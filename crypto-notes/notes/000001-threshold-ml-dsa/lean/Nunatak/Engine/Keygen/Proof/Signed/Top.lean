import Nunatak.Engine.Keygen.Proof.Signed.Forge
import Nunatak.Engine.Keygen.Proof.Signed.Counts
/-! # The binding, and the reduction to the byte game -/
noncomputable section
namespace Nunatak.Engine.Keygen.Signed
open Classical Finset Function Common Nunatak.Protocol Nunatak.Whole
open Bind (Paired Unbound Clash hostOn draws)
variable {G : FieldQ} {κ : Kem} {Γ : Scheme} {Yb Y α : Type} {L : ℕ} {c : Party}

theorem level_at {N : List (Bind.Note κ)} {k : ℕ} {n} : (N.map level)[k]? = some n ↔ ∃ m, N[k]? = some m ∧ level m = n := by
  rw [List.getElem?_map, Option.map_eq_some_iff]
theorem paired_level {N : List (Bind.Note κ)} {k i a} : Paired c (N.map level) k i a ↔ Paired c N k i a := by
  constructor
  · rintro ⟨_, _, e, e', h⟩
    obtain ⟨n, a₁, rfl⟩ := level_at.1 e
    obtain ⟨n', a₂, rfl⟩ := level_at.1 e'
    exact ⟨n, n', a₁, a₂, by simpa only [level, Option.isSome_map] using h⟩
  · rintro ⟨n, n', e, e', h⟩
    exact ⟨_, _, level_at.2 ⟨n, e, rfl⟩, level_at.2 ⟨n', e', rfl⟩, by simpa only [level, Option.isSome_map] using h⟩
theorem unbound_level {N : List (Bind.Note κ)} : Unbound c (N.map level) ↔ Unbound c N := by
  simp only [Unbound, paired_level]
  constructor
  · rintro ⟨k, i, _, a, e, h⟩
    obtain ⟨n, a₁, rfl⟩ := level_at.1 e
    exact ⟨k, i, n, a, a₁, h⟩
  · rintro ⟨k, i, n, a, e, h⟩
    exact ⟨k, i, _, a, level_at.2 ⟨n, e, rfl⟩, h⟩
theorem wins_level {y} {N : List (Note κ Γ)} (h : Wins c y N) (n : ¬ Forged N) : Bind.Wins c y ((bases N).map level) := by
  obtain ⟨g, m, e, pa, no, op⟩ := h
  refine ⟨g, level m.toNote, level_at.2 ⟨_, by rw [bases, List.getElem?_map, e]; rfl, rfl⟩,
    pa.resolve_right fun x => n ⟨m, List.mem_of_getElem? e, _, x⟩, no, fun a n' p e' => ?_⟩
  obtain ⟨u, a₁, rfl⟩ := level_at.1 e'
  rw [bases, List.getElem?_map, Option.map_eq_some_iff] at a₁
  obtain ⟨v, a₂, rfl⟩ := a₁
  exact op a v (paired_level.1 p) a₂
theorem clash_low {s : List (Run G κ Γ Y)} (h : Clash c (s.map Run.base)) : Clash c (s.map low) := by
  obtain ⟨a, a', r, r', j, ne, hj, e, e', x⟩ := h
  rw [List.getElem?_map, Option.map_eq_some_iff] at e e'
  obtain ⟨u, e, rfl⟩ := e
  obtain ⟨u', e', rfl⟩ := e'
  exact ⟨a, a', low u, low u', j, ne, hj, by rw [List.getElem?_map, e]; rfl, by rw [List.getElem?_map, e']; rfl, x⟩

theorem collides_of {s : List (Run G κ Γ Y)} (h : Bind.Collides ((s.map Run.base).map Bind.Run.note)) : Collides (s.map Run.note) := by
  obtain ⟨_, hn, _, hn', i, i', d, e, e', ne⟩ := h
  obtain ⟨_, a, rfl⟩ := List.mem_map.1 hn
  obtain ⟨_, a', rfl⟩ := List.mem_map.1 hn'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 a
  obtain ⟨r', hr', rfl⟩ := List.mem_map.1 a'
  exact ⟨_, List.mem_map_of_mem hr, i, d, e, _, List.mem_map_of_mem hr', .inl ⟨i', e', fun x => ne (Prod.mk.inj x).2⟩⟩
theorem split_collides {s : List (Run G κ Γ Y)} (t : Bind.Inv c (s.map Run.base)) (h : Split c (s.map Run.note)) :
    Collides (s.map Run.note) := by
  obtain ⟨_, hn, i, a, n', pa, e, ne⟩ := h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hn
  obtain ⟨-, u, g, eu, x, y⟩ := ((t r.base (List.mem_map_of_mem hr)).2 i).2 a pa
  rw [List.getElem?_map, Option.map_eq_some_iff] at e eu
  obtain ⟨v, e, rfl⟩ := e
  obtain ⟨v', e', rfl⟩ := eu
  obtain rfl := Option.some.inj (e.symm.trans e')
  exact ⟨_, hn, i, g, x, _, List.mem_map_of_mem (List.mem_of_getElem? e), .inl ⟨_, y, fun z => ne (Prod.mk.inj z).1.symm⟩⟩
section Play
variable [Fintype Yb] [Nonempty Yb] (c) {code : Party → Said κ → Bytes} (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
  (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ Γ)
theorem play_inv (h : Plain Γ code) (B : Adversary G κ Γ Yb α) :
    Leaves (fun y => Inv c y.2 ∧ (Lent (y.2.map Run.note) → Collides (y.2.map Run.note))) (play c code C nm Mac F expandA dg B) := by
  rw [play_eq c C nm Mac F expandA dg h]
  exact leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun ks _ => leaves_mono (leaves_serve
    (Inv := fun s => Inv c s ∧ ∀ r ∈ s, Heads c (fun i => (ks i).1) r) (fun x s hs => leaves_mono
      (hostBy_next c code _ C nm Mac F expandA dg _ x s) fun _ ⟨_, m⟩ => ⟨m.inv hs.1, m.heads hs.1.1 hs.2⟩) B ⟨inv_nil, nofun⟩)
    fun _ a => ⟨a.1, lent_collides a.2⟩
/-- A forged message is a forgery or a collision. -/
theorem forged_le [Nonempty Γ.Sig] (h : Plain Γ code) (B : Adversary G κ Γ Yb α) :
    chance c code C nm Mac F expandA dg (fun _ N => Forged N ∨ Collides N) B ≤
      forgeries c code C nm Mac F expandA dg B + chance c code C nm Mac F expandA dg (fun _ => Collides) B := by
  refine le_trans ?_ (add_le_add (forges G κ Γ Yb L C nm Mac F expandA c code dg α B h) le_rfl)
  rw [chance, chance, chance]
  exact Env.pr_le_add_of_imp _ _ fun y hy x => (Classical.em _).elim .inr fun no => .inl ⟨x.resolve_right no,
    fun l => no ((Bind.law_leaves _ (play_inv c C nm Mac F expandA dg h B) y hy).2 l)⟩
end Play

theorem binds : Binds := by
  intro G κ Γ _ Yb _ _ L C nm Mac F expandA c code dg α B n h hn
  have fg := forged_le c C nm Mac F expandA dg h B
  have cl := (strip_le c C nm Mac F expandA dg h (fun _ b => Clash c b) B).trans (Bind.clash_rare c C nm Mac F expandA flat _
    (strip_starts c code dg (hn.of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) h <;> exact h))))
  have inv := play_inv c C nm Mac F expandA dg h B
  refine le_trans ?_ (add_le_add fg cl)
  rw [chance, chance]
  generalize play c code C nm Mac F expandA dg B = p at *
  refine Env.pr_le_add_of_imp (Env.random Call.law) p fun y hy x => ?_
  by_cases f : Forged (y.2.map Run.note)
  · exact .inl (.inl f)
  have no := not_exists.1 (mt forged_iff.2 f)
  have t := (Bind.law_leaves _ inv y hy).1.2 no
  have e : bases (y.2.map Run.note) = (y.2.map Run.base).map Bind.Run.note := by simp only [bases, List.map_map]; rfl
  rcases x.resolve_left f with x | x
  · exact (Bind.unbound_cases t (e ▸ x)).imp (fun z => .inr (collides_of z)) fun z => ⟨clash_low z, no⟩
  · exact .inl (.inr (split_collides t x))
theorem near : Near := by
  intro G κ Γ _ Yb _ _ L C nm Mac F expandA c code dg α E B h
  have up (E : α → List (Bind.Note κ) → Prop) : chance c code C nm Mac F expandA dg (fun y N => E y ((bases N).map level)) B ≤
      Bind.chance c C nm Mac F expandA flat E (strip c code dg B) + (forgeries c code C nm Mac F expandA dg B +
        chance c code C nm Mac F expandA dg (fun _ => Collides) B) := by
    refine le_trans ?_ (add_le_add (strips G κ Γ Yb L C nm Mac F expandA c code dg α E B h) (forged_le c C nm Mac F expandA dg h B))
    rw [chance, chance, chance]
    exact Env.pr_le_add_of_imp _ _ fun _ _ x => (Classical.em _).elim (fun f => .inr (.inl f)) fun f => .inl ⟨x, f⟩
  have a := up E
  have b := up fun y N => ¬ E y N
  have n₁ : chance c code C nm Mac F expandA dg (fun y N => ¬ E y ((bases N).map level)) B =
      1 - chance c code C nm Mac F expandA dg (fun y N => E y ((bases N).map level)) B := by
    rw [chance, chance, ← Env.pr_not, Functor.map_map]
  have n₂ : Bind.chance c C nm Mac F expandA flat (fun y N => ¬ E y N) (strip c code dg B) =
      1 - Bind.chance c C nm Mac F expandA flat E (strip c code dg B) := by
    rw [Bind.chance_eq, Bind.chance_eq, ← Env.pr_not, Functor.map_map]
  rw [n₁, n₂] at b
  rw [abs_le]
  constructor <;> linarith
theorem clean_level {N : List (Bind.Note κ)} {K} : Bind.Clean c (N.map level) K ↔ Bind.Clean c N K := by
  simp only [Bind.Clean, level_at]
  constructor
  · intro h i hi n e
    obtain ⟨a, b, d, f⟩ := h i hi _ ⟨n, e, rfl⟩
    refine ⟨a, fun x hx => ?_, d, fun n' e' => f (level n') ⟨n', e', rfl⟩⟩
    obtain ⟨_, ⟨m, e', rfl⟩, z⟩ := b x hx
    exact ⟨m, e', z⟩
  · rintro h i hi _ ⟨n, e, rfl⟩
    obtain ⟨a, b, d, f⟩ := h i hi n e
    refine ⟨a, fun x hx => ?_, d, ?_⟩
    · obtain ⟨m, e', z⟩ := b x hx
      exact ⟨_, ⟨m, e', rfl⟩, z⟩
    · rintro _ ⟨m, e', rfl⟩
      exact f m e'
theorem realizes_of (below : Bind.Realizes) : Realizes := by
  intro G κ Γ _ Yr Yb _ _ _ _ rd L C nm Mac F expandA c code dg B K d q hE h one hd hq F' A
  obtain ⟨n₁, n₂⟩ := (counts G κ Γ Yb L C nm Mac F' expandA c code dg _ B).2.1 d q one hd hq
  have a := below G κ Yr Yb rd L C nm Mac F expandA c flat (strip c code dg B) K d (q + d) hE (fun _ _ => trivial) n₁ n₂
  have b := near G κ Γ Yb L C nm Mac F' expandA c code dg _ (fun g N => g ∧ Bind.Clean c N K) B h
  simp only [clean_level] at b
  rw [show q + d + 301 * d = q + 302 * d by omega] at a
  rw [add_assoc, add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add b a)
theorem reduces_of (one : Bind.OnePair) : Reduces := by
  intro G κ Γ _ Yb _ _ L C nm Mac F expandA c code dg B n h hn
  have bd := binds G κ Γ Yb L C nm Mac F expandA c code dg _ B n h hn
  have st := strips G κ Γ Yb L C nm Mac F expandA c code dg _ (fun y N => Bind.Wins c y N ∧ ¬ Unbound c N) B h
  have hn' := strip_starts c code dg (hn.of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) h <;> exact h))
  have a : chance c code C nm Mac F expandA dg (Wins c) B ≤ chance c code C nm Mac F expandA dg
      (fun y N => (Bind.Wins c y ((bases N).map level) ∧ ¬ Unbound c ((bases N).map level)) ∧ ¬ Forged N) B +
      chance c code C nm Mac F expandA dg (fun _ N => Forged N ∨ Unbound c (bases N) ∨ Split c N) B := by
    rw [chance, chance, chance]
    exact Env.pr_le_add_of_imp _ _ fun y _ x => (Classical.em _).elim .inr fun no =>
      .inl ⟨⟨wins_level x fun f => no (.inl f), fun u => no (.inr (.inl (unbound_level.1 u)))⟩, fun f => no (.inl f)⟩
  generalize strip c code dg B = B' at *
  let p := B'.serve (hostOn c C nm Mac F expandA flat fun _ => draws) []
  let A (k₁ k₂ : ℕ) (y : ((ℕ × Party) × Prop) × Bind.Runs G κ Yb L) : Prop :=
    (y.1.2 ∧ y.1.1.1 = Bind.pair c k₁ k₂ y.1.1.2) ∧ Bind.Clean c (y.2.map Bind.Run.note) (Bind.pair c k₁ k₂)
  have m := Env.pr_mono_map (Env.random Call.law) p
    (A := fun y => Bind.Wins c y.1 (y.2.map Bind.Run.note) ∧ ¬ Unbound c (y.2.map Bind.Run.note))
    (B := fun y => ∃ k₁ ∈ range n, ∃ k₂ ∈ range n, A k₁ k₂ y) fun y hy x => by
      have l := Bind.law_leaves _ (Bind.play_length c C nm Mac F expandA flat _ hn') y hy
      obtain ⟨k₁, l₁, k₂, l₂, z⟩ := Bind.wins_clean (Bind.law_leaves _ (Bind.play_inv c C nm Mac F expandA flat _ B') y hy) x.1 x.2
      exact ⟨k₁, mem_range.2 (l₁.trans_le l), k₂, mem_range.2 (l₂.trans_le l), z⟩
  have e (k₁ k₂ : ℕ) : (Env.random Call.law).Pr (A k₁ k₂ <$> p) = Wire.realPr C nm Mac F c expandA
      (Bind.onePair c C nm Mac F expandA flat (Bind.pair c k₁ k₂) (Bind.within (Bind.pair c k₁ k₂) B')) := by
    rw [← one, Bind.chance_eq, Bind.within, serve_map, Functor.map_map]
  have b := (Bind.pr_exists_le (Env.random Call.law) p (range n) fun k₁ y => ∃ k₂ ∈ range n, A k₁ k₂ y).trans
    (sum_le_sum fun k₁ _ => (Bind.pr_exists_le (Env.random Call.law) p (range n) (A k₁)).trans_eq (sum_congr rfl fun k₂ _ => e k₁ k₂))
  rw [Bind.chance_eq] at st
  rw [add_assoc, add_assoc, ← add_assoc (forgeries ..)]
  exact a.trans (add_le_add (st.trans (m.trans b)) bd)
end Nunatak.Engine.Keygen.Signed
