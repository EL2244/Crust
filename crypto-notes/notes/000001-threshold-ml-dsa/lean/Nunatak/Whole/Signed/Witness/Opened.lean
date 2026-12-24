import Nunatak.Whole.Signed.Proof.Layer
import Nunatak.Engine.Keygen.Proof.Signed.Inv
/-! # Opened instances, in the game with signed broadcasts

A forger that opens one instance of the pair that it names wins only if a message was forged or the check failed to bind. A
forger that opens both instances never wins, under any scheme whose verifier draws nothing. -/
noncomputable section
namespace Nunatak.Whole.Signed.Witness
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Engine.Keygen.Bind (Unbound Tidy law_leaves third_facts peer_of leaves_and)
open Nunatak.Engine.Keygen.Signed (Scheme Said Plain bases Forged Next keyed hostBy hostBy_next play_eq)
open Nunatak.Whole.Bytes (Both)
open Nunatak.Whole.Bound (pairAt)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : FieldQ} {κ : Keygen.Kem} {Γ : Scheme} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α : Type} (c : Party)
  (code : Party → Said κ → Bytes) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Engine.Wire.Record F M L)
  (D : Keygen.Wire.Code G L') (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Keygen.Wire.Tag)
  (prf : PairKey → Name → Both L L' × KRec G) (expandA : Rho → Mat) (dg : Keygen.Signed.Digest G κ Γ) (H : Bytes → Out)
  (C : Engine.Wire.Code F M L)

/-- The runs of the game. -/
abbrev State (G : FieldQ) (κ : Keygen.Kem) (Γ : Scheme) (L L' : ℕ) := Keygen.Signed.Runs G κ Γ (Raw L) L'
/-- The instance of party j in run a is opened. -/
def Marked (a : ℕ) (j : Party) (s : State G κ Γ L L') : Prop := ∃ r, s[a]? = some r ∧ r.note.opened j
/-- The notes are in order, and hold no check of the corrupt party. -/
def Clear (s : State G κ Γ L L') : Prop := ∀ r ∈ s, Tidy r.base ∧ r.note.passed c = none ∧ r.note.forged c = none
theorem next_stays {pk m} {s s' : State G κ Γ L L'} (h : Next c code pk s m s') (t : Clear c s) :
    Clear c s' ∧ s.length ≤ s'.length ∧ ∀ a j, Marked a j s → Marked a j s' := by
  have ti := h.tidy fun r hr => (t r hr).1
  have set {k r r'} (e : s[k]? = some r) (o : ∀ j, r.note.opened j → r'.note.opened j) (a j) : Marked a j s → Marked a j (s.set k r') := by
    rintro ⟨u, eu, x⟩
    by_cases y : k = a
    · subst y
      exact ⟨r', List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, o j (Option.some.inj (eu.symm.trans e) ▸ x)⟩
    · exact ⟨u, (List.getElem?_set_ne y).trans eu, x⟩
  cases h with
  | still | other => exact ⟨t, le_rfl, fun _ _ => id⟩
  | start ρ w =>
    refine ⟨fun u hu => ⟨ti u hu, (List.mem_append.1 hu).elim (fun a => (t u a).2) fun a => List.mem_singleton.1 a ▸ ⟨rfl, rfl⟩⟩,
      by simp, fun a j ⟨u, eu, x⟩ => ⟨u, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 eu).1, eu], x⟩⟩
  | @deliver k r i bad peer ik d msg y g e hi live hy =>
    have tr := t r (List.mem_of_getElem? e)
    refine ⟨fun u hu => ⟨ti u hu, (List.mem_or_eq_of_mem_set hu).elim (fun a => (t u a).2) fun a => a ▸
      ⟨(Bind.noteAfter_ne c bad peer _ y.1 hi.symm _ _ _ g).2.2.2.2.trans tr.2.1, ?_⟩⟩, List.length_set.ge,
      set e (Bind.noteAfter_grows c bad peer _ y.1 (tr.1 i fun x => live (.inl x)) _ g).opened⟩
    show ((if _ then _ else _ : Party → Option (Said κ × Γ.Sig)) c) = none
    split
    exacts [(update_of_ne hi.symm _ _).trans tr.2.2, tr.2.2]
  | @abroad k r _ _ _ _ e =>
    exact ⟨fun u hu => ⟨ti u hu, (List.mem_or_eq_of_mem_set hu).elim (fun a => (t u a).2) fun a => a ▸
      (t r (List.mem_of_getElem? e)).2⟩, List.length_set.ge, set e fun _ => id⟩
  | @opens k r i e =>
    exact ⟨fun u hu => ⟨ti u hu, (List.mem_or_eq_of_mem_set hu).elim (fun a => (t u a).2) fun a => a ▸
      (t r (List.mem_of_getElem? e)).2⟩, List.length_set.ge, set e (Bind.openAt_grows r.base i).opened⟩
theorem stays (ks) (p : Keygen.Signed.Adversary G κ Γ (Raw L) α) {s : State G κ Γ L L'} (t : Clear c s) :
    Leaves (fun y => Clear c y.2 ∧ s.length ≤ y.2.length ∧ ∀ a j, Marked a j s → Marked a j y.2)
      (p.serve (keyed c code D nm Mac prf expandA dg ks) s) :=
  leaves_serve (Inv := fun u => Clear c u ∧ s.length ≤ u.length ∧ ∀ a j, Marked a j s → Marked a j u) (fun x u hu =>
    leaves_mono (hostBy_next c code _ D nm Mac prf expandA dg _ x u) fun _ ⟨_, n⟩ =>
      let ⟨a, b, d⟩ := next_stays c code n hu.1
      ⟨a, hu.2.1.trans b, fun k j m => d k j (hu.2.2 k j m)⟩) p ⟨t, le_rfl, fun _ _ => id⟩

variable [EarlyRule] (strong : Bool)
theorem outside_eq (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) : outside c e e' Fw expandA H C strong B =
    B.first.via guard >>= fun r => (r.1, ·) <$> after c e e' Fw H expandA C strong r.1 (B.two r.1 r.2) := by
  have h : B.one = (·, []) <$> B.first.via guard := serve_still guard B.first []
  rw [outside, h, bind_map_left]
theorem chance_univ (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) :
    chance c code e e' Fw D nm Mac prf expandA dg H C strong Set.univ B =
      Keygen.Signed.chance c code D nm Mac prf expandA dg (Wins c) (outside c e e' Fw expandA H C strong B) := by
  simp only [chance, Set.mem_univ, and_true]
/-- A first stage that starts a run after the part p₀, opens the instances of the parties in l in run 0 after the part p₁, and names
the pair k after the part p₂. -/
def opener {τ₀ τ₁ σ : Type} (ρ : Roles) (l : List Party) (k : ℕ) (p₀ : Keygen.Signed.Adversary G κ Γ (Raw L) τ₀)
    (p₁ : τ₀ → Keygen.Signed.Adversary G κ Γ (Raw L) τ₁)
    (p₂ : τ₁ → List (Option (PState G κ × (Party → κ.Coins))) → Keygen.Signed.Adversary G κ Γ (Raw L) σ) :
    Keygen.Signed.Adversary G κ Γ (Raw L) (ℕ × σ) := do
  let t₀ ← p₀
  ask (.start ρ)
  let t₁ ← p₁ t₀
  let shown ← l.mapM fun j => ask (.opens 0 j)
  (k, ·) <$> p₂ t₁ shown
theorem opener_marks {τ₀ τ₁ σ : Type} (ρ : Roles) (l : List Party) (hl : ∀ j ∈ l, j ≠ c) (k : ℕ)
    (p₀ : Keygen.Signed.Adversary G κ Γ (Raw L) τ₀) (p₁ : τ₀ → Keygen.Signed.Adversary G κ Γ (Raw L) τ₁)
    (p₂ : τ₁ → _ → Keygen.Signed.Adversary G κ Γ (Raw L) σ) (rest) (pl : Plain Γ code) :
    Leaves (fun y => y.1.1 = k ∧ Clear c y.2 ∧ ∀ j ∈ l, Marked 0 j y.2) (Keygen.Signed.play c code D nm Mac prf expandA dg
      (outside c e e' Fw expandA H C strong ⟨σ, opener ρ l k p₀ p₁ p₂, rest⟩)) := by
  rw [play_eq c D nm Mac prf expandA dg pl]
  refine leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun ks _ => ?_
  have all (l : List Party) (hl : ∀ j ∈ l, j ≠ c) (s : State G κ Γ L L') (t : Clear c s) (z : 0 < s.length) :
      Leaves (fun y => Clear c y.2 ∧ ∀ j ∈ l, Marked 0 j y.2) (((l.mapM fun j => ask (.opens 0 j)).via guard).serve
        (keyed c code D nm Mac prf expandA dg ks) s) := by
    induction l generalizing s with
    | nil => exact ⟨t, nofun⟩
    | cons j l ih =>
      simp only [List.mapM_cons, via_bind, serve_seq]
      refine leaves_bind (leaves_and (stays c code D nm Mac prf expandA dg ks _ t) (P' := fun y => Marked 0 j y.2) ?_)
        fun y ⟨⟨a, b, _⟩, m⟩ => leaves_bind (leaves_and (ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) y.2 a (by omega))
          (stays c code D nm Mac prf expandA dg ks _ a)) fun z ⟨⟨a', m'⟩, _, _, k⟩ => ⟨a', fun i hi => ?_⟩
      · simp only [ask, via_call, guard, serve_call, hostBy, Keygen.Signed.pre, List.getElem?_eq_getElem z,
          if_neg (hl j List.mem_cons_self)]
        exact ⟨_, List.getElem?_set_self z, update_self ..⟩
      · rcases List.mem_cons.1 hi with rfl | hi
        exacts [k _ _ m, m' i hi]
  rw [outside_eq]
  simp only [opener, via_bind, serve_seq, bind_assoc, via_map, serve_map, bind_map_left]
  refine leaves_bind (stays c code D nm Mac prf expandA dg ks _ nofun) fun y₀ h₀ => ?_
  refine leaves_bind (leaves_and (stays c code D nm Mac prf expandA dg ks _ h₀.1) (P' := fun y => 0 < y.2.length) ?_)
    fun y₁ h₁ => ?_
  · simp only [ask, via_call, guard, serve_call]
    exact fun _ _ _ => List.length_pos_iff.2 (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  refine leaves_bind (stays c code D nm Mac prf expandA dg ks _ h₁.1.1) fun y₂ h₂ => ?_
  refine leaves_bind (all l hl _ h₂.1 (h₁.2.trans_le h₂.2.1)) fun y₃ h₃ => ?_
  refine leaves_bind (stays c code D nm Mac prf expandA dg ks _ h₃.1) fun y₄ h₄ => ?_
  exact leaves_map _ (leaves_mono (stays c code D nm Mac prf expandA dg ks _ h₄.1) fun y₅ h₅ =>
    ⟨rfl, h₅.1, fun j hj => h₅.2.2 _ _ (h₄.2.2 _ _ (h₃.2 j hj))⟩)
omit [EarlyRule] in
/-- The instance on which a win counts is an honest party's, and is not opened. -/
theorem wins_at {s : State G κ Γ L L'} (t : Clear c s) {y : ℕ × Prop} (h : Wins c y (s.map (·.note))) :
    ∃ i ≠ c, ¬ Marked (pairAt c y.1 i) i s ∧ (Marked (pairAt c y.1 (third i c)) (third i c) s →
      Forged (s.map (·.note)) ∨ Unbound c (bases (s.map (·.note)))) := by
  obtain ⟨-, i, n, en, pa, no, op⟩ := h
  have at' {k : ℕ} {r} (e : s[k]? = some r) : (s.map (·.note))[k]? = some r.note := by rw [List.getElem?_map, e]; rfl
  obtain ⟨r, er, rfl⟩ : ∃ r, s[pairAt c y.1 i]? = some r ∧ r.note = n := by
    rwa [List.getElem?_map, Option.map_eq_some_iff] at en
  refine ⟨i, ?_, fun ⟨u, eu, x⟩ => no (Option.some.inj (eu.symm.trans er) ▸ x), fun ⟨u, eu, x⟩ => pa.symm.imp
    (fun f => ⟨_, List.mem_of_getElem? en, i, f⟩) fun pa => ⟨pairAt c y.1 i, i, r.note.toNote, _, ?_, pa,
      fun a => op _ _ ((a _).2 rfl) (at' eu) x⟩⟩
  · rintro rfl
    have := t r (List.mem_of_getElem? er)
    simp [this.2.1, this.2.2] at pa
  · rw [bases, List.getElem?_map, en]; rfl
/-- **One opened instance.** A forger that opens the instance of an honest party in run 0 at some point of its first stage, and names
a pair with that instance, wins at most with the two terms of EUF-CMA, the chance of a collision of the digest and `n² / 2^255`. -/
theorem opened_one_of (binds : Keygen.Signed.Binds) [Nonempty Γ.Sig] {τ₀ τ₁ σ : Type} (ρ : Roles) {j : Party} (hj : j ≠ c) {k : ℕ}
    (hk : pairAt c k j = 0) (p₀ : Keygen.Signed.Adversary G κ Γ (Raw L) τ₀) (p₁ : τ₀ → Keygen.Signed.Adversary G κ Γ (Raw L) τ₁)
    (p₂ : τ₁ → _ → Keygen.Signed.Adversary G κ Γ (Raw L) σ) (rest) (n₁ n : ℕ) (pl : Plain Γ code) :
    let B : Forger (signed G κ Γ L c) F M (.plain H expandA) := ⟨σ, opener ρ [j] k p₀ p₁ p₂, rest⟩
    Starts c B n₁ n → chance c code e e' Fw D nm Mac prf expandA dg H C strong Set.univ B ≤
      forgeries c code e e' Fw D nm Mac prf expandA dg H C strong B +
        collides c code e e' Fw D nm Mac prf expandA dg H C strong B + n ^ 2 / 2 ^ 255 := by
  intro B hn
  refine le_trans ?_ (binds G κ Γ _ L' D nm Mac prf expandA c code dg _ _ n pl
    ((outside_calls c e e' Fw expandA H C strong B (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) hn.2).of_le
      (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) h <;> exact h)))
  refine Env.pr_mono_map _ _ fun y hy w => ?_
  obtain ⟨a, t, m⟩ := law_leaves _ (opener_marks c code e e' Fw D nm Mac prf expandA dg H C strong ρ [j] (by simpa) k p₀ p₁ p₂
    rest pl) y hy
  obtain ⟨i, hi, no, h⟩ := wins_at c t w.1
  have m : Marked (pairAt c y.1.1 j) j y.2 := by rw [a, hk]; exact m j List.mem_cons_self
  obtain rfl := peer_of i j c hi hj fun x => no (x ▸ m)
  exact (h m).imp_right .inl
/-- **Two opened instances.** A forger that opens both instances of run 0 at some point of its first stage, and names that pair, never
wins. -/
theorem opened_lost {τ₀ τ₁ σ : Type} (ρ : Roles) (p₀ : Keygen.Signed.Adversary G κ Γ (Raw L) τ₀)
    (p₁ : τ₀ → Keygen.Signed.Adversary G κ Γ (Raw L) τ₁) (p₂ : τ₁ → _ → Keygen.Signed.Adversary G κ Γ (Raw L) σ) (rest)
    (pl : Plain Γ code) :
    chance c code e e' Fw D nm Mac prf expandA dg H C strong Set.univ ⟨σ, opener ρ [c + 1, c + 2] 0 p₀ p₁ p₂, rest⟩ = 0 := by
  obtain ⟨h1, h2, -, -, -, all⟩ := Control.parties c
  have h := opener_marks c code e e' Fw D nm Mac prf expandA dg H C strong ρ [c + 1, c + 2] (by simp [h2]) 0 p₀ p₁ p₂ rest pl
  have z (j : Party) : pairAt c 0 j = 0 := ite_self _
  refine le_antisymm ?_ (Env.pr_nonneg _ _)
  refine (Env.pr_mono_map _ _ (B := fun _ => False) fun y hy w => ?_).trans_eq ?_
  · obtain ⟨a, t, b⟩ := law_leaves _ h y hy
    obtain ⟨i, hi, no, -⟩ := wins_at c t w.1
    rw [a, z] at no
    rcases all i with rfl | rfl | rfl
    exacts [hi rfl, no (b _ List.mem_cons_self), no (b _ (by simp))]
  · rw [Env.Pr, Env.law_map, ← mean_ind_true, mean_map]; simp [ind]
end Nunatak.Whole.Signed.Witness
