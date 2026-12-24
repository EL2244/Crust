import Gyre.Records.Late.Proof.ChainBad
import Common.Tools.Mean
/-! # The game on hash chains that bounds luck -/
noncomputable section
namespace Gyre.Records.Late.Chain
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open scoped BigOperators
variable {p : Setup} {κ : Kinds p}

/-- Inputs of the hash, keys that are hashed, and challenges. -/
abbrev Point (κ : Kinds p) := κ.Node ⊕ Place κ ⊕ κ.Digest
abbrev Val (κ : Kinds p) := κ.Digest × Ext Fq
abbrev Far (κ : Kinds p) := Place κ ⊕ Option κ.Key × κ.Digest × κ.Digest × κ.Slot × ℕ × ℕ
abbrev Far.Out : Far κ → Type := Two (fun _ => κ.Long) fun _ => Fq
instance : (z : Far κ) → Fintype z.Out | .inl _ => κ.finL | .inr _ => inferInstanceAs (Fintype Fq)
instance : (z : Far κ) → Nonempty z.Out | .inl _ => ⟨(default : κ.Long)⟩ | .inr _ => ⟨(0 : Fq)⟩
variable (F : Format κ) (names : κ.Node → Finset κ.Digest) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
def know (D : Finset (Point κ × Val κ)) : Know κ :=
  ⟨fun a d => a.Wf F ∧ ∃ g, value g (F.code a) = d ∧ ∀ n ∈ reads g (F.code a), ∃ y, (.inl n, y) ∈ D ∧ y.1 = g n,
    fun a d => ∃ y, (.inr (.inl a), y) ∈ D ∧ y.1 = d⟩
def named : Point κ → Finset κ.Digest | .inl n => names n | .inr (.inl _) => ∅ | .inr (.inr d) => {d}
def partOf : Point κ → Option ℕ | .inr (.inr _) => some 0 | _ => none
/-- The game for a fixed table `g` of streams and pads. -/
def game (g : (z : Far κ) → z.Out) (l : ℕ) : HashChain.Game (Draws κ) (Point κ) (Val κ) κ.Digest where
  ω := unif _
  head := Prod.fst
  part _ := partOf
  names _ := named names
  wit w D x := (∀ a ∈ D, (partOf a.1).isSome → ∀ b ∈ D, (partOf b.1).isSome → a = b) ∧ #{a ∈ D | partOf a.1 = none} ≤ l ∧
    (∀ a ∈ D, a.1 ≠ x → ∃ b ∈ D, b.1 ≠ a.1 ∧ a.2.1 ∈ named names b.1) ∧
    ∃ a y, x = .inr (.inr a) ∧ (x, y) ∈ D ∧ Bad (fun z => g (.inl z)) w (know F D) Γ H E a y.2

theorem value_congr {g g' : κ.Node → κ.Digest} {c} (h : ∀ n ∈ reads g c, g' n = g n) : value g' c = value g c ∧ reads g' c = reads g c := by
  induction c with
  | ret a => exact ⟨rfl, rfl⟩
  | draw => exact ⟨rfl, rfl⟩
  | ask x k ih =>
    simp only [value, reads, h x List.mem_cons_self]
    have := ih (g x) fun n hn => h n (List.mem_cons_of_mem _ hn)
    exact ⟨this.1, by rw [this.2]⟩
theorem length_reads (g : κ.Node → κ.Digest) {c} {n : ℕ} (h : Law.Plain (fun _ => true) c n) : (reads g c).length ≤ n := by
  induction c generalizing n with
  | ret a => exact Nat.zero_le _
  | draw => exact Nat.zero_le _
  | ask x k ih => have := ih _ (h.2.2 (g x)); have := h.2.1; simp only [reads, List.length_cons]; omega
variable {F names} {c ν : ℕ}
theorem know_firm (ok : F.Ok names c ν) {D : Finset (Point κ × Val κ)} (one : ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 → a = b)
    (no : ¬ HashChain.Clash Prod.fst D) : (know F D).Firm := by
  refine ⟨?_, ?_⟩
  · let g₀ (n : κ.Node) : κ.Digest := (epsilon fun y : Val κ => (Sum.inl n, y) ∈ D).1
    have e {n y} (h : (Sum.inl n, y) ∈ D) : g₀ n = y.1 :=
      congrArg (·.2.1) (one _ (epsilon_spec (p := fun y : Val κ => (Sum.inl n, y) ∈ D) ⟨y, h⟩) _ h rfl)
    have norm {a d} (h : (know F D).dat a d) : value g₀ (F.code a) = d ∧ ∀ n ∈ reads g₀ (F.code a), ∃ y, (.inl n, y) ∈ D ∧ y.1 = g₀ n := by
      obtain ⟨-, g, h₁, h₂⟩ := h
      obtain ⟨b₁, b₂⟩ := value_congr (g' := g₀) fun n hn => (h₂ n hn).elim fun y b => (e b.1).trans b.2
      exact ⟨b₁.trans h₁, fun n hn => (h₂ n (b₂ ▸ hn)).imp fun y b => ⟨b.1, (e b.1).symm⟩⟩
    intro a b d ha hb
    obtain ⟨a₁, a₂⟩ := norm ha; obtain ⟨b₁, b₂⟩ := norm hb
    refine (ok.binds g₀ a b ha.1 hb.1 (a₁.trans b₁.symm)).resolve_right fun ⟨x, hx, y, hy, ne, h⟩ => ?_
    obtain ⟨u, hu, eu⟩ := a₂ x hx; obtain ⟨v, hv, ev⟩ := b₂ y hy
    exact no ⟨_, hu, _, hv, fun h => ne (Sum.inl.inj h), eu.trans (h.trans ev.symm)⟩
  · rintro a b d ⟨u, hu, eu⟩ ⟨v, hv, ev⟩
    by_contra ne
    exact no ⟨_, hu, _, hv, fun h => ne (Sum.inl.inj (Sum.inr.inj h)), eu.trans ev.symm⟩
theorem unif_snd {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] : (unif (α × β)).map Prod.snd = unif β :=
  ext_mean fun φ => by rw [mean_map, mean_unif_prod]; exact mean_const _ (mean (unif β) φ)
theorem unif_fst {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] : (unif (α × β)).map Prod.fst = unif α :=
  ext_mean fun φ => by rw [mean_map, mean_unif_prod]; simp only [mean_const]
theorem game_ok (ok : F.Ok names c ν) (g) : (game F names Γ H E g (sizes κ Γ c ν).l).Ok (sizes κ Γ c ν) where
  spread t := by
    have : (unif (Val κ)).toOuterMeasure {y | y.1 = t} = ((unif (Val κ)).map Prod.fst).toOuterMeasure {t} := by
      rw [PMF.toOuterMeasure_map_apply]; rfl
    refine this.trans_le ?_
    rw [unif_fst, PMF.toOuterMeasure_apply_singleton, unif_apply]
    simp [sizes, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (Fintype.card_pos (α := κ.Digest)))]
  few _ x := by
    rcases x with n | a | d
    exacts [(ok.few n).trans (Nat.le_succ _), Nat.zero_le _, Nat.succ_pos _]
  parts _ x r h := by rcases x with n | a | d <;> cases h; exact one_pos
  last := by rintro _ _ _ ⟨-, -, -, a, y, rfl, h, -⟩; exact ⟨⟨y, h⟩, rfl⟩
  one := fun _ _ _ h a ha b hb u e => h.1 a ha u b hb (by rw [show partOf b.1 = partOf a.1 from e.symm]; exact u)
  rest := fun _ _ _ h => by convert h.2.1; rfl
  linked := fun _ _ _ h => h.2.2.1
  rare w D x r one no hx hr := by
    obtain ⟨a, rfl⟩ : ∃ a, x = .inr (.inr a) := by rcases x with n | a | d <;> first | exact ⟨_, rfl⟩ | cases hr
    refine le_trans (MeasureTheory.measure_mono (t := Prod.snd ⁻¹' {r | Bad (fun z => g (.inl z)) w (know F D) Γ H E a r}) ?_) ?_
    · rintro y ⟨D', hD, -, -, -, a', y', e, h, b⟩
      cases e
      have back {u : Point κ × Val κ} (hu : u ∈ D') (ne : u.1 ≠ .inr (.inr a)) : u ∈ D :=
        (mem_insert.1 (by convert hD hu)).resolve_left fun e => ne (by rw [e])
      obtain rfl : y' = y := by
        rcases mem_insert.1 (by convert hD h : _ ∈ insert (_, y) D) with e | e
        exacts [(Prod.mk.inj e).2, (hx _ e).elim]
      refine Bad.mono (K := know F D') (K' := know F D) ⟨fun a d ⟨h₀, g, h₁, h₂⟩ => ⟨h₀, g, h₁, fun n hn => (h₂ n hn).imp fun y b => ⟨back b.1 (by simp), b.2⟩⟩, ?_⟩ b
      exact fun a d ⟨y, h₁, h₂⟩ => ⟨y, back h₁ (by simp), h₂⟩
    · rw [← PMF.toOuterMeasure_map_apply, unif_snd]
      exact bad_rare (know_firm ok one no) a

/-! ## A witness from lists of data and keys -/
variable (A : List (Datum κ × κ.Digest)) (B : List (Place κ × κ.Digest))
def lists : Know κ := ⟨fun a d => (a, d) ∈ A, fun a d => (a, d) ∈ B⟩
/-- The digests that hang from `a` through the data of `A`. -/
inductive Tied (a : κ.Digest) : κ.Digest → Prop
  | base : Tied a a
  | step {u d d'} : (u, d) ∈ A → Tied a d → d' ∈ u.refs → Tied a d'
variable {A B}
theorem Tied.mono {A'} (h : A ⊆ A') {a d : κ.Digest} (t : Tied A a d) : Tied A' a d := by
  induction t with
  | base => exact .base
  | step b _ c ih => exact ih.step (h b) c
theorem witness (ok : F.Ok names c ν) (g : (z : Far κ) → z.Out) (w : Draws κ) (γ : Point κ → Val κ) {D : Finset (Point κ × Val κ)} {a : κ.Digest} {l : ℕ}
    (wf : ∀ u ∈ A, u.1.Wf F) (hA : ∀ u ∈ A, Tied A a u.2 ∧ u.2 = value (fun n => (γ (.inl n)).1) (F.code u.1) ∧
      ∀ n ∈ reads (fun n => (γ (.inl n)).1) (F.code u.1), (.inl n, γ (.inl n)) ∈ D)
    (hB : ∀ u ∈ B, Tied A a u.2 ∧ u.2 = (γ (.inr (.inl u.1))).1 ∧ (.inr (.inl u.1), γ (.inr (.inl u.1))) ∈ D)
    (hx : (.inr (.inr a), γ (.inr (.inr a))) ∈ D) (hl : c * A.length + B.length ≤ l)
    (bad : Bad (fun z => g (.inl z)) w (lists A B) Γ H E a (γ (.inr (.inr a))).2) : (game F names Γ H E g l).Wins w D := by
  rename' g => far
  set g : κ.Node → κ.Digest := fun n => (γ (.inl n)).1
  let x : Point κ := .inr (.inr a)
  let L : List (Point κ) := A.flatMap (fun u => (reads g (F.code u.1)).map .inl) ++ B.map fun u => .inr (.inl u.1)
  let D' : Finset (Point κ × Val κ) := ((x :: L).map fun v => (v, γ v)).toFinset
  have mem {u : Point κ × Val κ} : u ∈ D' ↔ (u.1 = x ∨ u.1 ∈ L) ∧ u.2 = γ u.1 := by
    simp only [D', List.mem_toFinset, List.mem_map, List.mem_cons]
    exact ⟨fun ⟨v, h, e⟩ => e ▸ ⟨h, rfl⟩, fun h => ⟨u.1, h.1, Prod.ext rfl h.2.symm⟩⟩
  have inA {u n} (hu : u ∈ A) (hn : n ∈ reads g (F.code u.1)) : Sum.inl n ∈ L :=
    List.mem_append_left _ (List.mem_flatMap.2 ⟨u, hu, List.mem_map_of_mem hn⟩)
  have inB {u} (hu : u ∈ B) : Sum.inr (.inl u.1) ∈ L := List.mem_append_right _ (List.mem_map.2 ⟨u, hu, rfl⟩)
  have cases {v} (hv : v ∈ L) : (∃ u ∈ A, ∃ n ∈ reads g (F.code u.1), v = .inl n) ∨ ∃ u ∈ B, v = .inr (.inl u.1) := by
    rcases List.mem_append.1 hv with h | h
    · obtain ⟨u, hu, h⟩ := List.mem_flatMap.1 h; obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h; exact .inl ⟨u, hu, n, hn, rfl⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h; exact .inr ⟨u, hu, rfl⟩
  have none {v} (hv : v ∈ L) : partOf v = none := by rcases cases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  let Reach := Relation.ReflTransGen (fun u v : Point κ => v ∈ L ∧ (γ v).1 ∈ named names u) x
  have down {u} (hu : u ∈ A) (h : ∃ v, Reach v ∧ u.2 ∈ named names v) {n} (hn : n ∈ reads g (F.code u.1)) : Reach (.inl n) := by
    obtain ⟨v, hv, h⟩ := h
    obtain ⟨y, hy, e, r⟩ := ok.reached g u.1 (wf u hu) n hn
    have : Reach (.inl y) := hv.tail ⟨inA hu hy, by rw [(hA u hu).2.1, ← e] at h; exact h⟩
    clear hn
    induction r with
    | refl => exact this
    | tail _ s ih => exact ih.tail ⟨inA hu s.1, s.2⟩
  have tied {d} (t : Tied A a d) : ∃ v, Reach v ∧ d ∈ named names v := by
    induction t with
    | base => exact ⟨x, .refl, mem_singleton_self _⟩
    | step b _ r ih => obtain ⟨y, hy, h⟩ := ok.refs g _ (wf _ b) _ r; exact ⟨_, down b ih hy, h⟩
  have reach {v} (hv : v ∈ L) : Reach v := by
    rcases cases hv with ⟨u, hu, n, hn, rfl⟩ | ⟨u, hu, rfl⟩
    · exact down hu (tied (hA u hu).1) hn
    · obtain ⟨v, r, h⟩ := tied (hB u hu).1
      exact r.tail ⟨hv, (hB u hu).2.1 ▸ h⟩
  have link {v} (r : Reach v) (ne : v ≠ x) : ∃ u, (u = x ∨ u ∈ L) ∧ u ≠ v ∧ (γ v).1 ∈ named names u := by
    induction r with
    | refl => exact (ne rfl).elim
    | @tail u v r s ih =>
      by_cases e : u = v
      · subst e; exact ih ne
      · exact ⟨u, by cases r with | refl => exact .inl rfl | tail _ s => exact .inr s.1, e, s.2⟩
  refine .inr ⟨D', fun u hu => ?_, x, fun u hu pu v hv pv => ?_, ?_, fun u hu ne => ?_, a, γ x, rfl, mem.2 ⟨.inl rfl, rfl⟩, bad.mono ⟨?_, ?_⟩⟩
  · obtain ⟨v, y⟩ := u
    obtain ⟨h, rfl⟩ : (v = x ∨ v ∈ L) ∧ y = γ v := mem.1 hu
    rcases h with rfl | h
    · exact hx
    · rcases cases h with ⟨u, hv, n, hn, rfl⟩ | ⟨u, hv, rfl⟩
      exacts [(hA u hv).2.2 n hn, (hB u hv).2.2]
  · have e {u : Point κ × Val κ} (hu : u ∈ D') (pu : (partOf u.1).isSome) : u = (x, γ x) := by
      obtain ⟨h | h, e⟩ := mem.1 hu
      · exact Prod.ext h (h ▸ e)
      · rw [none h] at pu; cases pu
    rw [e hu pu, e hv pv]
  · refine (card_le_card (t := (L.map fun v => (v, γ v)).toFinset) fun u hu => ?_).trans ((List.toFinset_card_le _).trans (le_trans ?_ hl))
    · obtain ⟨h | h, e⟩ := mem.1 (mem_filter.1 hu).1
      · have := (mem_filter.1 hu).2; rw [h] at this; cases this
      · exact List.mem_toFinset.2 (List.mem_map.2 ⟨u.1, h, Prod.ext rfl e.symm⟩)
    · simp only [L, List.length_map, List.length_append, List.length_flatMap]
      refine Nat.add_le_add_right ((List.sum_le_card_nsmul _ c fun n hn => ?_).trans (by simp [mul_comm])) _
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hn
      exact length_reads g (ok.plain _)
  · obtain ⟨h, e⟩ := mem.1 hu
    obtain ⟨v, hv, n, h⟩ := link (reach (h.resolve_left ne)) ne
    exact ⟨(v, γ v), mem.2 ⟨hv, rfl⟩, n, e ▸ h⟩
  · exact fun u d h => ⟨wf _ h, g, (hA _ h).2.1.symm, fun n hn => ⟨_, mem.2 ⟨.inr (inA h hn), rfl⟩, rfl⟩⟩
  · exact fun u d h => ⟨_, mem.2 ⟨.inr (inB h), rfl⟩, (hB _ h).2.1.symm⟩
end Gyre.Records.Late.Chain
