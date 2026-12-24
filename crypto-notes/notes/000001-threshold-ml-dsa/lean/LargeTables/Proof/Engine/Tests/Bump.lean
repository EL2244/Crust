import LargeTables.Proof.Engine.Tests.Lists
import LargeTables.Proof.Engine.Peeks.Tools

/-! A change of one MAC in the hidden table, and the messages and tests that do not read it. -/
noncomputable section
namespace LargeTables.Engine.Tests
open Finset Function Classical Common LargeTables.Setting Peeks
open scoped ENNReal

/-- Averaging over a family of one-to-one maps of the hidden value. -/
theorem mass_le_of_maps {Q Ω A : Type} {R : Q → Type} [Fintype Ω] [Nonempty Ω] [Fintype A] [Nonempty A] (f : Ω → (q : Q) → PMF (R q)) (τ : Peeks.Log R)
    (β : A → Ω → Ω) (inj : ∀ a, Injective (β a)) (φ : Ω → ℝ≥0∞) (ψ : A → Ω → ℝ≥0∞) {ε : ℝ≥0∞}
    (hw : ∀ a ω, (⟨unif Ω, f⟩ : World R Ω).weight (β a ω) τ * φ (β a ω) ≤ (⟨unif Ω, f⟩ : World R Ω).weight ω τ * ψ a ω)
    (hψ : ∀ ω, mean (unif A) (ψ · ω) ≤ ε) : (⟨unif Ω, f⟩ : World R Ω).mass φ τ ≤ ε * (⟨unif Ω, f⟩ : World R Ω).mass 1 τ := by
  set W : World R Ω := ⟨unif Ω, f⟩
  calc W.mass φ τ = mean (unif A) fun _ => W.mass φ τ := (mean_const ..).symm
    _ = mean (unif A) fun a => mean (unif Ω) fun ω => W.weight (β a ω) τ * φ (β a ω) :=
      congrArg _ (funext fun a => (mean_unif_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (inj a))) fun ω => W.weight ω τ * φ ω).symm)
    _ ≤ mean (unif A) fun a => mean (unif Ω) fun ω => W.weight ω τ * ψ a ω := mean_mono _ fun a _ => mean_mono _ fun ω _ => hw a ω
    _ = mean (unif Ω) fun ω => W.weight ω τ * mean (unif A) (ψ · ω) := by rw [mean_comm]; simp only [mean_mul]
    _ ≤ mean (unif Ω) fun ω => ε * (W.weight ω τ * 1) := mean_mono _ fun ω _ => by rw [mul_one, mul_comm ε]; gcongr; exact hψ ω
    _ = _ := mean_mul ..
theorem mean_one_le {A : Type} [Fintype A] [Nonempty A] {E : A → Prop} (h : ∀ a b, E a → E b → a = b) :
    mean (unif A) (fun a => ind (E a)) ≤ 1 / Fintype.card A := by
  simpa using mean_unif_set {a | E a} 1 (Set.encard_le_one_iff.2 h)

variable {G : Setting} {C C' : Finset G.H}
/-- The tables differ in MACs only. -/
structure Rest (T T' : G.Table) : Prop where (deal : T.deal = T'.deal) (pad : T.pad = T'.pad) (level : T.level = T'.level) (blind : T.blind = T'.blind)
/-- The run stands at the step that reads MACs of the use u. -/
def Reads (L : G.Live) (u : Fin 3) : Prop := (u = 0 ∧ L.taken = 0) ∨ (u = 1 ∧ L.taken = 1) ∨ (u = 2 ∧ L.taken = L.levels)
def lab (L : G.Live) (u : Fin 3) : G.Dg := if u = 2 then L.now else L.rid
def ReadsList (L : G.Live) (b : Bool) : Prop := L.taken = L.levels + if b then 3 else 1
variable {T T' : G.Table} {L : G.Live} {j : G.H}
theorem Rest.points (h : Rest T T') : L.points T j = L.points T' j := by simp only [Live.points, Live.drafts, h.deal]
theorem Rest.listed (h : Rest T T') (b : Bool) : L.listed T j b = L.listed T' j b := by simp only [Live.listed, h.points]
theorem Rest.message (h : Rest T T') (le : L.taken ≤ L.levels + 3) (hm : ∀ u, Reads L u → T.mac u (lab L u) j = T'.mac u (lab L u) j)
    (hl : ∀ b, ReadsList L b → ∀ l, T.list b L.now j l (L.listed T' j b) = T'.list b L.now j l (L.listed T' j b)) : L.message T j = L.message T' j := by
  have e : L.levels = L.prog.depth + 1 + L.prog.height := rfl
  simp only [Live.message, Live.drafts, h.points, h.listed, h.deal, h.pad, h.level, h.blind]
  by_cases c₁ : L.taken + 1 = 1
  · simp only [if_pos c₁]; rw [show T.mac 0 L.rid j = T'.mac 0 L.rid j from hm 0 (.inl ⟨rfl, by omega⟩)]
  simp only [if_neg c₁]
  by_cases c₂ : L.taken + 1 ≤ L.prog.depth
  · simp only [if_pos c₂]
    by_cases c : L.taken + 1 = 2
    · rw [show T.mac 1 L.rid j = T'.mac 1 L.rid j from hm 1 (.inr (.inl ⟨rfl, by omega⟩))]
    · simp only [if_neg c]
  simp only [if_neg c₂]
  by_cases c₃ : L.taken = L.prog.depth
  · simp only [if_pos c₃]
  by_cases c₄ : L.taken < L.levels
  · simp only [if_neg c₃, if_pos c₄]
  simp only [if_neg c₃, if_neg c₄]
  by_cases c₅ : L.taken = L.levels
  · simp only [if_pos c₅]; rw [show T.mac 2 L.now j = T'.mac 2 L.now j from hm 2 (.inr (.inr ⟨rfl, c₅⟩))]
  by_cases c₆ : L.taken = L.levels + 1
  · simp only [if_neg c₅, if_pos c₆, hl false c₆]
  by_cases c₇ : L.taken = L.levels + 2
  · simp only [if_neg c₅, if_neg c₆, if_pos c₇]
  simp only [if_neg c₅, if_neg c₆, if_neg c₇, hl true (show L.taken = L.levels + 3 by omega)]
theorem Rest.tests (h : Rest T T') {e : G.Reply} (due : Due L j e) (hm : ∀ u, Reads L u → ∀ l, T.mac u (lab L u) l j = T'.mac u (lab L u) l j)
    (hl : ∀ b, ReadsList L b → ∀ l a, T.list b L.now l j a = T'.list b L.now l j a) : Tests L T j e = Tests L T' j e := by
  cases e with
  | slices sum y =>
    refine forall_congr fun u => implies_congr_ctx rfl fun a => implies_congr_ctx rfl fun b => ?_
    have : u ≠ 2 := by rintro rfl; simp at a; omega
    have r : Reads L u := by fin_cases u <;> simp_all [Reads]
    have := hm u r
    simp only [lab, if_neg ‹u ≠ 2›] at this
    simp only [this]
  | echo sum => simp only [Tests, show ∀ l, T.mac 2 L.now l j = T'.mac 2 L.now l j from hm 2 (.inr (.inr ⟨rfl, due⟩))]
  | form sum y o => simp only [Tests, Live.Holds, h.listed, hl false due]
  | last sum y => simp only [Tests, Live.Holds, h.listed, hl true due.1]
  | _ => rfl

/-- The table with a added to one MAC of Join or an echo, or of a list. -/
def bumpMac (K : Fin 3 × G.Dg × G.H × G.H) (a : G.Mac) (t : G.Table) : G.Table :=
  { t with mac := fun u g l j => t.mac u g l j + if (u, g, l, j) = K then a else 0 }
def bumpList (K : Bool × G.Dg × G.H × G.H × G.Ver) (a : G.Mac) (t : G.Table) : G.Table :=
  { t with list := fun u g l j y => t.list u g l j y + if (u, g, l, j, y) = K then a else 0 }
theorem bumpMac_inj (K) (a : G.Mac) : Injective (bumpMac K a) := fun t t' h => by
  cases t; cases t'
  simp only [bumpMac, Table.mk.injEq, funext_iff, add_left_inj] at h ⊢
  exact h
theorem bumpList_inj (K) (a : G.Mac) : Injective (bumpList K a) := fun t t' h => by
  cases t; cases t'
  simp only [bumpList, Table.mk.injEq, funext_iff, add_left_inj] at h ⊢
  exact h
theorem quiet_iff {l j : G.H} : (∀ x ∈ s(l, j), x ∉ C) ↔ l ∉ C ∧ j ∉ C := by simp
theorem mix_bumpMac {K : Fin 3 × G.Dg × G.H × G.H} (h : K.2.2.1 ∉ C ∧ K.2.2.2 ∉ C) (a : G.Mac) (t k : G.Table) :
    Table.mix C C' (bumpMac K a t) k = bumpMac K a (Table.mix C C' t k) := by
  simp only [Table.mix, bumpMac, Table.mk.injEq, true_and, and_true]
  funext u g l j
  by_cases e : (u, g, l, j) = K
  · subst e; simp [h.1, h.2]
  · split_ifs <;> simp
theorem mix_bumpList {K : Bool × G.Dg × G.H × G.H × G.Ver} (h : K.2.2.1 ∉ C ∧ K.2.2.2.1 ∉ C) (a : G.Mac) (t k : G.Table) :
    Table.mix C C' (bumpList K a t) k = bumpList K a (Table.mix C C' t k) := by
  simp only [Table.mix, bumpList, Table.mk.injEq, true_and, and_true]
  funext u g l j y
  by_cases e : (u, g, l, j, y) = K
  · subst e; simp [h.1, h.2]
  · split_ifs <;> simp [e]

/-- All answers but messages and tests read no MAC. -/
theorem answer_rest {ω ω' : Omega G} (h : ∀ k, Rest (Table.mix C C' ω.1 k) (Table.mix C C' ω'.1 k)) (r : ω.2 = ω'.2) (q : Peek G)
    (hs : ∀ j p S, q = .send j p S → p.L.message (S.table C C' ω.1) j = p.L.message (S.table C C' ω'.1) j)
    (ht : ∀ j p S e, q = .test j p S e → Tests p.L (S.table C C' ω.1) j e = Tests p.L (S.table C C' ω'.1) j e) :
    answer C C' false true ω q = answer C C' false true ω' q := by
  have pts (S : Snap G) : S.points C C' false ω.1 = S.points C C' false ω'.1 := funext fun l => by
    simp only [Snap.points, Snap.table, (h S.known).points]
  cases q with
  | send j p S =>
    have := hs j p S rfl
    simp only [answer, message, Snap.values, pts, r]
    rw [show (p.as C' false j).message (S.table C C' ω.1) j = (p.as C' false j).message (S.table C C' ω'.1) j from this]
  | test j p S e => exact congrArg pure (ht j p S e rfl)
  | first Pr S y => simp only [answer, Bool.false_eq_true, if_false, Snap.vectors, pts]
  | result j p S m =>
    simp only [answer, Bool.false_eq_true, if_false]
    congr 1; funext ρ x
    simp only [Live.outs, Snap.table, (h S.known).points]

end LargeTables.Engine.Tests
