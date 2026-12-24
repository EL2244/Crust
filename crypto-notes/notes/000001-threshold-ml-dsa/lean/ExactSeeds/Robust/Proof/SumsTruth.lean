import ExactSeeds.Robust.Proof.MidDefs
import ExactSeeds.Robust.Proof.InvDefs
import ExactSeeds.Shares.Proof.SumsTruth
/-! True replies as the ideal engine gives them, and rows on values. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Truth
open Classical Finset Function Common Engine Relation
open Shares (Rg Seat Place Product Wire bitOf)
open Shares.Engine (pick tableRow mixed)
open Shares.Proof.Setup.Truth (bits_iff both_cast markValue markValue_eq)

/-! ## One hand in all slots -/

section Parts
variable {Γ : Profile} {G : Engine Γ} (A : Mat) (s : G.Seen)
/-- The form less the mask on one hand. -/
def formOn (v : G.Hand) (cubic : Bool) (c : Rg) (x : Place Γ.σ c) : G.P c :=
  s.products v cubic c x + s.line A v c x + s.known c x - v.masked c x
theorem products_false (v : G.Hand) (c x) : s.products v false c x = s.cross v c x := by
  refine sum_congr rfl fun n _ => ?_
  cases Seen.inner c x n <;> rfl
/-- The linear summands add up over hands whose wires add up. -/
theorem line_sum {ι : Type} (T : Finset ι) (p : ι → G.Hand) (v : G.Hand) (h : ∀ c w, ∑ i ∈ T, (p i).wire c w = v.wire c w) :
    ∀ c x, ∑ i ∈ T, s.line A (p i) c x = s.line A v c x
  | .two, .top .. => h .two _
  | .two, .mark x => by
    simp only [Seen.line, sum_add_distrib, ← h .two]
    rw [sum_comm]
  | .short, .fetch .. => sum_const_zero
  | .short, .shift _ => h .short _
  | .long, .low k => by
    have n : s.nonce v = ∑ i ∈ T, s.nonce (p i) := funext fun i => by
      simp only [Seen.nonce, Finset.sum_apply]
      split_ifs <;> exact (h .long _).symm
    have e : (fun k => v.wire .long (.key₂ k)) = ∑ i ∈ T, fun k => (p i).wire .long (.key₂ k) :=
      funext fun k => by simp only [Finset.sum_apply, h .long]
    simp only [Seen.line, sum_add_distrib, ← sum_mul, h .long, n, e, scale_sum, app_sum, Finset.sum_apply]
    rw [mul_sum]
  | .long, .band k => by
    simp only [Seen.line]
    split_ifs
    exacts [h .long _, sum_const_zero]
  | .long, .release i => by
    have n : s.nonce v i = ∑ l ∈ T, s.nonce (p l) i := by
      simp only [Seen.nonce]
      split_ifs <;> exact (h .long _).symm
    have e : (fun k => v.wire .long (.key₁ k)) = ∑ i ∈ T, fun k => (p i).wire .long (.key₁ k) :=
      funext fun k => by simp only [Finset.sum_apply, h .long]
    simp only [Seen.line, n, sum_add_distrib, e, scale_sum, Finset.sum_apply]
variable {h : G.Store} {v : G.Hand} (e : ∀ t, h.hand s t = v)
include e
theorem sum_less (c x d) : ∑ t, s.less A h c x d t = s.line A v c x + (s.known c x - v.masked c x - d) := by
  simp only [Seen.less, e, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  rw [line_sum A s univ _ v fun c' w => by simp [Seen.only, ← e ((s.apart c' w).getD (s.home c x)), Store.hand]]
theorem sum_part (cubic c x) : ∑ t, s.part A h cubic c x t = formOn A s v cubic c x := by
  simp only [Seen.part, e, sum_add_distrib, sum_less A s e, sum_ite_eq, mem_univ, if_true, formOn]; ring
theorem sum_row (c x) : ∑ t, s.row A h c x t = formOn A s v false c x - G.up c (s.got (.plain c x)) := by
  simp only [Seen.row, Seen.rest, e, sum_add_distrib, sum_less A s e, sum_ite_eq, mem_univ, if_true, formOn, products_false]; ring
end Parts

/-! ## Forms on values -/

variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st : X.St} {V : X.Vals} {k : Check} {c : Rg}
theorem up_injective (c : Rg) : Injective (X.G.up c) := by
  cases c
  · exact Injective.of_comp (f := X.G.embE) (X.G.embE.comp X.G.bit).injective
  · exact injective_id
  · exact injective_id
theorem down_up (c : Rg) (v : c.V) : X.down c (X.G.up c v) = v := leftInverse_invFun (up_injective c) v
/-- The hand of values on an attempt. -/
def flat (V : X.Vals) (s : X.G.Seen) : X.G.Hand := V.store.hand s 0
theorem hand_eq (V : X.Vals) (s : X.G.Seen) (t : X.G.Sl) : V.store.hand s t = flat V s := rfl
theorem plain_eq (V : X.Vals) (s : X.G.Seen) (cubic c x) : V.plain s cubic c x = X.down c (formOn X.A s (flat V s) cubic c x) :=
  congrArg _ (sum_part X.A s (hand_eq V s) cubic c x)
theorem mark_up (s : X.G.Seen) (e : Bool) (x : Seat X.Γ.σ) :
    formOn X.A s (flat V s) e .two (.mark x) =
      X.G.bit (markValue (fun h => V.val .two (.rows (s.owner x.1) x.1 x.2 h)) (fun l => V.val .two (.columns (s.owner x.1) x.1 x.2 l))
        (V.val .two (.lam (s.owner x.1) x.1 x.2)) (s.got (.plain .short (.shift x)))) := by
  refine ((sub_zero _).trans (add_zero _)).trans ?_
  rw [markValue, map_add, map_add, map_sum, map_sum]
  refine congrArg₂ (· + ·) ((sum_range _).trans (sum_congr rfl fun i _ => ?_)) rfl
  simp only [Seen.pair, Seen.markPair, Seen.inner, Option.filter_none, Option.map_none, Option.getD_none]
  cases (mixed (s.got (.plain .short (.shift x))))[i.val]? with
  | none => simp
  | some h =>
    simp only [Option.map_some, Option.getD_some, map_mul, map_sum]
    rfl
theorem formOn_up (s : X.G.Seen) (e : Bool) : ∀ (c : Rg) (x : Place X.Γ.σ c), ∃ v, formOn X.A s (flat V s) e c x = X.G.up c v
  | .two, .top i b => ⟨V.val .two (.top s.name i b), by
      show (0 : X.G.E) + X.G.bit _ + 0 - 0 = X.G.bit _
      rw [zero_add, add_zero, sub_zero]⟩
  | .two, .mark x => ⟨_, mark_up s e x⟩
  | .short, _ => ⟨_, rfl⟩
  | .long, _ => ⟨_, rfl⟩
/-- On values, a form less its mask is a value of its ring, the true reply. -/
theorem form_up (V : X.Vals) (s : X.G.Seen) (e : Bool) (c : Rg) (x : Place X.Γ.σ c) :
    ∑ n, s.part X.A V.store e c x n = X.G.up c (V.plain s e c x) := by
  obtain ⟨v, hv⟩ := formOn_up (V := V) s e c x
  rw [plain_eq, sum_part X.A s (hand_eq V s), hv, down_up]
/-- A row on values is the form that reads the kept wires, less the reply. -/
theorem row_eq (V : X.Vals) (s : X.G.Seen) (c : Rg) (x : Place X.Γ.σ c) :
    ∑ n, s.row X.A V.store c x n = X.G.up c (V.plain s false c x - s.got (.plain c x)) := by
  rw [sum_row X.A s (hand_eq V s), map_sub, ← form_up, sum_part X.A s (hand_eq V s)]
theorem row_iff (s : X.G.Seen) (c : Rg) (x : Place X.Γ.σ c) :
    ∑ n, s.row X.A V.store c x n = 0 ↔ V.plain s false c x = s.got (.plain c x) := by
  rw [row_eq, map_eq_zero_iff _ (up_injective c), sub_eq_zero]
theorem plain_short (s : X.G.Seen) (e : Bool) (x) : V.plain s e .short x = formOn X.A s (flat V s) e .short x :=
  (plain_eq V s e _ x).trans (down_up .short _)
theorem plain_long (s : X.G.Seen) (e : Bool) (x) : V.plain s e .long x = formOn X.A s (flat V s) e .long x :=
  (plain_eq V s e _ x).trans (down_up .long _)
theorem products_fetch (s : X.G.Seen) (u : X.G.Hand) (e : Bool) (x : Seat X.Γ.σ) (n) :
    s.products u e .short (.fetch x n) = s.cross u .short (.fetch x n) := rfl
theorem plain_fetch (s : X.G.Seen) (e : Bool) (x : Seat X.Γ.σ) (n) : V.plain s e .short (.fetch x n) =
    s.cross (flat V s) .short (.fetch x n) - (flat V s).mask (.plain .short (.fetch x n)) := by
  rw [plain_short]
  show s.cross (flat V s) .short (.fetch x n) + 0 + 0 - _ = _
  rw [add_zero, add_zero]; rfl
theorem products_shift (s : X.G.Seen) (u : X.G.Hand) (e : Bool) (x : Seat X.Γ.σ) : s.products u e .short (.shift x) =
    ∑ n : Fin x.1.height, u.wire .short (.a (s.owner x.1) x.1 x.2 n) *
      if e then s.cross u .short (.fetch x n) else s.fetched u x n := by
  refine (sum_range _).trans (sum_congr rfl fun n _ => ?_)
  have l : n.val < x.1.height := n.2
  simp only [Seen.pair, Seen.inner, dif_pos l]
  cases e <;> rfl
/-- Only Shift has two forms, and they agree if its Fetch got true replies. -/
theorem plain_cubic (s : X.G.Seen) (e e' : Bool) : ∀ (c : Rg) (x : Place X.Γ.σ c),
    (∀ y, (⟨c, x⟩ : (c : Rg) × Place X.Γ.σ c) = ⟨.short, .shift y⟩ →
      ∀ n, V.plain s e .short (.fetch y n) = s.got (.plain .short (.fetch y n))) → V.plain s e' c x = V.plain s e c x
  | .two, .top .., _ | .two, .mark _, _ | .short, .fetch .., _ | .long, .low _, _ | .long, .band _, _ | .long, .release _, _ => by
    rw [plain_eq, plain_eq]; rfl
  | .short, .shift y, h => by
    have f (n) : s.cross (flat V s) .short (.fetch y n) = s.fetched (flat V s) y n := by
      rw [Seen.fetched, ← h y rfl n, plain_fetch]; ring
    simp only [plain_short, formOn, products_shift, f, ite_self]
theorem covers_fetch {σ : Slots} {short : Bool} {x : Seat σ} (h : Covers short k .short (.shift x)) (n : Fin x.1.height) :
    Covers short k .short (.fetch x n) := by
  cases k <;> exact h
theorem left_fetch {Γ : Profile} {y : Refusal Γ} {x : Seat Γ.σ} (h : y.Left .short (.shift x)) (n : Fin x.1.height) :
    y.Left .short (.fetch x n) := by
  revert h
  unfold Refusal.Left
  generalize y.view.getLast? = o
  split
  · exact id
  · exact id
  · split_ifs <;> exact id
theorem test_fetch {u : X.G.Sight} {a i} {x : Seat X.Γ.σ} (h : (u.test k a).covers i .short (.shift x)) (n : Fin x.1.height) :
    (u.test k a).covers i .short (.fetch x n) := by
  unfold Sight.test at h ⊢
  split at h
  · exact ⟨h.1, covers_fetch h.2 n⟩
  · exact let ⟨y, l, h⟩ := h; ⟨y, l, left_fetch h n⟩
/-- Rows are zero exactly if the replies under the test are true. -/
theorem rows_iff {u : X.G.Sight} {a : ℕ} (e : Bool) : V.Rows (u.test k a) c ↔
    ∀ i w, (u.test k a).covers i c w → V.plain ((u.test k a).seen i) e c w = ((u.test k a).seen i).got (.plain c w) := by
  simp only [Vals.Rows, row_iff]
  have key (e e' : Bool) (h : ∀ i w, (u.test k a).covers i c w →
      V.plain ((u.test k a).seen i) e c w = ((u.test k a).seen i).got (.plain c w)) (i w) (o : (u.test k a).covers i c w) :
      V.plain ((u.test k a).seen i) e' c w = ((u.test k a).seen i).got (.plain c w) := by
    rw [← h i w o]
    refine plain_cubic _ e e' c w fun y q n => ?_
    cases q
    exact h i _ (test_fetch o n)
  exact ⟨key false e, key e false⟩
/-- In a slot with no product the left vector of the claim is zero at each level. -/
theorem folded_idle (x : X.G.Test) (u : X.G.Store) {n} (h : ¬ x.Busy c n) : ∀ t, (x.folded X.A u c t).X n = 0
  | 0 => funext fun i => sum_eq_zero fun p hp => by
      have := (mem_filter.1 hp).2.1
      cases p
      exacts [(h this).elim, (h ⟨_, _, this⟩).elim]
  | t + 1 => funext fun i => by
      simp only [Test.folded, SeedEngine.Triple.next, SeedEngine.fold, folded_idle x u h t, Pi.zero_apply, mul_zero, sum_const_zero]
/-- Open in a slot with no product has the true reply zero. -/
theorem truth_idle {x : X.G.Test} {n} (h : ¬ x.Busy c n) : V.opened x c n = 0 := congrFun (folded_idle x _ h _) 0
/-- Four bits give a value of the high bits back. -/
theorem tops_iff (s : X.G.Seen) (w : Tops) : s.tops = w ↔ ∀ i b, s.got (.plain .two (.top i b)) = bitOf (w i) b :=
  funext_iff.trans (forall_congr' fun i => bits_iff (fun b => s.got (.plain .two (.top i b))) (w i))

/-! ## The values of the ideal engine -/

theorem truth_band (s : X.G.Seen) (e : Bool) (i) : (X.vals μ m st).plain s e .long (.band i) =
    if i ∈ s.doubt then ((st.values.gate s.gate i : ℤ) : Fq) else 0 := by
  rw [plain_long]
  show (0 : Fq) + (if i ∈ s.doubt then ((st.values.gate s.gate i : ℤ) : Fq) else 0) + 0 - 0 = _
  rw [zero_add, add_zero, sub_zero]
theorem shifts_eq (s : X.G.Seen) (P : Part) (h i : ℕ) : s.shifts (flat (X.vals μ m st) s) P h i = shiftsOf X.s s.c P h i := by
  have e₁ : (scale s.c fun i => (flat (X.vals μ m st) s).wire .short (.key₁ i)) = fun i => ((scale s.c X.s.1 i : ℤ) : Fp) :=
    funext fun i => (cast_scale (F := Fp) s.c X.s.1 i).symm
  have e₂ : (scale s.c fun i => (flat (X.vals μ m st) s).wire .short (.key₂ i)) = fun i => ((scale s.c X.s.2 i : ℤ) : Fp) :=
    funext fun i => (cast_scale (F := Fp) s.c X.s.2 i).symm
  cases P <;> simp only [Seen.shifts, shiftsOf, pick, entry, keptOf, freshOf, e₁, e₂]
section Ideal
variable (s : X.G.Seen) (e : Bool) (p : st.values.parts s.name = (s.kept, s.fresh))
theorem truth_top (i b) : (X.vals μ m st).plain s e .two (.top i b) = bitOf (X.topOf s.name st.values i) b := by
  rw [plain_eq]
  show X.down .two (0 + X.G.bit (bitOf (X.topOf s.name st.values i) b) + 0 - 0) = _
  rw [zero_add, add_zero, sub_zero]
  exact down_up .two _
include p
theorem slots_eq (P : Part) : st.values.slots s.name P = st.values.slot (s.owner P) P := by
  cases P <;> simp only [Held.slots, Seen.owner, p]
theorem nonce_eq : s.nonce (flat (X.vals μ m st) s) = modq (st.values.nonce s.name) := by
  funext i
  simp only [Seen.nonce, modq, Held.nonce, p, join]
  split_ifs <;> rfl
theorem truth_shift (x : Seat X.Γ.σ) (δ : ℕ → Fp) (d : ∀ h : Fin x.1.height, δ h = if e then 0 else
      s.got (.plain .short (.fetch x h)) - (X.vals μ m st).plain s e .short (.fetch x h)) :
    (X.vals μ m st).plain s e .short (.shift x) = (st.values.slots s.name x.1 x.2).shift x.1 (shiftsOf X.s s.c x.1) δ := by
  rw [slots_eq s p, Slot.shift, sum_range, plain_short, formOn, products_shift]
  show (∑ h : Fin x.1.height, (st.values.slot (s.owner x.1) x.1 x.2).a h *
    (if e then s.cross (flat (X.vals μ m st) s) .short (.fetch x h) else s.fetched (flat (X.vals μ m st) s) x h)) +
      (st.values.slot (s.owner x.1) x.1 x.2).zeta + 0 - 0 = _
  rw [sub_zero, add_zero, add_comm]
  refine congrArg _ (sum_congr rfl fun h _ => congrArg _ ?_)
  have inner : s.cross (flat (X.vals μ m st) s) .short (.fetch x h) =
      ∑ i ∈ range x.1.width, (st.values.slot (s.owner x.1) x.1 x.2).b i * shiftsOf X.s s.c x.1 h i :=
    sum_congr rfl fun i _ => congrArg _ (shifts_eq s _ _ _)
  rw [Slot.fetch, d h, ← inner, plain_fetch, Seen.fetched]
  split_ifs <;> ring
theorem truth_mark (x : Seat X.Γ.σ) (hot : ∃ l < 32, (st.values.slots s.name x.1 x.2).B = unit (some l)) :
    (X.vals μ m st).plain s e .two (.mark x) = (st.values.slots s.name x.1 x.2).mark (s.got (.plain .short (.shift x))) := by
  rw [← markValue_eq _ _ hot, slots_eq s p, plain_eq, mark_up]
  exact down_up .two _
theorem truth_low (i) : (X.vals μ m st).plain s e .long (.low i) =
    ((both (X.A.app (modq (st.values.nonce s.name)) i) : Fq) - (s.tops i).val) * (16 : Fq)⁻¹ + (scale s.c X.s.2 i : ℤ) +
      (st.values.gate s.gate i : ℤ) := by
  rw [plain_long]
  show (0 : Fq) + (-16 * X.A.app (s.nonce (flat (X.vals μ m st) s)) i * (16 : Fq)⁻¹ +
    scale s.c (fun k => ((X.s.2 k : ℤ) : Fq)) i + ((st.values.gate s.gate i : ℤ) : Fq)) +
    (4190208 - (s.tops i).val) * (16 : Fq)⁻¹ - 0 = _
  rw [nonce_eq s p, both_cast, cast_scale]
  ring
theorem truth_release (i) : (X.vals μ m st).plain s e .long (.release i) =
    (modq (st.values.nonce s.name) + scale s.c (modq X.s.1)) i := by
  rw [plain_long]
  show (0 : Fq) + (s.nonce (flat (X.vals μ m st) s) i + scale s.c (modq X.s.1) i) + 0 - 0 = _
  rw [zero_add, add_zero, sub_zero, nonce_eq s p, Pi.add_apply]
end Ideal
end ExactSeeds.Robust.Proof.Setup.Truth
