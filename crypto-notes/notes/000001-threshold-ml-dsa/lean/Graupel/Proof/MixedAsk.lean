import Graupel.Proof.MixedHeld
import Graupel.Proof.MixedSets
import Quantum.Proof.RangeDepthWalkTree
open Compressed Quantum.Deep
noncomputable section
set_option linter.unusedSectionVars false
open Classical Finset Matrix Function
namespace Graupel.Proof.Mixed
open Common.Walk Quantum
open Quantum.Deep (len On Ideal iota actF Good Addr Apart Joint lift)
open Quantum.Deep.Count (tt wt mid bit right iota_apply lift_update lift_none wt_put tt_prod tt_sq spread_le right_cell)
open Quantum.Deep.Walk (test len_sq)
variable {B C V Y U A : Type} [Fintype B] [Fintype C] [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y] [Fintype U] [Nonempty U]
  [Fintype A] {S : Regs}

def opens (al : ℂ) (be : V → ℂ) (v : V) : ℂ := be v + tt V * (al - tt V * ∑ u, be u)
theorem tt_mul : (tt V : ℂ) * tt V = (Fintype.card V : ℂ)⁻¹ := by rw [← Complex.ofReal_mul, ← sq, tt_sq]; simp
theorem root_mul : ((√(Fintype.card V) : ℝ) : ℂ) * (√(Fintype.card V) : ℝ) = Fintype.card V := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
theorem root_ne : ((√(Fintype.card V) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 card_pos').ne'
theorem opens_le (al : ℂ) (be : V → ℂ) : ∑ v, ‖opens al be v‖ ^ 2 ≤ ‖al‖ ^ 2 + ∑ v, ‖be v‖ ^ 2 := by
  have M : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have r := root_ne (V := V)
  have sum : ∑ v, opens al be v = Fintype.card V * (tt V * al) := by
    simp only [opens, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_sub, ← mul_assoc (tt V : ℂ), tt_mul]; field_simp; ring
  refine (slice_norms (opens al be) al (tt V * al) (fun v => be v - mid be) (by rw [sum]; field_simp) ?_ fun v => ?_).2.trans_le
    (add_le_add_right (spread_le be) _)
  · rw [sum, eq_div_iff r, ← root_mul]; simp only [tt, Complex.ofReal_inv]; field_simp
  · simp only [opens, mid, mul_sub, ← mul_assoc (tt V : ℂ), tt_mul]; ring
abbrev own (_ : C) (y : Y) : Y := y
theorem apart_iff (a : C → Y → A) (D : Compressed.DB C Y) (Γ : A → U) : Apart (lift a D Γ) ↔ ¬ Any own D := by
  refine ⟨fun h ⟨x, hx, y, hy, ne, e, _⟩ => ne (h x.1 y.1 (x.2, Γ (a x.1 x.2)) (y.2, Γ (a y.1 y.2))
    (by simp [lift, mem_entries.1 hx]) (by simp [lift, mem_entries.1 hy]) e), fun h x x' p p' hx hx' e => by_contra fun ne => ?_⟩
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 hx'
  exact h ⟨(x, u), mem_entries.2 hu, (x', u'), mem_entries.2 hu', ne, e, trivial, trivial⟩
def first (j : C) (E : Compressed.DB C Y) : Set Y := {y | ¬ Any own E ∧ Any own (E.put j y)}
def shown (Rc : Compressed.DB C Y) (j : C) (Ψ : St B C Y) : ℝ := ∑ b, ∑ E : Compressed.DB C Y, if E j = none then
  ∑ y, if y ∈ first j E then ‖turned Rc j Ψ b E y‖ ^ 2 else 0 else 0
theorem shown_le {Rc : Compressed.DB C Y} {j : C} (hj : Rc j = none) {Ψ : St B C Y} {c n : ℕ} (hA : Agrees Rc Ψ) (hT : Compressed.Thin Rc c Ψ)
    (hR : Rc.AtMost n) : shown Rc j Ψ ≤ 2 * (leftBoth own Rc j Ψ + leftOne own Rc j Ψ) + 2 * ((c + n) / Fintype.card Y) * nrm Ψ := by
  have one (x x' : C) (y' : Y) (_ : x ≠ x') : (Compressed.chance {y | own x y = own x' y'} : ℝ) ≤ (Fintype.card Y : ℝ)⁻¹ := by simp [chance_eq]
  have en := empty_le Rc j Ψ
  rw [Fintype.sum_prod_type] at en
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (show weight Rc j (first j) Ψ ≤ _ from first_le hj Ψ) zero_le_two) (mul_le_mul_of_nonneg_left en (by positivity)))
  simp only [shown, weight_eq, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b _ => sum_le_sum fun E _ => ?_
  split_ifs with hE
  swap; simp
  by_cases hz : ∀ u, turned Rc j Ψ b E u = 0
  · simp only [hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ite_self, sum_const_zero]; positivity
  obtain ⟨u, hu⟩ := not_forall.1 hz
  have near := chance_near one (by positivity) (j := j) (L := first j E)
    (fun y hy => (hy.2.new.resolve_left hy.1).elim (·.2) (·.2)) (loose_le hR (rest_ok Rc j hj c Ψ hA hT b E hE u hu).2)
  refine (slice_set _ _ _ _ (slice_norms _ _ _ _ rfl (comp_empty Rc j hj Ψ b E hE) (comp_held Rc j hj Ψ b E)).1
    (comp_held Rc j hj Ψ b E) _ _ near).trans (add_sq_le.trans_eq ?_)
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => by split_ifs <;> simp), mul_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
def next (j : C) (ω : Deep.Ideal B C Y U → ℂ) (r : Y × U) (i : Deep.Ideal B C Y U) : ℂ := if i.2 j = some r ∧ Apart i.2 then
  opens (ω (i.1, update i.2 j none)) (fun p => ω (i.1, update i.2 j (some p))) r else 0
variable {j : C} {m : ℕ} {ω : Deep.Ideal B C Y U → ℂ}
theorem thin_next (hω : Deep.Thin m ω) (r) : Deep.Thin (m + 1) (next j ω r) := fun i hi => by
  have h : i.2 j = some r ∧ Apart i.2 := by by_contra h; exact hi (if_neg h)
  obtain ⟨o, ho⟩ : ∃ o, ω (i.1, update i.2 j o) ≠ 0 := by
    by_contra k; push Not at k; exact hi (by simp [next, opens, k])
  refine ⟨h.2, (card_le_card (t := insert j _) fun c hc => ?_).trans ((card_insert_le ..).trans (Nat.add_le_add_right (hω _ ho).2 1))⟩
  by_cases e : c = j <;> simp_all
theorem sum_answers {β : Type} [Fintype β] (o : Option β) (p : Prop) (F : β → ℂ) {_ : ∀ r, Decidable (o = some r ∧ p)} :
    ∑ r, ‖if o = some r ∧ p then F r else 0‖ ^ 2 ≤ o.elim 0 fun r => ‖F r‖ ^ 2 := by
  rcases o with _ | v; simp
  rw [sum_eq_single v (fun r _ h => by simp [Ne.symm h]) (by simp)]
  split_ifs <;> simp
theorem len_next : ∑ r, len (next j ω r) ^ 2 ≤ len ω ^ 2 := by
  simp only [len_sq, Fintype.sum_prod_type (α₁ := B)]
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  rw [sum_comm]
  refine (sum_split j _).trans_le (le_of_le_of_eq (sum_le_sum fun E _ => ?_) (sum_split j _).symm)
  split_ifs with hE
  · refine le_trans (add_le_add (sum_answers ..) (sum_le_sum fun p _ => sum_answers ..)) ?_
    have blank : update E j none = E := update_eq_self_iff.2 hE.symm
    simpa only [hE, DB.put, update_self, update_idem, blank, Option.elim, zero_add] using opens_le (ω (b, E)) fun p => ω (b, update E j (some p))
  · rfl
variable {a : C → Y → A} {Rc : Compressed.DB C Y}
theorem slice_next (hω : Deep.Thin m ω) (hj : Rc j = none) (Ψ : Joint B C Y U A) (b Γ) {E : Compressed.DB C Y} (hE : E j = none) (y : Y)
    (h : y ∉ first j E) :
    turned Rc j (st Ψ) (b, Γ) E y - wt U A (E.put j y) * next j ω (y, Γ (a j y)) (b, lift a (E.put j y) Γ) =
      opens ((held Rc Ψ - iota a *ᵥ ω) (b, E, Γ)) (fun u => (held Rc Ψ - iota a *ᵥ ω) (b, E.put j u, Γ)) y + tt Y * right a ω b E Γ j := by
  have M : (Fintype.card Y : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have N : (Fintype.card U : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have sq := root_mul (V := U)
  have tp : (tt Y : ℂ) = tt (Y × U) * (√(Fintype.card U) : ℝ) := by rw [← tt_prod (U := U)]; simp
  have real : turned Rc j (st Ψ) (b, Γ) E y = opens (held Rc Ψ (b, E, Γ)) (fun u => held Rc Ψ (b, E.put j u, Γ)) y := by
    have r := root_ne (V := Y)
    simp only [opens, held, comp_empty Rc j hj _ _ E hE, comp_held Rc j hj, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      tt, Complex.ofReal_inv, ← root_mul (V := Y)]
    field_simp; ring
  have blank : update (lift a E Γ) j none = lift a E Γ := update_eq_self_iff.2 ((lift_none E Γ j).2 hE).symm
  rw [real]
  by_cases k : Any own E
  · have zero (o) : ω (b, update (lift a E Γ) j o) = 0 := by
      by_contra e
      have ne {x p} (hx : lift a E Γ x = some p) : x ≠ j := by rintro rfl; simp [lift, hE] at hx
      exact (apart_iff a E Γ).1 (fun x x' p p' hx hx' => (hω _ e).1 x x' p p' ((update_of_ne (ne hx) ..).trans hx)
        ((update_of_ne (ne hx') ..).trans hx')) k
    have z := zero none
    rw [blank] at z
    simp [opens, next, right, bit, mid, iota_apply, DB.put, lift_update, zero, z]
  · have g : Apart (lift a (E.put j y) Γ) := (apart_iff ..).2 fun e => h ⟨k, e⟩
    rw [next, if_pos ⟨by simp [DB.put, lift], g⟩]
    simp only [opens, right, bit, mid, iota_apply, DB.put, lift_update, update_idem, blank, wt_put hE, Pi.sub_apply, hE, if_true,
      Option.map_some, sum_sub_distrib, Fintype.sum_prod_type, ← sum_div, ← mul_sum, tp]
    push_cast
    field_simp
    linear_combination -(tt (Y × U) ^ 2 * wt U A E * (√(Fintype.card U) : ℝ) * ∑ y, ∑ u, ω (b, update (lift a E Γ) j (some (y, u)))) * sq
theorem sum_real (F : Deep.Real B C Y U A → ℝ) : ∑ i, F i = ∑ p : B × (A → U), ∑ D, F (p.1, D, p.2) := by
  simp only [Fintype.sum_prod_type]; exact sum_congr rfl fun _ _ => sum_comm
theorem held_test (Ψ : Joint S.Basis C Y U A) (r : Y × U) (i : Deep.Real S.Basis C Y U A) :
    held (Rc.put j r.1) (actF a (test j r) Ψ) i =
      if lift a i.2.1 i.2.2 j = some r then Compressed.comp (update (angle Rc) j 0) (st Ψ (i.1, i.2.2)) i.2.1 else 0 := by
  have e : st (actF a (test j r) Ψ) (i.1, i.2.2) = fun h => if h j = r.1 then
      (if i.2.2 (a j r.1) = r.2 then st Ψ (i.1, i.2.2) h else 0) else 0 := funext fun h => by
    by_cases k : h j = r.1 <;> by_cases k' : i.2.2 (a j r.1) = r.2 <;> simp [st, actF, test, Deep.answers, Prod.ext_iff, k, k']
  rw [held, e, angle_put, comp_cut _ _ _ _ (update_self ..)]
  cases k : i.2.1 j <;> by_cases k' : i.2.2 (a j r.1) = r.2 <;> simp [lift, k, k', Prod.ext_iff, Compressed.comp] <;> aesop
theorem ask_free (ha : Addr a) {ω : Deep.Ideal S.Basis C Y U → ℂ} (hω : Deep.Thin m ω) (hj : Rc j = none) (Ψ : Joint S.Basis C Y U A) :
    √(∑ r, gap a (Rc.put j r.1) (actF a (test j r) Ψ) (next j ω r) ^ 2) ≤
      √(gap a Rc Ψ ω ^ 2 + shown Rc j (st Ψ)) + √(Fintype.card Y : ℝ)⁻¹ * len ω := by
  let δ := held Rc Ψ - iota a *ᵥ ω
  let G (i : (S.Basis × (A → U)) × Compressed.DB C Y × Y) : ℂ := if i.2.1 j = none then if i.2.2 ∈ first j i.2.1 then
    turned Rc j (st Ψ) i.1 i.2.1 i.2.2 else opens (δ (i.1.1, i.2.1, i.1.2)) (fun u => δ (i.1.1, i.2.1.put j u, i.1.2)) i.2.2 else 0
  let H (i : (S.Basis × (A → U)) × Compressed.DB C Y × Y) : ℂ := if i.2.2 ∈ first j i.2.1 then 0 else tt Y * right a ω i.1.1 i.2.1 i.1.2 j
  refine le_trans (Real.sqrt_le_sqrt ?_) ((Deep.Rot.len_add G H).trans (add_le_add (Real.sqrt_le_sqrt ?_) ?_))
  · simp only [gap, len_sq, sum_real]
    rw [sum_comm, Fintype.sum_prod_type (α₂ := Compressed.DB C Y × Y)]
    refine sum_le_sum fun p _ => ?_
    rw [sum_comm, sum_split j, Fintype.sum_prod_type]
    refine sum_le_sum fun E _ => ?_
    split_ifs with hE
    swap; positivity
    have one (D : Compressed.DB C Y) (r : Y × U) : (held (Rc.put j r.1) (actF a (test j r) Ψ) - iota a *ᵥ next j ω r) (p.1, D, p.2) =
        if lift a D p.2 j = some r ∧ True then Compressed.comp (update (angle Rc) j 0) (st Ψ p) D - wt U A D * next j ω r (p.1, lift a D p.2) else 0 := by
      rw [Pi.sub_apply, held_test, iota_apply]
      by_cases k : lift a D p.2 j = some r <;> simp [k, next]
    simp only [one]
    refine (add_le_add (sum_answers ..) (sum_le_sum fun y _ => sum_answers ..)).trans_eq ?_
    rw [(lift_none E p.2 j).2 hE, Option.elim, zero_add]
    refine sum_congr rfl fun y _ => ?_
    rw [show lift a (E.put j y) p.2 j = some (y, p.2 (a j y)) by simp [lift, DB.put], Option.elim, Pi.add_apply]
    simp only [G, H, hE, if_true]
    split_ifs with k
    · rw [next, if_neg fun e => (apart_iff ..).1 e.2 k.2, mul_zero, sub_zero, add_zero]; rfl
    · rw [← slice_next hω hj Ψ p.1 p.2 hE y k]; rfl
  · rw [gap, len_sq, sum_real, shown, ← sum_add_distrib, Fintype.sum_prod_type]
    refine sum_le_sum fun p _ => ?_
    rw [sum_split j, ← sum_add_distrib, Fintype.sum_prod_type]
    refine sum_le_sum fun E _ => ?_
    simp only [G]
    split_ifs with hE
    swap; simp
    refine le_trans ?_ (add_le_add_left (opens_le ..) _)
    rw [← sum_add_distrib]
    exact sum_le_sum fun y _ => by split_ifs; exacts [le_add_of_nonneg_left (sq_nonneg _), (add_zero _).ge]
  · rw [len, len, ← Real.sqrt_mul (by positivity), Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := S.Basis), mul_sum]
    refine Real.sqrt_le_sqrt (sum_le_sum fun b _ => le_trans ?_ (right_cell ha hω j))
    rw [sum_comm (s := (univ : Finset (Compressed.DB C Y)))]
    refine sum_le_sum fun Γ _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun E _ => (sum_le_sum (g := fun _ => tt Y ^ 2 * ‖right a ω b E Γ j‖ ^ 2) fun y _ => ?_).trans_eq ?_
    · simp only [H]; split_ifs; exacts [by simp; positivity, by simp [mul_pow]]
    · rw [sum_const, card_univ, nsmul_eq_mul, tt_sq, mul_inv_cancel_left₀ card_pos'.ne']
end Graupel.Proof.Mixed
