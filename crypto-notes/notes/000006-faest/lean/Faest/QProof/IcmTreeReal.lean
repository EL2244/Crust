import Faest.QProof.IcmTreeDefs
/-! A2*: the triples of a call. -/
namespace Faest.QI.Tr
open Prog hiding pure bind
open Ideal Ctx Swap
variable {κ d b K : Nat} {β : Type} {P : Prog (ChalSig κ) β}

/-- The sum of `h` over the slots, each with the cipher programmed at the later slots and the preimage of its output. -/
noncomputable def sumSlots (h : Triple κ 128 → Cipher κ 128 → Rat) : List (Triple κ 128) → Cipher κ 128 → Rat
  | [], _ => 0
  | s :: l, E => h (s.1, s.2.1, (prog l E).dec s.1 s.2.2) (prog l E) + sumSlots h l E

namespace Trip

def one (k : BitVec κ) (xs ys : List Block) : List (Triple κ 128) := (xs.zip ys).map fun xy => (k, xy)

theorem U_log (P : Prog (ChalSig κ) β) (cs) (F : β × List (Chal κ) → Rat) :
    (P.simulate (logged drawUnif) cs).expect F = (U P).expect fun r => F (r.1, r.2 ++ cs) := by
  unfold U
  induction P generalizing cs F with
  | pure a => rfl
  | unif n k ih => simp only [simulate_unif, expect_unif]; exact avg_congr fun i => ih i cs F
  | query q k ih =>
    simp only [simulate_query, Ideal.logged, expect_bind, expect_pure]
    congr 1; funext ys
    rw [ih, ih _ [_]]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem U_query (q) (k : List Block → Prog (ChalSig κ) β) (F : β × List (Chal κ) → Rat) :
    (U (.query q k)).expect F = (drawUnif q.2).expect fun ys => (U (k ys)).expect fun r => F (r.1, r.2 ++ [⟨q.1, q.2, ys⟩]) := by
  simp only [U, simulate_query, Ideal.logged, expect_bind, expect_pure]
  congr 1; funext ys
  exact U_log _ _ _

theorem slots_snoc (cs : List (Chal κ)) (c) : slots (cs ++ [c]) = one c.k c.ins c.outs ++ slots cs := by
  simp only [slots, one, List.reverse_append, List.reverse_singleton, List.singleton_append, List.flatMap_cons]

theorem prog_append (l l' : List (Triple κ 128)) (E) : prog (l ++ l') E = prog l (prog l' E) := List.foldr_append

theorem sum_append (h : Triple κ 128 → Cipher κ 128 → Rat) (l l' E) :
    sumSlots h (l ++ l') E = sumSlots h l (prog l' E) + sumSlots h l' E := by
  induction l with
  | nil => simp only [List.nil_append, sumSlots, Rat.zero_add]
  | cons s l ih => simp only [List.cons_append, sumSlots, ih, prog_append, Rat.add_assoc]

theorem icm_avg (f : Block → Cipher κ 128 → Rat) : avg (fun y => icm (f y)) = icm fun E => avg fun y => f y E :=
  (expect_avg_comm _ fun E y => f y E).symm

theorem draw_cons (x : Block) (xs) (f : List Block → Rat) :
    (drawUnif (x :: xs)).expect f = avg fun y => (drawUnif xs).expect fun ys => f (y :: ys) := by
  simp only [drawUnif, mapList, expect_bind, expect_pure, expect_bits]

theorem sw_inv (k : BitVec κ) (x) (g : Cipher κ 128 → Rat) : avg (fun y => icm fun E => g (sw (k, x, y) E)) = icm g := by
  rw [icm_avg, icm_congr (g := fun E => avg fun t => g (E.swapIn (k, x, t))) fun E hE => by
    rw [← avg_inj (E.enc k) (fun _ _ => hE.inj)]
    exact avg_congr fun t => by rw [swapIn_eq hE]; rfl, ← icm_avg]
  simp only [icm_swapIn, avg_const]

theorem one_inv (k : BitVec κ) (xs) (g : Cipher κ 128 → Rat) :
    (drawUnif xs).expect (fun ys => icm fun E => g (prog (one k xs ys) E)) = icm g := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    rw [draw_cons, ← sw_inv k x g]
    exact avg_congr fun y => ih fun E => g (sw (k, x, y) E)

/-- Programming uniform blocks keeps the cipher uniform. -/
theorem prog_inv (P : Prog (ChalSig κ) β) (g : Cipher κ 128 → Rat) :
    (U P).expect (fun r => icm fun E => g (prog (slots r.2) E)) = icm g := by
  induction P generalizing g with
  | pure a => rfl
  | unif n k ih => simp only [U, simulate_unif, expect_unif] at ih ⊢; simp only [ih, avg_const]
  | query q k ih =>
    rw [U_query, ← one_inv q.1 q.2 g]
    congr 1; funext ys
    simp only [slots_snoc, prog_append]
    exact ih ys fun E => g (prog (one q.1 q.2 ys) E)

variable (h : Triple κ 128 → Cipher κ 128 → Rat)
noncomputable def w (k : BitVec κ) (x : Block) : Rat := avg fun t => icm (h (k, x, t))

theorem one_sum (k : BitVec κ) (xs) :
    (drawUnif xs).expect (fun ys => icm (sumSlots h (one k xs ys))) = lsum xs (w h k) := by
  induction xs with
  | nil => exact expect_const _ _
  | cons x xs ih =>
    have e (y) : (drawUnif xs).expect (fun ys => icm (sumSlots h (one k (x :: xs) (y :: ys)))) =
        icm (fun E => h (k, x, E.dec k y) E) + lsum xs (w h k) := by
      rw [← ih, ← one_inv k xs fun E => h (k, x, E.dec k y) E, ← expect_add]
      congr 1; funext ys
      exact expect_add _ _ _
    rw [draw_cons]
    simp only [e]
    rw [avg_add, avg_const, lsum_cons]
    refine congrArg (· + lsum xs (w h k)) ?_
    rw [w, icm_avg, icm_avg]
    refine icm_congr fun E hE => ?_
    have i (a b) (e : E.dec k a = E.dec k b) : a = b := by rw [← (hE k a).2, e, (hE k b).2]
    exact avg_inj (E.dec k) i fun t => h (k, x, t) E

theorem all_sum (P : Prog (ChalSig κ) β) : (U P).expect (fun r => icm (sumSlots h (slots r.2))) =
    (U P).expect fun r => lsum r.2 fun c => lsum c.ins (w h c.k) := by
  induction P with
  | pure a => exact expect_const _ _
  | unif n k ih => simp only [U, simulate_unif, expect_unif] at ih ⊢; simp only [ih]
  | query q k ih =>
    rw [U_query, U_query]
    have e (ys) : (U (k ys)).expect (fun r => icm (sumSlots h (slots (r.2 ++ [⟨q.1, q.2, ys⟩])))) =
        icm (sumSlots h (one q.1 q.2 ys)) + (U (k ys)).expect fun r => lsum r.2 fun c => lsum c.ins (w h c.k) := by
      rw [← ih, ← prog_inv (k ys) (sumSlots h (one q.1 q.2 ys)), ← expect_add]
      congr 1; funext r
      rw [slots_snoc, show sumSlots h (one q.1 q.2 ys ++ slots r.2) = _ from funext (sum_append h _ _)]
      exact expect_add _ _ _
    simp only [e, lsum_append, lsum_cons, lsum_nil, expect_add, expect_const, one_sum, Rat.add_zero]
    exact Rat.add_comm _ _

theorem lsum_nodup {l : List Block} (hl : l.Nodup) (f : Block → Rat) :
    lsum l f = lsum Enum.elems fun x => f x * ind (x ∈ l) := by
  simp only [← lsum_ind_eq_of_nodup hl, ← lsum_mul_left]
  rw [lsum_comm]
  refine lsum_congr fun a _ => ?_
  have (x : Block) : f x * ind (a = x) = ind (x = a) * f a := by
    by_cases e : x = a
    · subst e; exact Rat.mul_comm _ _
    · rw [ind_false e, ind_false (Ne.symm e), Rat.mul_zero, Rat.zero_mul]
  simp only [this]
  rw [lsum_mul_right, lsum_ind_eq_of_nodup Enum.nodup, ind_true (Enum.complete _), Rat.one_mul]

end Trip
open Trip

/-- Each triple is nearly uniform and independent of the cipher. -/
theorem sum_le (hP : CallOK P b K) {h : Triple κ 128 → Cipher κ 128 → Rat} (h0 : ∀ T E, 0 ≤ h T E) :
    (U P).expect (fun r => icm (sumSlots h (slots r.2))) ≤ b * K * avg fun T => icm (h T) := by
  have w0 (x) : 0 ≤ avg fun k => w h k x := avg_nonneg fun _ => avg_nonneg fun _ => expect_nonneg _ fun _ => h0 _ _
  have e : avg (fun T => icm (h T)) = avg fun x => avg fun k => w h k x := by
    rw [avg_prod, avg_comm fun x k => w h k x]
    exact avg_congr fun k => avg_prod _
  rw [all_sum, hP.key fun _ xs _ k => lsum xs (w h k), e,
    expect_congr_on hP.size (g := fun r => lsum Enum.elems fun x => avg (fun k => w h k x) * ind (x ∈ r.2.flatMap (·.ins)))
      fun r hr => by rw [← lsum_nodup hr.1, lsum_flatMap]; exact lsum_congr fun c _ => avg_lsum _ _, expect_lsum]
  simp only [expect_mul_left]
  refine Rat.le_trans (lsum_mono fun x _ => Rat.mul_le_mul_of_nonneg_left (hP.spread x) (w0 x)) (Std.le_of_eq ?_)
  rw [lsum_mul_right]
  generalize (fun x => avg fun k => w h k x) = f
  unfold avg
  rw [card_bitVec, Rat.natCast_pow]
  generalize lsum Enum.elems f = s
  simp only [Rat.div_def, Rat.natCast_ofNat]
  generalize ((2 : Rat) ^ 128)⁻¹ = u
  grind

end Faest.QI.Tr
