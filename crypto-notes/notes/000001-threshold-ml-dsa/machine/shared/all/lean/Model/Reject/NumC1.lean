import Model.Reject.Model
import Model.Reject.NumL
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub
namespace Num.CoefAux

noncomputable def evA (v : ℝ) (i : Nat) : ℝ := if i % 2 = 0 then term (-(v / 2)) (i / 2) else 0
noncomputable def hT (v y : ℝ) (d : Nat) : ℝ := sumTo (d + 1) (fun i => evA v i * term y (d - i))

theorem evA_step (v : ℝ) (i : Nat) : ((i + 1 + 1 : Nat) : ℝ) * evA v (i + 1 + 1) = -v * evA v i := by
  unfold evA
  by_cases h : i % 2 = 0
  · rw [if_pos h, if_pos (by omega), show (i + 1 + 1) / 2 = i / 2 + 1 by omega]
    have t := term_succ (-(v / 2)) (i / 2)
    have e : ((i + 1 + 1 : Nat) : ℝ) = 2 * (((i / 2 : Nat) : ℝ) + 1) := by
      rw [show i + 1 + 1 = 2 * (i / 2 + 1) by omega, Noise.cast_mul, Noise.cast_add, Noise.cast_one, Noise.cast_lit 2]
    rw [e]
    generalize term (-(v / 2)) (i / 2 + 1) = a at *
    generalize term (-(v / 2)) (i / 2) = b at *
    grind
  · rw [if_neg h, if_neg (by omega)]; grind

theorem hT_rec (v y : ℝ) (d : Nat) : ((d : ℝ) + 1 + 1) * hT v y (d + 1 + 1) = y * hT v y (d + 1) - v * hT v y d := by
  have a : sumTo (d + 1 + 1 + 1) (fun i => (i : ℝ) * evA v i * term y (d + 1 + 1 - i)) = -v * hT v y d := by
    rw [sumTo_succ', sumTo_succ', hT, ← sumTo_mul_left,
      sumTo_congr (g := fun i => -v * (evA v i * term y (d - i))) (fun i _ => by
        rw [evA_step, show d + 1 + 1 - (i + 1 + 1) = d - i by omega, Semiring.mul_assoc]),
      show evA v (0 + 1) = 0 from if_neg (by omega), Noise.cast_zero]
    grind
  have b : sumTo (d + 1 + 1 + 1) (fun i => evA v i * (term y (d + 1 + 1 - i) * ((d + 1 + 1 - i : Nat) : ℝ)))
      = y * hT v y (d + 1) := by
    rw [sumTo_succ, Nat.sub_self, Noise.cast_zero, hT, ← sumTo_mul_left,
      sumTo_congr (g := fun i => y * (evA v i * term y (d + 1 - i))) (fun i hi => by
        rw [show d + 1 + 1 - i = d + 1 - i + 1 by omega, Noise.cast_add, Noise.cast_one, term_succ]; grind)]
    grind
  have c : ((d : ℝ) + 1 + 1) * hT v y (d + 1 + 1)
      = sumTo (d + 1 + 1 + 1) (fun i => (i : ℝ) * evA v i * term y (d + 1 + 1 - i))
        + sumTo (d + 1 + 1 + 1) (fun i => evA v i * (term y (d + 1 + 1 - i) * ((d + 1 + 1 - i : Nat) : ℝ))) := by
    rw [hT, ← sumTo_mul_left, ← sumTo_add]
    apply sumTo_congr; intro i hi
    rw [Noise.cast_sub (show i ≤ d + 1 + 1 by omega), Noise.cast_add, Noise.cast_add, Noise.cast_one]; grind
  rw [c, a, b]; grind

theorem cast_fact (k : Nat) : ((fact (k + 1) : Nat) : ℝ) = ((k : ℝ) + 1) * (fact k : Nat) := by
  rw [fact, Noise.cast_mul, Noise.cast_add, Noise.cast_one]

theorem He_eq (v y : ℝ) : ∀ d, He v d y = (fact d : ℝ) * hT v y d
  | 0 => by
    rw [He, hT, sumTo_succ, sumTo_zero, evA, if_pos rfl, term_zero, term_zero, fact, Noise.cast_one]; grind
  | 1 => by
    have t := term_succ y 0
    rw [term_zero, Noise.cast_zero] at t
    rw [He, hT, sumTo_succ, sumTo_succ, sumTo_zero, show evA v 1 = 0 from if_neg (by omega), evA, if_pos rfl, term_zero,
      cast_fact, fact, Noise.cast_one, Noise.cast_zero]
    grind
  | d + 2 => by
    have r := hT_rec v y d
    rw [He, He_eq v y (d + 1), He_eq v y d, show d + 2 = d + 1 + 1 from rfl, cast_fact (d + 1), cast_fact d,
      Noise.cast_add, Noise.cast_one]
    generalize hT v y (d + 1 + 1) = a at *
    generalize hT v y (d + 1) = b at *
    generalize hT v y d = c at *
    generalize ((fact d : Nat) : ℝ) = F
    grind

noncomputable def be : ℝ := sqrt 11264 / (2 * sv)
theorem be_sq : be * be = 91 / (92 * 167767695) := by
  have a := (sqrt_spec (a := 11264) (by grind)).2
  have b := sv_sq
  have c := sv_pos
  have e : be * (2 * sv) = sqrt 11264 := Field.div_mul_cancel (by grind)
  generalize sqrt 11264 = s at *
  generalize be = x at *
  generalize sv = w at *
  have : x * x * (4 * (w * w)) = 11264 := by rw [← a, ← e]; grind
  rw [b] at this; grind

noncomputable def hm (d : Nat) : ℝ := sumTo (d + 1) (fun i => evA 167767695 i * momT (d - i))

theorem cf_eq (d : Nat) : cf d = be ^ d * ((fact d : ℝ) * hm d) := by
  have c := sv_pos
  have e : ∀ e : Int, He r2 d (xi e) = be ^ d * ((fact d : ℝ) * hT 167767695 ((2 * e : Int) : ℝ) d) := fun e => by
    rw [← He_eq, ← He_scale, be_sq]
    congr 1
    · unfold r2; grind
    · rw [Ring.intCast_mul, show ((2 : Int) : ℝ) = 2 from Ring.intCast_ofNat 2]; unfold xi be; grind
  unfold cf
  simp only [e, hT]
  rw [mean_en.smul, mean_en.smul, mean_en.sumTo, hm]
  congr 2
  exact sumTo_congr (fun i _ => mean_en.smul _ _)

theorem hm_odd {d : Nat} (h : d % 2 = 1) : hm d = 0 :=
  sumTo_eq_zero (fun i hi => by
    by_cases c : i % 2 = 0
    · rw [momT_odd (by omega), Semiring.mul_zero]
    · rw [evA, if_neg c, Semiring.zero_mul])

theorem hm_even (k : Nat) : hm (2 * k) = sumTo (k + 1) (fun j => term (-(167767695 / 2 : ℝ)) j * momT (2 * (k - j))) := by
  have := sum_even (fun j => term (-(167767695 / 2 : ℝ)) j * momT (2 * (k - j))) (2 * k + 1)
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega] at this
  rw [hm, ← this]
  apply sumTo_congr; intro i hi
  unfold evA
  split
  · rw [show 2 * (k - i / 2) = 2 * k - i by omega]
  · exact Semiring.zero_mul _

noncomputable def powMul (w : Nat) (l : List Nat) : Nat → List Nat :=
  List.rec (fun _ => []) (fun c _ ih p => force (Nat.mul c p) fun z => force (Nat.mul p w) fun p' => z :: ih p') l
theorem powMul_getD (w : Nat) (l : List Nat) : ∀ p i, (powMul w l p).getD i 0 = l.getD i 0 * (p * w ^ i) := by
  induction l with
  | nil => intro p i; show ([] : List Nat).getD i 0 = _; simp
  | cons c l ih =>
    intro p i
    show (force (Nat.mul c p) fun z => force (Nat.mul p w) fun p' => z :: powMul w l p').getD i 0 = _
    rw [force_eq, force_eq]
    cases i with
    | zero => simp
    | succ i =>
      rw [List.getD_cons_succ, List.getD_cons_succ, ih, Nat.pow_succ]
      show _ * (p * w * w ^ i) = _
      rw [Nat.mul_assoc p w, Nat.mul_comm w]
theorem getD_range (n : Nat) (f : Nat → Nat) {i : Nat} (hi : i < n) : (normL ((List.range n).map f)).getD i 0 = f i := by
  rw [normL_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

noncomputable def dot (rb : List Nat) : List Nat → Nat :=
  List.rec (fun _ => 0) (fun y _ ih a => List.casesOn a 0 (fun x a' => Nat.add (Nat.mul x y) (ih a'))) rb
noncomputable def convGo (a b : List Nat) : List Nat → List Nat :=
  List.rec (fun _ => []) (fun y _ ih rb => force (dot (y :: rb) a) fun s => s :: ih (y :: rb)) b
noncomputable def convD (a b : List Nat) : List Nat := normL (convGo a b [])

theorem cast_dot (rb : List Nat) : ∀ a, ((dot rb a : Nat) : ℝ) = sumTo rb.length (fun d => at' a d * at' rb d) := by
  induction rb with
  | nil => intro a; rw [List.length_nil, sumTo_zero]; exact Noise.cast_zero
  | cons y rb ih =>
    intro a
    cases a with
    | nil =>
      rw [sumTo_eq_zero (fun d _ => by rw [at', List.getD_nil, Noise.cast_zero, Semiring.zero_mul])]
      exact Noise.cast_zero
    | cons x a =>
      show ((x * y + dot rb a : Nat) : ℝ) = _
      rw [List.length_cons, sumTo_succ', Noise.cast_add, Noise.cast_mul, ih]; rfl
theorem convGo_length (a b : List Nat) : ∀ rb, (convGo a b rb).length = b.length := by
  induction b with
  | nil => intro rb; rfl
  | cons y b ih =>
    intro rb
    show (force (dot (y :: rb) a) fun s => s :: convGo a b (y :: rb)).length = _
    rw [force_eq, List.length_cons, List.length_cons, ih]
theorem at_convGo (a b : List Nat) : ∀ (rb : List Nat) (g : Nat → ℝ) (m : Nat),
    (∀ d, d < rb.length → at' rb d = g (rb.length - 1 - d)) → (∀ i, i < b.length → at' b i = g (rb.length + i)) →
    m < b.length → at' (convGo a b rb) m = sumTo (rb.length + m + 1) (fun d => at' a d * g (rb.length + m - d)) := by
  induction b with
  | nil => intro rb g m _ _ hm; exact absurd hm (Nat.not_lt_zero m)
  | cons y b ih =>
    intro rb g m h1 h2 hm
    have h3 : ∀ d, d < (y :: rb).length → at' (y :: rb) d = g ((y :: rb).length - 1 - d) := fun d hd => by
      rw [List.length_cons] at hd ⊢
      cases d with
      | zero => exact h2 0 (by simp)
      | succ d => rw [show rb.length + 1 - 1 - (d + 1) = rb.length - 1 - d by omega]; exact h1 d (by omega)
    show at' (force (dot (y :: rb) a) fun s => s :: convGo a b (y :: rb)) m = _
    rw [force_eq]
    cases m with
    | zero =>
      show ((dot (y :: rb) a : Nat) : ℝ) = _
      rw [cast_dot]
      exact sumTo_congr (fun d hd => by rw [h3 d hd]; rfl)
    | succ m =>
      show at' (convGo a b (y :: rb)) m = _
      rw [ih (y :: rb) g m h3 (fun i hi => by
          rw [List.length_cons, show rb.length + 1 + i = rb.length + (i + 1) by omega]
          exact h2 (i + 1) (by rw [List.length_cons]; omega)) (by rw [List.length_cons] at hm; omega),
        List.length_cons, show rb.length + 1 + m = rb.length + (m + 1) by omega]
theorem convD_length (a b : List Nat) : (convD a b).length = b.length := by rw [convD, normL_eq, convGo_length]
theorem at_convD (a b : List Nat) {m : Nat} (hm : m < b.length) :
    at' (convD a b) m = sumTo (m + 1) (fun d => at' a d * at' b (m - d)) := by
  have := at_convGo a b [] (at' b) m (fun d hd => absurd hd (Nat.not_lt_zero d)) (fun i _ => by rw [List.length_nil, Nat.zero_add]) hm
  rw [List.length_nil, Nat.zero_add] at this
  rw [convD, normL_eq, this]

end Num.CoefAux
end Rej
