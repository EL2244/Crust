import Aggregate.Circuit.Statement.Fidelity.Value
import Aggregate.More.Statement.Scalar
import Aggregate.Trees.Statement.CoreRecorder
open Aggregate.Iop.Keccak

/-! # The Keccak layers in a circuit: small gadgets, the correlation and the weights -/

open Finset hiding val
namespace Aggregate.Tree.Core
open Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript
open Aggregate.Iop.Fidelity.Walk (val)

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} (φ : R →ₐ[K] E) {σ : ℕ → K}

@[simp] theorem val_nth (l : List (Lc R)) (i : ℕ) : val φ σ (nth l i) = vals φ σ l i := rfl

variable {φ} in
theorem _root_.Aggregate.Iop.Fidelity.TabV.eq {t : List (Lc R)} {n : ℕ} {f : ℕ → E} (h : TabV φ σ t n f) (i : ℕ) (hi : i < n := by omega) :
    vals φ σ t i = f i := h.2 i hi

theorem spec_dotAdd (a b : List (Lc R)) (lin : Lc R) : Spec X σ (dotAdd X.O a b lin) fun c =>
    val φ σ c = val φ σ lin + ∑ i ∈ range a.length, vals φ σ a i * vals φ σ b i :=
  spec_hintE.bind fun w => (V.assertDot φ a b _).bind fun _ => .pure fun _ h _ => by
    rw [h.2, V.val_add]; linear_combination -val φ σ lin * V.two φ X

theorem spec_notMul (a b : Lc R) : Spec X σ (notMul X.O a b) fun c => val φ σ c = (1 + val φ σ a) * val φ σ b :=
  (V.mulAdd φ a b b).mono fun _ _ h => by rw [h]; ring

theorem vals_last (l : List (Lc R)) : val φ σ (l.getLastD []) = vals φ σ l (l.length - 1) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, V.val_getD']

theorem vals_snoc (l : List (Lc R)) (a : Lc R) :
    vals φ σ (l ++ [a]) = Function.update (vals φ σ l) l.length (val φ σ a) := by
  funext i
  rw [V.vals_append, Function.update_apply]
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · simp [h2]
  · rw [V.vals_past φ (by simp; omega), V.vals_past φ (by omega)]

theorem TabV.snoc {l : List (Lc R)} {n : ℕ} {F : ℕ → E} (h : TabV φ σ l n F) {a : Lc R} (ha : val φ σ a = F n) :
    TabV φ σ (l ++ [a]) (n + 1) F :=
  ⟨by simp [h.1], fun i hi => by
    rw [vals_snoc, h.1, Function.update_apply]; split_ifs with e
    · rw [e, ha]
    · exact h.2 i (by omega)⟩

theorem spec_extend {f : Lc R → M R (Lc R)} {g : E → E} (hf : ∀ x, Spec X σ (f x) fun c => val φ σ c = g (val φ σ x))
    (a : Lc R) (n : ℕ) : Spec X σ (extend f [a] n) fun l => TabV φ σ l (n + 1) fun i => g^[i] (val φ σ a) := by
  refine (spec_turns _ (fun d l => TabV φ σ l (d.length + 1) fun i => g^[i] (val φ σ a)) (List.range n)
    (fun d _ _ l _ => (hf _).bind fun x => .pure fun _ hx h => ?_) _ [] [a] rfl).mono fun l _ h => ?_
  · rw [List.length_append]
    refine TabV.snoc φ h ?_
    rw [hx, vals_last, h.1, Nat.add_sub_cancel, h.2 _ (by omega), Function.iterate_succ_apply']
  · simpa using h ⟨rfl, fun i hi => by obtain rfl : i = 0 := by simpa using hi
                                       rfl⟩

theorem spec_powers' (a e : Lc R) (n : ℕ) : Spec X σ (extend (fun x => mul X.O x e) [a] n) fun l =>
    TabV φ σ l (n + 1) fun i => val φ σ a * val φ σ e ^ i :=
  (spec_extend φ (g := (· * val φ σ e)) (fun x => V.mul φ x e) a n).mono fun _ _ h =>
    h.congr fun i _ => by rw [mul_right_iterate]

theorem spec_squares (a : Lc R) (n : ℕ) : Spec X σ (extend (Fidelity.sq X.O) [a] n) fun l =>
    TabV φ σ l (n + 1) (More.powers (val φ σ a)) :=
  (spec_extend φ (g := (· ^ 2)) (fun x => V.sq φ x) a n).mono fun _ _ h =>
    h.congr fun i _ => by rw [pow_iterate]; rfl

theorem spec_planes (r : List (Lc R)) {n : ℕ} (hn : n ≤ 8) : Spec X σ (planes X.O r n) fun t =>
    TabV φ σ t n (pl (vals φ σ r)) := by
  refine (V.mul φ _ _).bind fun p => (V.seqRange n _ (fun y c => val φ σ c =
    let q := vals φ σ [sum X.O [one X.O, nth r 6, nth r 7, p], add X.O (nth r 6) p, add X.O (nth r 7) p, p]
    if y < 4 then q y * vals φ σ r 8 + q y else q (y - 4) * vals φ σ r 8) fun y _ => ?_).mono
      fun t h1 h hp => ⟨h.1, fun y hy => (h.2 y hy []).trans ?_⟩
  · split_ifs
    · exact V.mulAdd φ _ _ _
    · exact V.mul φ _ _
  have two := V.two φ X
  have : y < 8 := by omega
  simp only [val_nth] at hp
  interval_cases y <;>
    simp [pl, eqv, prod_range_succ, Nat.testBit, V.val_one φ h1, hp] <;> grind

theorem planes_sum (two : (2 : E) = 0) (r : ℕ → E) : 1 + (r 8 + pl r 4) = ∑ y ∈ range 5, pl r y := by
  simp [pl, eqv, prod_range_succ, sum_range_succ, Nat.testBit]; grind

/-- The value of a flagged form. -/
noncomputable def fv (σ : ℕ → K) (a : Flagged R) : E := (if a.1 then 1 else 0) + val φ σ a.2

theorem spec_times (a b : Flagged R) (lin : Lc R) : Spec X σ (times X.O a b lin) fun c =>
    c.1 = (a.1 && b.1) ∧ fv φ σ c = val φ σ lin + fv φ σ a * fv φ σ b :=
  (V.mulAdd φ _ _ _).bind fun w => .pure fun _ h => ⟨rfl, by
    obtain ⟨_ | _, a⟩ := a <;> obtain ⟨_ | _, b⟩ := b <;> simp [fv] at h ⊢ <;> rw [h] <;> ring⟩

/-- The coefficients of a list whose entry `c` is held without its 1. -/
noncomputable def co (σ : ℕ → K) (l : List (Lc R)) (c i : ℕ) : E := vals φ σ l i + if i = c then 1 else 0

/-- The coefficients of a product with `F 0 X^-s + F 1 + F 2 X^s`. -/
def conv (s : ℕ) (P F : ℕ → E) (j : ℕ) : E :=
  (if j < 2 * s - 1 then F 0 * P j else 0) + (if s ≤ j ∧ j < 3 * s - 1 then F 1 * P (j - s) else 0) +
    if 2 * s ≤ j then F 2 * P (j - 2 * s) else 0

theorem spec_widen {s : ℕ} (hs : s = 2 ∨ s = 4) (p f : List (Lc R)) : Spec X σ (widen X.O s p f) fun t =>
    vals φ σ f 1 = vals φ σ f 0 + vals φ σ f 2 →
      ∀ j < 4 * s - 1, co φ σ t (2 * s - 1) j = conv s (co φ σ p (s - 1)) (co φ σ f 1) j := by
  have two := V.two φ X
  refine (spec_seq _ _ _ fun d _ => spec_times φ _ _ _).bind fun c => (spec_seq _ (fun e x =>
    let hi := vals φ σ p (e + s - 1); let lo := vals φ σ p (e - 1); let F := vals φ σ f
    vals φ σ x 0 = F 0 * lo ∧ vals φ σ x 1 = F 1 * (hi + lo) + (lo + F 2 * hi) ∧
      vals φ σ x 2 = F 1 * (hi + lo) + (hi + F 0 * lo) ∧ vals φ σ x 3 = F 2 * hi) _ fun e _ =>
      (V.mul φ _ _).bind fun _ => (V.mul φ _ _).bind fun _ => (V.mulAdd φ _ _ _).bind fun _ =>
        (V.mulAdd φ _ _ _).bind fun _ => .pure fun _ h4 h3 h2 h1 => by simp_all).bind
    fun x => .pure fun _ hx hc hf j hj => ?_
  rcases hc with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩⟩
  simp only [fv, c0.1, c1.1, c2.1, val_nth, V.val_nil] at c0 c1 c2
  rw [co, V.vals_map_range, if_pos hj]
  rcases hs with rfl | rfl
  · rcases hx with _ | ⟨x1, _ | _⟩
    interval_cases j <;> simp [co, conv] at * <;> grind
  · rcases hx with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩
    interval_cases j <;> simp [co, conv] at * <;> grind

/-- The factor of coordinate `k`, and the sums that the low three and the high three coordinates give. -/
def factor (a b : ℕ → E) (k i : ℕ) : E :=
  if i = 0 then b k * (1 + a k) else if i = 1 then 1 + a k + b k else a k * (1 + b k)
@[inherit_doc factor] def lowSum (a b : ℕ → E) (i : ℕ) : E :=
  ∑ z ∈ range 8, if 7 ≤ z + i ∧ z + i < 15 then eqv 3 a (z + i - 7) * eqv 3 b z else 0
@[inherit_doc factor] def highSum (a b : ℕ → E) (i : ℕ) : E :=
  ∑ z ∈ range 8, eqv 3 (drop 3 a) ((z + i) % 8) * eqv 3 (drop 3 b) z

theorem low_conv0 (two : (2 : E) = 0) (a b : ℕ → E) (j : ℕ) (h : 0 ≤ j) (hj : j < 5) :
    conv 4 (conv 2 (factor a b 0) (factor a b 1)) (factor a b 2) j = lowSum a b j := by
  interval_cases j <;> simp [conv, factor, lowSum, sum_range_succ, eqv, prod_range_succ, Nat.testBit] <;> grind
theorem low_conv1 (two : (2 : E) = 0) (a b : ℕ → E) (j : ℕ) (h : 5 ≤ j) (hj : j < 8) :
    conv 4 (conv 2 (factor a b 0) (factor a b 1)) (factor a b 2) j = lowSum a b j := by
  interval_cases j <;> simp [conv, factor, lowSum, sum_range_succ, eqv, prod_range_succ, Nat.testBit] <;> grind
theorem low_conv2 (two : (2 : E) = 0) (a b : ℕ → E) (j : ℕ) (h : 8 ≤ j) (hj : j < 11) :
    conv 4 (conv 2 (factor a b 0) (factor a b 1)) (factor a b 2) j = lowSum a b j := by
  interval_cases j <;> simp [conv, factor, lowSum, sum_range_succ, eqv, prod_range_succ, Nat.testBit] <;> grind
theorem low_conv3 (two : (2 : E) = 0) (a b : ℕ → E) (j : ℕ) (h : 11 ≤ j) (hj : j < 15) :
    conv 4 (conv 2 (factor a b 0) (factor a b 1)) (factor a b 2) j = lowSum a b j := by
  interval_cases j <;> simp [conv, factor, lowSum, sum_range_succ, eqv, prod_range_succ, Nat.testBit] <;> grind
theorem low_conv (two : (2 : E) = 0) (a b : ℕ → E) (j : ℕ) (hj : j < 15) :
    conv 4 (conv 2 (factor a b 0) (factor a b 1)) (factor a b 2) j = lowSum a b j := by
  rcases (by omega : j < 5 ∨ (5 ≤ j ∧ j < 8) ∨ (8 ≤ j ∧ j < 11) ∨ 11 ≤ j) with h | h | h | h
  exacts [low_conv0 two a b j (by omega) h, low_conv1 two a b j h.1 h.2, low_conv2 two a b j h.1 h.2,
    low_conv3 two a b j h hj]

theorem high_conv (two : (2 : E) = 0) (a b : ℕ → E) : let q := conv 2 (factor a b 3) (factor a b 4)
    let q' i := if i < 7 then q i else 0
    ∀ i < 8, (if i % 4 = 0 then ((if i = 0 then 1 else 0) + (a 5 + b 5)) * q 3
      else (a 5 + b 5) * (q' ((i + 3) % 8) + q' ((i + 7) % 8)) + q' ((i + 3) % 8)) = highSum a b i := by
  intro q q' i hi
  interval_cases i <;>
    simp [q, q', conv, factor, highSum, drop, sum_range_succ, eqv, prod_range_succ, Nat.testBit] <;> grind

theorem eqv_six (a : ℕ → E) {u : ℕ} (hu : u < 8) (v : ℕ) : eqv 6 a (u + 8 * v) = eqv 3 a u * eqv 3 (drop 3 a) v := by
  rw [show 6 = 3 + 3 from rfl, eqv, prod_range_add]
  congr 1
  · exact prod_congr rfl fun i hi => by
      rw [add_comm, show 8 = 2 ^ 3 from rfl, Nat.testBit_two_pow_mul_add _ hu, if_pos (mem_range.1 hi)]
  · exact prod_congr rfl fun i _ => by
      rw [add_comm u, show 8 = 2 ^ 3 from rfl, Nat.testBit_two_pow_mul_add _ hu,
        if_neg (show ¬ 3 + i < 3 by omega), Nat.add_sub_cancel_left]
      rfl

theorem sum_eight (f : ℕ → E) (n : ℕ) : ∑ z ∈ range (8 * n), f z = ∑ u ∈ range 8, ∑ v ∈ range n, f (u + 8 * v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_add, mul_one, sum_range_add, ih, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by rw [sum_range_succ, add_comm (8 * n)]

theorem corr_split (a b : ℕ → E) (d : ℕ) : ∑ z ∈ range 64, eqv 6 a ((z + d) % 64) * eqv 6 b z =
    (if d % 8 = 0 then 0 else lowSum a b (d % 8 - 1) * highSum a b ((d / 8 + 1) % 8)) +
      lowSum a b (d % 8 + 7) * highSum a b (d / 8) := by
  have e : (if d % 8 = 0 then 0 else lowSum a b (d % 8 - 1) * highSum a b ((d / 8 + 1) % 8)) =
      (∑ z ∈ range 8, if 8 ≤ z + d % 8 then eqv 3 a (z + d % 8 - 8) * eqv 3 b z else 0) *
        highSum a b ((d / 8 + 1) % 8) := by
    split_ifs with h
    · rw [sum_eq_zero fun z hz => if_neg (by have := mem_range.1 hz; omega), zero_mul]
    · refine congrArg (· * _) (sum_congr rfl fun z hz => ?_)
      have := mem_range.1 hz
      exact if_congr (by omega) (by congr 2; omega) rfl
  rw [e, show 64 = 8 * 8 from rfl, sum_eight, lowSum, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  have hu := mem_range.1 hu
  simp only [highSum, eqv_six b hu]
  by_cases h : 8 ≤ u + d % 8
  · rw [if_pos h, if_neg (by omega), zero_mul, add_zero, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [show (u + 8 * v + d) % (8 * 8) = u + d % 8 - 8 + 8 * ((v + (d / 8 + 1) % 8) % 8) by omega,
      eqv_six a (by omega)]; ring
  · rw [if_neg h, if_pos (by omega), zero_mul, zero_add, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [show (u + 8 * v + d) % (8 * 8) = u + (d % 8 + 7) - 7 + 8 * ((v + d / 8) % 8) by omega,
      eqv_six a (by omega)]; ring

theorem conv_congr {s : ℕ} {P P' F F' : ℕ → E} (hP : ∀ i < 2 * s - 1, P i = P' i) (hF : ∀ i < 3, F i = F' i)
    {j : ℕ} (hj : j < 4 * s - 1) : conv s P F j = conv s P' F' j := by
  unfold conv
  rw [hF 0 (by omega), hF 1 (by omega), hF 2 (by omega)]
  congr 1; congr 1
  all_goals exact if_ctx_congr Iff.rfl (fun _ => by rw [hP _ (by omega)]) fun _ => rfl

theorem getD_idxOf {ι α : Type} [BEq ι] [LawfulBEq ι] {Φ : ι → α → Prop} {l : List ι} {r : List α}
    (h : List.Forall₂ Φ l r) {i : ι} (hi : i ∈ l) (d : α) : Φ i (r.getD (l.idxOf i) d) := by
  have hl := List.idxOf_lt_length_of_mem hi
  have := (V.forall₂_at h).2 _ hl (h.length_eq ▸ hl)
  rwa [List.getElem_idxOf, ← List.getD_eq_getElem _ d] at this

theorem forall₂_zip {ι α β : Type} {Φ : ι → α → Prop} {Ψ : ι × α → β → Prop} {l : List ι} {r : List α} {t : List β}
    (h : List.Forall₂ Φ l r) (h' : List.Forall₂ Ψ (l.zip r) t) : List.Forall₂ (fun i b => ∃ a, Φ i a ∧ Ψ (i, a) b) l t := by
  induction h generalizing t with
  | nil => cases h'; exact .nil
  | cons a _ ih => cases h' with | cons b h' => exact .cons ⟨_, a, b⟩ (ih h')

theorem spec_correlation (a b : List (Lc R)) : Spec X σ (correlation X.O a b) fun c => ∀ d ∈ shifts,
    fv φ σ (c d) = ∑ z ∈ range 64, eqv 6 (vals φ σ a) ((z + d) % 64) * eqv 6 (vals φ σ b) z := by
  have two := V.two φ X
  set A := vals φ σ a; set B := vals φ σ b
  refine (V.seqRange 5 _ (fun k f => vals φ σ f 1 = vals φ σ f 0 + vals φ σ f 2 ∧ ∀ i < 3, co φ σ f 1 i = factor A B k i)
    fun k _ => (V.mulAdd φ _ _ _).bind fun up => (V.mulAdd φ _ _ _).bind fun dn => .pure fun _ h2 h1 =>
      ⟨by simp [add_comm], fun i hi => by interval_cases i <;> simp_all [co, factor, A, B] <;> grind⟩).bind fun f =>
    (spec_widen φ (.inl rfl) _ _).bind fun l1 => (spec_widen φ (.inl rfl) _ _).bind fun q =>
    (spec_widen φ (.inr rfl) _ _).bind fun lo => ?_
  refine (V.seqRange 8 _ (fun i c => (if i = 0 then 1 else 0) + val φ σ c = if i % 4 = 0 then
      ((if i = 0 then 1 else 0) + (A 5 + B 5)) * co φ σ q 3 3
      else (A 5 + B 5) * (vals φ σ q ((i + 3) % 8) + vals φ σ q ((i + 7) % 8)) + vals φ σ q ((i + 3) % 8))
    fun i _ => ?_).bind fun hi => (spec_seq _ (fun d x => val φ σ x = if d % 8 = 0 then 0 else
      co φ σ lo 7 (d % 8 - 1) * co φ σ hi 0 ((d / 8 + 1) % 8)) _ fun d _ => ?_).bind fun first =>
    (spec_seq _ _ _ fun x _ => spec_times φ _ _ _).bind fun out => .pure fun _ ho hf hh hlo hq hl hF d hd => ?_
  · split_ifs with h h'
    · exact (spec_times φ _ _ _).bind fun x => .pure fun _ hx => by simpa [fv, hx.1, h', co, A, B, add_comm] using hx.2
    · exact (spec_times φ _ _ _).bind fun x => .pure fun _ hx => by simpa [fv, hx.1, h', co, A, B, add_comm] using hx.2
    · omega
    · exact (V.mulAdd φ _ _ _).mono fun _ _ hx => by simpa [A, B] using hx
  · split_ifs with h
    · exact .pure fun _ => V.val_nil φ
    · refine (spec_times φ _ _ _).bind fun x => .pure fun _ hx => ?_
      simpa [fv, hx.1, co, show d % 8 - 1 ≠ 7 by omega, add_comm] using hx.2
  have F k (hk : k < 5) := hF.2 k hk []
  have elo : ∀ j < 15, co φ σ lo 7 j = lowSum A B j := fun j hj => by
    rw [← low_conv two A B j hj, hlo (F 2 (by omega)).1 j hj]
    exact conv_congr (fun i hi => (hl (F 1 (by omega)).1 i hi).trans
      (conv_congr (F 0 (by omega)).2 (F 1 (by omega)).2 hi)) (F 2 (by omega)).2 hj
  have eq' : ∀ j < 7, co φ σ q 3 j = conv 2 (factor A B 3) (factor A B 4) j := fun j hj =>
    (hq (F 4 (by omega)).1 j hj).trans (conv_congr (F 3 (by omega)).2 (F 4 (by omega)).2 hj)
  have ehi : ∀ i < 8, co φ σ hi 0 i = highSum A B i := fun i h8 => by
    rw [← high_conv two A B i h8, co, add_comm]
    refine (hh.2 i h8 []).trans (if_ctx_congr Iff.rfl (fun _ => by rw [eq' 3 (by omega)]) fun h => ?_)
    have e j (h3 : j ≠ 3) (h7 : j < 7) : vals φ σ q j = if j < 7 then conv 2 (factor A B 3) (factor A B 4) j else 0 := by
      rw [if_pos h7, ← eq' j h7, co, if_neg h3, add_zero]
    rw [e _ (by omega) (by omega), e ((i + 7) % 8) (by omega) (by omega)]
  have d64 : d < 64 := by revert d; decide
  obtain ⟨x, hx, -, ho⟩ := getD_idxOf (forall₂_zip hf ho) hd (false, [])
  rw [ho, hx, corr_split, ← elo _ (show d % 8 + 7 < 15 by omega), ← ehi _ (show d / 8 < 8 by omega)]
  congr 1
  · exact if_ctx_congr Iff.rfl (fun _ => rfl) fun _ => by rw [elo _ (by omega), ehi _ (by omega)]
  · simp [fv, co, add_comm]

/-- The sum over the numbers below `n` with `k` bits, where bit `i` weighs `u i` if set and `w i` if not. -/
def under (u w : ℕ → E) (k n : ℕ) : E := ∑ x ∈ range n, ∏ i ∈ range k, if x.testBit i then u i else w i

theorem under_low (u w : ℕ → E) {k m : ℕ} (hm : m ≤ 2 ^ k) : under u w (k + 1) m = w k * under u w k m := by
  rw [under, under, mul_sum]
  exact sum_congr rfl fun x hx => by
    rw [prod_range_succ, Nat.testBit_lt_two_pow ((mem_range.1 hx).trans_le hm), mul_comm]; rfl

theorem under_high (u w : ℕ → E) {k m : ℕ} (hm : m ≤ 2 ^ k) :
    under u w (k + 1) (2 ^ k + m) = w k * under u w k (2 ^ k) + u k * under u w k m := by
  rw [under, sum_range_add, ← under, under_low u w le_rfl, under, under, mul_sum _ _ (u k)]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  have hx := (mem_range.1 hx).trans_le hm
  rw [prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx, mul_comm]
  exact congrArg _ (prod_congr rfl fun i hi => by rw [Nat.testBit_two_pow_add_gt (mem_range.1 hi)])

theorem under_succ (u w : ℕ → E) (k n : ℕ) : under u w (k + 1) (n % 2 ^ (k + 1)) =
    if n.testBit k then w k * under u w k (2 ^ k) + u k * under u w k (n % 2 ^ k) else w k * under u w k (n % 2 ^ k) := by
  have hm := (Nat.mod_lt n (Nat.two_pow_pos k)).le
  rw [Nat.mod_pow_succ, ← Nat.toNat_testBit]
  cases n.testBit k
  · simpa using under_low u w hm
  · simpa [add_comm (n % 2 ^ k)] using under_high u w hm

theorem under_full (u w : ℕ → E) (k : ℕ) : under u w k (2 ^ k) = ∏ i ∈ range k, (w i + u i) := by
  induction k with
  | zero => simp [under]
  | succ k ih => rw [pow_succ, mul_two, under_high u w le_rfl, prod_range_succ, ih]; ring

theorem range_split {n i : ℕ} {d rest : List ℕ} (e : List.range n = d ++ i :: rest) : i = d.length ∧ i < n := by
  have := congrArg (·[d.length]?) e
  have hl := congrArg List.length e
  simp only [List.length_range, List.length_append, List.length_cons] at hl
  simp only [List.getElem?_range (show d.length < n by omega)] at this
  simp at this; omega

omit [Algebra K E] in
/-- A loop over bits computes such a sum. `g` reads a form as the sum so far. -/
theorem spec_byBits {start : ℕ → Lc R} {set clear : ℕ → Lc R → M R (Lc R)} (u w : ℕ → E) (g : Lc R → E) (n len : ℕ)
    (h0 : σ (stmt 0) = 1 → ∀ k < len, g (start k) = w k * ∏ i ∈ range k, (w i + u i))
    (h1 : ∀ k < len, ∀ p, Spec X σ (set k p) fun c => g c = w k * ∏ i ∈ range k, (w i + u i) + u k * g p)
    (h2 : ∀ k < len, ∀ p, Spec X σ (clear k p) fun c => g c = w k * g p) :
    Spec X σ (byBits start set clear n len) fun v => v.elim 0 g = under u w len (n % 2 ^ len) := by
  refine (spec_turns _ (fun d (v : Option (Lc R)) => v.elim 0 g = under u w d.length (n % 2 ^ d.length))
    (List.range len) (fun d k rest v e => ?_) _ [] none rfl).mono fun v _ h => by simpa using h (by simp [under, Nat.mod_one])
  obtain ⟨rfl, hk⟩ := range_split e
  simp only [List.length_append, List.length_singleton, under_succ, under_full]
  cases v with
  | none => exact .pure fun e h => by split_ifs <;> simp [← h, h0 e _ hk]
  | some p =>
    dsimp only
    split_ifs
    · exact (h1 _ hk p).bind fun _ => .pure fun _ hx h => by rw [← h]; exact hx
    · exact (h2 _ hk p).bind fun _ => .pure fun _ hx h => by rw [← h]; exact hx

end Aggregate.Tree.Core
