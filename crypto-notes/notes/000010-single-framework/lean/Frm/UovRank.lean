import Frm.UovMore
namespace Frm.Oil
set_option linter.unusedSectionVars false
open Skel Skel.Dist Classical Lean.Grind Arith Unif
attribute [local instance 5000] Classical.propDecidable

section count
variable {α : Type} [FinT α]
theorem card_fun (n : Nat) : card (Fin n → α) = card α ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show ((pairs (univ α) (univ (Fin n → α))).map _).length = _
    rw [List.length_map, length_pairs, Nat.pow_succ, Nat.mul_comm]; exact congrArg (· * card α) ih
theorem unif_succ (n : Nat) (f : (Fin (n + 1) → α) → Rat) :
    (unifT (Fin (n + 1) → α)).E f = (unifT (Fin n → α)).E fun g => (unifT α).E fun a => f (Fin.cases a g) := by
  rw [E_comm]
  simp only [unifT_E, card_fun, Rat.div_def, Skel.lsum_mul_right]
  show Skel.lsum ((pairs (univ α) (univ (Fin n → α))).map _) f * _ = _
  rw [Skel.lsum_map, pairs, Skel.lsum_flatMap, Nat.pow_succ, Rat.natCast_mul, Rat.inv_mul_rev]
  simp only [Skel.lsum_map]; grind
theorem Pr_le_of_list {p : α → Prop} (l : List α) (h : ∀ a, p a → a ∈ l) :
    (unifT α).Pr (fun a => decide (p a)) ≤ l.length / card α := by
  rw [unifT_Pr, Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (cnt_le_of_list l h)) (inv_nonneg' Rat.natCast_nonneg)
end count

variable {K : Type} [Field K] [FinT K] {v : Nat}
def dot (x u : Fin v → K) : K := sum (Fin v) fun i => x i * u i
theorem dot_l {x y z : Fin v → K} (c : K) (e : ∀ i, z i = x i + c * y i) (u) : dot z u = dot x u + c * dot y u :=
  lsum_lc _ c fun i => by rw [e]; grind
theorem dot_r (x) {u w z : Fin v → K} (c : K) (e : ∀ i, z i = u i + c * w i) : dot x z = dot x u + c * dot x w :=
  lsum_lc _ c fun i => by rw [e]; grind
/-- All linear combinations of the vectors of a list. -/
def span : List (Fin v → K) → List (Fin v → K)
  | [] => [fun _ => 0]
  | y :: l => (pairs (univ K) (span l)).map fun p i => p.2 i + p.1 * y i
theorem length_span (l : List (Fin v → K)) : (span l).length = card K ^ l.length := by
  induction l with
  | nil => rfl
  | cons y l ih => rw [span, List.length_map, length_pairs, ih, List.length_cons, Nat.pow_succ, Nat.mul_comm]; rfl
/-- Some linear form is 1 at x and 0 on the list. -/
def Apart (l : List (Fin v → K)) (x : Fin v → K) : Prop := ∃ u, dot x u = 1 ∧ ∀ y ∈ l, dot y u = 0
theorem dot_span {l : List (Fin v → K)} {u} (h : ∀ y ∈ l, dot y u = 0) {x} (hx : x ∈ span l) : dot x u = 0 := by
  induction l generalizing x with
  | nil => cases List.mem_singleton.1 hx; exact Arith.lsum_eq_zero fun _ _ => by grind
  | cons y l ih =>
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    rw [dot_l p.1 fun _ => rfl, ih (fun z m => h z (List.mem_cons_of_mem _ m)) (mem_pairs.1 hp).2, h y List.mem_cons_self]; grind
theorem apart_or_span (l : List (Fin v → K)) (x : Fin v → K) : Apart l x ∨ x ∈ span l := by
  induction l generalizing x with
  | nil =>
    by_cases h : ∃ i, x i ≠ 0
    · obtain ⟨i, ne⟩ := h
      refine .inl ⟨fun j => if j = i then (x i)⁻¹ else 0, ?_, nofun⟩
      exact (lsum_one i fun j n => by simp only [n, if_false]; grind).trans (by simp only [if_true]; exact Field.mul_inv_cancel ne)
    · exact .inr (List.mem_singleton.2 (funext fun i => Classical.byContradiction fun n => h ⟨i, n⟩))
  | cons y l ih =>
    have up : ∀ (c : K) z, z ∈ span l → (∀ i, x i = z i + c * y i) → x ∈ span (y :: l) := fun c z m e =>
      List.mem_map.2 ⟨(c, z), mem_pairs.2 ⟨mem_univ _, m⟩, (funext e).symm⟩
    rcases ih y with ⟨w, w1, w0⟩ | hy
    · rcases ih (fun i => x i + -dot x w * y i) with ⟨u, u1, u0⟩ | hx
      · rw [dot_l (-dot x w) fun _ => rfl] at u1
        refine .inl ⟨fun i => u i + -dot y u * w i, by rw [dot_r x (-dot y u) fun _ => rfl]; grind, fun z m => ?_⟩
        rw [dot_r z (-dot y u) fun _ => rfl]
        rcases List.mem_cons.1 m with rfl | m
        · grind
        · rw [u0 z m, w0 z m]; grind
      · exact .inr (up (dot x w) _ hx fun i => by grind)
    · rcases ih x with ⟨u, u1, u0⟩ | hx
      · exact .inl ⟨u, u1, fun z m => (List.mem_cons.1 m).elim (fun e => e ▸ dot_span u0 hy) (u0 z)⟩
      · exact .inr (up 0 x hx fun i => by grind)
/-- A uniform vector lies in the span of s vectors with probability at most |K|^(s − v). -/
theorem not_apart (l : List (Fin v → K)) :
    (unifT (Fin v → K)).Pr (fun x => decide (¬ Apart l x)) ≤ (card K : Rat) ^ l.length / (card K : Rat) ^ v := by
  have := Pr_le_of_list (p := fun x => ¬ Apart l x) (span l) fun x n => (apart_or_span l x).resolve_left n
  rwa [length_span, card_fun, Rat.natCast_pow, Rat.natCast_pow] at this

/-- The matrix with the rows B j has full row rank. -/
def Onto {m : Nat} (B : Fin m → Fin v → K) : Prop := ∀ t : Fin m → K, ∃ y, ∀ j, dot (B j) y = t j
theorem onto_succ {m : Nat} {B : Fin m → Fin v → K} {a} (h : Onto B) (ha : Apart (List.ofFn B) a) :
    Onto (m := m + 1) (Fin.cases a B) := fun t => by
  obtain ⟨y, hy⟩ := h fun j => t j.succ
  obtain ⟨u, u1, u0⟩ := ha
  refine ⟨fun i => y i + (t 0 - dot a y) * u i, fun j => ?_⟩
  rw [dot_r _ (t 0 - dot a y) fun _ => rfl]
  cases j using Fin.cases with
  | zero => show dot a y + _ * dot a u = _; grind
  | succ j => show dot (B j) y + _ * dot (B j) u = _; rw [hy, u0 _ (List.mem_ofFn.2 ⟨j, rfl⟩)]; grind
theorem ind_or {p q r : Prop} (h : p → q ∨ r) : ind (decide p) ≤ ind (decide q) + ind (decide r) := by
  have := ind_nonneg (decide q); have := ind_nonneg (decide r)
  by_cases a : p
  · rcases h a with b | b <;> simp only [a, b, decide_true, ind_true] <;> grind
  · simp only [a, decide_false, ind_false]; grind
theorem ind_and {p q r : Prop} (h : p ↔ q ∧ r) : ind (decide p) = ind (decide q) * ind (decide r) := by
  by_cases a : q <;> by_cases b : r <;> simp [h, a, b]
/-- A uniform matrix with m rows and v columns lacks full row rank with probability at most |K|^(m − v) / (|K| − 1). -/
theorem not_onto (m : Nat) : (card K - 1 : Rat) * (unifT (Fin m → Fin v → K)).Pr (fun B => decide (¬ Onto B)) ≤
    (card K : Rat) ^ m / (card K : Rat) ^ v := by
  haveI : Nonempty (Fin v → K) := ⟨fun _ => 0⟩
  have q : (1 : Rat) ≤ card K := Rat.natCast_le_natCast.2 (List.length_pos_of_mem (mem_univ (0 : K)))
  induction m with
  | zero =>
    have : (unifT (Fin 0 → Fin v → K)).Pr (fun B => decide (¬ Onto B)) = 0 :=
      (E_congr _ fun B => congrArg ind (decide_eq_false fun n => n fun _ => ⟨fun _ => 0, fun j => j.elim0⟩)).trans (E_zero _)
    rw [this, Rat.mul_zero]; exact div_nonneg' (Rat.pow_nonneg Rat.natCast_nonneg) (Rat.pow_nonneg Rat.natCast_nonneg)
  | succ m ih =>
    have b : 0 ≤ (card K : Rat) ^ m / (card K : Rat) ^ v := div_nonneg' (Rat.pow_nonneg Rat.natCast_nonneg) (Rat.pow_nonneg Rat.natCast_nonneg)
    have : (unifT (Fin (m + 1) → Fin v → K)).Pr (fun B => decide (¬ Onto B)) ≤
        (unifT (Fin m → Fin v → K)).Pr (fun B => decide (¬ Onto B)) + (card K : Rat) ^ m / (card K : Rat) ^ v := by
      unfold Pr; rw [unif_succ]
      refine Rat.le_trans (E_mono _ (g := fun B => ind (decide (¬ Onto B)) + (card K : Rat) ^ m / (card K : Rat) ^ v) fun B => ?_) ?_
      · refine Rat.le_trans (E_mono _ fun a => ind_or (q := ¬ Onto B) (r := ¬ Apart (List.ofFn B) a) fun n =>
          Classical.byContradiction fun c => n (onto_succ (by grind) (by grind))) ?_
        have := not_apart (List.ofFn B)
        rw [List.length_ofFn] at this
        rw [E_add, E_const, unifT_mass, Rat.one_mul]; exact Rat.add_le_add_left.2 this
      · rw [E_add]; exact Rat.add_le_add_left.2 (E_le_const _ b fun _ _ => Rat.le_refl)
    have c := Rat.mul_le_mul_of_nonneg_left this (show (0 : Rat) ≤ card K - 1 by grind)
    rw [Rat.pow_succ, Rat.div_def] at *
    grind

variable {Sa : Type} [Mod K Sa] {o m : Nat} (gen : Dist (UKey K v o m)) (salt : Dist Sa)
/-- The matrix of the system for key and vinegar values. -/
def sysM (k : UKey K v o m) (x : Fin v → K) (j : Fin m) (a : Fin o) : K :=
  dot x fun i => (sum (Fin v) fun l => (k.2.1 j i l + k.2.1 j l i) * k.1 l a) + k.2.2 j i a
theorem full_iff (k x) : (uov gen salt).Full k ((uov gen salt).vin x) ↔ Onto (sysM k x) := by
  have e : ∀ y j, (uov gen salt).A k ((uov gen salt).vin x) y j = dot (sysM k x j) y := fun y j => by
    rw [uov_A]; unfold bil sum
    rw [lsum_swap]
    exact Arith.lsum_congr fun a _ => by
      show _ = Arith.lsum _ _ * y a
      rw [CommSemiring.mul_comm _ (y a), lsum_mul]; exact Arith.lsum_congr fun i _ => by unfold sum; grind
  exact forall_congr' fun t => exists_congr fun y => ⟨fun h j => (e y j).symm.trans (congrFun h j), fun h => funext fun j => (e y j).trans (h j)⟩
/-- Each vector of the list is apart from those after it. -/
def Indep : List (Fin v → K) → Prop | [] => True | x :: l => Apart l x ∧ Indep l
/-- Under a uniform key the systems of independent vinegar vectors are independent uniform matrices. -/
theorem indep_fail {l : List (Fin v → K)} (h : Indep l) :
    (unifT (UKey K v o m)).Pr (fun k => decide (∀ x ∈ l, ¬ Onto (sysM k x))) =
      (unifT (Fin m → Fin o → K)).Pr (fun B => decide (¬ Onto B)) ^ l.length := by
  haveI : Nonempty (UKey K v o m) := ⟨(fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0)⟩
  haveI : Nonempty (Fin m → Fin o → K) := ⟨fun _ _ => 0⟩
  induction l with
  | nil => exact (E_congr _ fun k => congrArg ind (_root_.decide_eq_true fun _ m => nomatch m)).trans ((unifT_mass _).trans (Rat.pow_zero _).symm)
  | cons x l ih =>
    obtain ⟨⟨u, u1, u0⟩, hl⟩ := h
    let sh (c : K) (B : Fin m → Fin o → K) (k : UKey K v o m) : UKey K v o m := (k.1, k.2.1, fun j i a => k.2.2 j i a + c * B j a * u i)
    have bk : ∀ c c' B k, c + c' = 0 → sh c' B (sh c B k) = k := fun c c' B k e =>
      Prod.ext rfl (Prod.ext rfl (funext fun j => funext fun i => funext fun a =>
        show k.2.2 j i a + c * B j a * u i + c' * B j a * u i = _ by grind))
    have s : ∀ B k y, sysM (sh 1 B k) y = fun j a => sysM k y j a + B j a * dot y u := fun B k y =>
      funext fun j => funext fun a => dot_r y (B j a) fun i => by simp only [sh]; grind
    let G (k : UKey K v o m) := ind (decide (∀ y ∈ x :: l, ¬ Onto (sysM k y)))
    have a : ∀ B, (unifT (UKey K v o m)).E (fun k => G (sh 1 B k)) = (unifT (UKey K v o m)).E G := fun B =>
      unifT_bij (sh 1 B) (sh (-1) B) (fun k => bk _ _ B k (by grind)) (fun k => bk _ _ B k (by grind)) G
    have b : ∀ k, (unifT (Fin m → Fin o → K)).E (fun B => G (sh 1 B k)) =
        ind (decide (∀ y ∈ l, ¬ Onto (sysM k y))) * (unifT (Fin m → Fin o → K)).Pr (fun B => decide (¬ Onto B)) := fun k => by
      unfold Pr
      rw [← unifT_bij (fun B j a => sysM k x j a + B j a) (fun B j a => B j a - sysM k x j a)
        (fun _ => funext fun _ => funext fun _ => by grind) (fun _ => funext fun _ => funext fun _ => by grind)
        fun B => ind (decide (¬ Onto B)), ← E_mul_left]
      refine E_congr _ fun B => ?_
      have e1 : sysM (sh 1 B k) x = fun j a => sysM k x j a + B j a := by simp only [s, u1, Semiring.mul_one]
      have e0 : ∀ y ∈ l, sysM (sh 1 B k) y = sysM k y := fun y hy => by simp only [s, u0 y hy, Semiring.mul_zero, Semiring.add_zero]
      have : (∀ y ∈ l, ¬ Onto (sysM (sh 1 B k) y)) ↔ ∀ y ∈ l, ¬ Onto (sysM k y) :=
        forall_congr' fun y => forall_congr' fun hy => by rw [e0 y hy]
      exact ind_and (by rw [List.forall_mem_cons, e1, this]; exact and_comm)
    have c := E_comm (unifT (Fin m → Fin o → K)) (unifT (UKey K v o m)) fun B k => G (sh 1 B k)
    simp only [a, b, E_const, unifT_mass, Rat.one_mul, E_mul_right] at c
    rw [List.length_cons, Rat.pow_succ, ← ih hl]; exact c
theorem draws_fail (r : Nat) : ∀ {l : List (Fin v → K)}, Indep l →
    (unifT (UKey K v o m)).E (fun k => ind (decide (∀ x ∈ l, ¬ Onto (sysM k x))) * (uov gen salt).fails k ^ r) ≤
      (unifT (Fin m → Fin o → K)).Pr (fun B => decide (¬ Onto B)) ^ (l.length + r) +
        ((card K : Rat) ^ (l.length + r) - (card K : Rat) ^ l.length) / (card K : Rat) ^ v := by
  have q : (2 : Rat) ≤ card K := Rat.natCast_le_natCast.2 (cnt_true (α := K) ▸ le_cnt_of_list (l := [0, 1])
    (by simp [Field.zero_ne_one]) fun _ _ => trivial)
  induction r with
  | zero => intro l h; simp only [Rat.pow_zero, Rat.mul_one, Nat.add_zero]; rw [← indep_fail h, Rat.div_def]; unfold Pr; grind
  | succ r ih =>
    intro l h
    have e : ∀ k, ind (decide (∀ x ∈ l, ¬ Onto (sysM k x))) * (uov gen salt).fails k ^ (r + 1) = (unifT (Fin v → K)).E fun x =>
        ind (decide (∀ y ∈ x :: l, ¬ Onto (sysM k y))) * (uov gen salt).fails k ^ r := fun k => by
      rw [Rat.pow_succ, ← Rat.mul_assoc]
      refine (E_mul_left (unifT (Fin v → K)) _ fun x => ind (decide (¬ (uov gen salt).Full k ((uov gen salt).vin x)))).symm.trans
        (E_congr _ fun x => ?_)
      rw [ind_and (p := ∀ y ∈ x :: l, ¬ Onto (sysM k y)) (q := ¬ (uov gen salt).Full k ((uov gen salt).vin x))
        (r := ∀ y ∈ l, ¬ Onto (sysM k y)) (by rw [List.forall_mem_cons, full_iff])]
      grind
    have p0 : 0 ≤ (card K : Rat) ^ l.length := Rat.pow_nonneg Rat.natCast_nonneg
    have up : (card K : Rat) ^ (l.length + 1) ≤ (card K : Rat) ^ (l.length + 1 + r) := by
      rw [← Rat.natCast_pow, ← Rat.natCast_pow]
      exact Rat.natCast_le_natCast.2 (Nat.pow_le_pow_right (List.length_pos_of_mem (mem_univ (0 : K))) (Nat.le_add_right _ _))
    have iv : 0 ≤ ((card K : Rat) ^ v)⁻¹ := inv_nonneg' (Rat.pow_nonneg Rat.natCast_nonneg)
    generalize hb : (unifT (Fin m → Fin o → K)).Pr (fun B => decide (¬ Onto B)) ^ (l.length + 1 + r) +
      ((card K : Rat) ^ (l.length + 1 + r) - (card K : Rat) ^ (l.length + 1)) / (card K : Rat) ^ v = b
    have b0 : 0 ≤ b := hb ▸ Rat.add_nonneg (Rat.pow_nonneg (E_nonneg _ fun _ => ind_nonneg _))
      (div_nonneg' (by grind) (Rat.pow_nonneg Rat.natCast_nonneg))
    simp only [e]; rw [E_comm]
    refine Rat.le_trans (E_mono _ (g := fun x => b + ind (decide (¬ Apart l x))) fun x => ?_) ?_
    · by_cases a : Apart l x
      · have := ih (l := x :: l) ⟨a, h⟩
        have := ind_nonneg (decide (¬ Apart l x))
        rw [List.length_cons, hb] at *; grind
      · have : (unifT (UKey K v o m)).E (fun k => ind (decide (∀ y ∈ x :: l, ¬ Onto (sysM k y))) * (uov gen salt).fails k ^ r) ≤ 1 :=
          E_le_const _ (by grind) fun k _ => by
            have := Rat.mul_le_mul_of_nonneg_right (ind_le_one (decide (∀ y ∈ x :: l, ¬ Onto (sysM k y))))
              (Rat.pow_nonneg (n := r) ((uov gen salt).fails_nn k))
            have := (uov gen salt).fails_pow k r
            grind
        rw [decide_eq_true a, ind_true]; grind
    · have a := not_apart l
      have c := E_le_const (unifT (Fin v → K)) (f := fun _ => b) b0 fun _ _ => Rat.le_refl
      have d := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left q p0) iv
      rw [E_add, show l.length + (r + 1) = l.length + 1 + r from (Nat.add_right_comm _ 1 r).symm]
      unfold Pr at a
      rw [Rat.div_def] at *; rw [Rat.pow_succ (n := l.length)] at hb
      grind
/-- **The term of capped_cma for uniform keys** of oil and vinegar over a field with q elements: for s ≤ r it is at most
(q^(m − o) / (q − 1))^s + q^(s − v). -/
theorem uov_uniform (salt : Dist Sa) {r s : Nat} (h : s ≤ r) : let S := uov (unifT (UKey K v o m)) salt; let q : Rat := card K
    S.gen.E (fun k => S.fails k ^ r) ≤ (q ^ m / q ^ o / (q - 1)) ^ s + q ^ s / q ^ v := by
  intro S q
  have q2 : (2 : Rat) ≤ q := Rat.natCast_le_natCast.2 (cnt_true (α := K) ▸ le_cnt_of_list (l := [0, 1])
    (by simp [Field.zero_ne_one]) fun _ _ => trivial)
  have a := draws_fail (unifT (UKey K v o m)) salt s (l := []) trivial
  have b := not_onto (K := K) (v := o) m
  have p0 : 0 ≤ (unifT (Fin m → Fin o → K)).Pr (fun B => decide (¬ Onto B)) := E_nonneg _ fun _ => ind_nonneg _
  generalize (unifT (Fin m → Fin o → K)).Pr (fun B => decide (¬ Onto B)) = p at *
  have c : p ≤ q ^ m / q ^ o / (q - 1) := by
    have := Rat.mul_le_mul_of_nonneg_right b (inv_nonneg' (show 0 ≤ q - 1 by grind))
    have := Rat.mul_inv_cancel (q - 1) (by grind)
    rw [Rat.div_def _ (q - 1)]
    exact Rat.le_trans (le_of_eq' (show p = (q - 1) * p * (q - 1)⁻¹ by grind)) ‹_›
  have d : ∀ i : Nat, p ^ i ≤ (q ^ m / q ^ o / (q - 1)) ^ i := fun i => by
    induction i with
    | zero => simp only [Rat.pow_zero]; exact Rat.le_refl
    | succ i ih =>
      rw [Rat.pow_succ, Rat.pow_succ]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih p0)
        (Rat.mul_le_mul_of_nonneg_left c (Rat.pow_nonneg (Rat.le_trans p0 c)))
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  refine Rat.le_trans (E_mono _ (g := fun k => ind (decide (∀ x ∈ [], ¬ Onto (sysM k x))) * S.fails k ^ s) fun k => ?_)
    (Rat.le_trans a ?_)
  · have := Rat.mul_le_mul_of_nonneg_left (S.fails_pow k t) (Rat.pow_nonneg (n := s) (S.fails_nn k))
    rw [Semiring.pow_add (S.fails k)]
    simp only [List.not_mem_nil, false_imp_iff, implies_true, decide_true, ind_true]; grind
  · have := d s
    have iv : 0 ≤ (q ^ v)⁻¹ := inv_nonneg' (Rat.pow_nonneg Rat.natCast_nonneg)
    simp only [List.length_nil, Nat.zero_add, Rat.pow_zero, Rat.div_def] at *
    grind
attribute [-instance] Classical.propDecidable in
/-- **Numbers.** With uniform keys, 2^64 slots add at most 2^(−206) for |K| = 256, 68 vinegar variables, 44 equations and 34 draws
or more, and at most 2^(−123) for |K| = 16, 96 vinegar variables, 64 equations and 48 draws or more. -/
theorem uov_numbers (salt : Dist Sa) (r : Nat) :
    (card K = 256 → 34 ≤ r → let S := uov (unifT (UKey K 68 44 44)) salt
      (2 ^ 64 : Nat) * S.gen.E (fun k => S.fails k ^ r) ≤ 1 / 2 ^ 206) ∧
    (card K = 16 → 48 ≤ r → let S := uov (unifT (UKey K 96 64 64)) salt
      (2 ^ 64 : Nat) * S.gen.E (fun k => S.fails k ^ r) ≤ 1 / 2 ^ 123) := by
  refine ⟨fun c h => ?_, fun c h => ?_⟩ <;>
  · refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (uov_uniform salt h) Rat.natCast_nonneg) ?_
    rw [c]; decide +kernel
end Frm.Oil
