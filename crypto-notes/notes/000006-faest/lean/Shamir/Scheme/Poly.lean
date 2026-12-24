import Shamir.Scheme.Field
/-! Sums, polynomial functions and interpolation over a small field. -/
namespace Faest.Shamir.Small
open List (range finRange)
variable {ν : Nat} {ι κ : Type}

@[simp] theorem sumOf_nil (f : ι → Small ν) : sumOf [] f = 0 := rfl
@[simp] theorem sumOf_cons (a l) (f : ι → Small ν) : sumOf (a :: l) f = f a + sumOf l f := rfl
@[simp] theorem productOf_nil (f : ι → Small ν) : productOf [] f = 1 := rfl
@[simp] theorem productOf_cons (a l) (f : ι → Small ν) : productOf (a :: l) f = f a * productOf l f := rfl
theorem sumOf_congr {l : List ι} {f g : ι → Small ν} (h : ∀ i ∈ l, f i = g i) : sumOf l f = sumOf l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumOf_cons, h a (by simp), ih fun i m => h i (by simp [m])]
theorem sumOf_map (l : List κ) (g : κ → ι) (f : ι → Small ν) : sumOf (l.map g) f = sumOf l fun i => f (g i) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

variable [Ok ν]

theorem sumOf_zero {l : List ι} {f : ι → Small ν} (h : ∀ i ∈ l, f i = 0) : sumOf l f = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumOf_cons, h a (by simp), ih fun i m => h i (by simp [m])]; grind
theorem sumOf_add (l : List ι) (f g : ι → Small ν) : sumOf l (fun i => f i + g i) = sumOf l f + sumOf l g := by
  induction l with
  | nil => simp; grind
  | cons a l ih => simp only [sumOf_cons, ih]; grind
theorem mul_sumOf (c : Small ν) (l : List ι) (f : ι → Small ν) : c * sumOf l f = sumOf l fun i => c * f i := by
  induction l with
  | nil => simp; grind
  | cons a l ih => simp only [sumOf_cons, ← ih]; grind
theorem sumOf_filter (l : List ι) (Q : ι → Bool) (f : ι → Small ν) :
    sumOf (l.filter Q) f = sumOf l fun i => if Q i then f i else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases q : Q a <;> simp [q, ih]; grind
theorem sumOf_single {l : List ι} (nd : l.Nodup) {a} (m : a ∈ l) {f : ι → Small ν} (h : ∀ i ∈ l, i ≠ a → f i = 0) :
    sumOf l f = f a := by
  induction l with
  | nil => cases m
  | cons b l ih =>
    rw [List.nodup_cons] at nd
    rcases List.mem_cons.1 m with rfl | m
    · rw [sumOf_cons, sumOf_zero fun i mi => h i (by simp [mi]) fun e => nd.1 (e ▸ mi)]; grind
    · rw [sumOf_cons, ih nd.2 m fun i mi => h i (by simp [mi]), h b (by simp) fun e => nd.1 (e ▸ m)]; grind

/-- f is a polynomial of degree less than n. -/
def Deg : Nat → (Small ν → Small ν) → Prop
  | 0, f => ∀ x, f x = 0
  | n + 1, f => ∃ c g, Deg n g ∧ ∀ x, f x = c + x * g x

variable {n m : Nat} {f g : Small ν → Small ν}

omit [Ok ν] in
theorem Deg.congr (h : Deg n f) (e : ∀ x, f x = g x) : Deg n g := funext e ▸ h
theorem Deg.zero : ∀ {n}, Deg (ν := ν) n fun _ => 0
  | 0 => fun _ => rfl
  | _ + 1 => ⟨0, _, Deg.zero, fun _ => by grind⟩
theorem Deg.add (h : Deg n f) (h' : Deg n g) : Deg n fun x => f x + g x := by
  induction n generalizing f g with
  | zero => intro x; show f x + g x = 0; rw [h x, h' x]; grind
  | succ n ih =>
    obtain ⟨c, a, ha, e⟩ := h
    obtain ⟨c', b, hb, e'⟩ := h'
    exact ⟨c + c', _, ih ha hb, fun x => by simp only [e, e']; grind⟩
theorem Deg.smul (h : Deg n f) (c : Small ν) : Deg n fun x => c * f x := by
  induction n generalizing f with
  | zero => intro x; show c * f x = 0; rw [h x]; grind
  | succ n ih =>
    obtain ⟨c', a, ha, e⟩ := h
    exact ⟨c * c', _, ih ha, fun x => by simp only [e]; grind⟩
theorem Deg.succ (h : Deg n f) : Deg (n + 1) f := by
  induction n generalizing f with
  | zero => exact Deg.zero.congr fun x => (h x).symm
  | succ n ih =>
    obtain ⟨c, a, ha, e⟩ := h
    exact ⟨c, a, ih ha, e⟩
theorem Deg.mono (h : Deg n f) (l : n ≤ m) : Deg m f := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih.succ
theorem Deg.const (c : Small ν) : Deg 1 fun _ => c := ⟨c, _, Deg.zero, fun _ => by grind⟩
theorem Deg.mul (h : Deg n f) (h' : Deg (m + 1) g) : Deg (n + m) fun x => f x * g x := by
  induction n generalizing f with
  | zero => exact Deg.zero.congr fun x => by rw [h x]; grind
  | succ n ih =>
    obtain ⟨c, a, ha, e⟩ := h
    have one : Deg (n + m + 1) fun x => x * (a x * g x) := ⟨0, _, ih ha, fun x => by grind⟩
    rw [Nat.add_right_comm]
    exact (((h'.smul c).mono (by omega)).add one).congr fun x => by rw [e]; grind
theorem Deg.sum (l : List ι) {f : ι → Small ν → Small ν} (h : ∀ i ∈ l, Deg n (f i)) : Deg n fun x => sumOf l (f · x) := by
  induction l with
  | nil => exact Deg.zero
  | cons a l ih => exact (h a (by simp)).add (ih fun i m => h i (by simp [m]))
theorem Deg.quo (h : Deg (n + 1) f) (r) : ∃ g, Deg n g ∧ ∀ x, f x = f r + (x + r) * g x := by
  induction n generalizing f with
  | zero =>
    obtain ⟨c, a, ha, e⟩ := h
    exact ⟨_, Deg.zero, fun x => by rw [e, e, ha x, ha r]; grind⟩
  | succ n ih =>
    obtain ⟨c, a, ha, e⟩ := h
    obtain ⟨b, hb, e'⟩ := ih ha
    exact ⟨fun x => a r + x * b x, ⟨_, _, hb, fun _ => rfl⟩, fun x => by rw [e, e, e' x]; grind⟩
theorem Deg.vanish (h : Deg n f) {l : List (Small ν)} (nd : l.Nodup) (len : n ≤ l.length) (z : ∀ a ∈ l, f a = 0) (x) : f x = 0 := by
  induction n generalizing f l with
  | zero => exact h x
  | succ n ih =>
    cases l with
    | nil => simp at len
    | cons r l =>
      obtain ⟨g, hg, e⟩ := h.quo r
      rw [List.nodup_cons] at nd
      have zr := z r (by simp)
      have := ih hg nd.2 (by simpa using len) fun a m => by
        have := e a
        rw [z a (by simp [m]), zr] at this
        exact eq_zero_of_mul (a := a + r) (by grind) (add_ne fun e => nd.1 (e ▸ m))
      rw [e, zr, this]; grind

variable {nodes : List (Small ν)} {node x : Small ν}

omit [Ok ν] in
theorem lagrange_cons (o) : lagrange (o :: nodes) node x =
    (if o = node then 1 else (x + o) * inverse (node + o)) * lagrange nodes node x := rfl

theorem lagrange_deg' : Deg (nodes.length + 1) (lagrange nodes node) := by
  induction nodes with
  | nil => exact Deg.const 1
  | cons o l ih =>
    by_cases e : o = node
    · exact ((ih.smul 1).succ).congr fun x => by rw [lagrange_cons, ite_eq_left e]
    · have lin : Deg 2 fun x => (x + o) * inverse (node + o) := ⟨o * inverse (node + o), _, Deg.const (inverse (node + o)), fun x => by grind⟩
      exact ((lin.mul ih).mono (by simp; omega)).congr fun x => by rw [lagrange_cons, ite_eq_right e]
theorem lagrange_deg (m : node ∈ nodes) : Deg nodes.length (lagrange nodes node) := by
  induction nodes with
  | nil => cases m
  | cons o l ih =>
    by_cases e : o = node
    · exact (lagrange_deg'.smul 1).congr fun x => by rw [lagrange_cons, ite_eq_left e]
    · have m' : node ∈ l := (List.mem_cons.1 m).resolve_left (Ne.symm e)
      have lin : Deg 2 fun x => (x + o) * inverse (node + o) := ⟨o * inverse (node + o), _, Deg.const (inverse (node + o)), fun x => by grind⟩
      have pos := List.length_pos_of_mem m'
      have := ih m'
      obtain ⟨k, hk⟩ : ∃ k, l.length = k + 1 := ⟨l.length - 1, by omega⟩
      rw [hk] at this
      exact ((lin.mul this).mono (by simp; omega)).congr fun x => by rw [lagrange_cons, ite_eq_right e]
theorem lagrange_self : lagrange nodes node node = 1 := by
  induction nodes with
  | nil => rfl
  | cons o l ih =>
    rw [lagrange_cons, ih]
    split
    · grind
    · next e => rw [mul_inverse (add_ne (Ne.symm e))]; grind
theorem lagrange_other (m : x ∈ nodes) (e : x ≠ node) : lagrange nodes node x = 0 := by
  induction nodes with
  | nil => cases m
  | cons o l ih =>
    rw [lagrange_cons]
    rcases List.mem_cons.1 m with rfl | m
    · rw [ite_eq_right e]; grind
    · rw [ih m]; grind
theorem lagrange_ne (m : x ∉ nodes) : lagrange nodes node x ≠ 0 := by
  induction nodes with
  | nil => exact zero_ne_one.symm
  | cons o l ih =>
    rw [lagrange_cons]
    refine mul_ne_zero ?_ (ih fun h => m (by simp [h]))
    split
    · exact zero_ne_one.symm
    · next e => exact mul_ne_zero (add_ne fun e => m (by simp [e])) (inverse_ne (add_ne (Ne.symm e)))

theorem sum_at_node (nd : nodes.Nodup) (m : x ∈ nodes) (f : Small ν → Small ν) :
    sumOf nodes (fun s => lagrange nodes s x * f s) = f x := by
  rw [sumOf_single nd m fun s _ e => by rw [lagrange_other m (Ne.symm e)]; grind, lagrange_self]; grind
theorem interpolant_deg (f : Small ν → Small ν) : Deg nodes.length fun x => sumOf nodes fun s => lagrange nodes s x * f s :=
  Deg.sum _ fun s m => ((lagrange_deg m).smul (f s)).congr fun _ => by grind
theorem Deg.interpolate (h : Deg nodes.length f) (nd : nodes.Nodup) (x) : sumOf nodes (fun s => lagrange nodes s x * f s) = f x := by
  have := ((interpolant_deg f).add h).vanish nd (Nat.le_refl _) (fun a m => by rw [sum_at_node nd m]; grind) x
  grind

end Faest.Shamir.Small
