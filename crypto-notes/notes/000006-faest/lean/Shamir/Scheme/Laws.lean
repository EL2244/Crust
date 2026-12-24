import Shamir.Scheme.Planes
/-! Shamir's scheme has the laws. -/
namespace Faest.Shamir.Small
open Rep3
open List (range finRange)
variable {ν n d : Nat} [Ok ν]

abbrev first (n d : Nat) : Members n := fun j => j.val ≤ d
abbrev outside (Q : Members n) : Members n := fun j => !Q j

theorem size_first' (n d) : (first n d).size = min n (d + 1) := by
  unfold Members.size
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last, List.countP_append, List.countP_map]
    have : List.countP (first (n + 1) d ∘ Fin.castSucc) (finRange n) = min n (d + 1) := ih
    rw [this]
    by_cases h : n ≤ d <;> simp [first, h] <;> omega
theorem size_outside (Q : Members n) : (outside Q).size + Q.size = n := by
  have := List.length_eq_countP_add_countP Q (l := finRange n)
  simp only [List.length_finRange] at this
  unfold Members.size
  refine (Nat.add_comm ..).trans (Eq.trans ?_ this.symm)
  congr 2; funext a; simp

def On (d b : Nat) (x : Sharing n ν) (f : Small ν → Small ν) : Prop := Deg (d + 1) f ∧ ∀ i, elem b x i = f (point i)
def IsBit (a : Small ν) : Prop := a = 0 ∨ a = 1
def interp (n d : Nat) (f : Small ν → Small ν) (z : Small ν) : Small ν :=
  sumOf (points (first n d)) fun s => lagrange (points (first n d)) s z * f s

omit [Ok ν] in
theorem isBit_ofB (t) : IsBit (ofB t : Small ν) := by cases t <;> simp [IsBit, ofB]

variable (hn : n < 2 ^ ν) (hd : 2 * d < n)
include hn hd

omit [Ok ν] hn in
theorem length_first : (points (first n d) : List (Small ν)).length = d + 1 := by rw [length_points, size_first']; omega
omit hn in
theorem interp_deg (f : Small ν → Small ν) : Deg (d + 1) (interp n d f) := length_first (ν := ν) hd ▸ interpolant_deg f
theorem interp_eq {f : Small ν → Small ν} (h : Deg (d + 1) f) (z) : interp n d f z = f z :=
  Deg.interpolate (length_first (ν := ν) hd ▸ h) (nodup_points hn _) z

omit hn hd in
theorem bit_first {b} {x : Sharing n ν} {f} (h : ∀ j, f (point j) = elem b x j) (w z) :
    bit b ((form (through (points (first n d)) (first n d) w z)).eval x) = T (w * interp n d f z) := by
  rw [bit_form, sum_through _ _ _ _ fun j _ => h j]; rfl
omit hn hd in
theorem bit_check {b} {x : Sharing n ν} {f} (h : ∀ j, f (point j) = elem b x j) (i w) :
    bit b ((form fun j => add (if j = i then w else ofNat 0) (through (points (first n d)) (first n d) w (point i) j)).eval x) =
      T (w * elem b x i) + T (w * interp n d f (point i)) := by
  rw [bit_form, ← T_add, sumOf_congr (g := fun j => (if j = i then w else 0) * elem b x j +
    through (points (first n d)) (first n d) w (point i) j * elem b x j) fun j _ => by simp only [add_eq, zero_eq]; grind,
    sumOf_add, sum_through _ _ _ _ fun j _ => h j,
    sumOf_single (List.nodup_finRange n) (List.mem_finRange i) fun j _ e => by rw [ite_eq_right e]; grind, ite_eq_left rfl]; rfl

def Low (d : Nat) (x : Sharing n ν) : Prop := ∀ i p, p < ν → (form fun j =>
    add (if j = i then basis ν p else ofNat 0) (through (points (first n d)) (first n d) (basis ν p) (point i) j)).eval x = 0
omit [Ok ν] hn hd in
theorem valid_unfold (x : Sharing n ν) : (polynomials ν d n).valid x = true ↔ Low d x ∧ ∀ p, p < ν →
    (form (through (points (first n d)) (first n d) (add (basis ν p) (basis ν 0)) (ofNat 0))).eval x = 0 := by
  simp only [Scheme.valid, polynomials, List.all_append, Bool.and_eq_true, List.all_eq_true, List.mem_flatMap, List.mem_map,
    List.mem_range, List.mem_finRange, true_and]
  exact and_congr ⟨fun h i p l => of_decide_eq_true (h _ ⟨i, p, l, rfl⟩), fun h _ ⟨i, p, l, e⟩ => decide_eq_true (e ▸ h i p l)⟩
    ⟨fun h p l => of_decide_eq_true (h _ ⟨p, l, rfl⟩), fun h _ ⟨p, l, e⟩ => decide_eq_true (e ▸ h p l)⟩

theorem low_on {x : Sharing n ν} (h : Low d x) (b) : ∃ f, On d b x f ∧ interp n d f = f := by
  obtain ⟨f, hf, -⟩ := exists_fun hn (elem b x)
  refine ⟨interp n d f, ⟨interp_deg hd f, fun i => T_inj fun p l => ?_⟩, funext (interp_eq hn hd (interp_deg hd f))⟩
  have := bit_check (d := d) hf i (basis ν p)
  rw [h i p l, bit_zero] at this
  grind
theorem low_of {x : Sharing n ν} (h : ∀ b, ∃ f, On d b x f) : Low d x :=
  fun i p _ => bit_ext (ν := ν) fun b _ => by
    obtain ⟨f, hf, e⟩ := h b
    rw [bit_check fun j => (e j).symm, interp_eq hn hd hf, e, bit_zero]; grind
theorem valid_on {x : Sharing n ν} (h : (polynomials ν d n).valid x = true) (b) : ∃ f, On d b x f ∧ IsBit (f 0) := by
  obtain ⟨l, c⟩ := (valid_unfold x).1 h
  obtain ⟨f, hf, e⟩ := low_on hn hd l b
  refine ⟨f, hf, ?_⟩
  have same (p) (l : p < ν) : T (basis ν p * f 0) = T (basis ν 0 * f 0) := by
    have := bit_first (d := d) (fun j => (hf.2 j).symm) (add (basis ν p) (basis ν 0)) (ofNat 0)
    rw [c p l, bit_zero, e, add_eq, zero_eq, Small.add_mul, T_add] at this
    grind
  rcases isBit_ofB (ν := ν) (trace (basis ν 0 * f 0)) with z | z
  · exact .inl (T_inj fun p l => by rw [same p l, Small.mul_zero, T_zero]; exact z)
  · exact .inr (T_inj fun p l => by rw [same p l, Small.mul_one, T_basis l]; exact z)
theorem valid_of {x : Sharing n ν} (h : ∀ b, ∃ f, On d b x f ∧ IsBit (f 0)) : (polynomials ν d n).valid x = true :=
  (valid_unfold x).2 ⟨low_of hn hd fun b => (h b).imp fun _ h => h.1, fun p l => bit_ext (ν := ν) fun b _ => by
    obtain ⟨f, ⟨hf, e⟩, z⟩ := h b
    rw [bit_first fun j => (e j).symm, interp_eq hn hd hf, bit_zero, add_eq, zero_eq]
    rcases z with z | z
    · rw [z, Small.mul_zero, T_zero]
    · rw [z, Small.mul_one, T_add, T_basis l, T_basis pos]; grind⟩

theorem prod_bits {b c} {x y : Sharing n ν} {f g} (hf : On d b x f) (zf : IsBit (f 0)) (hg : On d c y g) (zg : IsBit (g 0)) :
    (sumOf (finRange n) fun i => sumOf (finRange ν) fun p => bit b (x i p) * bit c (y i p)) = f 0 * g 0 := by
  have len : (points (fun _ : Fin n => true) : List (Small ν)).length = n := by rw [length_points]; simp [Members.size]
  have deg : Deg (points (fun _ : Fin n => true) : List (Small ν)).length fun z => f z * g z := (hf.1.mul hg.1).mono (by omega)
  have := deg.interpolate (nodup_points hn _) 0
  rw [sum_points] at this
  rw [sumOf_congr (g := fun i => T (basis ν 0 * (lagrange (points fun _ : Fin n => true) (point i) 0 * (f (point i) * g (point i)))))
    fun i _ => by
      rw [dot_raw, raw_elem hn, raw_elem hn, hf.2, hg.2, ← Small.mul_assoc (basis ν 0), ← scale_sq]; congr 1; grind,
    ← T_sumOf, ← mul_sumOf]
  simp only [ite_true] at this
  rw [this]
  have one := T_basis (pos (ν := ν))
  have zero := T_zero (ν := ν)
  rcases zf with zf | zf <;> rcases zg with zg | zg <;>
    simp only [zf, zg, Small.mul_zero, Small.mul_one, one, zero]

theorem bit_value {b} {x : Sharing n ν} {f} (hf : On d b x f) (zf : IsBit (f 0)) : bit b (value x) = f 0 := by
  have := prod_bits hn hd hf zf hf zf
  simp only [bit, ofB_sq] at this
  rw [value, bit_sum, sumOf_congr fun i _ => bit_sum b (x i)]
  refine this.trans ?_
  rcases zf with z | z <;> rw [z] <;> grind

theorem scaled {a : Small ν → Small ν} (h : Deg (d + 1) a) (z : a 0 = 1) (v) :
    (polynomials ν d n).valid (Table.scale (fun i => planes i (a (point i))) v) = true ∧
      value (Table.scale (fun i : Fin n => planes i (a (point i))) v) = v := by
  have on (b) : On d b (Table.scale (fun i : Fin n => planes i (a (point i))) v) fun x => bit b v * a x :=
    ⟨h.smul _, fun i => elem_planes hn ..⟩
  have e (b) : bit b v * a 0 = bit b v := by rw [z, Small.mul_one]
  have bt (b) : IsBit (bit b v * a 0) := by rw [e]; exact isBit_ofB _
  exact ⟨valid_of hn hd fun b => ⟨_, on b, bt b⟩, bit_ext (ν := ν) fun b _ => (bit_value hn hd (on b) (bt b)).trans (e b)⟩

omit hn hd in
theorem form_outside (nodes) {Q : Members n} {j} (h : Q j = false) (w x : Small ν) (q) : form (through nodes Q w x) j q = false := by
  simp only [form, through, h, Bool.false_eq_true, ite_false, mul_eq, zero_eq, Small.zero_mul, trace_zero]

def fill (Q : Members n) (s : Sharing n ν) : Sharing n ν := fun i p =>
  (form (through (0 :: points (outside Q)) (outside Q) (basis ν p * scale i) (point i))).eval s
def gen (n d m : Nat) (j : Fin n) : Small ν := lagrange (points (first n d)) (ofNat (m + 1)) (point j)

omit hn hd in
theorem vanish {b} {x : Sharing n ν} {f} (h : On d b x f) {l : List (Small ν)} (nd : l.Nodup) (len : d + 1 ≤ l.length)
    (z : ∀ a ∈ l, f a = 0) (i) : elem b x i = elem b (fun _ _ => 0) i := by
  rw [h.2, h.1.vanish nd len z, elem_zero rfl]

def OnP (d b : Nat) (x : Sharing n ν) (f : Small ν → Small ν) : Prop := Deg (d + 1) f ∧ ∀ i, pol b (x i) = f (point i)

omit hn hd in
theorem bitP_first {b} {x : Sharing n ν} {f} (h : ∀ j, f (point j) = pol b (x j)) (p z) :
    bit b ((bitForm p (through (points (first n d)) (first n d) (ofNat 1) z)).eval x) = C p (interp n d f z) := by
  rw [bit_bitForm, sum_through _ _ _ _ fun j _ => h j, one_eq, Small.one_mul]; rfl
omit hn hd in
theorem bitP_check {b} {x : Sharing n ν} {f} (h : ∀ j, f (point j) = pol b (x j)) (i p) :
    bit b ((bitForm p fun j => add (if j = i then ofNat 1 else ofNat 0) (through (points (first n d)) (first n d) (ofNat 1) (point i) j)).eval x) =
      C p (pol b (x i)) + C p (interp n d f (point i)) := by
  rw [bit_bitForm, ← C_add, sumOf_congr (g := fun j => (if j = i then 1 else 0) * pol b (x j) +
    through (points (first n d)) (first n d) (ofNat 1) (point i) j * pol b (x j)) fun j _ => by simp only [add_eq, zero_eq, one_eq]; grind,
    sumOf_add, sum_through _ _ _ _ fun j _ => h j,
    sumOf_single (List.nodup_finRange n) (List.mem_finRange i) fun j _ e => by rw [ite_eq_right e]; grind, ite_eq_left rfl, one_eq,
    Small.one_mul, Small.one_mul]; rfl
omit [Ok ν] hn hd in
theorem lowP_unfold (x : Sharing n ν) : (polynomials ν d n).lowDegree x = true ↔ ∀ i p, p < ν → (bitForm p fun j =>
    add (if j = i then ofNat 1 else ofNat 0) (through (points (first n d)) (first n d) (ofNat 1) (point i) j)).eval x = 0 := by
  simp only [Scheme.lowDegree, polynomials, List.all_eq_true, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_finRange, true_and]
  exact ⟨fun h i p l => of_decide_eq_true (h _ ⟨i, p, l, rfl⟩), fun h _ ⟨i, p, l, e⟩ => decide_eq_true (e ▸ h i p l)⟩
theorem lowP_on {x : Sharing n ν} (h : (polynomials ν d n).lowDegree x = true) (b) : ∃ f, OnP d b x f := by
  obtain ⟨f, hf, -⟩ := exists_fun hn fun j => pol b (x j)
  refine ⟨interp n d f, interp_deg hd f, fun i => C_inj fun p l => ?_⟩
  have := bitP_check (d := d) hf i p
  rw [(lowP_unfold x).1 h i p l, bit_zero] at this
  grind
theorem lowP_of {x : Sharing n ν} (h : ∀ b, ∃ f, OnP d b x f) : (polynomials ν d n).lowDegree x = true :=
  (lowP_unfold x).2 fun i p _ => bit_ext (ν := ν) fun b _ => by
    obtain ⟨f, hf, e⟩ := h b
    rw [bitP_check fun j => (e j).symm, interp_eq hn hd hf, e, bit_zero]; grind

section
variable (Q : Members n) (hQ : Q.size = n - d)
include hQ

theorem one_law (v : K) : (polynomials ν d n).valid (Table.scale (fun i => planes i (lagrange (points (outside Q)) (0 : Small ν) (point i))) v) = true ∧
    value (Table.scale (fun i : Fin n => planes i (lagrange (points (outside Q)) (0 : Small ν) (point i))) v) = v := by
  have so := size_outside Q
  have lo : (points (outside Q) : List (Small ν)).length = d := by rw [length_points]; omega
  have lq : (points Q : List (Small ν)).length = n - d := by rw [length_points]; omega
  exact scaled hn hd (a := lagrange (points (outside Q)) 0) (lo ▸ lagrange_deg') lagrange_self v

theorem one_outside (i : Fin n) (p : Fin ν) (h : Q i = false) : planes i (lagrange (points (outside Q)) (0 : Small ν) (point i)) p = false := by
  have so := size_outside Q
  have lo : (points (outside Q) : List (Small ν)).length = d := by rw [length_points]; omega
  have lq : (points Q : List (Small ν)).length = n - d := by rw [length_points]; omega
  have mo {i} (h : Q i = false) : (point i : Small ν) ∈ points (outside Q) := (mem_points hn).2 (by simp [h])
  rw [lagrange_other (mo h) (point_ne hn i)]
  simp only [planes, mul_eq, Small.mul_zero, trace_zero]

theorem fill_law (s : Sharing n ν) : (polynomials ν d n).valid (fill Q s) = true ∧ value (fill Q s) = 0 ∧ ∀ i, Q i = false → fill Q s i = s i := by
  have so := size_outside Q
  have lo : (points (outside Q) : List (Small ν)).length = d := by rw [length_points]; omega
  have lq : (points Q : List (Small ν)).length = n - d := by rw [length_points]; omega
  have nd : ((0 : Small ν) :: points (outside Q)).Nodup := List.nodup_cons.2 ⟨zero_not_mem hn _, nodup_points hn _⟩
  have mo {i} (h : Q i = false) : (point i : Small ν) ∈ points (outside Q) := (mem_points hn).2 (by simp [h])
  have on (b) : ∃ g, On d b (fill Q s) g ∧ g 0 = 0 ∧ ∀ i, Q i = false → g (point i) = elem b s i := by
    obtain ⟨f, hf, f0⟩ := exists_fun hn (elem b s)
    refine ⟨fun z => sumOf (0 :: points (outside Q)) fun t => lagrange (0 :: points (outside Q)) t z * f t,
      ⟨by have := interpolant_deg (nodes := 0 :: points (outside Q)) f; rwa [List.length_cons, lo] at this,
        fun i => elem_eq hn fun p => ?_⟩, (sum_at_node nd (by simp) f).trans f0,
      fun i h => (sum_at_node nd (List.mem_cons_of_mem _ (mo h)) f).trans (hf i)⟩
    show bit b ((form (through (0 :: points (outside Q)) (outside Q) (basis ν p * scale i) (point i))).eval s) = _
    rw [bit_form, sum_through _ _ _ _ fun j _ => hf j]
    simp only [sumOf_cons, f0, Small.mul_zero, Small.zero_add]
  refine ⟨valid_of hn hd fun b => (on b).imp fun g h => ⟨h.1, .inl h.2.1⟩, bit_ext (ν := ν) fun b _ => ?_,
    fun i h => share_ext hn fun b => ?_⟩
  · obtain ⟨g, o, z, -⟩ := on b
    rw [bit_value hn hd o (.inl z), z, bit_zero]
  · obtain ⟨g, o, -, e⟩ := on b
    rw [o.2, e i h]

theorem unique_law (x : Sharing n ν) (v : (polynomials ν d n).valid x = true) (z : value x = 0) (o : ∀ i, Q i = false → x i = fun _ => 0) :
    x = fun _ _ => 0 := by
  have so := size_outside Q
  have lo : (points (outside Q) : List (Small ν)).length = d := by rw [length_points]; omega
  have lq : (points Q : List (Small ν)).length = n - d := by rw [length_points]; omega
  have nd : ((0 : Small ν) :: points (outside Q)).Nodup := List.nodup_cons.2 ⟨zero_not_mem hn _, nodup_points hn _⟩
  refine funext fun i => share_ext (y := fun _ _ => 0) hn fun b => ?_
  obtain ⟨f, on, bt⟩ := valid_on hn hd v b
  refine vanish on nd (by simp [lo]) (fun a m => ?_) i
  rcases List.mem_cons.1 m with rfl | m
  · rw [← bit_value hn hd on bt, z, bit_zero]
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m
    rw [← on.2, elem_zero (o j (by simpa using hj))]

theorem recover_law (x : Sharing n ν) (v : (polynomials ν d n).valid x = true) :
    (fun i (p : Fin ν) => (form (through (points Q) Q (basis ν p * scale i) (point i))).eval x) = x := by
  have so := size_outside Q
  have lo : (points (outside Q) : List (Small ν)).length = d := by rw [length_points]; omega
  have lq : (points Q : List (Small ν)).length = n - d := by rw [length_points]; omega
  refine funext fun i => funext fun p => bit_ext (ν := ν) fun b _ => ?_
  obtain ⟨f, on, -⟩ := valid_on hn hd v b
  show bit b ((form (through (points Q) Q (basis ν p * scale i) (point i))).eval x) = _
  rw [bit_form, sum_through _ _ _ _ fun j _ => (on.2 j).symm, (on.1.mono (by omega)).interpolate (nodup_points hn Q), coord hn, on.2]

theorem degree_law (y : Sharing n ν) (v : (polynomials ν d n).lowDegree y = true) (z : ∀ i, Q i → y i = fun _ => 0) : y = fun _ _ => 0 := by
  have lq : (points Q : List (Small ν)).length = n - d := by rw [length_points]; omega
  refine funext fun i => funext fun p => bit_ext (ν := ν) fun b _ => ?_
  obtain ⟨f, on⟩ := lowP_on hn hd v b
  rw [← coord_pol, on.2, on.1.vanish (nodup_points hn Q) (by omega) fun a m => ?_, C_zero, bit_zero]
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m
  rw [← on.2, z j (by simpa using hj), pol_zero]

theorem onto_law (a) (ha : a < ν * (d + 1)) : ∃ b : Table n ν, (∀ j k, Q j = false → b j k = false) ∧
    ∀ a', a' < ν * (d + 1) → ∀ v, (bitForm (a' % ν) (gen n d (a' / ν))).eval (b.scale v) = if a' = a then v else 0 := by
  have lq : (points Q : List (Small ν)).length = n - d := by rw [length_points]; omega
  have ν0 := pos (ν := ν)
  have row {a} (ha : a < ν * (d + 1)) : a / ν < d + 1 := Nat.div_lt_of_lt_mul ha
  let pt (a) (ha : a < ν * (d + 1)) : Fin n := ⟨a / ν, by have := row ha; omega⟩
  have mem (a ha) : (point (pt a ha) : Small ν) ∈ points (first n d) :=
    (mem_points hn).2 (by have := row ha; simp [pt]; omega)
  let E : Fin n → Small ν := through (points Q) Q (power (a % ν)) (point (pt a ha))
  refine ⟨fun j k => (E j).val.getLsbD k, fun j k h => ?_, fun a' ha' v => bit_ext (ν := ν) fun b _ => ?_⟩
  · simp [E, through, h, ofNat]
  · let g := lagrange (points (first n d)) (point (pt a' ha') : Small ν)
    have dg : Deg (d + 1) g := length_first (ν := ν) hd ▸ lagrange_deg (mem a' ha')
    have : bit b ((bitForm (a' % ν) (gen n d (a' / ν))).eval (Table.scale (fun j (k : Fin ν) => (E j).val.getLsbD k) v)) =
        C (a' % ν) (bit b v * sumOf (finRange n) fun j => E j * g (point j)) := by
      rw [bit_bitForm, mul_sumOf]
      refine congrArg _ (sumOf_congr fun j _ => ?_)
      rw [pol_eq (a := bit b v * E j) fun p => by rw [Table.scale, bit_times, Small.mul_comm, C_bit]; rfl]
      show g (point j) * _ = _
      grind
    rw [this, sum_through _ _ _ _ fun _ _ => rfl, (dg.mono (by omega)).interpolate (nodup_points hn Q)]
    have l' := Nat.mod_lt a' ν0
    by_cases r : a' / ν = a / ν
    · have : pt a ha = pt a' ha' := Fin.ext r.symm
      rw [this, show g (point (pt a' ha')) = 1 from lagrange_self, Small.mul_one, C_bit, C_power l']
      have q := Nat.div_add_mod a ν
      have q' := Nat.div_add_mod a' ν
      by_cases e : a' = a
      · simp only [e, decide_true, ofB, ite_true, Small.mul_one]
      · have : a % ν ≠ a' % ν := fun m => e (by rw [← q, ← q', r, m])
        simp only [e, this, decide_false, ofB, ite_false, Bool.false_eq_true, Small.mul_zero, bit_zero]
    · rw [show g (point (pt a ha)) = 0 from lagrange_other (mem a ha) fun e => r (congrArg Fin.val (point_inj hn e)).symm,
        Small.mul_zero, Small.mul_zero, C_zero, ite_eq_right fun e => r (by rw [e]), bit_zero]

theorem lawsFor : (polynomials ν d n).LawsFor Q :=
  ⟨one_law hn hd Q hQ, one_outside hn hd Q hQ, fill_law hn hd Q hQ, fun _ _ _ _ h => form_outside (ν := ν) _ (by simp [h]) ..,
   unique_law hn hd Q hQ, recover_law hn hd Q hQ, fun _ _ _ _ h => form_outside (ν := ν) _ h .., degree_law hn hd Q hQ,
   degree_law hn hd Q hQ, onto_law hn hd Q hQ⟩
end

theorem product_law (x y : Sharing n ν) (vx : (polynomials ν d n).valid x = true) (vy : (polynomials ν d n).valid y = true) :
    (sum fun i => dot (x i) (y i)) = value x * value y := by
  refine product_of_bits fun b c => ?_
  obtain ⟨f, on, bt⟩ := valid_on hn hd vx b
  obtain ⟨g, on', bt'⟩ := valid_on hn hd vy c
  rw [bit_value hn hd on bt, bit_value hn hd on' bt']
  exact prod_bits hn hd on bt on' bt'

def pack (x : Fin ν → Sharing n ν) : Sharing n ν := fun i q =>
  Table.eval (fun (k p : Fin ν) => ((basis ν p * inverse (scale i)) * power k : Small ν).val.getLsbD q) fun k => x k i
def unpack (d : Nat) (y : Sharing n ν) : Share ν := fun k => (bitForm k (through (points (first n d)) (first n d) (ofNat 1) (ofNat 0))).eval y

theorem pol_unpack {b} {y : Sharing n ν} {f} (h : OnP d b y f) : pol b (unpack d y) = f 0 :=
  pol_eq fun k => by rw [unpack, bitP_first fun j => (h.2 j).symm, interp_eq hn hd h.1]; rfl

theorem pack_law (x : Fin ν → Sharing n ν) (v : ∀ k, (polynomials ν d n).valid (x k) = true) : (polynomials ν d n).lowDegree (pack x) = true ∧
    ∀ k : Fin ν, unpack d (pack x) k = value (x k) := by
  have on (b) : ∃ g, OnP d b (pack x) g ∧ g 0 = pol b fun k => value (x k) := by
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice fun k : Fin ν => valid_on hn hd (v k) b
    refine ⟨fun z => sumOf (finRange ν) fun k => power k * f k z, ⟨Deg.sum _ fun k _ => (hf k).1.1.smul _,
      fun i => pol_eq fun q => ?_⟩, ?_⟩
    · rw [pack, Table.eval, bit_sum, C_sumOf]
      refine sumOf_congr fun k _ => ?_
      rw [bit_sum, ← (hf k).1.2, elem, raw, show ∀ s : Small ν, power k * (s * inverse (scale i)) = (power k * inverse (scale i)) * s by
        intro s; grind, mul_sumOf, C_sumOf]
      refine sumOf_congr fun p _ => ?_
      rw [bit_times, Small.mul_comm]
      show _ * C _ _ = _
      rw [← C_bit]; congr 1; grind
    · exact sumOf_congr fun k _ => by rw [bit_value hn hd (hf k).1 (hf k).2, Small.mul_comm]
  refine ⟨lowP_of hn hd fun b => (on b).imp fun _ h => h.1, fun k => bit_ext (ν := ν) fun b _ => ?_⟩
  obtain ⟨g, o, e⟩ := on b
  rw [← coord_pol, pol_unpack hn hd o, e, coord_pol]

def extend (y : Fin (d + 1) → Sharing n ν) (j : Fin n) : Sharing n ν := fun i q =>
  (bitForm q fun m : Fin (d + 1) => gen n d m j).eval fun m => y m i

theorem extend_law (y : Fin (d + 1) → Sharing n ν) (v : ∀ m, (polynomials ν d n).lowDegree (y m) = true) :
    (∀ j, (polynomials ν d n).lowDegree (extend y j) = true) ∧ (polynomials ν d n).lowDegree (fun j => unpack d (extend y j)) = true ∧
    ∀ (m : Fin (d + 1)) (k : Fin ν), Table.eval (fun (j : Fin n) (q : Fin ν) => decide (j.val = m.val ∧ q = k))
      (fun j => unpack d (extend y j)) = unpack d (y m) k := by
  let pt (m : Fin (d + 1)) : Fin n := ⟨m, by have := m.isLt; omega⟩
  have mem (m) : (point (pt m) : Small ν) ∈ points (first n d) := (mem_points hn).2 (by have := m.isLt; simp [pt]; omega)
  have on (b) : ∃ f : Fin (d + 1) → Small ν → Small ν, (∀ m, OnP d b (y m) (f m)) ∧
      ∀ j, OnP d b (extend y j) fun z => sumOf (finRange (d + 1)) fun m => gen n d m j * f m z := by
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice fun m => lowP_on hn hd (v m) b
    refine ⟨f, hf, fun j => ⟨Deg.sum _ fun m _ => (hf m).1.smul _, fun i => pol_eq fun q => ?_⟩⟩
    rw [extend, bit_bitForm]
    exact congrArg _ (sumOf_congr fun m _ => by rw [(hf m).2])
  refine ⟨fun j => lowP_of hn hd fun b => (on b).elim fun _ h => ⟨_, h.2 j⟩, lowP_of hn hd fun b => ?_, fun m k => ?_⟩
  · obtain ⟨f, -, h⟩ := on b
    refine ⟨fun z => sumOf (finRange (d + 1)) fun m => f m 0 * lagrange (points (first n d)) (point (pt m)) z,
      Deg.sum _ fun m _ => (length_first (ν := ν) hd ▸ lagrange_deg (mem m) : Deg (d + 1) _).smul _, fun j => ?_⟩
    exact (pol_unpack hn hd (h j)).trans (sumOf_congr fun m _ => Small.mul_comm ..)
  · refine bit_ext (ν := ν) fun b _ => ?_
    obtain ⟨f, hf, h⟩ := on b
    rw [Table.eval, bit_sum, sumOf_single (List.nodup_finRange n) (List.mem_finRange (pt m)) fun j _ e => by
        rw [bit_sum]
        exact sumOf_zero fun q _ => by
          rw [bit_times, decide_eq_false fun x => e (Fin.ext x.1)]; simp only [ofB, Bool.false_eq_true, ite_false, Small.zero_mul],
      bit_sum, sumOf_single (List.nodup_finRange ν) (List.mem_finRange k) fun q _ e => by
        rw [bit_times, decide_eq_false fun x => e x.2]; simp only [ofB, Bool.false_eq_true, ite_false, Small.zero_mul],
      bit_times, decide_eq_true ⟨rfl, rfl⟩, ← coord_pol, ← coord_pol b (unpack d (y m)), pol_unpack hn hd (h _), pol_unpack hn hd (hf m),
      sumOf_single (List.nodup_finRange _) (List.mem_finRange m) fun m' _ e => by
        rw [show gen n d m' (pt m) = 0 from lagrange_other (mem m) fun x =>
          e (Fin.ext (congrArg Fin.val (point_inj hn (j := pt m') x)).symm), Small.zero_mul],
      show gen n d m (pt m) = 1 from lagrange_self]
    simp only [ofB, ite_true, Small.one_mul]

theorem laws : (polynomials ν d n).Laws :=
  have unit := scaled hn hd (a := fun _ => 1) ((Deg.const 1).mono (by omega)) rfl
  have p : 0 < ν := pos
  ⟨hd, p, product_law (ν := ν) hn hd, unit, pack_law (ν := ν) hn hd, extend_law (ν := ν) hn hd, lawsFor hn hd⟩

end Faest.Shamir.Small
