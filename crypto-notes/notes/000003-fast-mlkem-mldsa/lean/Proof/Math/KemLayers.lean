import Proof.Twin.Fips203
import Spec.Real
import Proof.Twin.Fips202
import Proof.Math.Layers
/-! # The loops of Algorithms 9 and 10, layer by layer -/
namespace PQ.Math.Kem
open Spec.Kem

def poly (f : Nat → Zq) : Poly := (List.range 256).map f

@[simp] theorem length_poly (f : Nat → Zq) : (poly f).length = 256 := by simp [poly]
theorem at_poly (f : Nat → Zq) {j : Nat} (h : j < 256) : (poly f)[j]! = f j := by simp [poly, h]

theorem poly_ext {a b : Poly} (ha : a.length = 256) (hb : b.length = 256) (h : ∀ j, j < 256 → a[j]! = b[j]!) : a = b :=
  List.ext_getElem (ha.trans hb.symm) fun j h1 h2 => by simpa [h1, h2] using h j (ha ▸ h1)

theorem at_set (w : Poly) (j i : Nat) (v : Zq) (h : j < w.length) : (w.set j v)[i]! = if i = j then v else w[i]! := by
  by_cases e : i = j
  · subst e; simp [h]
  · simp [e, Ne.symm e, List.getElem!_eq_getElem?_getD]

theorem butterflies (step : Poly → Nat → Poly) (lo hi : Zq → Zq → Zq) (start len : Nat)
    (hl : ∀ w j, (step w j).length = w.length)
    (h : ∀ w j i, w.length = 256 → j < start + len → (step w j)[i]! =
      if i = j then lo w[j]! w[j + len]! else if i = j + len then hi w[j]! w[j + len]! else w[i]!)
    (w : Poly) (hw : w.length = 256) (n : Nat) (hn : n ≤ len) :
    let r := ((List.range n).map (start + ·)).foldl step w
    r.length = 256 ∧ ∀ i, r[i]! =
      if start ≤ i ∧ i < start + n then lo w[i]! w[i + len]!
      else if start + len ≤ i ∧ i < start + len + n then hi w[i - len]! w[i]! else w[i]! := by
  induction n with
  | zero => exact ⟨hw, fun i => by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl⟩
  | succ n ih =>
    obtain ⟨e, ih⟩ := ih (by omega)
    simp only [List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    refine ⟨by rw [hl, e], fun i => ?_⟩
    rw [h _ _ _ e (by omega), ih, ih, ih,
      ite_eq_right (c := start ≤ start + n ∧ _) (by omega), ite_eq_right (c := start + len ≤ start + n ∧ _) (by omega),
      ite_eq_right (c := start ≤ start + n + len ∧ _) (by omega),
      ite_eq_right (c := start + len ≤ start + n + len ∧ _) (by omega)]
    by_cases a : i = start + n
    · subst a; rw [ite_eq_left rfl, ite_eq_left (by omega)]
    · rw [ite_eq_right a]
      by_cases b : i = start + n + len
      · subst b; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]
      · rw [ite_eq_right b]; congr 1; · apply propext; omega
        congr 1; apply propext; omega

theorem layer (step : Nat → Poly → Nat → Poly) (next : Nat → Nat) (lo hi : Nat → Zq → Zq → Zq) (len : Nat) (h0 : 0 < len)
    (hl : ∀ m w j, (step m w j).length = w.length)
    (h : ∀ m w j i, w.length = 256 → j + len < 256 → (step m w j)[i]! =
      if i = j then lo m w[j]! w[j + len]! else if i = j + len then hi m w[j]! w[j + len]! else w[i]!)
    (w : Poly) (hw : w.length = 256) (m0 : Nat) (n : Nat) (hn : 2 * len * n ≤ 256) :
    let r := ((List.range n).map (2 * len * ·)).foldl (init := (w, m0)) fun (s : Poly × Nat) start =>
      ((within start len).foldl (step s.2) s.1, next s.2)
    r.2 = Nat.repeat next n m0 ∧ r.1.length = 256 ∧ ∀ i, r.1[i]! =
      if i < 2 * len * n then
        if i % (2 * len) < len then lo (Nat.repeat next (i / (2 * len)) m0) w[i]! w[i + len]!
        else hi (Nat.repeat next (i / (2 * len)) m0) w[i - len]! w[i]!
      else w[i]! := by
  induction n with
  | zero => exact ⟨rfl, hw, fun i => by simp⟩
  | succ n ih =>
    rw [Nat.mul_succ] at hn
    obtain ⟨e, el, ih⟩ := ih (by omega)
    simp only [List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    obtain ⟨bl, b⟩ := butterflies (step (Nat.repeat next n m0)) (lo _) (hi _) (2 * len * n) len (hl _)
      (fun w j i hw hj => h _ w j i hw (by omega)) _ el len (Nat.le_refl _)
    refine ⟨by rw [e]; rfl, by rw [e]; exact bl, fun i => ?_⟩
    rw [e, within, b, ih, ih, ih, Nat.mul_succ]
    generalize hS : 2 * len * n = S at *
    by_cases a : i < S
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left a, ite_eq_left (c := i < S + _) (by omega)]
    by_cases b : i < S + 2 * len
    · have dv : i / (2 * len) = n := Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.succ_mul, Nat.mul_comm n]; omega)
      have md : i % (2 * len) = i - S := by have := Nat.div_add_mod i (2 * len); rw [dv] at this; omega
      rw [ite_eq_left b, dv, md, ite_eq_right a]
      by_cases c : i - S < len
      · rw [ite_eq_left (by omega), ite_eq_left c, ite_eq_right (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right c, ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right a, ite_eq_right b]

def zeta (m : Nat) : Zq := ζpow (bitRev7 m)

/-- A layer of Algorithm 9. -/
def forward (w : Poly) (len : Nat) : Poly := poly fun i =>
  let z := zeta (128 / len + i / (2 * len))
  if i % (2 * len) < len then w[i]! + z * w[i + len]! else w[i - len]! - z * w[i]!

/-- A layer of Algorithm 10. -/
def backward (w : Poly) (len : Nat) : Poly := poly fun i =>
  let z := zeta (256 / len - 1 - i / (2 * len))
  if i % (2 * len) < len then w[i]! + w[i + len]! else z * (w[i]! - w[i - len]!)

theorem repeat_succ (n m : Nat) : Nat.repeat (· + 1) n m = m + n := by
  induction n with | zero => rfl | succ n ih => simp only [Nat.repeat, ih]; omega
theorem repeat_pred (n m : Nat) : Nat.repeat (· - 1) n m = m - n := by
  induction n with | zero => rfl | succ n ih => simp only [Nat.repeat, ih]; omega

def lens : List Nat := [128, 64, 32, 16, 8, 4, 2]

def fwd (s : Poly × Nat) (len : Nat) : Poly × Nat :=
  (starts len).foldl (init := s) fun (s : Poly × Nat) start =>
    ((within start len).foldl (init := s.1) fun f j =>
      (f.set (j + len) (f[j]! - zeta s.2 * f[j + len]!)).set j
        ((f.set (j + len) (f[j]! - zeta s.2 * f[j + len]!))[j]! + zeta s.2 * f[j + len]!), s.2 + 1)

theorem forward_step (w : Poly) (len m : Nat) (hw : w.length = 256) (hl : len ∈ lens) (hm : m = 128 / len) :
    fwd (w, m) len = (forward w len, 256 / len) := by
  subst hm
  have f : 0 < len ∧ 2 * len * (128 / len) = 256 ∧ 128 / len + 128 / len = 256 / len := by revert len; decide
  obtain ⟨e, el, a⟩ := layer (fun m f j => (f.set (j + len) (f[j]! - zeta m * f[j + len]!)).set j
      ((f.set (j + len) (f[j]! - zeta m * f[j + len]!))[j]! + zeta m * f[j + len]!))
    (· + 1) (fun m a b => a + zeta m * b) (fun m a b => a - zeta m * b) len f.1 (by simp)
    (fun m w j i hw h => by
      rw [at_set _ _ _ _ (by simp; omega), at_set _ _ _ _ (by omega), at_set _ _ _ _ (by omega), ite_eq_right (c := j = j + len) (by omega)])
    w hw (128 / len) (128 / len) (by omega)
  refine Prod.ext (poly_ext el (length_poly _) fun i hi => (a i).trans ?_) (e.trans (by rw [repeat_succ]; exact f.2.2))
  rw [ite_eq_left (by omega), forward, at_poly _ hi, repeat_succ]

@[simp] theorem length_forward (w : Poly) (len : Nat) : (forward w len).length = 256 := length_poly _
@[simp] theorem length_backward (w : Poly) (len : Nat) : (backward w len).length = 256 := length_poly _

theorem ntt_layers (w : Poly) (hw : w.length = 256) : ntt w = lens.foldl forward w := by
  refine .trans ?_ (fold_layers fwd forward (·.length = 256) (128 / ·) (256 / ·) lens
    (fun w l hl hw => ⟨forward_step w l _ hw hl rfl, length_forward ..⟩) w 1 (by decide) hw)
  unfold ntt lens
  exact congrArg (fun F => (List.foldl F (w, 1) _).1) (funext fun _ => funext fun _ => rfl)

def bwd (s : Poly × Nat) (len : Nat) : Poly × Nat :=
  (starts len).foldl (init := s) fun (s : Poly × Nat) start =>
    ((within start len).foldl (init := s.1) fun f j =>
      (f.set j (f[j]! + f[j + len]!)).set (j + len) (zeta s.2 * ((f.set j (f[j]! + f[j + len]!))[j + len]! - f[j]!)), s.2 - 1)

theorem backward_step (w : Poly) (len m : Nat) (hw : w.length = 256) (hl : len ∈ lens) (hm : m = 256 / len - 1) :
    bwd (w, m) len = (backward w len, 128 / len - 1) := by
  subst hm
  have f : 0 < len ∧ 2 * len * (128 / len) = 256 ∧ 256 / len - 1 - 128 / len = 128 / len - 1 := by revert len; decide
  obtain ⟨e, el, a⟩ := layer (fun m f j => (f.set j (f[j]! + f[j + len]!)).set (j + len)
      (zeta m * ((f.set j (f[j]! + f[j + len]!))[j + len]! - f[j]!)))
    (· - 1) (fun _ a b => a + b) (fun m a b => zeta m * (b - a)) len f.1 (by simp)
    (fun m w j i hw h => by
      rw [at_set _ _ _ _ (by simp; omega), at_set _ _ _ _ (by omega), at_set _ _ _ _ (by omega), ite_eq_right (c := j + len = j) (by omega)]
      by_cases a : i = j
      · rw [ite_eq_right (by omega), ite_eq_left a, ite_eq_left a]
      · simp only [a, ite_false])
    w hw (256 / len - 1) (128 / len) (by omega)
  refine Prod.ext (poly_ext el (length_poly _) fun i hi => (a i).trans ?_) (e.trans (by rw [repeat_pred]; exact f.2.2))
  rw [ite_eq_left (by omega), backward, at_poly _ hi, repeat_pred]

theorem nttInv_layers (w : Poly) (hw : w.length = 256) : nttInv w = (lens.reverse.foldl backward w).map (3303 * ·) := by
  rw [← fold_layers bwd backward (·.length = 256) (256 / · - 1) (128 / · - 1) lens.reverse
    (fun w l hl hw => ⟨backward_step w l _ hw (List.mem_reverse.1 hl) rfl, length_backward ..⟩) w 127 (by decide) hw,
    show lens.reverse = [2, 4, 8, 16, 32, 64, 128] from rfl]
  unfold nttInv
  exact congrArg (fun F => List.map (3303 * ·) (List.foldl F (w, 127) _).1) (funext fun _ => funext fun _ => rfl)

end PQ.Math.Kem
