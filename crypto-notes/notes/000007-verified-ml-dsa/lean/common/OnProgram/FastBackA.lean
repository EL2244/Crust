import Routines.Proof.Mul
/-! The inverse transform on values that carry the factor 2^-32: one group of four places. -/
namespace MlDsa.PCode.Back
open MlDsa.Lang MlDsa.Pm

/-- x is X / 2^32 modulo q. -/
def Sc (x X : Nat) : Prop := x * 4294967296 % 8380417 = X
theorem by_tw {z ζ x m X : Nat} (hz : z = ζ * 4193792 % 8380417) (hm : m * 4294967296 % 8380417 = z * x % 8380417)
    (hx : x * 4294967296 % 8380417 = X % 8380417) : m * 4294967296 % 8380417 = ζ * X % 8380417 := by
  rw [hm, hz, Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_mod_mod, show 4193792 * x % 8380417 = X % 8380417 by omega, Nat.mul_mod_mod]
theorem drop {a b : Nat} (h : a * 4294967296 % 8380417 = b * 4294967296 % 8380417) : a % 8380417 = b % 8380417 := by
  have e : ∀ x : Nat, x % 8380417 = x * 4294967296 % 8380417 * 8265825 % 8380417 := fun x => by
    rw [Nat.mod_mul_mod]; omega
  rw [e a, e b, h]
/-- A constant that holds 2^64 c removes the factor. -/
theorem by_scale {k c x m X : Nat} (hk : k = c * 4193792 * 4193792 % 8380417) (hm : m * 4294967296 % 8380417 = k * x % 8380417)
    (hx : x * 4294967296 % 8380417 = X % 8380417) : m % 8380417 = c * X % 8380417 := by
  have a := by_tw hk hm hx
  rw [Nat.mul_right_comm] at a
  exact drop (a.trans (by rw [Nat.mul_mod (c * X) 4294967296, show 4294967296 % 8380417 = 4193792 % 8380417 by decide, ← Nat.mul_mod]))
theorem by_plain {z ζ x m : Nat} (hz : z = ζ * 4193792 % 8380417) (hm : m * 4294967296 % 8380417 = z * x % 8380417) :
    m % 8380417 = ζ * x % 8380417 := drop ((by_tw hz hm rfl).trans (by rw [Nat.mul_assoc]))
theorem dif {x y X Y C : Nat} (hx : Sc x X) (hy : Sc y Y) (hC : C * 4294967296 % 8380417 = 0) (h : y ≤ C) :
    (x + C - y) * 4294967296 % 8380417 = (X + 8380417 - Y) % 8380417 % 8380417 := by
  have k : ∀ a b c : Nat, c % 8380417 = 0 → b ≤ c →
      (a + c - b) % 8380417 = (a % 8380417 + 8380417 - b % 8380417) % 8380417 % 8380417 := fun a b c _ _ => by omega
  rw [Nat.sub_mul, Nat.add_mul, ← hx, ← hy]
  exact k _ _ _ hC (Nat.mul_le_mul_right 4294967296 h)

section
variable {r t u v e f g m n V0 V1 V2 V3 : Nat} (hr : Sc r V0) (ht : Sc t V1) (hu : Sc u V2) (hv : Sc v V3)
  (br : r < 1072693376) (bt : t < 1072693376) (bu : u < 1072693376)
include hr ht br in
theorem gap : (t + 1072693376 - r) * 4294967296 % 8380417 = (V1 + 8380417 - V0) % 8380417 % 8380417 :=
  dif ht hr (by decide) (by omega)
include hr ht in
theorem sum : Sc (r + t) ((V0 + V1) % 8380417) := by unfold Sc at *; rw [Nat.add_mul, Nat.add_mod, hr, ht]
include hr ht hu hv br bt in
theorem cross : (u + v + 2145386752 - r - t) * 4294967296 % 8380417 =
    ((V2 + V3) % 8380417 + 8380417 - (V0 + V1) % 8380417) % 8380417 % 8380417 := by
  rw [Nat.sub_sub]
  exact dif (sum hu hv) (sum hr ht) (by decide) (by omega)
include hr ht hu hv br bt bu in
theorem fly {y x z ζy ζx ζz : Nat} (be : e < 16760834) (hy : y = ζy * 4193792 % 8380417) (hx : x = ζx * 4193792 % 8380417)
    (hz : z = ζz * 4193792 % 8380417) (he : e * 4294967296 % 8380417 = y * (t + 1072693376 - r) % 8380417)
    (hf : f * 4294967296 % 8380417 = x * (v + 1072693376 - u) % 8380417)
    (hm : m * 4294967296 % 8380417 = z * (u + v + 2145386752 - r - t) % 8380417)
    (hn : n * 4294967296 % 8380417 = z * (f + 16760834 - e) % 8380417) :
    Sc (r + t + u + v) (((V0 + V1) % 8380417 + (V2 + V3) % 8380417) % 8380417) ∧
    Sc (e + f) ((ζy * ((V1 + 8380417 - V0) % 8380417) % 8380417 + ζx * ((V3 + 8380417 - V2) % 8380417) % 8380417) % 8380417) ∧
    Sc m (ζz * (((V2 + V3) % 8380417 + 8380417 - (V0 + V1) % 8380417) % 8380417) % 8380417) ∧
    Sc n (ζz * ((ζx * ((V3 + 8380417 - V2) % 8380417) % 8380417 + 8380417 - ζy * ((V1 + 8380417 - V0) % 8380417) % 8380417) %
      8380417) % 8380417) := by
  have E : Sc e _ := by_tw hy he (gap hr ht br)
  have G : Sc f _ := by_tw hx hf (gap hu hv bu)
  exact ⟨by rw [Nat.add_assoc (r + t)]; exact sum (sum hr ht) (sum hu hv), sum E G, by_tw hz hm (cross hr ht hu hv br bt), by_tw hz hn (dif G E (by decide) (by omega))⟩
theorem scaled (c a X : Nat) : c * (a * X % 8380417) % 8380417 = c * a * X % 8380417 := by rw [Nat.mul_mod_mod, Nat.mul_assoc]
theorem scaled_add (c A B : Nat) : c * ((A + B) % 8380417) % 8380417 = (c * A % 8380417 + c * B % 8380417) % 8380417 := by
  rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]
include hr ht hu hv br bt bu in
theorem last (be : e < 16760834) (he : e * 4294967296 % 8380417 = 5356017 * (t + 1072693376 - r) % 8380417)
    (hf : f * 4294967296 % 8380417 = 1225192 * (v + 1072693376 - u) % 8380417)
    (hg : g * 4294967296 % 8380417 = 41978 * (r + t + u + v) % 8380417)
    (hm : m * 4294967296 % 8380417 = 4404704 * (u + v + 2145386752 - r - t) % 8380417)
    (hn : n * 4294967296 % 8380417 = 25847 * (f + 16760834 - e) % 8380417) :
    g % 8380417 = 8347681 * (((V0 + V1) % 8380417 + (V2 + V3) % 8380417) % 8380417) % 8380417 ∧
    (e + f) % 8380417 = 8347681 * ((3761513 * ((V1 + 8380417 - V0) % 8380417) % 8380417 +
      3765607 * ((V3 + 8380417 - V2) % 8380417) % 8380417) % 8380417) % 8380417 ∧
    m % 8380417 = 8347681 * (4808194 * (((V2 + V3) % 8380417 + 8380417 - (V0 + V1) % 8380417) % 8380417) % 8380417) % 8380417 ∧
    n % 8380417 = 8347681 * (4808194 * ((3765607 * ((V3 + 8380417 - V2) % 8380417) % 8380417 + 8380417 -
      3761513 * ((V1 + 8380417 - V0) % 8380417) % 8380417) % 8380417) % 8380417) % 8380417 := by
  have E := by_scale (c := 8347681 * 3761513) (by decide) he (gap hr ht br)
  have G := by_scale (c := 8347681 * 3765607) (by decide) hf (gap hu hv bu)
  have S := sum (sum hr ht) (sum hu hv)
  rw [← Nat.add_assoc] at S
  rw [← scaled] at E G
  refine ⟨by_scale (c := 8347681) (by decide) hg (S.trans (Nat.mod_mod _ _).symm), by rw [scaled_add, ← E, ← G, Nat.add_mod],
    by rw [scaled]; exact by_scale (c := 8347681 * 4808194) (by decide) hm (cross hr ht hu hv br bt), ?_⟩
  have lA := Nat.mod_lt (3761513 * ((V1 + 8380417 - V0) % 8380417)) (show 0 < 8380417 by decide)
  generalize 3761513 * ((V1 + 8380417 - V0) % 8380417) % 8380417 = A at *
  generalize 3765607 * ((V3 + 8380417 - V2) % 8380417) % 8380417 = B at *
  have D : (f + 16760834 - e) % 8380417 = 8347681 * ((B + 8380417 - A) % 8380417) % 8380417 := by
    rw [Nat.mul_mod_mod, Nat.mul_sub, Nat.mul_add]
    have : 8347681 * A ≤ 8347681 * 8380417 := Nat.mul_le_mul_left _ (Nat.le_of_lt lA)
    generalize 8347681 * A = a at *
    generalize 8347681 * B = b at *
    clear he hf hg hm hn S hr ht hu hv
    omega
  rw [by_plain (ζ := 4808194) (by decide) hn, ← Nat.mul_mod_mod, D, scaled, scaled, Nat.mul_comm 4808194]
end

theorem shape {l : Nat} (hl : l < 4) {b : Nat} (hb : b < 64 / 2 ^ (2 * l)) {h top : Nat} (hh : h = 2 ^ (2 * l)) (ht : top = 128 / 2 ^ (2 * l) - 1) :
    4 * (h * b) + 4 * h ≤ 256 ∧ 256 / h - 1 - 2 * b = 2 * (top - b) + 1 ∧ 256 / h - 1 - (2 * b + 1) = 2 * (top - b) ∧
      256 / (2 * h) - 1 - b = top - b ∧ b ≤ top ∧ top < 128 := by
  subst hh ht
  have c : b < 64 := Nat.lt_of_lt_of_le hb (Nat.div_le_self ..)
  revert hb; revert b; revert l
  decide +kernel
theorem all {l : Nat} (hl : l < 3) : 4 * 2 ^ (2 * l) * (64 / 2 ^ (2 * l)) = 256 ∧ 1 ≤ 128 / 2 ^ (2 * l) ∧ 1 ≤ 2 ^ (2 * l) ∧
    2 ^ (2 * l) ≤ 16 ∧ 2 ^ (2 * (l + 1)) = 4 * 2 ^ (2 * l) := by
  have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide
/-- Two layers at the places j, j + h, j + 2h, j + 3h of block b. -/
theorem two_at {l b j h top : Nat} (hl : l < 4) (hb : b < 64 / 2 ^ (2 * l)) (hh : h = 2 ^ (2 * l)) (ht : top = 128 / 2 ^ (2 * l) - 1)
    (w : Nat → Nat) (h1 : 4 * h * b ≤ j) (h2 : j < 4 * h * b + h) (V F : Nat → Nat) (hV : V = invTo w (2 * l))
    (hF : F = invTo w (2 * (l + 1))) :
    F j = ((V j + V (j + h)) % 8380417 + (V (j + 2 * h) + V (j + 3 * h)) % 8380417) % 8380417 ∧
    F (j + h) = (zeta (2 * (top - b) + 1) * ((V (j + h) + 8380417 - V j) % 8380417) % 8380417 +
      zeta (2 * (top - b)) * ((V (j + 3 * h) + 8380417 - V (j + 2 * h)) % 8380417) % 8380417) % 8380417 ∧
    F (j + 2 * h) = zeta (top - b) * (((V (j + 2 * h) + V (j + 3 * h)) % 8380417 + 8380417 - (V j + V (j + h)) % 8380417) %
      8380417) % 8380417 ∧
    F (j + 3 * h) = zeta (top - b) * ((zeta (2 * (top - b)) * ((V (j + 3 * h) + 8380417 - V (j + 2 * h)) % 8380417) % 8380417 +
      8380417 - zeta (2 * (top - b) + 1) * ((V (j + h) + 8380417 - V j) % 8380417) % 8380417) % 8380417) % 8380417 := by
  obtain ⟨-, s1, s2, s3, -⟩ := shape hl hb hh ht
  have e2 : 2 ^ (2 * l + 1) = 2 * h := by rw [Nat.pow_succ, ← hh, Nat.mul_comm]
  have p0 : 4 * h * b = 4 * (h * b) := Nat.mul_assoc ..
  have p1 : 2 * h * (2 * b) = 4 * (h * b) := by rw [Nat.mul_assoc, Nat.mul_left_comm h]; omega
  have p2 : 2 * h * (2 * b + 1) = 4 * (h * b) + 2 * h := by rw [Nat.mul_succ, p1]
  have p3 : 2 * (2 * h) * b = 4 * (h * b) := by rw [Nat.mul_assoc, Nat.mul_assoc]; omega
  have a := inv_at (l := 2 * l) (b := 2 * b) (j := j) (by omega) V (by rw [← hh]; omega) (by rw [← hh]; omega)
  have a' := inv_at (l := 2 * l) (b := 2 * b + 1) (j := j + 2 * h) (by omega) V (by rw [← hh]; omega) (by rw [← hh]; omega)
  have c := inv_at (l := 2 * l + 1) (b := b) (j := j) (by omega) (invLayer h V) (by rw [e2]; omega) (by rw [e2]; omega)
  have c' := inv_at (l := 2 * l + 1) (b := b) (j := j + h) (by omega) (invLayer h V) (by rw [e2]; omega) (by rw [e2]; omega)
  have eF : F = invLayer (2 * h) (invLayer h V) := by rw [hF, hV, hh, ← e2.trans (congrArg (2 * ·) hh)]; rfl
  rw [← hh, s1] at a
  rw [← hh, s2, show j + 2 * h + h = j + 3 * h by omega] at a'
  rw [e2, s3, a.1, a'.1] at c
  rw [e2, s3, show j + h + 2 * h = j + 3 * h by omega, a.2, a'.2] at c'
  rw [eF]
  exact ⟨c.1, c'.1, c.2, c'.2⟩

/-- The places that are done meet D, the others N. -/
def Quad (a : Vec) (D N : Nat → Nat → Prop) (s h j : Nat) : Prop := ∀ i, i < 256 →
  ((i < j ∨ (s + h ≤ i ∧ i < j + h) ∨ (s + 2 * h ≤ i ∧ i < j + 2 * h) ∨ (s + 3 * h ≤ i ∧ i < j + 3 * h)) → D i (rd a i)) ∧
  (¬ (i < j ∨ (s + h ≤ i ∧ i < j + h) ∨ (s + 2 * h ≤ i ∧ i < j + 2 * h) ∨ (s + 3 * h ≤ i ∧ i < j + 3 * h)) → N i (rd a i))
section
variable {a : Vec} {D N : Nat → Nat → Prop} {s h j : Nat}
theorem Quad.start (e : ∀ i, i < 256 → N i (rd a i)) (hs : s = 0) : Quad a D N s h s :=
  fun i hi => ⟨fun c => by omega, fun _ => e i hi⟩
theorem Quad.next {t : Nat} (e : Quad a D N s h (s + h)) (ht : t = s + 4 * h) : Quad a D N t h t :=
  fun i hi => ⟨fun c => (e i hi).1 (by omega), fun c => (e i hi).2 (by omega)⟩
theorem Quad.done (e : Quad a D N s h s) (hs : s = 256) : ∀ i, i < 256 → D i (rd a i) := fun i hi => (e i hi).1 (by omega)
theorem Quad.old (e : Quad a D N s h j) (h1 : s ≤ j) (h2 : j < s + h) (h3 : s + 4 * h ≤ 256) :
    N j (rd a j) ∧ N (j + h) (rd a (j + h)) ∧ N (j + 2 * h) (rd a (j + 2 * h)) ∧ N (j + 3 * h) (rd a (j + 3 * h)) :=
  ⟨(e _ (by omega)).2 (by omega), (e _ (by omega)).2 (by omega), (e _ (by omega)).2 (by omega), (e _ (by omega)).2 (by omega)⟩
theorem Quad.step {x0 x1 x2 x3 : Nat} (e : Quad a D N s h j) (sz : a.size = 256) (h1 : s ≤ j) (h2 : j < s + h) (h3 : s + 4 * h ≤ 256)
    (d0 : D j x0) (d1 : D (j + h) x1) (d2 : D (j + 2 * h) x2) (d3 : D (j + 3 * h) x3) :
    Quad (wr (wr (wr (wr a j x0) (j + h) x1) (j + 2 * h) x2) (j + 3 * h) x3) D N s h (j + 1) := fun i hi => by
  by_cases c3 : i = j + 3 * h
  · rw [c3, rd_wr_same (by simp only [size_wr]; omega)]; exact ⟨fun _ => d3, fun c => by omega⟩
  rw [rd_wr_ne c3]
  by_cases c2 : i = j + 2 * h
  · rw [c2, rd_wr_same (by simp only [size_wr]; omega)]; exact ⟨fun _ => d2, fun c => by omega⟩
  rw [rd_wr_ne c2]
  by_cases c1 : i = j + h
  · rw [c1, rd_wr_same (by simp only [size_wr]; omega)]; exact ⟨fun _ => d1, fun c => by omega⟩
  rw [rd_wr_ne c1]
  by_cases c0 : i = j
  · rw [c0, rd_wr_same (by omega)]; exact ⟨fun _ => d0, fun c => by omega⟩
  rw [rd_wr_ne c0]
  exact ⟨fun c => (e i hi).1 (by omega), fun c => (e i hi).2 (by omega)⟩
theorem Quad.bnd {B : Nat} (e : Quad a D N s h j) (sz : a.size = 256) (h0 : 0 < B) (hD : ∀ i x, D i x → x < B) (hN : ∀ i x, N i x → x < B) :
    Bnd a B := Bnd.of_lt h0 fun i hi => Classical.byCases (fun c => hD _ _ ((e i (by omega)).1 c)) fun c => hN _ _ ((e i (by omega)).2 c)
end
end MlDsa.PCode.Back
