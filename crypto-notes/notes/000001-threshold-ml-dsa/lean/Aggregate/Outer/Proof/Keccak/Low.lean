import Aggregate.Outer.Proof.Keccak.Cube

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Keccak

variable {E : Type} [Field E] [Fintype E] [CharP E 2] {ly : Layout} {κ δ : ℚ} {D : ℕ}

namespace Low

omit [Fintype E] [CharP E 2] in
theorem kindOf_lt (t : ℕ) : kindOf ly t < 8 := by
  have h1 : jOf ly t < 2 := Nat.mod_lt _ (by norm_num)
  have h2 : cls ly (bOf ly t) < 4 := by unfold cls; split_ifs <;> norm_num
  unfold kindOf
  omega

omit [Fintype E] [CharP E 2] in
theorem sum_planes (g : ℕ → E) (h : ∀ y, 5 ≤ y → g y = 0) :
    ∑ y ∈ range 8, g y = ∑ y : Fin 5, g y := by
  rw [Fin.sum_univ_eq_sum_range g 5]
  simp [Finset.sum_range_succ, h 5, h 6, h 7]

variable (ly) (w : ℕ → ℕ → Fin 64 → E) (i : ℕ) (f : Form E)

def rcBit (k i : ℕ) (z : Fin 64) : E := if k % 4 < 2 then bitOf (rc (k / 4) i) z else 0

def kf (p : ℕ → E) : E := pl p 0 * shifted f (fun z => eqv 6 p z) 0

def rest (p : ℕ → E) : E :=
  lowWeight f p 0 * pl p 0 * extTZ ly (fun t z => rcBit (kindOf ly t) i z) p +
    kf f p * extTZ ly (fun t z => carVal w f.car (kindOf ly t) (instOf ly t) z) p

def Bx (p : ℕ → E) (x : Fin 5) : E :=
  ext ly (fun t y z => Bi w (kindOf ly t) (instOf ly t) i x y z) p

def G (p : ℕ → E) : E := ∑ x, lowWeight f p x * chi5 (Bx ly w i p) x + rest ly w i f p

variable {ly w i f}

omit [CharP E 2] in
theorem lowWeight_eq (p : ℕ → E) (x : Fin 5) :
    lowWeight f p x = ∑ y : Fin 5, pl p y * Wt f (fun z => eqv 6 p z) x y := by
  simp only [lowWeight, Wt, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    add_assoc]
  rw [Fin.sum_univ_eq_sum_range (fun y => pl p y) 5]

section Degrees
omit [CharP E 2]

theorem degIn_shifted {a k : ℕ} (hb : ∀ z : ℕ, DegIn a k fun p : ℕ → E => eqv 6 p z) (d : Fin 64) :
    DegIn a k fun p : ℕ → E => shifted f (fun z => eqv 6 p z) d :=
  DegIn.sum _ fun z _ => ((degIn_const _).mul (hb z)).mono (by omega)

theorem degIn_Wt {a k : ℕ} (hb : ∀ z : ℕ, DegIn a k fun p : ℕ → E => eqv 6 p z) (x y : Fin 5) :
    DegIn a k fun p : ℕ → E => Wt f (fun z => eqv 6 p z) x y := by
  have h : ∀ (c : E) (d : Fin 64), DegIn a k fun p : ℕ → E => c * shifted f (fun z => eqv 6 p z) d :=
    fun c d => ((degIn_const c).mul (degIn_shifted hb d)).mono (by omega)
  exact (h _ _).add (DegIn.sum _ fun y' _ => (h _ _).add (h _ _))

theorem degIn_lowWeight_aux {a c k : ℕ} (hb : ∀ z : ℕ, DegIn a k fun p : ℕ → E => eqv 6 p z)
    (hc : ∀ y, DegIn c k fun p : ℕ → E => pl p y) (x : Fin 5) :
    DegIn (c + a) k fun p : ℕ → E => lowWeight f p x := by
  simp only [lowWeight_eq]
  exact DegIn.sum _ fun y _ => (hc y).mul (degIn_Wt hb x y)

theorem degIn_lowWeight (k : ℕ) (x : Fin 5) : DegIn 1 k fun p : ℕ → E => lowWeight f p x := by
  by_cases h6 : k < 6
  · exact degIn_lowWeight_aux (degIn_eqv_low 6) (fun y => degIn_pl_out y (Or.inl h6)) x
  · exact degIn_lowWeight_aux (fun z => degIn_eqv_low_out z (by omega)) (degIn_pl k) x

end Degrees

theorem degIn_chi5 (k : ℕ) (x : Fin 5) : DegIn 2 k fun p => chi5 (Bx ly w i p) x := by
  have h : ∀ x, DegIn 1 k fun p => Bx ly w i p x := fun x => degIn_ext _ k
  exact (((h x).add (h _)).mono (by norm_num)).add ((h _).mul (h _))

theorem degIn_G_low {k : ℕ} : DegIn 3 k (G ly w i f) :=
  (DegIn.sum _ fun x _ => (degIn_lowWeight k x).mul (degIn_chi5 k x)).add
    ((((degIn_lowWeight k 0).mul (degIn_pl k 0)).mul (degIn_extTZ _ k)).add
      (((degIn_pl k 0).mul (degIn_shifted (degIn_eqv_low 6) 0)).mul (degIn_extTZ _ k)))

theorem degIn_G_high {k : ℕ} (hk : 9 ≤ k) : DegIn 2 k (G ly w i f) := by
  have hz : ∀ z : ℕ, DegIn 0 k fun p : ℕ → E => eqv 6 p z :=
    fun z => degIn_eqv_low_out z (by omega)
  have hy : ∀ y, DegIn 0 k fun p : ℕ → E => pl p y := fun y => degIn_pl_out y (Or.inr hk)
  have hw := fun x => degIn_lowWeight_aux (f := f) hz hy x
  exact (DegIn.sum _ fun x _ => (hw x).mul (degIn_chi5 k x)).add
    (DegIn.mono ((((hw 0).mul (hy 0)).mul (degIn_extTZ _ k)).add
      (((hy 0).mul (degIn_shifted hz 0)).mul (degIn_extTZ _ k))) (by norm_num))

omit [Fintype E] [CharP E 2] in
theorem weight_eq (r : ℕ → E) (j : ℕ) :
    (∏ k ∈ range (9 + ly.fv), if j.testBit k then (if k < 9 then 1 else r k)
      else (if k < 9 then 1 else 1 + r k)) = eqT ly r (j / 512) := by
  rw [Finset.prod_range_add, Finset.prod_eq_one fun k hk => by simp [mem_range.1 hk], one_mul]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [show (512 : ℕ) = 2 ^ 9 from rfl, Nat.testBit_div_two_pow, add_comm k 9]
  simp

omit [Fintype E] [CharP E 2] in
theorem Si_succ (k n : ℕ) (x y : Fin 5) (z : Fin 64) :
    Si w k n (i + 1) x y z = chi5 (fun x' => lin3 (Si w k n i) x' y z) x +
      if x = 0 ∧ y = 0 then rcBit k i z else 0 := by
  unfold Si rcBit
  split_ifs with h h' h'
  · simp only [run, iota, chi, chi5, lin3, h', and_self, if_true]; ring
  · simp only [run, iota, chi, chi5, lin3, h', if_false]; ring
  · simp [chi5, lin3, piStep, rhoStep, theta]
  · simp [chi5, lin3, piStep, rhoStep, theta]

noncomputable def wt (f : Form E) (x : Fin 5) (y : ℕ) (z : Fin 64) : E :=
  if h : y < 5 then Wt f (fun z' => if z = z' then 1 else 0) x ⟨y, h⟩ else 0

theorem lowWeight_bitsOf (j : ℕ) (x : Fin 5) :
    lowWeight f (bitsOf j) x = wt f x (j / 64 % 8) (zOf j) := by
  rw [lowWeight_eq]
  have hs : (fun z : Fin 64 => eqv 6 (bitsOf j : ℕ → E) z) = fun z' => if zOf j = z' then 1 else 0 :=
    funext (eqv6_bitsOf j)
  rw [hs, Finset.sum_congr rfl fun y _ => by rw [pl_bitsOf j (y.2.trans (by norm_num))]]
  unfold wt
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨_, h⟩]
    · simp
    · intro y _ hy
      rw [if_neg fun e => hy (Fin.ext e.symm), zero_mul]
    · simp
  · refine Finset.sum_eq_zero fun y _ => ?_
    have hy := y.2
    rw [if_neg (by omega), zero_mul]

noncomputable def H (ly : Layout) (w : ℕ → ℕ → Fin 64 → E) (i : ℕ) (f : Form E) (t y : ℕ)
    (z : Fin 64) : E :=
  ∑ x, wt f x y z * chi5 (fun x' => Bi w (kindOf ly t) (instOf ly t) i x' y z) x +
    (wt f 0 y z * (if y = 0 then 1 else 0) * rcBit (kindOf ly t) i z +
      (if y = 0 then 1 else 0) * eqv 6 f.r z * carVal w f.car (kindOf ly t) (instOf ly t) z)

theorem G_bitsOf {j : ℕ} (hj : j < 2 ^ (9 + ly.fv)) :
    G ly w i f (bitsOf j) = H ly w i f (j / 512) (j / 64 % 8) (zOf j) := by
  have hB : Bx ly w i (bitsOf j) = fun x' =>
      Bi w (kindOf ly (j / 512)) (instOf ly (j / 512)) i x' (j / 64 % 8) (zOf j) :=
    funext fun x => ext_bitsOf _ hj
  have hs : shifted f (fun z => eqv 6 (bitsOf j : ℕ → E) z) 0 = eqv 6 f.r (zOf j) := by
    simp [shifted, eqv6_bitsOf]
  simp only [G, rest, kf, H, hB, hs, lowWeight_bitsOf, extTZ_bitsOf _ hj,
    pl_bitsOf j (show 0 < 8 by norm_num)]

theorem sum_H (t : ℕ) :
    ∑ z : Fin 64, ∑ y ∈ range 8, H ly w i f t y z = ∑ z : Fin 64, eqv 6 f.r z *
      (∑ x : Fin 5, ∑ y : Fin 5, f.η ^ (x.1 + 1) * pl f.r y *
          lin3 (Si w (kindOf ly t) (instOf ly t) (i + 1)) x y z +
        carVal w f.car (kindOf ly t) (instOf ly t) z) := by
  simp only [mul_add, Finset.sum_add_distrib]
  rw [adjoint]
  have hW : ∑ x, ∑ y, Wt f (Si w (kindOf ly t) (instOf ly t) (i + 1) x y) x y =
      ∑ z : Fin 64, ∑ y : Fin 5, ∑ x : Fin 5, Si w (kindOf ly t) (instOf ly t) (i + 1) x y z *
        Wt f (fun z' => if z = z' then 1 else 0) x y := by
    rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset (Fin 64)))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Wt_eq_sum f _ x y
  rw [hW, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [sum_planes _ fun y hy => by simp [H, wt, show ¬ y < 5 by omega, show y ≠ 0 by omega]]
  have hc : eqv 6 f.r z * carVal w f.car (kindOf ly t) (instOf ly t) z =
      ∑ y : Fin 5, (if (y : ℕ) = 0 then 1 else 0) * eqv 6 f.r z *
        carVal w f.car (kindOf ly t) (instOf ly t) z := by
    simp
  rw [hc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [H, wt, Bi, y.2, dif_pos, Fin.eta, Si_succ, add_mul, Finset.sum_add_distrib, add_assoc]
  congr 1
  · exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  · congr 1
    by_cases hy : y = 0
    · subst hy
      simp [mul_comm]
    · have : (y : ℕ) ≠ 0 := fun e => hy (Fin.ext e)
      simp [hy, this]

theorem sum_G :
    ∑ j ∈ range (2 ^ (9 + ly.fv)), (∏ k ∈ range (9 + ly.fv),
      if j.testBit k then (if k < 9 then 1 else f.r k) else (if k < 9 then 1 else 1 + f.r k)) *
        G ly w i f (bitsOf j) = formValue ly w (i + 1) f := by
  rw [Finset.sum_congr rfl fun j hj => by rw [weight_eq, G_bitsOf (mem_range.1 hj)],
    sum_cube fun t y z => eqT ly f.r t * H ly w i f t y z]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [← Finset.mul_sum]
  rw [sum_H]

omit [Fintype E] [CharP E 2] in
theorem carVal_next (car : List (Carried E)) (c c' : E) {k : ℕ} (hk : k < 8) (n : ℕ) (z : Fin 64) :
    carVal w ((car.map fun e => (e.1, e.2.1, e.2.2 * c)) ++ constants i c') k n z =
      c' * rcBit k i z + c * carVal w car k n z := by
  have h1 : carVal w (car.map fun e => (e.1, e.2.1, e.2.2 * c)) k n z = c * carVal w car k n z := by
    unfold carVal
    induction car with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons, List.sum_cons, mul_add] at ih ⊢
      rw [ih]
      congr 1
      split_ifs <;> ring
  have h2 : carVal w (constants i c') k n z = c' * rcBit k i z := by
    interval_cases k <;> simp [carVal, constants, rcBit]
  rw [← h1, ← h2, add_comm]
  simp only [carVal, List.map_append, List.sum_append]

theorem close_value (p : ℕ → E) (c η : E) :
    ∑ x : Fin 5, η ^ (x.1 + 1) * Bx ly w i p x + rest ly w i f p =
      formValue ly w i ⟨c, η, p, (f.car.map fun e => (e.1, e.2.1, e.2.2 * kf f p)) ++
        constants i (lowWeight f p 0 * pl p 0)⟩ := by
  simp only [formValue, carVal_next _ _ _ (kindOf_lt _), Bx, rest, ext, extTZ]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _,
    Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hy : ∀ (x : Fin 5) (z : Fin 64),
      ∑ y ∈ range 8, pl p y * Bi w (kindOf ly t) (instOf ly t) i x y z =
        ∑ y : Fin 5, pl p y * lin3 (Si w (kindOf ly t) (instOf ly t) i) x y z := by
    intro x z
    rw [sum_planes _ fun y hy => by simp [Bi, show ¬ y < 5 by omega]]
    exact Finset.sum_congr rfl fun y _ => by simp [Bi]
  simp only [hy, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => by ring
  · congr 1 <;> exact Finset.sum_congr rfl fun z _ => by ring

end Low

theorem tracks_lower (hB : Bounds E D κ δ) (w : ℕ → ℕ → Fin 64 → E) (i : ℕ) (f : Form E) :
    Tracks κ δ (f.claim = formValue ly w (i + 1) f) (fun g => g.claim = formValue ly w i g)
      (lower ly i f) := by
  have hr := tracks_rounds (κ := κ) (δ := δ)
    (round := fun k => if k < 9 then cubic else eqRound 2 (f.r k))
    (fun k => if k < 9 then 1 else 1 + f.r k) (fun k => if k < 9 then 1 else f.r k)
    (fun k => if k < 9 then 3 else 2) (9 + ly.fv) (fun k _ claim h hh => by
      by_cases hk : k < 9
      · simp only [hk, if_true] at hh ⊢
        exact tracks_cubic hB claim h hh
      · simp only [hk, if_false] at hh ⊢
        exact tracks_eqRound hB (by norm_num) (le_trans (by norm_num) hB.low) _ claim h hh)
    (Low.G ly w i f) (fun k _ => by
      by_cases hk : k < 9
      · simp only [hk, if_true]
        exact Low.degIn_G_low
      · simp only [hk, if_false]
        exact Low.degIn_G_high (by omega)) f.claim
  rw [Low.sum_G] at hr
  refine hr.bind fun o => ?_
  refine (tracks_close hB (lowWeight f o.2) (Low.Bx ly w i o.2) o.1 (Low.rest ly w i f o.2)).bind
    fun c => tracks_ret ?_
  rw [Low.close_value o.2 c.1 c.2]
  rfl

end Aggregate.Iop.Keccak
