import Moulin.QTiltC
/-! Tables whose entries have laws that differ by a small factor cannot be told apart in superposition. -/
namespace Threshold.Moulin
open Skel Skel.Dist Skel.Q Classical
namespace Tilt

/-- A rational angle of about ε. -/
theorem angle {ε : Rat} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 16) :
    ∃ co si : Rat, co * co + si * si = 1 ∧ si * si ≤ ε * ε ∧ 16 / 25 * ε ≤ 9 / 25 - (co * (3 / 5) + -si * (4 / 5)) * (co * (3 / 5) + -si * (4 / 5)) := by
  obtain ⟨t, ht⟩ : ∃ t : Rat, t = 3 / 8 * ε := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by grind
  have t1 : t ≤ 1 / 40 := by grind
  have s0 := sq_nn t
  have s1 : t * t ≤ 1 / 40 * (1 / 40) := mul_le_mul' t1 t1 t0 t0
  have p : 0 < 1 + t * t := by grind
  obtain ⟨u, hu⟩ : ∃ u : Rat, u = (1 + t * t)⁻¹ := ⟨_, rfl⟩
  have e : u * (1 + t * t) = 1 := hu ▸ Rat.inv_mul_cancel _ (Rat.ne_of_gt p)
  have u0 : 0 ≤ u := hu ▸ inv_nonneg' (Rat.le_of_lt p)
  have m0 := Rat.mul_nonneg u0 s0
  have u1 : u ≤ 1 := by grind
  have m1 : u * (t * t) ≤ 1 * (1 / 40 * (1 / 40)) := mul_le_mul' u1 s1 u0 s0
  have u2 : 99 / 100 ≤ u := by grind
  have a1 : 99 / 100 * t ≤ u * t := Rat.mul_le_mul_of_nonneg_right u2 t0
  have a2 : u * t ≤ 1 * t := Rat.mul_le_mul_of_nonneg_right u1 t0
  obtain ⟨co, hc⟩ : ∃ co : Rat, co = 1 - 2 * (u * (t * t)) := ⟨_, rfl⟩
  obtain ⟨si, hs⟩ : ∃ si : Rat, si = 2 * (u * t) := ⟨_, rfl⟩
  have one : co * co + si * si = 1 := by
    have : co * co + si * si = 1 + 4 * (u * (t * t)) * (u * (1 + t * t) - 1) := by rw [hc, hs]; grind
    rw [this, e]; grind
  have i0 : 0 ≤ si := by grind
  have i1 : si ≤ ε := by grind
  have b : si * (23 / 25) ≤ si * ((24 * co - 7 * si) / 25) := Rat.mul_le_mul_of_nonneg_left (by grind) i0
  have c : 9 / 25 - (co * (3 / 5) + -si * (4 / 5)) * (co * (3 / 5) + -si * (4 / 5)) =
      si * ((24 * co - 7 * si) / 25) + 9 / 25 * (1 - (co * co + si * si)) := by grind
  refine ⟨co, si, one, mul_le_mul' i1 i1 i0 i0, ?_⟩
  rw [c, one]
  generalize si * ((24 * co - 7 * si) / 25) = z at *
  grind

variable {X Z : Type} [DecidableEq X] [DecidableEq Z] {uZ : List Z}
def ofW (uZ : List Z) (w : Z → Rat) (h0 : ∀ z, 0 ≤ w z) (h1 : lsum uZ w = 1) : Dist Z where
  atoms := uZ.map fun z => (z, w z)
  nn p hp := by obtain ⟨z, _, rfl⟩ := List.mem_map.1 hp; exact h0 z
  le1 := by rw [lsum_map]; exact le_of_eq' h1
omit [DecidableEq Z] in
theorem E_ofW (w : Z → Rat) (h0 h1) (G : Z → Rat) : (ofW uZ w h0 h1).E G = lsum uZ fun z => w z * G z := lsum_map ..
omit [DecidableEq Z] in
theorem mass_ofW (w : Z → Rat) (h0 h1) : (ofW uZ w h0 h1).mass = 1 :=
  (E_ofW w h0 h1 fun _ => 1).trans ((lsum_congr fun _ _ => Rat.mul_one _).trans h1)
/-- Both laws are mixtures of the same two laws. -/
theorem split_law (hZ : Full uZ) {D D' : Dist Z} (m : D.mass = 1) (m' : D'.mass = 1) {ε a : Rat} (h0 : 0 ≤ ε) (ha : 16 / 25 * ε ≤ 9 / 25 - a)
    (h : ∀ z, D'.pmf z ≤ (1 + ε) * D.pmf z ∧ (1 - ε) * D.pmf z ≤ D'.pmf z) : ∃ L : Dist Z × Dist Z, L.1.mass = 1 ∧ L.2.mass = 1 ∧
      ∀ G, D.E G = 9 / 25 * L.1.E G + 16 / 25 * L.2.E G ∧ D'.E G = a * L.1.E G + (1 - a) * L.2.E G := by
  have s : ∀ (d : Dist Z) G, d.E G = lsum uZ fun z => d.pmf z * G z := fun d G => E_eq_sum_pmf d hZ.nodup (fun z _ => hZ.all z) G
  have s1 : ∀ d : Dist Z, d.mass = 1 → lsum uZ d.pmf = 1 := fun d md =>
    (lsum_congr fun z _ => (Rat.mul_one _).symm).trans ((s d fun _ => 1).symm.trans md)
  obtain ⟨r, hr⟩ : ∃ r : Rat, r = 9 / 25 - a := ⟨_, rfl⟩
  rw [← hr] at ha
  obtain ⟨δ, hδ⟩ : ∃ δ : Z → Rat, δ = fun z => r⁻¹ * (D.pmf z - D'.pmf z) := ⟨_, rfl⟩
  have k : ∀ z, r * δ z = D.pmf z - D'.pmf z ∧ 16 / 25 * δ z ≤ D.pmf z ∧ -D.pmf z ≤ 16 / 25 * δ z := fun z => by
    have p0 := pmf_nonneg D z
    obtain ⟨b1, b2⟩ := h z
    rw [hδ]
    dsimp only
    generalize D.pmf z = x at *
    generalize D'.pmf z = y at *
    by_cases e : r = 0
    · have : ε = 0 := by grind
      subst this
      have : x - y = 0 := by grind
      rw [this]; grind
    · have rp : 0 < r := by grind
      have i := Rat.mul_inv_cancel r e
      have c := Rat.mul_le_mul_of_nonneg_right ha p0
      have j : r * (r⁻¹ * (x - y)) = x - y := by rw [← Rat.mul_assoc, i, Rat.one_mul]
      generalize r⁻¹ * (x - y) = w at *
      refine ⟨j, Rat.le_of_mul_le_mul_left ?_ rp, Rat.le_of_mul_le_mul_left ?_ rp⟩ <;> grind
  have z0 : lsum uZ δ = 0 := by rw [hδ, lsum_mul_left, lsum_sub, s1 D m, s1 D' m']; grind
  have w0 : lsum uZ (fun z => D.pmf z + 16 / 25 * δ z) = 1 := by rw [lsum_add, lsum_mul_left, z0, s1 D m]; grind
  have w1 : lsum uZ (fun z => D.pmf z - 9 / 25 * δ z) = 1 := by rw [lsum_sub, lsum_mul_left, z0, s1 D m]; grind
  have n0 : ∀ z, 0 ≤ D.pmf z + 16 / 25 * δ z := fun z => by have := k z; grind
  have n1 : ∀ z, 0 ≤ D.pmf z - 9 / 25 * δ z := fun z => by have := k z; have := pmf_nonneg D z; grind
  have e : ∀ (x y : Rat) G, x * (ofW uZ _ n0 w0).E G + y * (ofW uZ _ n1 w1).E G =
      lsum uZ fun z => x * ((D.pmf z + 16 / 25 * δ z) * G z) + y * ((D.pmf z - 9 / 25 * δ z) * G z) := fun x y G => by
    rw [E_ofW, E_ofW, lsum_add, lsum_mul_left, lsum_mul_left]
  refine ⟨(ofW uZ _ n0 w0, ofW uZ _ n1 w1), mass_ofW _ n0 w0, mass_ofW _ n1 w1, fun G =>
    ⟨(s D G).trans (Eq.trans (lsum_congr fun z _ => by grind) (e _ _ G).symm),
     (s D' G).trans (Eq.trans (lsum_congr fun z _ => ?_) (e _ _ G).symm)⟩⟩
  have e' : D'.pmf z = D.pmf z - (9 / 25 - a) * δ z := by have := (k z).1; grind
  rw [e']; grind

def pairOf (L : Dist Z × Dist Z) : Dist (Z × Z) := L.1.bind fun a => L.2.map (a, ·)
omit [DecidableEq Z] in
/-- A product of mixtures: first both values at each point, then the coins. -/
theorem mix (D : X → Dist Z) (P : X → Dist (Z × Z)) (C : Dist Bool) (y₀ : Z)
    (h : ∀ x G, (D x).E G = (P x).E fun a => C.E fun b => G (if b then a.2 else a.1)) (zs : List X) (F : (X → Z) → Rat) :
    (prodF D (fun _ => y₀) zs).E F =
      (prodF P (fun _ => (y₀, y₀)) zs).E fun p => (prodF (fun _ => C) (fun _ => false) zs).E fun c => F (tb p c) := by
  induction zs generalizing F with
  | nil => simp only [prodF, E_pure]; rfl
  | cons x l ih =>
    have e : ∀ (p : X → Z × Z) a c b, tb (setAt p x a) (setAt c x b) = setAt (tb p c) x (if b then a.2 else a.1) := fun p a c b =>
      funext fun z => by
        unfold tb setAt
        split <;> rfl
    simp only [prodF, E_bind, E_map, e]
    rw [h]
    refine E_congr _ fun a => ?_
    rw [E_comm (prodF P (fun _ => (y₀, y₀)) l) C]
    exact E_congr _ fun b => ih _
omit [DecidableEq Z] in
theorem pair_coin {L : Dist Z × Dist Z} (m : L.1.mass = 1) (m' : L.2.mass = 1) (α : Bool → Rat) (hα) (G : Z → Rat) :
    ((pairOf L).E fun a => (coin α hα).E fun b => G (if b then a.2 else a.1)) = α false * α false * L.1.E G + α true * α true * L.2.E G := by
  simp only [pairOf, E_bind, E_map, E_coin, Bool.false_eq_true, if_false, if_true, E_add, E_const, m, m', Rat.one_mul, E_mul_left]
end Tilt

open Tilt in
theorem tilt {X Z : Type} [DecidableEq X] [DecidableEq Z] {R : Reg X Z} {uZ : List Z} (hZ : Full uZ) (D D' : X → Dist Z)
    (hD : ∀ x, (D x).mass = 1 ∧ (D' x).mass = 1) {ε η : Rat} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 16) (hη : 0 < η)
    (h : ∀ x z, (D' x).pmf z ≤ (1 + ε) * (D x).pmf z ∧ (1 - ε) * (D x).pmf z ≤ (D' x).pmf z) {zs : List X} (hn : zs.Nodup)
    (hp : ∀ x ∈ R.pts, x ∈ zs) (T : QP R X Z Bool) (c : Cov zs T) {n : Nat} (hT : T.Budget (fun _ => 1) 1 n) :
    (prodF D (fun _ => R.y0) zs).E (fun t => ev t ind T R.v0) ≤
      (1 + η) * (prodF D' (fun _ => R.y0) zs).E (fun t => ev t ind T R.v0) + (1 + η⁻¹) * (2 * n * ε) ^ 2 := by
  obtain ⟨co, si, one, small, big⟩ := angle h0 h1
  obtain ⟨L, hL⟩ := Classical.axiomOfChoice fun x => split_law hZ (hD x).1 (hD x).2 h0 big (h x)
  let α : Bool → Rat := fun b => if b then 4 / 5 else 3 / 5
  have hα : α false * α false + α true * α true = 1 := by decide +kernel
  have hβ := tilted_unit one hα
  have β0 : tilted co si α false = co * (3 / 5) + -si * (4 / 5) := rfl
  rw [mix D (fun x => pairOf (L x)) (coin α hα) R.y0 fun x G => by
      rw [pair_coin (hL x).1 (hL x).2.1, ((hL x).2.2 G).1, show α false * α false = 9 / 25 by decide +kernel,
        show α true * α true = 16 / 25 by decide +kernel],
    mix D' (fun x => pairOf (L x)) (coin _ hβ) R.y0 fun x G => by
      rw [pair_coin (hL x).1 (hL x).2.1, ((hL x).2.2 G).2, ← β0,
        show tilted co si α true * tilted co si α true = 1 - tilted co si α false * tilted co si α false by grind], ← E_mul_left]
  have n0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have b0 := inv_add_nn hη
  have k : 4 * (n : Rat) * n * (si * si) ≤ (2 * n * ε) ^ 2 :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left small (Rat.mul_nonneg (by grind) n0)) (le_of_eq' (by grind))
  refine Rat.le_trans (E_mono _ fun p => Rat.le_trans (coins_le hZ one hn hp hη p hα T c hT)
    (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left k b0))) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const _ (Rat.mul_nonneg b0 (Rat.le_trans
    (Rat.mul_nonneg (Rat.mul_nonneg (by grind) n0) (sq_nn si)) k)) fun _ _ => Rat.le_refl)
end Threshold.Moulin
