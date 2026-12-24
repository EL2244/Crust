import Potluck.Tight.Total
import Potluck.Tight.Hop
import Potluck.Tight.Early
import Potluck.Tight.Ideal
import Potluck.Tight.Symmetry
import Potluck.Tight.Moduli
import Potluck.Tight.Resources
import Potluck.Quantum.Main
import Potluck.Quantum.LiftMain
/-! The theorems of `Potluck/Spec/TightStatement.lean`. -/
namespace Faest.Tight
open Quantum Quantum.Final
namespace Final
variable {C : Ctx}

theorem good (s T b) (hT : (faest s T b).TablesOK) (hW : (faest s T b).WtreeInjective) (hI : (faest s T b).ModuliIrreducible) :
    Good (faest s T b) :=
  ⟨faest_OK s T b hT, hW, hI, padm_ge s T b,
    by show s.params.tau + 3 * s.params.lam / 5 + 34 ≤ s.params.lam; clear hT hW hI T; cases s <;> decide,
    by show 11 ≤ s.params.tau; clear hT hW hI T; cases s <;> decide⟩

theorem gap {d} {B : QProg C.TreeSig C.P.M d Bool} {α} (h : C.advQTree 0 B ≤ α) :
    probQROM (B.lift C.treeReal) ≤ probQROM (B.lift C.treeIdeal) + α := by
  have : ∀ r i : Rat, r - (1 + 0) * i ≤ α → r ≤ i + α := by clear h; grind
  exact this _ _ (Rat.le_trans (max0 _).2 h)

theorem chain {r1 i1 r2 i2 r3 i3 r' i' n α ζ : Rat} (_ : 0 ≤ α) (_ : 0 ≤ ζ) (_ : r1 ≤ i1 + α) (_ : r3 ≤ i3 + α) (_ : r' ≤ i' + α)
    (_ : r2 + r' = n) (_ : i2 + i' = n) (_ : r2 ≤ 2001 / 1000 * r3) (_ : i1 ≤ 11 / 10 * i2 + ζ ∧ i3 ≤ ζ) :
    r1 ≤ 431 / 100 * α + 4 * ζ := by grind

theorem games {p1 e1 e2 p2 c ci u α ζ K : Rat} (hα : 0 ≤ α) (hζ : 0 ≤ ζ) (k0 : 0 ≤ K) (k1 : K ≤ 64) (_ : p1 ≤ e1 + c) (_ : e2 ≤ p2)
    (_ : c ≤ ci + α) (_ : ci ≤ u) (_ : e1 ≤ 2 * e2 + 625 / 144 * (K + 5 / 2) ^ 2 * (431 / 100 * α + 4 * ζ)) :
    p1 + 2 * α ≤ 2 * p2 + u + 131072 * ζ + 20 * (K + 3) ^ 2 * α := by
  have a := Rat.mul_nonneg k0 hα
  have := Rat.mul_nonneg k0 a
  have := Rat.mul_le_mul_of_nonneg_right k1 hζ
  have := Rat.mul_le_mul_of_nonneg_right k1 (Rat.mul_nonneg k0 hζ)
  grind

def zeta (C : Ctx) (q : Nat) : Rat := 2 ^ 7 * ((q : Rat) + 1) ^ 2 / 2 ^ (2 * C.P.lam)

/-- From Game 1 to Game 2. -/
theorem hop (G : Good C) {d strong} {A : Family C d} {q qp K α} (hA : ∀ k pk, (A k pk).AtMost (Ctx.PreQ.isRO .H23) (·.tag = .H23) q)
    (hp : qp ≤ 2 ^ 64) (hU : ∀ k pk, (A k pk).Unitary) (k1 : K ≤ 64) (hK : qp ≤ 2 ^ K) (hc : C.advQTree 0 (clashAdv C qp) ≤ α)
    (h : ∀ w, ∀ l ≤ K, ∀ B ∈ [testing C A qp w l false false, testing C A qp w l true true,
      (testing C A qp w l true false).bind fun b => .pure (!b)], C.advQTree 0 B ≤ α) :
    probQROM (gameLate C false strong A qp) + 2 * α ≤
      2 * probQROM (gameLate C true strong A qp) + 1 / 2 ^ C.P.lam + 131072 * zeta C q + 20 * ((K : Rat) + 3) ^ 2 * α := by
  have hα : 0 ≤ α := Rat.le_trans (max0 _).1 hc
  have hζ : 0 ≤ zeta C q := Rat.le_trans (probQROM_nonneg _) (ideal_le G hA hp false 0).2
  refine games hα hζ Rat.natCast_nonneg (Rat.natCast_le_natCast.2 k1) (early_le G false strong A qp).2 (early_le G true strong A qp).1
    (gap hc) (clash_ideal G hp) (early_hop G strong hU hK fun w l hl => ?_)
  have t := h w l hl
  have o := Total.opposite (Total.tests hU qp w l true false)
  exact chain hα hζ (gap (t _ (.head _))) (gap (t _ (.tail _ (.head _)))) (gap (t _ (.tail _ (.tail _ (.head _)))))
    (o C.treeReal) (o C.treeIdeal) (real_swap G hU qp w l) (ideal_le G hA hp w l)

/-- From the real game to Game 3. -/
theorem to_ideal (G : Good C) {strong A q qp K α} (hA : C.QPreBounded A q 0 qp) (hp : qp ≤ 2 ^ 64) (hU : ∀ pk, (A.run pk).Unitary)
    (k1 : K ≤ 64) (hK : qp ≤ 2 ^ K) (h : TreeHides C strong A qp K α) : probQROM (C.qPreGame strong A) ≤
      2 * probQROM ((treeAdv C strong A qp).lift C.treeIdeal) + 1 / 2 ^ C.P.lam + 131072 * zeta C q + 20 * ((K : Rat) + 3) ^ 2 * α := by
  have a : probQROM (gameAdvance C false strong A qp) + _ ≤ 2 * probQROM (gameAdvance C true strong A qp) + _ + _ + _ :=
    hop G (A := fun _ => A.run) (fun _ pk => (hA pk).1 _) hp (fun _ => hU) k1 hK h.2.1 h.2.2
  rw [advance_eq_treeReal G.ok, ← real_eq_advance hA] at a
  have ar : ∀ {p r i x y z : Rat}, p + 2 * α ≤ 2 * r + x + y + z → r ≤ i + α → p ≤ 2 * i + x + y + z := by clear a h; grind
  exact ar a (gap h.1)

theorem zeta_le (s T b) (q : Nat) :
    131072 * zeta (faest s T b) q ≤ ((q : Rat) + 1) * ((q : Rat) + 1) * (1 / 2 ^ (faest s T b).P.lam) := by
  have : ∀ x a D u : Rat, 131072 * (a / D) ≤ u → 131072 * (a * x ^ 2 / D) ≤ x * x * u := fun x a D u h => by
    have := Rat.mul_le_mul_of_nonneg_left h (sq_pos x)
    simp only [Rat.div_def] at this ⊢; generalize D⁻¹ = E at *; clear h; grind
  refine this _ _ _ _ ?_
  rw [show (faest s T b).P = s.params from rfl]; clear T; cases s <;> decide +kernel

theorem last {r I e c P prg b1 b2 z l u n x y t : Rat} (hr : r ≤ 2 * I + u + x + t) (hx : x ≤ y) (hy : 11 * (y + n) ≤ z / 16)
    (h : I ≤ e + c * ((1 + 1 / 1024) * P + prg)) (he : e ≤ n + 524288 * u)
    (hP : P ≤ b1 + b2 + 15 * (z / 16)) (c0 : 0 ≤ c) (hc : c ≤ 216 / 10 * l) (hl : 128 ≤ l) (hb : 0 ≤ b1 + b2) (hg : 0 ≤ prg)
    (hu : 0 ≤ u) (hn : 0 ≤ n) (hZ : 11 * (1089 * u + n) ≤ z / 16) : r ≤ 44 * l * (prg + b1 + b2 + z) + t := by
  have Z0 : 0 ≤ z := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_left (show (1 + 1 / 1024) * P + prg ≤ (1 + 1 / 1024) * (prg + b1 + b2 + 15 / 16 * z) by grind) c0
  have h2 := Rat.mul_le_mul_of_nonneg_right hc (show 0 ≤ prg + b1 + b2 + 15 / 16 * z by grind)
  have := Rat.mul_le_mul_of_nonneg_right hl Z0
  have := Rat.mul_le_mul_of_nonneg_right hl hb
  have := Rat.mul_le_mul_of_nonneg_right hl hg
  grind

theorem big {r l k z n t : Rat} (_ : r ≤ 1) (hl : 128 ≤ l) (_ : 0 ≤ k) (_ : 11 * (1 + n) ≤ z / 16) (_ : 0 ≤ n) (_ : 0 ≤ t) :
    r ≤ 44 * l * (k + z) + t := by
  have := Rat.mul_le_mul_of_nonneg_right hl (show 0 ≤ k + z by grind); grind

theorem e1 (a x d : Rat) : a * x / d = a / d * x := by simp only [Rat.div_def]; rw [Rat.mul_assoc, Rat.mul_comm x, ← Rat.mul_assoc]
theorem e2 (n D : Rat) : (n + 2 ^ 19) / D = n * (1 / D) + 524288 * (1 / D) := by simp only [Rat.div_def, Rat.one_mul, Rat.add_mul]; rfl
theorem e3 (t x D : Rat) : 15 * t * x / D = 15 * (16 * t * x / D / 16) := by simp only [Rat.div_def]; grind

end Final
open Final

theorem unforgeable : Unforgeable := fun s T b strong hT hW A q qp hA hp hI hU K k1 hK α h => by
  have F := facts s T b
  have G := good s T b hT hW hI
  have hN := fun hq => pNoKey_le s T b hT hA hq hp strong
  have hG : _ ≤ _ / (2 : Rat) ^ (faest s T b).P.lam := epsGate_le s T b hp
  have hρ := qRho_lt s T b (η := 1 / 2 ^ 10) (by decide +kernel) (by decide +kernel)
  have hζ := zeta_le s T b q
  dsimp only at hN
  show probQROM ((faest s T b).qPreGame strong A) ≤ bound (faest s T b) strong A q qp K α
  generalize faest s T b = C at *
  have n0 := Rat.mul_nonneg (Rat.natCast_nonneg (a := qp)) F.u
  have q0 : (0 : Rat) ≤ q := Rat.natCast_nonneg
  by_cases hq : q ≤ 2 ^ (C.P.lam / 2)
  case neg =>
    have hs := stat_ge F q qp (x := (2 ^ (C.P.lam / 2) : Nat)) Rat.natCast_nonneg (by
      have := Rat.natCast_le_natCast.2 (show 2 ^ (C.P.lam / 2) ≤ q + 33 by omega); simpa using this)
    rw [F.root] at hs
    exact big (probQROM_le_one _) F.lam (keyTerms_nonneg ..) hs n0
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (pow_two_nonneg _)) (Rat.le_trans (max0 _).1 h.1))
  have hJ := treeIdeal_le G.ok strong A qp (by decide +kernel) hρ
  have hZ := stat_ge F q qp (x := 33) (by decide) (by simpa using Rat.add_le_add_right (c := 33).2 q0)
  have hN := hN hq
  rw [e1 (16 * _ / 3)] at hJ; rw [e2] at hG; rw [e3] at hN
  rw [show (33 * 33 : Rat) = 1089 by decide +kernel] at hZ
  exact last (z := stat C q qp) (to_ideal G hA hp hU k1 hK h) hζ
    (stat_ge F q qp (Rat.add_nonneg q0 (by decide)) (Rat.add_le_add_left.2 (by decide))) hJ hG hN F.iso.1 F.iso.2 F.lam
    (Rat.add_nonneg (ite_nn _ (probQROM_nonneg _)) (ite_nn _ (probQROM_nonneg _))) (max0 _).1 F.u n0 hZ

theorem threshold : Threshold := by
  intro s T b n t f r hn G E hc hs A q hA hT hW hI hU h0 K k1 hK F strong Q α hQ B h
  have hB := Static.QLift.bounded E hA hQ
  rw [h0] at hB
  exact Rat.le_trans (Static.qToPreROM s T b n t f r hn E hc hs A q hA F strong) (Rat.add_le_add_right.2
    (unforgeable s T b strong hT hW _ _ _ hB (Nat.le_trans hK (Nat.pow_le_pow_right (by decide) k1)) hI (Total.static E hU) K k1 hK α h))

theorem Final.stat_mono (C : Ctx) (q) {n n' : Nat} (h : n ≤ n') : stat C q n ≤ stat C q n' :=
  div_le_div_right' (Rat.pow_nonneg (by decide)) (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2 (Rat.natCast_le_natCast.2 h))
    (Rat.mul_nonneg (by decide) Rat.natCast_nonneg))

theorem numbers : Numbers := fun s T b strong hT hW A q qp hA hp hI hU hq g => by
  obtain ⟨hk, ht⟩ := g
  refine Rat.le_trans (unforgeable s T b strong hT hW A q qp hA hp hI hU 64 (Nat.le_refl _) hp _ ht) ?_
  refine Rat.le_trans (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans (Rat.add_le_add_right.2 hk) (Rat.add_le_add_left.2 (stat_mono _ q hp))) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg))) ?_
  simp only [stat, show (faest s T b).P = s.params from rfl, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq ⊢
  clear hk ht hU hA hp A hT hW hI T
  rcases hq with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> revert e <;> cases s <;> decide +kernel

theorem thresholdNumbers : ThresholdNumbers := by
  intro s T b m t f r hn G E hc hs A q hA F strong h n hT hW hI hU e hq hF g
  obtain ⟨hk, ht⟩ := g
  subst e
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
  refine Rat.le_trans (threshold s T b m t f r hn E hc hs A _ hA hT hW hI hU rfl 64 (Nat.le_refl _)
    (by show n ≤ _; rcases hq with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> omega) F strong (h + 3 * n) _
    (fun t => by simp only [Static.qReduction]; split <;> split <;> omega) ht) ?_
  refine Rat.le_trans (Rat.add_le_add_left.2 (Rat.add_le_add_right.2 hF)) (Rat.le_trans (Rat.add_le_add_right.2 (Rat.add_le_add_right.2
    (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.2 hk) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)))) ?_)
  simp only [G, stat, Static.epsQuantum, show (faest s T b).P = s.params from rfl] at hq ⊢
  clear hF hk ht hU hA hT hW hI F A hs hc E G T hn
  rcases hq with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;> revert e <;> cases s <;> decide +kernel

end Faest.Tight
