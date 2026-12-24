import Potluck.Spec.Levels
import Potluck.Main
import Faest.Proof.Levels
/-! The bounds of `Potluck/Spec/Levels.lean`. -/
namespace Faest.Levels
open Prog hiding pure bind
open Ctx

def preStat (C : Ctx) (strong : Bool) (Q n : Nat) : Rat := Single.stat C strong (fun _ => Q) n 0

theorem check_pre (s T b strong) : check s (faest s T b) (num (faest s T b) strong (preStat (faest s T b) strong)) := by
  show check s (faest s (T0 _) false) (num (faest s (T0 _) false) strong (preStat (faest s (T0 _) false) strong))
  clear T; cases strong <;> cases s <;> decide +kernel

theorem pre_gen (s T b) (hT : (faest s T b).TablesOK) {A q qs qp} (hA : (faest s T b).PreBounded A q qs qp)
    (hs : s.params.tau * (qs + qp) * (faest s T b).muBlocks ^ 2 < 2 ^ 128) (strong m) :
    let C := faest s T b
    probROM (C.preGame strong A) ≤ gen C (Single.treeAdv C strong A) (qs + qp)
      (C.advOW (Single.inverter C strong A) + Single.binding C strong A + Single.stat C strong q qs qp) m := by
  cases m
  · exact preUnforgeable s T b strong hT A q qs qp hA _ (eta_nn _)
  · exact preUnforgeableMU s T b strong hT A q qs qp hA _ (eta_nn _)
  · exact preUnforgeablePRP s T b strong hT A q qs qp hA _ (eta_nn _) hs

theorem stat_le {C : Ctx} {strong Q qs qp} : Single.stat C strong (fun _ => Q) qs qp ≤ preStat C strong Q (qs + qp) := by
  refine add Rat.le_refl (div (two _) ?_)
  simpa only [Rat.natCast_mul, Rat.natCast_add] using
    cast (Nat.mul_le_mul (Nat.le_add_right qs qp) (Nat.add_le_add_left (Nat.le_add_right qs qp) Q))

theorem bounded_le {C : Ctx} {A q qs qp Q qp'} (h : C.PreBounded A q qs qp) (hq : ∀ t, q t ≤ Q) (hp : qp ≤ qp') :
    C.PreBounded A (fun _ => Q) qs qp' := fun pk => ⟨fun t => ((h pk).1 t).mono (hq t), (h pk).2.1, (h pk).2.2.mono hp⟩

theorem rest_eq {C : Ctx} {V m strong A t Q n} (g : C.PreGeneric V m strong A t n) (hn : n ≤ 2 ^ 64)
    (h1 : ∀ pk, (Single.tested C strong A pk).Always (·.length ≤ keys C Q n)) (h2 : (Single.sprAdv C A).AtMost C.isSprNew n) :
    C.advOW (Single.inverter C strong A) + Single.binding C strong A ≤ rest C V strong t Q n := by
  rw [Single.binding, ← Rat.add_assoc]
  refine add (add (g.2.1 _ h1) ?_) ?_
  · split
    · exact g.2.2.1 ‹_›
    · exact Rat.le_refl
  · split
    · exact g.2.2.2 ‹_› _ hn h2
    · exact Rat.le_refl

/-- In units of `2^-λ`: the key terms, and the sizes of the other counts. -/
theorem rest_generic (s T b strong t Q n) :
    let C := faest s T b
    let w : Rat := C.work t n
    let h : Rat := (Q + 1024 * (n + 1) : Nat)
    rest C C.generic strong t Q n ≤ (16 / 3 * w + 56 / 3 * h) / 2 ^ C.P.lam ∧ 100 * ((n : Rat) + 1) ≤ w ∧ C.total Q t n = w + h := by
  intro C w h
  have a : 100 ≤ C.W ∧ C.P.L ≤ C.W ∧ C.P.nmult ≤ 704 := by
    show let C := faest s (T0 _) false; 100 ≤ C.W ∧ C.P.L ≤ C.W ∧ C.P.nmult ≤ 704
    clear w C T; cases s <;> decide +kernel
  have a1 := Nat.mul_le_mul_left (n + 1) a.1
  have a2 := Nat.mul_le_mul_right (n + 1) a.2.2
  have a3 : C.W ≤ (n + 1) * C.W := Nat.le_mul_of_pos_left _ (by omega)
  have k : (keys C Q n : Rat) ≤ 8 * h := by simpa [h] using cast (show keys C Q n ≤ 8 * (Q + 1024 * (n + 1)) by unfold keys; omega)
  have l : (C.P.L : Rat) ≤ w := cast (by unfold work; omega)
  have z : (0 : Rat) ≤ w := nn
  refine ⟨?_, by simpa [w] using cast (show 100 * (n + 1) ≤ C.work t n by unfold work; omega), ?_⟩
  · have e : rest C C.generic strong t Q n =
        (7 / 3 * (w + keys C Q n) + (if C.P.em then w + C.P.L else 0) + if strong then w else 0) / 2 ^ C.P.lam := by
      simp only [rest, generic, Rat.natCast_add, w, Rat.div_def]
      generalize ((2 : Rat) ^ C.P.lam)⁻¹ = u
      split <;> split <;> grind
    rw [e]
    refine div (two _) ?_
    clear e a a1 a2 a3
    split <;> split <;> grind
  · rw [← Rat.natCast_add]; congr 1; simp only [total, work, Nat.mul_add]; omega

theorem lin_tree (s T b strong t Q n) {c c' : Rat} (hc : (1 + 1 / 2 ^ 10) * (56 / 3 + c) ≤ c') :
    let C := faest s T b
    shape C n (hid C C.generic t n .tree) (rest C C.generic strong t Q n + c * (Q + 1024 * (n + 1) : Nat) / 2 ^ C.P.lam) .tree ≤
      C.weighted c' Q t n := by
  intro C
  obtain ⟨h1, h2, h3⟩ := rest_generic s T b strong t Q n
  refine Rat.le_trans (add Rat.le_refl (mul (by decide +kernel) (add h1 Rat.le_refl))) ?_
  have z := @nn (Q + 1024 * (n + 1))
  have y := @nn (C.work t n)
  have x := Rat.mul_le_mul_of_nonneg_right hc z
  show (4.02 * (C.work t n : Rat) + n + 1) / _ + _ ≤ (c' * (Q + 1024 * (n + 1) : Nat) + 10 * (C.work t n : Rat)) / _
  rw [show (4.02 : Rat) = 402 / 100 by decide +kernel]
  rw [show (1 + 1 / 2 ^ 10 : Rat) = 1025 / 1024 by decide +kernel] at *
  clear h1 h3 hc
  generalize ((Q + 1024 * (n + 1) : Nat) : Rat) = h at *
  generalize (C.work t n : Rat) = w at *
  have := div (two C.P.lam) (show 402 / 100 * w + n + 1 + 1025 / 1024 * (16 / 3 * w + 56 / 3 * h + c * h) ≤ c' * h + 10 * w by grind)
  refine Rat.le_trans (show _ ≤ _ from ?_) this
  clear this x
  simp only [Rat.div_def _ (2 ^ _)]
  generalize ((2 : Rat) ^ C.P.lam)⁻¹ = u
  grind

theorem weighted_le (s T b t Q n) {c : Rat} (h10 : 10 ≤ c) :
    let C := faest s T b
    C.weighted c Q t n ≤ c * C.total Q t n / 2 ^ C.P.lam := by
  intro C
  have v := Rat.mul_le_mul_of_nonneg_right h10 (@nn (C.work t n))
  rw [(rest_generic s T b false t Q n).2.2]
  show (c * (Q + 1024 * (n + 1) : Nat) + 10 * (C.work t n : Rat)) / _ ≤ _
  exact div (two _) (by grind)

theorem lin_prp (s T b strong t Q n) (hn : n ≤ 2 ^ 64) {c c' : Rat} (hc : 56 / 3 + c ≤ c') (h10 : 10 ≤ c') (c0 : 0 ≤ c) :
    let C := faest s T b
    shape C n (hid C C.generic t n .prp) (rest C C.generic strong t Q n + c * (Q + 1024 * (n + 1) : Nat) / 2 ^ C.P.lam) .prp ≤
      (1 + 1 / 2 ^ 40) * (c' + (C.nh * C.P.tau * n : Nat)) * C.total Q t n / 2 ^ C.P.lam := by
  intro C
  obtain ⟨h1, h2, h3⟩ := rest_generic s T b strong t Q n
  obtain ⟨-, -, -, -, s1, s2⟩ := statNumbers s T b
  have le : C.P.tau * n * C.muBlocks ^ 2 ≤ C.P.tau * 2 ^ 64 * C.muBlocks ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn)
  have r0 := renyi_nn (Nat.lt_of_le_of_lt le s1)
  have r1 : C.renyi n ≤ C.renyi (2 ^ 64) := by
    have a := div (two 128) (cast le)
    have b := div (two 128) (cast (show C.P.tau * 2 ^ 64 * C.muBlocks ^ 2 + 1 ≤ 2 ^ 128 from s1))
    rw [show ((2 ^ 128 : Nat) : Rat) / 2 ^ 128 = 1 by decide +kernel, Rat.natCast_add, Rat.div_def, Rat.add_mul, ← Rat.div_def] at b
    have key {x y z : Rat} (a : x ≤ y) (b : y + z ≤ 1) (c : 0 < z) : 1 / (1 - x) ≤ 1 / (1 - y) :=
      div2 (by decide) Rat.le_refl (by grind) (by grind)
    exact key a b (by decide +kernel)
  have r2 := Rat.le_trans (pow_le_pow_of_le r0 r1 C.nh) s2
  have z := @nn (Q + 1024 * (n + 1))
  have y := @nn (C.work t n)
  have x := Rat.mul_le_mul_of_nonneg_right hc z
  have v := Rat.mul_le_mul_of_nonneg_right h10 y
  have k := Rat.mul_nonneg (@nn (C.nh * C.P.tau * n)) z
  have j := Rat.mul_nonneg (@nn (C.nh * C.P.tau * n)) y
  have i := Rat.mul_nonneg c0 z
  refine Rat.le_trans (mul (Rat.pow_nonneg r0) (add (add h1 Rat.le_refl) Rat.le_refl)) ?_
  rw [h3]
  have e : (16 / 3 * (C.work t n : Rat) + 56 / 3 * (Q + 1024 * (n + 1) : Nat)) / 2 ^ C.P.lam + c * (Q + 1024 * (n + 1) : Nat) / 2 ^ C.P.lam
      + C.nh * ((C.P.tau * n : Nat) * hid C C.generic t n .prp) = (16 / 3 * (C.work t n : Rat) + 56 / 3 * (Q + 1024 * (n + 1) : Nat)
      + c * (Q + 1024 * (n + 1) : Nat) + (C.nh * C.P.tau * n : Nat) * (C.work t n : Rat)) / 2 ^ C.P.lam := by
    show _ + _ * (_ * ((C.work t n : Rat) / 2 ^ C.P.lam)) = _
    simp only [Rat.div_def _ (2 ^ _), Rat.natCast_mul]
    generalize ((2 : Rat) ^ C.P.lam)⁻¹ = u
    clear r0 r1 r2 h1 h2 h3 s1 s2 le x v k j i; grind
  rw [e, Rat.mul_assoc, Rat.div_def (_ * _) (2 ^ _), Rat.mul_assoc, ← Rat.div_def]
  clear e h1 h3 r1 s1 s2 le hn
  generalize ((Q + 1024 * (n + 1) : Nat) : Rat) = h at *
  generalize (C.work t n : Rat) = w at *
  generalize ((C.nh * C.P.tau * n : Nat) : Rat) = g at *
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right r2 (rat_div_nn (by clear r0 r2; grind) (Rat.le_of_lt (two _))))
    (mul (by decide +kernel) (div (two _) (by clear r0 r2; grind)))

theorem side64 (s T b) {n} (hn : n ≤ 2 ^ 64) : s.params.tau * n * (faest s T b).muBlocks ^ 2 < 2 ^ 128 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn)) (statNumbers s T b).2.2.2.2.1

end Levels
open Levels

theorem preConcrete : PreConcrete := by
  intro s T b strong hT A q qs qp hA _ _ Q hq
  refine levels (check_pre s T b strong) fun m Q' n' hQ hn h64 hs g => ?_
  obtain ⟨qp', rfl, hp⟩ : ∃ x, n' = qs + x ∧ qp ≤ x := ⟨n' - qs, by omega, by omega⟩
  have big := bounded_le hA (fun t => Nat.le_trans (hq t) hQ) hp
  have r := preResources s T b strong hT _ _ _ _ big 0 Rat.le_refl
  refine Rat.le_trans (pre_gen s T b hT big hs.1 strong m)
    (gen_le g.1 h64 r.1 r.2.1 (fun l => (r.2.2.2.1 l).1) hs.1 (hid_le hQ) (add ?_ stat_le))
  rw [Single.binding, ← Rat.add_assoc]
  exact rest_le hQ hn h64 hs g.2.1 g.2.2 (fun pk => (r.2.2.2.2.1 pk).2) r.2.2.2.2.2.2.1

theorem preLinear : PreLinear := by
  intro s T b strong hT A q qs qp hA _ _ Q t hq n c hn
  have big := bounded_le hA hq (Nat.le_refl _)
  have r := preResources s T b strong hT _ _ _ _ big 0 Rat.le_refl
  have hs := side64 s T b hn
  let c0 : Rat := if s.params.em then 9 else 25
  have hc : (1 + 1 / 2 ^ 10) * (56 / 3 + c0) ≤ c ∧ 10 ≤ c ∧ 56 / 3 + c0 ≤ c ∧ 0 ≤ c0 := by
    show (1 + 1 / 2 ^ 10) * (56 / 3 + c0) ≤ (if s.params.em then 28 else 44) ∧ 10 ≤ (if s.params.em then 28 else 44 : Rat) ∧
      56 / 3 + c0 ≤ (if s.params.em then 28 else 44) ∧ 0 ≤ c0
    unfold c0; cases s.params.em <;> decide +kernel
  rcases Rat.le_total (a := c0 * (Q + 1024 * (qs + qp + 1) : Nat)) (b := 2 ^ s.params.lam) with small | large
  · have st := Closed.closed s T b strong (fun _ => Q) qs qp Q c0 hn (fun _ => Nat.le_refl _) (.inl rfl) small
    have k (m) (g : (faest s T b).PreGeneric (faest s T b).generic m strong A t n) := Rat.le_trans (pre_gen s T b hT big hs strong m)
      (gen_le g.1 hn r.1 r.2.1 (fun l => (r.2.2.2.1 l).1) hs Rat.le_refl
        (add (rest_eq g hn (fun pk => (r.2.2.2.2.1 pk).2) r.2.2.2.2.2.2.1) st))
    exact ⟨fun g => ⟨Rat.le_trans (k _ g) (lin_tree s T b strong t Q n hc.1), weighted_le s T b t Q n hc.2.1⟩,
      fun g => Rat.le_trans (k _ g) (lin_prp s T b strong t Q n hn hc.2.2.1 hc.2.1 hc.2.2.2)⟩
  · have one {x : Rat} (h : c0 ≤ x) : probROM ((faest s T b).preGame strong A) ≤ x * (faest s T b).total Q t n / 2 ^ s.params.lam := by
      have a := div (two s.params.lam) (Rat.le_trans large (Rat.le_trans (mul hc.2.2.2 (cast (show _ ≤ (faest s T b).total Q t n by
        simp only [Ctx.total, Nat.mul_add, n]; omega))) (Rat.mul_le_mul_of_nonneg_right h nn)))
      rw [Rat.div_def, Rat.mul_inv_cancel _ (Rat.ne_of_gt (two _))] at a
      exact Rat.le_trans (Closed.probROM_le_one _) a
    have := @nn ((faest s T b).nh * (faest s T b).P.tau * n)
    refine ⟨fun _ => ⟨Rat.le_trans (Closed.probROM_le_one _) ?_, weighted_le s T b t Q n hc.2.1⟩, fun _ => one ?_⟩
    · have z := @nn (Q + 1024 * (qs + qp + 1))
      have y := @nn ((faest s T b).work t n)
      have x := Rat.mul_le_mul_of_nonneg_right (show c0 ≤ c by clear one large; grind) z
      have a := div (two s.params.lam) (show (2 : Rat) ^ s.params.lam ≤
        c * (Q + 1024 * (qs + qp + 1) : Nat) + 10 * ((faest s T b).work t n : Rat) by clear one; grind)
      rw [Rat.div_def, Rat.mul_inv_cancel _ (Rat.ne_of_gt (two _))] at a
      exact a
    rw [show (1 + 1 / 2 ^ 40 : Rat) = 1099511627777 / 1099511627776 by decide +kernel]
    clear one large; grind

theorem thresholdLinear : ThresholdLinear := by
  intro s T b n' t' f rec hf hn' G A q hA strong Q t n r c hT hn hq hp g
  have big := bounded_le (thresholdResources s T b n' t' f rec hf hn' A q hA).1 (Compose.qReduction_le hq) (Nat.le_refl _)
  have R := preResources s T b strong hT _ _ _ _ big 0 Rat.le_refl
  have h : probROM (G.game strong A) ≤ G.C.weighted c (Q + r) t n := by
    have a := thresholdUnforgeable s T b n' t' f rec hf hn' A q hA strong Q _ hT hn hq hp (eta_nn .tree)
    refine Rat.le_trans a (Rat.le_trans (gen_le (m := .tree) g.1 hn R.1 R.2.1 (fun l => (R.2.2.2.1 l).1) (side64 s T b hn) Rat.le_refl
      (add (rest_eq g hn (fun pk => (R.2.2.2.2.1 pk).2) R.2.2.2.2.2.2.1) Rat.le_refl)) (lin_tree s T b strong t (Q + r) n ?_))
    unfold c; cases G.C.P.em <;> decide +kernel
  have h' : G.C.weighted c (Q + r) t n ≤ c * G.C.total (Q + r) t n / 2 ^ G.C.P.lam :=
    weighted_le s T b t (Q + r) n (by unfold c; cases G.C.P.em <;> decide +kernel)
  refine ⟨h, h', fun em l h2 h3 => ?_⟩
  have w : (faest s T b).W ≤ 2 ^ 21 := by
    show (faest s (T0 _) false).W ≤ _
    clear h h' g R big hT hA A c em l hn' G T; cases s <;> decide +kernel
  have e : c = 30 := by unfold c; rw [em]; rfl
  refine ⟨fun h1 => Rat.le_trans h (Rat.le_trans h' ?_), fun h1 h1' => Rat.le_trans h ?_⟩
  · have := Nat.mul_le_mul (Nat.add_le_add_right h2 1) (Nat.add_le_add_left w (2 ^ 10))
    rw [e, l]
    refine Rat.le_trans (div (two _) (mul (by decide) (cast (b := 2 ^ 80 + 2 ^ 65) (by show Q + r + t + (n + 1) * (2 ^ 10 + (faest s T b).W) ≤ _; omega)))) ?_
    decide +kernel
  · have := Nat.mul_le_mul (Nat.add_le_add_right h2 1) w
    unfold Ctx.weighted
    rw [e, l]
    refine Rat.le_trans (div (two _) (add (mul (by decide) (cast (b := 2 ^ 80 + 2 ^ 65) (by omega)))
      (mul (by decide) (cast (b := 2 ^ 80 + 2 ^ 65) (by show t + (n + 1) * (faest s T b).W ≤ _; omega))))) ?_
    decide +kernel

end Faest
