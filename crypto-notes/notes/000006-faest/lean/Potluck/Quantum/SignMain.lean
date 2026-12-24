import Potluck.Quantum.SignPre
import Potluck.Quantum.SignRho
import Potluck.Quantum.SignGuard
import Potluck.Quantum.SignWatch
import Potluck.Quantum.SignReprog
import Potluck.Quantum.SignLeaf
import Potluck.Quantum.SignLast
import Potluck.Tight.EarlyClash
/-! The theorems of `Potluck/Spec/QuantumSign.lean`. -/
namespace Faest
namespace Quantum.Sign
open Final
variable {C : Ctx} {strong : Bool} {q q3 qrep qs qp n : Nat} {E r t : Rat}

/-- `E` bounds the real tree by the ideal one. -/
def Bridges (C : Ctx) (strong : Bool) (B : C.QPreForger) (n : Nat) (E : Rat) : Prop :=
  0 ≤ E ∧ probQROM ((treeAdv C strong B n).lift C.treeReal) ≤ (1 + 1 / 1024) * probQROM ((treeAdv C strong B n).lift C.treeIdeal) + E

theorem bridges (F : Facts C) (hP : Ctx.ParamsOK C.P) {B} (hn : n ≤ 2 ^ 64) (h : E ∈ treeTerms C strong B n) : Bridges C strong B n E := by
  simp only [treeTerms, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · have : ∀ r i : Rat, r ≤ (1 + 1 / 1024) * i + max 0 (r - (1 + 1 / 2 ^ 10) * i) := fun r i => by
      have := (max0 (r - (1 + 1 / 2 ^ 10) * i)).2; grind
    exact ⟨(max0 _).1, this _ _⟩
  have hx := Nat.le_trans (Nat.mul_le_mul_right (C.muBlocks ^ 2) (Nat.mul_le_mul_left C.P.tau hn)) F.blocks
  have ht := Ctx.qtree_le_prp hP (Res.tree_calls strong B n) (η := 0) Rat.le_refl (by omega)
  have r := ratio_le (Rat.le_trans (div_le_div_right' (c := 2 ^ 128) (by decide +kernel) (Rat.natCast_le_natCast.2 hx))
    (show ((2 ^ 100 : Nat) : Rat) / 2 ^ 128 ≤ 1 / 2 ^ 28 by decide +kernel))
  have one : ∀ n : Nat, (1 + 0 : Rat) ^ n = 1 := fun n => by induction n <;> simp_all [Rat.pow_succ, Rat.add_zero]
  rw [one, Rat.one_mul] at ht
  have fac : C.renyi n ^ C.nh ≤ _ := Rat.le_trans (pow_mono r.1 r.2 _) F.levels
  unfold Bridges
  generalize hS : Ctx.sumTo C.nh _ = S at ht ⊢
  have S0 : 0 ≤ S := by
    rw [← hS]; simp only [sumTo_eq]; exact lsum_nonneg fun _ _ => lsum_nonneg fun _ _ => (max0 _).1
  have ht := Rat.le_trans ht (Rat.mul_le_mul_of_nonneg_right fac (Rat.add_nonneg (probQROM_nonneg _) S0))
  have a : ∀ r i : Rat, r ≤ (1 + 1 / 2 ^ 10) * (i + S) → r ≤ (1 + 1 / 1024) * i + 3 / 2 * S := by clear hS r fac one hx; grind
  exact ⟨Rat.mul_nonneg (by decide +kernel) S0, a _ _ ht⟩

theorem arith_two {g I E e c P prg b Z l} (hE : g ≤ (1 + 1 / 1024) * I + E) (h : I ≤ e + c * ((1 + 1 / 1024) * P + prg))
    (hP : P ≤ b + 15 * Z) (c0 : 0 ≤ c) (hc : c ≤ 216 / 10 * l) (hb : 0 ≤ b) (hg : 0 ≤ prg) (Z0 : 0 ≤ Z) (l0 : 0 ≤ l) (e0 : (0 : Rat) ≤ e) :
    g ≤ 217 / 10 * (l * (prg + b + 15 * Z)) + 2 * e + E := by
  have h1 := Rat.mul_le_mul_of_nonneg_left (show (1 + 1 / 1024) * P + prg ≤ (1 + 1 / 1024) * (prg + b + 15 * Z) by grind) c0
  have h2 := Rat.mul_le_mul_of_nonneg_right hc (show 0 ≤ prg + b + 15 * Z by grind)
  have := Rat.mul_nonneg l0 (show 0 ≤ prg + b + 15 * Z by grind)
  grind

theorem stat_nonneg (F : Facts C) (q n) : 0 ≤ stat C q n / 16 := by
  have := stat_ge F q n (x := 0) Rat.le_refl (by have := Rat.natCast_nonneg (a := q); grind)
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) F.u
  grind

/-- Game 2. -/
theorem game_two (s T b) (hT : (faest s T b).TablesOK) {B} (hB : (faest s T b).QPreBounded B q 0 n) (hn : n ≤ 2 ^ 64)
    (hq : q ≤ 2 ^ ((faest s T b).P.lam / 2)) (hE : Bridges (faest s T b) strong B n E) :
    probQROM (gameAdvance _ true strong B n) ≤ 217 / 10 * ((faest s T b).P.lam * (keyTerms _ strong B n + 15 * (stat (faest s T b) q n / 16)))
      + 2 * (n * (1 / 2 ^ (faest s T b).P.lam) + 524288 * (1 / 2 ^ (faest s T b).P.lam)) + E := by
  have F := facts s T b
  have hC := faest_OK s T b hT
  have hN := pNoKey_le s T b hT hB hq hn strong
  have hG : _ ≤ _ / (2 : Rat) ^ (faest s T b).P.lam := epsGate_le s T b hn
  have hρ := qRho_lt s T b (η := 1 / 2 ^ 10) (by decide +kernel) (by decide +kernel)
  dsimp only at hN
  generalize faest s T b = C at *
  have hI := treeIdeal_le hC strong B n (by decide +kernel) hρ
  have e1 : ∀ a x d : Rat, a * x / d = a / d * x := fun a x d => by simp only [Rat.div_def]; rw [Rat.mul_assoc, Rat.mul_comm x, ← Rat.mul_assoc]
  have e2 : ∀ n D : Rat, (n + 2 ^ 19) / D = n * (1 / D) + 524288 * (1 / D) := fun n D => by
    simp only [Rat.div_def, Rat.one_mul, Rat.add_mul]; rfl
  have e3 : ∀ t x D : Rat, 15 * t * x / D = 15 * (16 * t * x / D / 16) := fun t x D => by
    clear hI hN hG hE hρ hq e1 e2; simp only [Rat.div_def]; grind
  rw [e1 (16 * _ / 3), show (1 : Rat) / 2 ^ 10 = 1 / 1024 by decide +kernel] at hI; rw [e2] at hG; rw [e3] at hN
  rw [advance_eq_treeReal hC, keyTerms, Rat.add_assoc (C.advQPrg ..), show (1 : Rat) / 2 ^ 10 = 1 / 1024 by decide +kernel]
  have iso := F.iso
  rw [show (1 : Rat) / 2 ^ 10 = 1 / 1024 by decide +kernel] at iso
  exact arith_two hE.2 (Rat.le_trans hI (Rat.add_le_add_right.2 hG)) hN iso.1 iso.2
    (Rat.add_nonneg (ite_nn _ (probQROM_nonneg _)) (ite_nn _ (probQROM_nonneg _))) (max0 _).1 (stat_nonneg F q n) Rat.natCast_nonneg
    (Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg F.u) (Rat.mul_nonneg (by decide) F.u))

theorem root_arith {l r x v s m : Rat} (l0 : 0 < l) (l1 : l ≤ 1) (r0 : 0 ≤ r) (x0 : 0 ≤ x) (h : (x + 1) * l ≤ r ^ 2) (v0 : 0 < v)
    (s0 : 0 ≤ s) (m1 : m * v ≤ 1) : ∃ e, 0 < e ∧ 66 * s * (2 * l * (v * v) / e + e * x) + s * (m * (2 * l * (v * v))) ≤ 190 * (s * r * v) := by
  have xl := Rat.mul_nonneg x0 (Rat.le_of_lt l0)
  have lr : l ≤ r := Rat.not_lt.1 fun c => by
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (Rat.le_of_lt c) l1) r0; grind
  have rp : 0 < r := by grind
  have x1 : 0 < x + 1 := by grind
  have i0 := Rat.inv_pos.2 x1
  have ie := Rat.mul_inv_cancel (x + 1) (Rat.ne_of_gt x1)
  generalize (x + 1)⁻¹ = i at i0 ie
  have e0 : 0 < 3 / 2 * r * v * i := Rat.mul_pos (Rat.mul_pos (by grind) v0) i0
  refine ⟨_, e0, ?_⟩
  have rv := Rat.mul_pos rp v0
  have a : 2 * l * (v * v) / (3 / 2 * r * v * i) ≤ 4 / 3 * (r * v) := by
    have k : 2 * l * (v * v) ≤ 4 / 3 * (r * v) * (3 / 2 * r * v * i) := by
      have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.mul_pos i0 (Rat.mul_pos v0 v0)))
      rw [show (x + 1) * l * (i * (v * v)) = (x + 1) * i * (l * (v * v)) by clear this; grind, ie] at this
      rw [show 4 / 3 * (r * v) * (3 / 2 * r * v * i) = 2 * (r ^ 2 * (i * (v * v))) by clear this; grind]
      grind
    have := Rat.mul_le_mul_of_nonneg_right k (Rat.le_of_lt (Rat.inv_pos.2 e0))
    rwa [Rat.mul_assoc _ (3 / 2 * r * v * i), Rat.mul_inv_cancel _ (Rat.ne_of_gt e0), Rat.mul_one] at this
  have b : 3 / 2 * r * v * i * x ≤ 3 / 2 * (r * v) := by
    have := Rat.mul_pos rv i0
    have : r * v * ((x + 1) * i) = r * v := by rw [ie, Rat.mul_one]
    grind
  have c : m * (2 * l * (v * v)) ≤ 2 * (r * v) := by
    have := Rat.mul_le_mul_of_nonneg_right m1 (Rat.le_of_lt (Rat.mul_pos l0 v0))
    have := Rat.mul_le_mul_of_nonneg_right lr (Rat.le_of_lt v0)
    grind
  generalize 2 * l * (v * v) / _ = y at a
  have := Rat.mul_le_mul_of_nonneg_left (show 66 * (y + 3 / 2 * r * v * i * x) + m * (2 * l * (v * v)) ≤ 190 * (r * v) by grind) s0
  grind

theorem cast_le {a : Nat} (h : a ≤ 2 ^ 64) : (a : Rat) * (1 / 2 ^ 64) ≤ 1 := by
  have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) (show (0 : Rat) ≤ 1 / 2 ^ 64 by decide +kernel)
  rwa [show ((2 ^ 64 : Nat) : Rat) * (1 / 2 ^ 64) = 1 by decide +kernel] at this

theorem seed_arith {s q u n : Rat} (s0 : 0 ≤ s) (u0 : 0 ≤ u) (h : (s + 1) * u ≤ 1) (sn : s ≤ n) :
    (s + 1) * (260 * q * q + s + 1) * (u * u) ≤ 260 * (q * q * u) + n * u + u := by
  have := Rat.mul_le_mul_of_nonneg_right h (Rat.mul_nonneg (show 0 ≤ 260 * q * q + s + 1 by have := sq_pos q; grind) u0)
  have := Rat.mul_le_mul_of_nonneg_right sn u0
  grind

/-- From the signer with a hidden seed to Game 2, for one key. -/
theorem seeded_le (F : Facts C) (hP : Ctx.ParamsOK C.P) {A : C.QPreForger} (hA : C.QPreBounded A q qs qp) (hn : qp + qs ≤ 2 ^ 64)
    (hr : Root C q r) (k pk) : probQROM (given seeded (guarded strong k pk qp (A.run pk))) ≤
      2145 / 2048 * probQROM (advance C true strong (withoutSign C qp A) (qp + qs) k pk) + (200 * qs * r / 2 ^ 64 +
        (260 * (q * q * (1 / 2 ^ C.P.lam)) + (qp + qs : Nat) * (1 / 2 ^ C.P.lam) + 1 / 2 ^ C.P.lam)) := by
  have lf := leafClash_range (C := C)
  have u0 : (0 : Rat) < 1 / 2 ^ C.P.lam := one_div_pos (Rat.pow_pos (by decide))
  obtain ⟨e, e0, he⟩ := root_arith (v := 1 / 2 ^ 64) (s := qs) (m := (qp + qs : Nat)) (Std.lt_of_lt_of_le u0 lf.1) lf.2 hr.1 Rat.natCast_nonneg hr.2
    (by decide +kernel) Rat.natCast_nonneg (cast_le hn)
  have h1 := seed_hop strong k pk hP (hA pk)
  have h2 := uniform_le_lazy (qp := qp) strong k pk (A.run pk)
  have h3 := reprog_hop strong k pk (hA pk) (c := 2 * leafClash C * (1 / 2 ^ 64 * (1 / 2 ^ 64)))
    (by rw [show (1 : Rat) / 2 ^ 64 * (1 / 2 ^ 64) = (2 ^ 128 : Rat)⁻¹ by decide +kernel]; exact blockClash_le k pk hP) e0
  have h4 := lazy_le_advance strong k pk (hA pk)
  have h5 := seed_arith (q := q) (n := (qp + qs : Nat)) (Rat.natCast_nonneg (a := qs)) F.u (by
    have a : (1 : Rat) / 2 ^ C.P.lam ≤ 1 / 2 ^ 128 := Tight.Early.inv_pow_le hP.lam_ge
    have b : (qs : Rat) + 1 ≤ (2 ^ 64 + 1 : Nat) := by exact_mod_cast (show qs + 1 ≤ 2 ^ 64 + 1 by omega)
    exact Rat.le_trans (mul_le_mul' b a F.u Rat.natCast_nonneg) (by decide +kernel)) (Rat.natCast_le_natCast.2 (by omega))
  rw [Rat.div_def _ (2 ^ (2 * _)), Nat.two_mul, Lean.Grind.Semiring.pow_add, Rat.inv_mul_rev, ← Rat.one_mul (2 ^ C.P.lam : Rat)⁻¹,
    ← Rat.div_def] at h1
  have e2 : 200 * qs * r / 2 ^ 64 = 200 * (qs * r * (1 / 2 ^ 64)) := by simp only [Rat.div_def, Rat.one_mul, Rat.mul_assoc]
  have z := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := qs)) hr.1) (show (0 : Rat) ≤ 1 / 2 ^ 64 by decide +kernel)
  rw [e2]
  have ar : ∀ {a b c d f x y w s s' : Rat}, a ≤ 65 / 64 * b + s → b ≤ c → c ≤ 33 / 32 * d + x + y → d ≤ f → x + y ≤ 190 * w → 0 ≤ w → s ≤ s' →
      a ≤ 2145 / 2048 * f + (200 * w + s') := by clear h1 h2 h3 h4 h5 he e2 z lf; grind
  exact ar h1 h2 h3 h4 he z h5

theorem budget {a g l k Z E x u z n : Rat} (h : a ≤ 2145 / 2048 * g + (x + (260 * (z * z * u) + n * u + u)))
    (hg : g ≤ 217 / 10 * (l * (k + 15 * Z)) + 2 * (n * u + 524288 * u) + E) (hl : 128 ≤ l) (k0 : 0 ≤ k) (E0 : 0 ≤ E) (u0 : 0 ≤ u)
    (z0 : 0 ≤ z) (n0 : 0 ≤ n * u) (hZ : 11 * ((z + 33) * (z + 33) * u + n * u) ≤ Z) :
    a + (41 * n + 2 * (z + 33) ^ 2) * u + 2 * u ≤ 23 * l * (k + 16 * Z) + 17 / 16 * E + x := by
  have := Rat.mul_nonneg z0 u0
  have := Rat.mul_nonneg (sq_pos z) u0
  have Z0 : 0 ≤ Z := by grind
  have := Rat.mul_le_mul_of_nonneg_right hl Z0
  have := Rat.mul_le_mul_of_nonneg_right hl k0
  grind

/-- The same over the keys, with room for digests that meet and for `2^-λ`. -/
theorem seeded_eps (s T b) (hT : (faest s T b).TablesOK) {A} (hA : (faest s T b).QPreBounded A q qs qp) (hn : qp + qs ≤ 2 ^ 64)
    (hq : q ≤ 2 ^ ((faest s T b).P.lam / 2)) (hr : Root (faest s T b) q r) (hE : Bridges _ strong (withoutSign _ qp A) (qp + qs) E) :
    ((faest s T b).keyGen (S := Sig.empty)).expect (fun kp => probQROM (given seeded (guarded strong kp.1 kp.2 qp (A.run kp.2)))) +
      (41 * ((qp + qs : Nat) : Rat) + 2 * ((q : Rat) + 33) ^ 2) * (1 / 2 ^ (faest s T b).P.lam) + 2 * (1 / 2 ^ (faest s T b).P.lam) ≤
      eps _ strong (withoutSign _ qp A) q qs (qp + qs) E r := by
  have F := facts s T b
  have g := game_two s T b hT (without_bounded hA) hn hq hE
  have h := keys_le fun kp _ => seeded_le (strong := strong) F (faest_OK s T b hT).params hA hn hr kp.1 kp.2
  generalize faest s T b = C at *
  rw [gameAdvance, probQROM_keyGen] at g
  have := budget h g F.lam (keyTerms_nonneg ..) hE.1 F.u Rat.natCast_nonneg (Rat.mul_nonneg Rat.natCast_nonneg F.u)
    (stat_ge F q (qp + qs) (Rat.add_nonneg Rat.natCast_nonneg (by decide)) Rat.le_refl)
  rwa [show ∀ x : Rat, 16 * (x / 16) = x by grind] at this

theorem eps_big (F : Facts C) {B} (hq : ¬ q ≤ 2 ^ (C.P.lam / 2)) (E0 : 0 ≤ E) (r0 : 0 ≤ r) : 1 ≤ eps C strong B q qs n E r := by
  have h := stat_ge F q n (x := (2 ^ (C.P.lam / 2) : Nat)) Rat.natCast_nonneg (by
    have := Rat.natCast_le_natCast.2 (show 2 ^ (C.P.lam / 2) ≤ q + 33 by omega); simpa using this)
  rw [F.root] at h
  have big : ∀ {l k z n E p : Rat}, 128 ≤ l → 0 ≤ k → 11 * (1 + n) ≤ z / 16 → 0 ≤ n → 0 ≤ E → 0 ≤ p → 1 ≤ 23 * l * (k + z) + 17 / 16 * E + p := by
    clear h
    intro l k z n E p hl _ _ _ _ _
    have := Rat.mul_le_mul_of_nonneg_right hl (show 0 ≤ k + z by grind); grind
  exact big F.lam (keyTerms_nonneg ..) h (Rat.mul_nonneg Rat.natCast_nonneg F.u) E0
    (step_div_nn (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) r0) (by decide +kernel))

theorem keyed_le_world (A : C.QPreForger) : probQROM (keyed true strong A qp) ≤
    (C.keyGen (S := Sig.empty)).expect fun kp => probQROM (world strong kp.1 kp.2 (realSigner kp.1 kp.2) qp (A.run kp.2)) := by
  exact Rat.le_trans (Std.le_of_eq (probQROM_keyGen (d := A.d) C _)) (Prog.expect_mono _ fun kp => advance_le_world ..)

/-- What both kinds of signing give: a bound for Game 2 of the presignatures, or a bound above 1. -/
def Covered (C : Ctx) (strong : Bool) (R : C.QPreForger) (q qp : Nat) (ε : Rat) : Prop :=
  (q ≤ 2 ^ (C.P.lam / 2) ∧ probQROM (keyed true strong R qp) + 1 / 2 ^ C.P.lam ≤ ε) ∨ 1 ≤ ε

theorem randomised_covered (s T b) (hT : (faest s T b).TablesOK) {A} (hA : (faest s T b).QPreBounded A q qs qp) (hn : qp + qs ≤ 2 ^ 64)
    (h3 : Seeks _ A q3) (hrep : Repeats _ A qrep) (hr : Root (faest s T b) q r) (ht : 0 < t)
    (hE : E ∈ treeTerms _ strong (withoutSign _ qp (remembered _ (randomised _ A))) (qp + qs)) :
    Covered _ strong (remembered _ (randomised _ A)) q qp
      (epsRandomised _ strong (withoutSign _ qp (remembered _ (randomised _ A))) q q3 qrep qs (qp + qs) E r t) := by
  have F := facts s T b
  have hE := bridges F (faest_OK s T b hT).params hn hE
  have hR := remembered_bounded (randomised_bounded hA)
  have z : (0 : Rat) ≤ (1 + 1 / t) * (4 * q3 ^ 2 * qrep / 2 ^ (faest s T b).P.lam) := Rat.mul_nonneg (by have := one_div_pos ht; grind)
    (step_div_nn (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (pow_two_nonneg _)) Rat.natCast_nonneg) (step_two_pow_pos _))
  by_cases hq : q ≤ 2 ^ ((faest s T b).P.lam / 2)
  case neg =>
    have ar : ∀ {e z : Rat}, 1 ≤ e → 0 ≤ z → 1 ≤ (1 + t) * e + z := by
      intro e z h _; have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt ht); clear hE hR hA hr; grind
    exact .inr (ar (eps_big F hq hE.1 hr.1) z)
  have h1 := seeded_eps s T b hT hR hn hq hr hE
  have hS : NoKey.Sizes (faest s T b).P _ _ _ _ := NoKey.sizes s
  have h2 := keys_le (C := faest s T b) fun kp _ => Rat.le_trans (world_le_guarded strong kp.1 kp.2 hS (hR kp.2) hq hn)
    (Rat.le_trans (Rat.add_le_add_right.2 (rho_hop strong kp.1 kp.2 h3 hrep ht)) (Std.le_of_eq (Rat.add_assoc ..)))
  rw [hS.sq] at h2
  have ar : ∀ {a w g z c u e : Rat}, a ≤ w → w ≤ (1 + t) * g + (z + c) → g + c + 2 * u ≤ e → 0 ≤ c → 0 ≤ u → a + u ≤ (1 + t) * e + z := by
    clear h1 h2 hS hE hR hA hr z
    intro a w g z c u e _ _ h c0 u0
    have := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + t by grind)
    have := Rat.mul_nonneg (Rat.le_of_lt ht) c0; have := Rat.mul_nonneg (Rat.le_of_lt ht) u0
    grind
  exact .inl ⟨hq, ar (keyed_le_world _) h2 h1 (Rat.mul_nonneg (Rat.add_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
    (Rat.mul_nonneg (by decide) (pow_two_nonneg _))) F.u) F.u⟩

theorem chosen_covered (s T b) (hT : (faest s T b).TablesOK) {A} (hA : (faest s T b).QPreBounded A q qs qp) (hn : qp + qs ≤ 2 ^ 64)
    (h3 : Seeks _ A q3) (hr : Root (faest s T b) (q + 2 ^ 32) r)
    (hE : E ∈ treeTerms _ strong (withoutSign _ qp (watched _ (remembered _ A))) (qp + qs)) :
    Covered _ strong (remembered _ A) q qp (epsChosen _ strong (withoutSign _ qp (watched _ (remembered _ A))) q q3 qs (qp + qs) E r) := by
  have F := facts s T b
  have hE := bridges F (faest_OK s T b hT).params hn hE
  have hW := watched_bounded (C := faest s T b) (small s).1 (small s).2 (remembered_bounded hA)
  have n0 : (0 : Rat) ≤ q3 := Rat.natCast_nonneg
  by_cases hq : q + 2 ^ 32 ≤ 2 ^ ((faest s T b).P.lam / 2)
  case neg =>
    have ar : ∀ {e n : Rat}, 1 ≤ e → 0 ≤ n → 1 ≤ (n + 1) * e := by
      intro e n h k; have := Rat.mul_le_mul_of_nonneg_left h k; clear hE hW hA hr; grind
    exact .inr (ar (eps_big F hq hE.1 hr.1) n0)
  have h1 := seeded_eps s T b hT hW hn hq hr hE
  have hS : NoKey.Sizes (faest s T b).P _ _ _ _ := NoKey.sizes s
  have a1 : ∀ {a w h g c u n : Rat}, a ≤ (n + 1) * (w + u) → w ≤ h + c → h ≤ g → 0 ≤ n → a ≤ (n + 1) * g + (n + 1) * (c + u) := by
    clear h1 hS hE hW hA hr
    intro a w h g c u n _ _ _ _
    have := Rat.mul_le_mul_of_nonneg_left (show w + u ≤ g + (c + u) by grind) (show 0 ≤ n + 1 by grind); grind
  have h2 := keys_le (C := faest s T b) fun kp hk => a1 (watch_hop (qp := qp) strong s T b hT kp.1 kp.2 (remembered_seeks h3 kp.2) (by omega))
    (world_le_guarded strong kp.1 kp.2 hS (hW kp.2) hq hn) (private_hop strong kp.1 kp.2 hk (remembered_once kp.2 A)) n0
  rw [hS.sq] at h2
  have ar : ∀ {a w g c u e n : Rat}, a ≤ w → w ≤ (n + 1) * g + (n + 1) * (c + u) → g + c + 2 * u ≤ e → 0 ≤ n → 0 ≤ u → a + u ≤ (n + 1) * e := by
    clear h1 h2 hS hE hW hA hr a1
    intro a w g c u e n _ _ h n0 u0
    have := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ n + 1 by grind)
    have := Rat.mul_nonneg n0 u0
    grind
  exact .inl ⟨by omega, ar (keyed_le_world _) h2 h1 n0 F.u⟩

theorem prpSum_nonneg (A : C.QPreForger) : 0 ≤ prpSum C strong A qp := by
  simp only [prpSum, sumTo_eq]
  exact lsum_nonneg fun _ _ => lsum_nonneg fun _ _ => Rat.add_nonneg (max0 _).1 (max0 _).1

theorem finish (s T b) (hT : (faest s T b).TablesOK) (hW : (faest s T b).WtreeInjective) {A : (faest s T b).QPreForger}
    (hA : (faest s T b).QPreBounded A q qs qp) (hn : qp + qs ≤ 2 ^ 64) {ε} (h : Covered _ strong (remembered _ A) q qp ε) :
    probQROM ((faest s T b).qPreGame strong A) ≤ twice qp * ε + 9 * prpSum _ strong (remembered _ A) qp := by
  have u := (facts s T b).u
  have p := prpSum_nonneg (strong := strong) (qp := qp) (remembered _ A)
  have h0 := Rat.le_trans (remembered_le strong A) (real_le_keyed strong (remembered_bounded hA))
  have one := probQROM_le_one ((faest s T b).qPreGame strong A)
  unfold twice
  rcases h with ⟨hq, h⟩ | h
  · split
    · subst qp; rw [keyed_zero] at h0; clear hA hW hT one; grind
    · have := prp_hop strong s T b hT hW (remembered_bounded hA) hn hq
      clear hA hW hT one; grind
  · clear hA hW hT h0; split <;> grind

/-! ### Numbers -/

def rootOf (l q : Nat) : Rat := 3 * 2 ^ (q.log2 / 2 + 2) / 2 ^ (l / 2)

theorem root_of (h : leafClash C ≤ 2 ^ 5 / 2 ^ C.P.lam) (k : ((q : Rat) + 1) * (2 ^ 5 / 2 ^ C.P.lam) ≤ rootOf C.P.lam q ^ 2) :
    Root C q (rootOf C.P.lam q) :=
  ⟨step_div_nn (Rat.mul_nonneg (by decide) (Rat.pow_nonneg (by decide))) (step_two_pow_pos _),
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h (Rat.add_nonneg Rat.natCast_nonneg (by decide))) k⟩

def epsAt (C : Ctx) (q N : Nat) (k E : Rat) : Rat :=
  23 * C.P.lam * (k + stat C q N) + 17 / 16 * E + 200 * N * rootOf C.P.lam q / 2 ^ 64

theorem add_le {a b c e : Rat} (h : a ≤ b) (k : c ≤ e) : a + c ≤ b + e := by grind

theorem eps_le {B N k E'} (hk : keyTerms C strong B n ≤ k) (hE : E ≤ E') (hs : qs ≤ N) (hn : n ≤ N) :
    eps C strong B q qs n E (rootOf C.P.lam q) ≤ epsAt C q N k E' :=
  add_le (add_le (Rat.mul_le_mul_of_nonneg_left (add_le hk (div_le_div_right' (Rat.pow_nonneg (by decide))
      (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2 (Rat.natCast_le_natCast.2 hn)) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg))))
      (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)) (Rat.mul_le_mul_of_nonneg_left hE (by decide +kernel)))
    (div_le_div_right' (by decide +kernel) (Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 hs) (by decide))
      (step_div_nn (Rat.mul_nonneg (by decide) (Rat.pow_nonneg (by decide))) (step_two_pow_pos _))))

theorem randomised_le {B N k E' rep} (ht : 0 < t) (hk : keyTerms C strong B n ≤ k) (hE : E ≤ E') (hs : qs ≤ N) (hn : n ≤ N) (hr : qrep ≤ rep) :
    epsRandomised C strong B q q qrep qs n E (rootOf C.P.lam q) t ≤ (1 + t) * epsAt C q N k E' + (1 + 1 / t) * (4 * q ^ 2 * rep / 2 ^ C.P.lam) :=
  add_le (Rat.mul_le_mul_of_nonneg_left (eps_le hk hE hs hn) (by clear hk hE; grind))
    (Rat.mul_le_mul_of_nonneg_left (div_le_div_right' (Rat.pow_nonneg (by decide)) (Rat.mul_le_mul_of_nonneg_left
      (Rat.natCast_le_natCast.2 hr) (Rat.mul_nonneg (by decide) (pow_two_nonneg _)))) (by have := one_div_pos ht; clear hk hE; grind))

theorem chosen_le {B N k E'} (hk : keyTerms C strong B n ≤ k) (hE : E ≤ E') (hs : qs ≤ N) (hn : n ≤ N) :
    epsChosen C strong B q q qs n E (rootOf C.P.lam (q + 2 ^ 32)) ≤ ((q : Rat) + 1) * epsAt C (q + 2 ^ 32) N k E' :=
  Rat.mul_le_mul_of_nonneg_left (eps_le hk hE hs hn) (Rat.add_nonneg Rat.natCast_nonneg (by decide))

theorem fewer {S : Sig} {m d α} {p p' : S.Q → Bool} (h : ∀ x, p x = true → p' x = true) {B : QProg S m d α} {n}
    (hB : B.AtMost p' (fun _ => false) n) : B.AtMost p (fun _ => false) n := by
  induction B generalizing n with
  | pure a => trivial
  | unif _ k ih => exact fun i => ih i (hB i)
  | gate U _ k ih => exact ih hB
  | measure b k ih => exact fun r => ih r (hB r)
  | qquery x put _ k ih => simp only [QProg.atMost_qquery, QProg.touches_false] at hB ⊢; exact ⟨hB.1, ih hB.2⟩
  | query x k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_query.1 hB
    refine QProg.atMost_query.2 ⟨fun e => a (h x e), fun r => (ih r (b r)).mono ?_⟩
    by_cases e : p x = true
    · simp [e, h x e]
    · rw [ite_eq_right e]; split <;> omega

theorem repeats_all {A : C.QPreForger} (hA : C.QPreBounded A q qs qp) : Repeats C A qs := fun pk msg =>
  fewer (fun x h => by cases x <;> first | rfl | cases h) (hA pk).2.1

theorem generic_nonneg (N p) : 0 ≤ generic C N p :=
  step_div_nn (Rat.add_nonneg (Rat.mul_nonneg (by decide) (pow_two_nonneg _))
    (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (by decide +kernel) Rat.natCast_nonneg))) (step_two_pow_pos _)

theorem sums_le {a a' b b' : Nat} {f : Nat → Nat → Rat} {g : Rat} (g0 : 0 ≤ g) (h : ∀ i < a, ∀ j, f i j ≤ g) (ha : a ≤ a') (hb : b ≤ b') :
    (Ctx.sumTo a fun i => Ctx.sumTo b (f i)) ≤ a' * (b' * g) :=
  Rat.le_trans (cc_sumTo fun i hi => cc_sumTo fun j _ => h i hi j) (mul_le_mul' (Rat.natCast_le_natCast.2 ha)
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hb) g0) (Rat.mul_nonneg Rat.natCast_nonneg g0) Rat.natCast_nonneg)

theorem alone {x e e' : Rat} {A : C.QPreForger} (h : x ≤ twice 0 * e + 9 * prpSum C strong A 0) (k : e ≤ e') : x ≤ e' := by
  rw [show prpSum C strong A 0 = 0 from rfl, show twice 0 = 1 from rfl] at h; grind

theorem both {x e e' p p' : Rat} (h : x ≤ twice qp * e + 9 * p) (k : e ≤ e') (e0 : 0 ≤ e') (hp : p ≤ p') : x ≤ 2 * e' + 9 * p' := by
  unfold twice at h; split at h <;> grind

end Quantum.Sign
open Quantum.Sign

theorem qSignRandomised : QSignRandomised := fun s T b _ hT hW _ _ _ _ hA hn _ _ _ _ h3 hrep hr ht _ hE =>
  finish s T b hT hW (randomised_bounded hA) hn (randomised_covered s T b hT hA hn h3 hrep hr ht hE)

theorem qSignChosen : QSignChosen := fun s T b _ hT hW _ _ _ _ hA hn _ _ h3 hr _ hE =>
  finish s T b hT hW hA hn (chosen_covered s T b hT hA hn h3 hr hE)

theorem qSignHypotheses : QSignHypotheses := fun _ _ _ _ _ _ _ q _ _ hA _ =>
  have q0 : (0 : Rat) ≤ q + 1 := Rat.add_nonneg Rat.natCast_nonneg (by decide)
  ⟨fun pk => (hA pk).1 _, repeats_all hA, ⟨q0, by
    rw [show ∀ x : Rat, x ^ 2 = x * x by grind]
    exact Rat.mul_le_mul_of_nonneg_left (Rat.le_trans leafClash_range.2 (by have := Rat.natCast_nonneg (a := q); clear hA; grind)) q0⟩,
    leafClash_range.1⟩

theorem qSignNumbers : QSignNumbers := fun s T b strong hT hW A q qs qp hA hn h0 N hN => by
  subst h0
  refine ⟨fun hq hrep g => Rat.le_trans (alone (qSignRandomised s T b strong hT hW A q qs 0 hA hn q 1 _ (1 / 32) (fun pk => (hA pk).1 _) hrep
      (root_of g.1.2 ?_) (by decide +kernel) _ (.head _)) (randomised_le (by decide +kernel) (by rw [Nat.zero_add]; exact g.1.1)
        (by rw [Nat.zero_add]; exact g.2) hN (by omega) (Nat.le_refl 1))) ?_,
    fun hq g => Rat.le_trans (alone (qSignChosen s T b strong hT hW A q qs 0 hA hn q _ (fun pk => (hA pk).1 _)
      (root_of g.1.2 ?_) _ (.head _)) (chosen_le (by rw [Nat.zero_add]; exact g.1.1) (by rw [Nat.zero_add]; exact g.2) hN (by omega))) ?_⟩
  all_goals
    simp only [epsAt, generic, calls, Quantum.stat, show (faest s T b).P = s.params from rfl, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hq ⊢
    clear g hA hn hN hT hW
    first | clear hrep | skip
    clear A T
    repeat' rcases hq with ⟨e, rfl, rfl⟩ | hq
    all_goals first | obtain ⟨e, rfl, rfl⟩ := hq | skip
    all_goals revert e; cases s <;> decide +kernel

theorem qSignNumbersPRP : QSignNumbersPRP := fun s T b strong hT hW A q qs qp hA hn e hN => by
  have tree : ∀ {B w}, GenericPRP (faest s T b) strong B (qp + qs) w (2 ^ e) q → _ := fun g =>
    Rat.mul_le_mul_of_nonneg_left (c := 3 / 2) (sums_le (generic_nonneg ..) (fun l _ => g.2 l) (Nat.le_refl (faest s T b).nh)
      (Nat.mul_le_mul_left (faest s T b).P.tau hN)) (by decide +kernel)
  refine ⟨fun h0 hq h128 g => ?_, fun hq g hp => ?_⟩
  · subst h0
    rw [← Nat.zero_add qs] at g
    refine Rat.le_trans (alone (qSignRandomised s T b strong hT hW A q qs 0 hA hn q qs _ 1 (fun pk => (hA pk).1 _) (repeats_all hA)
      (root_of g.1.2 ?_) (by decide) _ (.tail _ (.head _))) (randomised_le (by decide) g.1.1 (tree g) (by omega) hN (show qs ≤ 2 ^ e by omega))) ?_
    all_goals
      simp only [epsAt, generic, calls, Quantum.stat, Ctx.nh, Ctx.D, show (faest s T b).P = s.params from rfl, List.mem_cons,
        Prod.mk.injEq, List.not_mem_nil, or_false] at hq h128 ⊢
      clear g hA hn hN hT hW tree
      clear A T
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert h128 <;> cases s <;> decide +kernel
  · refine Rat.le_trans (both (qSignChosen s T b strong hT hW A q qs qp hA hn q _ (fun pk => (hA pk).1 _)
      (root_of g.1.2 ?_) _ (.tail _ (.head _))) (chosen_le g.1.1 (tree g) (by omega) hN) ?_
      (sums_le (Rat.add_nonneg (generic_nonneg ..) (generic_nonneg ..)) (fun j hj J => add_le (hp false j hj J) (hp true j hj J))
        (show qp ≤ 2 ^ e by omega) (Nat.le_refl _))) ?_
    all_goals
      simp only [epsAt, generic, calls, Quantum.stat, Ctx.nh, Ctx.D, Ctx.nMarked, show (faest s T b).P = s.params from rfl, List.mem_cons,
        Prod.mk.injEq, List.not_mem_nil, or_false] at hq ⊢
      clear g hA hn hN hT hW hp tree
      clear A T
      repeat' rcases hq with ⟨e, rfl, rfl⟩ | hq
      all_goals first | obtain ⟨e, rfl, rfl⟩ := hq | skip
      all_goals revert e; cases s <;> decide +kernel

end Faest
