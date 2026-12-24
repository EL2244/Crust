import HidingStatements
import Hiding.Pins
import Hiding.Instance
/-! Statements that pin the game of Theorem 16, an instance, and the page's figures. -/
open Finset Classical Matrix LowDegreeOracle LowDegreeOracle.SimDistance
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcdResults
open QueryPcd
variable {K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt : Type} {m : ℕ} [Field K] [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y] [Module K Y]
  [Fintype Y] [Fintype (Φ →ₗ[K] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Fintype C] [Fintype Cu] [Fintype Pt]
  [Fintype D] [Fintype Dig] [Fintype X] [Fintype Θ] [Nonempty Non] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
variable {ζ0 ζ1 η : ℝ} {M : Type} [Fintype M]
/-- The honest world is the mean, over a uniform f, of the run under f in which the prover's proof piR answers each request. -/
theorem real_world (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) (P : Att S.π some none (X × Θ) (Pf Y D Dig Non m) M) (m0 : M) :
    P.acc S.real True (S.start m0) = mean fun f => S.under f True P fun x => if x = m0 then 1 else 0 := by
  rw [Zk.start, S.real_law, mean, div_eq_inv_mul, mul_sum, ← amp_sq]
  refine sum_congr rfl fun f _ => Eq.trans ?_ (S.under_smul f True P _ _)
  congr 1; funext x; simp [amp]
/-- The prover that publishes its secret meets the hypotheses if no request counts as good. One untested request tells the worlds apart. -/
theorem leak_told (π : Pic (Φ →ₗ[K] Y) Cu Y C Pt) (bits : D × Dig ↪ Cu) (ev e) (τ : Y → Dig) (kap : Y → Co) {s sec : D} (ne : s ≠ sec) (r_eq van)
    [Nonempty Pt] [Nonempty Dig] (dg nc) :
    let S := leakZk (η := η) π bits ev e τ kap s r_eq van dg nc
    let P : Att S.π some none (Unit × D) (Pf Y D Dig Dig 1) Unit := .ask (fun _ => ((), sec)) (.done fun x => x.2.1 0 = sec)
    P.acc S.real True (S.start ()) - P.acc S.sim True (S.start ()) = 1 := leak_wins π bits ev e τ kap ne r_eq van dg nc
/-- A test that depends on f. On the trace true the prover publishes f at z0, which is good if that value is y0. On the trace false it
publishes y0. The attacker calls f at z0 and picks the trace by the answer. -/
theorem tested_run (π : Pic (Φ →ₗ[K] Y) Cu Y C Pt) (bits : Y × Dig ↪ Cu) (ev : Pt → Φ) (e : Y × Dig → Φ) (τ : Y → Dig) (kap : Y → Co) (z0 : Pt) (y0 : Y)
    (r_eq : ∀ f w, π.r f (bits w) = f (e w)) (van : ∀ J g, g ∈ π.van J ↔ ∀ z ∈ J, g (ev z) = 0) [Nonempty Pt] [Nonempty Dig]
    (dg : ∀ σ r, P (fun y => kap y = r ∧ τ y = σ) ≤ η * P (fun y => kap y = r)) (nc : ∀ σ : Dig, P (fun n => n = σ) ≤ η) :
    ∃ S : Zk K Φ Y (Y × Dig) Y Dig Dig Co Pt Pt Unit Unit Unit Bool Cu C Pt 1 0 0 η, S.π = π ∧
      S.prover ((), true) = provTest ev (ev z0) y0 ∧ (∀ f, S.good ((), true) f ↔ f (ev z0) = y0) ∧
      ∃ O J T J' T' rd iso wt, ∀ P, (Att.step (π := S.π) (cl := some) (a := none) (M := Unit) O J T J' T' π.iota rd iso wt
        (.ask (fun y : Y => ((), decide (y = y0))) (.done P) : Att S.π some none _ (Pf Y Y Dig Dig 1) Y)).Tested S.good fun _ _ => True := by
  let S : Zk K Φ Y (Y × Dig) Y Dig Dig Co Pt Pt Unit Unit Unit Bool Cu C Pt 1 0 0 η :=
    { L := layOne e τ kap 0, π := π, bits := bits, ev := ev, r_eq := r_eq, van_iff := van, types := fun _ => rfl
      prover := fun r => bif r.2 then provTest ev (ev z0) y0 else provLeak ev y0 y0
      zp := id, S0 := fun _ _ _ _ _ _ => y0, same := fun ⟨_, b⟩ => by cases b <;> exact ⟨rfl, rfl⟩
      good := fun r f => r.2 = true → f (ev z0) = y0
      h4 := fun ⟨_, b⟩ f => ⟨fun G h => by
        split_ifs with g
        · have : ∀ ρ a c, view (layOne e τ kap 0) (bif b then provTest ev (ev z0) y0 else provLeak ev y0 y0) ρ a c f = fun _ => y0 :=
            fun _ _ _ => funext fun _ => (if_neg id).trans (by cases b; exacts [rfl, g rfl])
          simp only [this, add_zero]; cases b <;> exact le_rfl
        · exact le_add_of_nonneg_of_le (mean_nonneg fun _ => mean_nonneg fun _ => mean_nonneg fun _ => (h ..).1)
            ((mean_le fun _ => (mean_le fun _ => (mean_le fun _ => (h ..).2).trans_eq (mean_const _)).trans_eq (mean_const _)).trans_eq
              (mean_const _)),
        fun _ _ => by cases b <;> exact (add_zero _).ge, fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim⟩
      digest := dg, nonce := nc, chain := fun _ _ => .inl fun _ _ _ => rfl, l := 1, st := fun _ => 0, st_cell := fun _ _ => one_pos
      st_ch := fun _ _ h => h.elim, height := 0, ht := fun _ => 0, ht_ch := fun _ _ _ h => h.elim, ht_lt := fun _ _ h => h.elim
      q := 2, J := fun _ _ _ a => {a, z0}, J_card := fun _ _ _ _ => card_le_two, J_mono := fun _ _ _ _ _ _ => subset_rfl
      J_early := fun _ _ _ _ _ _ => rfl
      dat_early := fun ⟨_, b⟩ _ _ _ _ _ _ _ _ h => by cases b; exacts [rfl, h z0 (by simp)]
      Z_mem := fun ⟨_, b⟩ _ _ => by cases b <;> exact mem_insert_self _ _ }
  refine ⟨S, rfl, rfl, fun f => ⟨fun h => h rfl, fun h _ => h⟩, fun f => Matrix.of fun y _ => if y = f (ev z0) then 1 else 0,
    fun _ => {z0}, fun _ => ∅, fun _ => {z0}, fun _ => ∅, ⟨fun f g y _ a _ => by simp [(van _ _).1 a z0 (mem_singleton_self _)],
      fun _ _ _ _ => ⟨rfl, rfl⟩⟩, fun f => by ext; simp [mul_apply], fun _ => by simp [Pic.weight, S], fun P => ?_⟩
  refine And.intro (fun y f ⟨_, n⟩ b => ?_) trivial
  rw [← of_decide_eq_true b]
  exact (by_contra fun c => n (if_neg c) : y = _).symm
/-- With λ ≤ 149, 256-bit digests and salts and 2^30 proofs, the bound is 2^-58 for an idle attacker and below 1 at 2^110 queries. -/
theorem hiding_level (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m 0 0 (1 / 2 ^ 256)) (l : S.l + S.height ≤ 149)
    (P : Att S.π some none (X × Θ) (Pf Y D Dig Non m) M) (m0 : M) {n : ℕ} (hn : P.wsum + P.asks * S.w ≤ n) (room : n ≤ S.π.n0)
    (N : P.asks ≤ 2 ^ 30) (tested : P.Tested S.good fun _ _ => True) :
    let T := P.tsum + P.asks * (√(S.π.iota * S.q) + √m)
    let adv := |P.acc S.real True (S.start m0) - P.acc S.sim True (S.start m0)|
    (n ≤ 2 ^ 61 → T ≤ 2 ^ 48 → adv ≤ 1 / 2 ^ 58) ∧ (n ≤ 2 ^ 112 → T ≤ 2 ^ 110 → adv ≤ 1 / 2 + 1 / 2 ^ 32) := by
  intro T adv
  have z := zero_knowledge S P m0 hn room (by positivity) le_rfl le_rfl tested
  have a : (P.asks : ℝ) ≤ 2 ^ 30 := by exact_mod_cast N
  have b : ((S.l + S.height : ℕ) : ℝ) ≤ 149 := by exact_mod_cast l
  have s : ∀ {x y : ℝ}, 0 ≤ y → x ≤ y ^ 2 * 2 ^ 256 → √(x * (1 / 2 ^ 256)) ≤ y := fun y0 h =>
    Real.sqrt_le_iff.2 ⟨y0, by rwa [mul_one_div, div_le_iff₀ (by positivity)]⟩
  have c := s (y := 1 / 2 ^ 113) (by positivity) (a.trans (by norm_num))
  have k : ∀ {y t : ℝ}, 0 ≤ t → √(n * (1 / 2 ^ 256)) ≤ y → T ≤ t → adv ≤ 2 ^ 30 * (0 + 0 + (4 * 149 + 4) * y) + 4 * t * (1 / 2 ^ 113) :=
    fun t0 p q => z.trans (add_le_add (by have := (Real.sqrt_nonneg _).trans p; gcongr) (by gcongr))
  exact ⟨fun p q => (k (by positivity) (s (y := 0.71 / 2 ^ 97) (by positivity) ((Nat.cast_le.2 p).trans (by norm_num))) q).trans (by norm_num),
    fun p q => (k (by positivity) (s (y := 1 / 2 ^ 72) (by positivity) ((Nat.cast_le.2 p).trans (by norm_num))) q).trans (by norm_num)⟩
/-- The first figure for requests that may be declined, at the counts of the prototype's final proof: 5,738,522 points off the cube, and 25,832,019 on it, of which
6,160,713 are the mean of the tries. The positions have room for 198 times that mean. -/
theorem hiding_capped (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m 0 0 (1 / 2 ^ 256)) (l : S.l + S.height ≤ 149)
    (ι : S.π.iota = 2) (q : S.q ≤ 5738522) (cap : m ≤ 25832019 + 197 * 6160713) (room : 2 ^ 61 ≤ S.π.n0)
    (test : S.Test) {r0 f0} (h0 : S.good r0 f0) (P : Att S.π some none (Option X × Θ) (Pf Y D Dig Non m) M) (guards : test.Guards P) (m0 : M)
    (N : P.asks ≤ 2 ^ 30) (w : P.wsum ≤ 2 ^ 59) (t : P.tsum ≤ 2 ^ 47) :
    |P.acc (S.declining r0 f0 h0).real True (S.start m0) - P.acc (S.declining r0 f0 h0).sim True (S.start m0)| ≤ 1 / 2 ^ 58 := by
  have a : (P.asks : ℝ) ≤ 2 ^ 30 := by exact_mod_cast N
  have b : S.w ≤ 2 * (2 * 5738522) + (25832019 + 197 * 6160713) := by rw [Zk.w, ι]; omega
  have c : √(S.π.iota * S.q) ≤ 2 ^ 16 := Real.sqrt_le_iff.2 ⟨by positivity, by
    have : (S.q : ℝ) ≤ 5738522 := by exact_mod_cast q
    rw [ι]; push_cast; linarith⟩
  have d : √m ≤ 2 ^ 16 := Real.sqrt_le_iff.2 ⟨by positivity, by
    have : (m : ℝ) ≤ 25832019 + 197 * 6160713 := by exact_mod_cast cap
    linarith⟩
  exact (hiding_level (S.declining r0 f0 h0) l P m0 ((add_le_add w (Nat.mul_le_mul N b)).trans (by norm_num)) room N (guards.tested h0 _)).1 le_rfl
    ((add_le_add t (mul_le_mul a (add_le_add c d) (by positivity) (by positivity))).trans (by norm_num))
/-- With λ ≤ 2^20, which leaves room for the chains of the masked curve, the bound is 2^-47 for n ≤ 2^56. -/
theorem hiding_level_chains (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m 0 0 (1 / 2 ^ 256)) (l : S.l + S.height ≤ 2 ^ 20)
    (P : Att S.π some none (X × Θ) (Pf Y D Dig Non m) M) (m0 : M) {n : ℕ} (hn : P.wsum + P.asks * S.w ≤ n) (room : n ≤ S.π.n0)
    (N : P.asks ≤ 2 ^ 30) (tested : P.Tested S.good fun _ _ => True) (p : n ≤ 2 ^ 56)
    (q : P.tsum + P.asks * (√(S.π.iota * S.q) + √m) ≤ 2 ^ 48) :
    |P.acc S.real True (S.start m0) - P.acc S.sim True (S.start m0)| ≤ 1 / 2 ^ 47 := by
  have a : (P.asks : ℝ) ≤ 2 ^ 30 := by exact_mod_cast N
  have b : ((S.l + S.height : ℕ) : ℝ) ≤ 2 ^ 20 := by exact_mod_cast l
  have s : ∀ {x y : ℝ}, 0 ≤ y → x ≤ y ^ 2 * 2 ^ 256 → √(x * (1 / 2 ^ 256)) ≤ y := fun y0 h =>
    Real.sqrt_le_iff.2 ⟨y0, by rwa [mul_one_div, div_le_iff₀ (by positivity)]⟩
  have c := s (y := 1 / 2 ^ 113) (by positivity) (a.trans (by norm_num))
  have d := s (y := 1 / 2 ^ 100) (by positivity) ((Nat.cast_le.2 p).trans (by norm_num))
  refine (zero_knowledge S P m0 hn room (by positivity) le_rfl le_rfl tested).trans (le_trans (b :=
    2 ^ 30 * (0 + 0 + (4 * 2 ^ 20 + 4) * (1 / 2 ^ 100)) + 4 * 2 ^ 48 * (1 / 2 ^ 113)) (add_le_add (by gcongr) (by gcongr)) (by norm_num))
/-- What steps and requests count. A step weighs every cube point, those of App included. -/
theorem counts_form (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) {M' : Type} [Fintype M']
    (O : (Φ →ₗ[K] Y) → Matrix M' M ℂ) (J T J' T' k rd iso wt) (P : Att S.π some none (X × Θ) (Pf Y D Dig Non m) M')
    (rq : M → X × Θ) (P' : Att S.π some none (X × Θ) (Pf Y D Dig Non m) (M × Pf Y D Dig Non m)) (E : M → Prop) :
    let Q := Att.step O J T J' T' k rd iso wt P
    let Q' : Att S.π some none (X × Θ) (Pf Y D Dig Non m) M := .ask rq P'
    let Q0 : Att S.π some none (X × Θ) (Pf Y D Dig Non m) M := .done E
    (Q.wsum = k + P.wsum ∧ Q.tsum = √k + P.tsum ∧ Q.asks = P.asks) ∧ (Q'.wsum = P'.wsum ∧ Q'.tsum = P'.tsum ∧ Q'.asks = P'.asks + 1) ∧
    (Q0.wsum = 0 ∧ Q0.tsum = 0 ∧ Q0.asks = 0) ∧ S.w = 2 * (S.π.iota * S.q) + m ∧
    ∀ J T, S.π.weight some {none} J T = S.π.iota * #J + #T :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, fun J T => by
    rw [Pic.weight, sdiff_eq_self_of_disjoint (by simp), card_image_of_injective _ (Option.some_injective _)]⟩
/-- The first state meets the hypothesis of Lemma 15 with n = 0, and has norm 1. -/
theorem small_start (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) (m0 : M) :
    Small S.π none (fun _ => {none}) 0 (S.start m0) ∧ nn (S.start m0) = 1 := ⟨S.start_sm m0, S.start_nn m0⟩
/-- the oracle at m = 1312, a = 8, D = 2048, δ = 127 and δ' = 23, and its labels -/
abbrev protoOracle (K : Type) [Field K] [Fintype K] :=
  picTot K (Fin 1312) (Fin 8) (D := 2048) (δ := 127) (δ' := 23) (n0 := 2 ^ 125) (by simp) (by norm_num)
abbrev Labels {F Cu Y C Pt : Type} [AddCommGroup F] [AddCommGroup Y] [Fintype C] (_ : Pic F Cu Y C Pt) : Type := C
open LowDegreeOracle.SimDistance.Curve LowDegreeOracle.CurveInstance in
/-- The masked curve on 665 rows meets the hypotheses over a field of size 2^128, at m = 1312, D = 2048, 8 outputs and n₀ = 2^125, with
ζ = 0, η = 2^-256 and any encodings of its messages in chains of a + 1 and b + 1 points, where Curve.M a b ≤ 2^32. -/
theorem curve_hides [Fintype K] {N : Type} [Fintype N] (hN : Fintype.card N = 665) (eW eP eZ) (hK : Fintype.card K = 2 ^ 128) (a b : ℕ)
    (h : Curve.M a b ≤ 2 ^ 32) :
    ∃ S : Zk K (Module.Dual K (V K)) (CurveInstance.Y K) (Wz K a b) (Dat K) (CurveInstance.Dig K) (CurveInstance.Dig K) (CurveInstance.Co K)
      (CurveInstance.Pt K) (CurveInstance.Pt K) (CurveInstance.Dig K × CurveInstance.Dig K) Unit (Fin 4 → K)
      (N → CurveInstance.Pt K × CurveInstance.Y K) (Fin 1312 → Bool) (Labels (protoOracle K)) (CurveInstance.Pt K) (Curve.M a b) 0 0 (1 / 2 ^ 256),
      S.π = protoOracle K ∧ S.L = lay S.bits ∧ S.ev = pev (V K) ∧ (∀ x ρ z y s, S.S0 x ρ z y s = shown eZ x (z, y)) ∧
      S.π.n0 = 2 ^ 125 ∧ S.π.iota = 2 ∧ S.l + S.height = a + b + 6 ∧ S.q = 2048 * Fintype.card N + 2 ∧ (∀ r f, S.good r f) ∧
      ∃ nd hn al be, ∀ r, S.prover r = prov nd hn al be eW eP eZ r.1 r.2 := by
  obtain ⟨bits⟩ := bits_exist hK h
  obtain ⟨nd⟩ : Nonempty (N ⊕ Unit ↪ K) := Function.Embedding.nonempty_of_card_le (by rw [hK]; simp [hN])
  obtain ⟨t, -, ht⟩ := exists_subset_card_eq (s := (univ : Finset K)) (n := 2048 * Fintype.card N + 1) (by rw [card_univ, hK, hN]; norm_num)
  rw [← cardDig hK]
  exact ⟨_, rfl, rfl, rfl, fun _ _ _ _ _ => rfl, curveZk_numbers (δ := 127) (δ' := 23) (n0 := 2 ^ 125) nd nd.injective (fun c => ⟨c 0, mem_univ _⟩)
    (fun c => if ∃ r, nd (.inl r) = c 1 then nd (.inr ()) else c 1) eW eP eZ (fun c r => by
      split_ifs with x
      exacts [fun e => by simpa using nd.injective e, fun e => x ⟨r, e⟩]) bits t ht (by simp) (by norm_num)⟩
/-- The attacker that calls f at z0, makes the request rq for the answer, and gives the verdict E on the answer and the proof. -/
def callAsk (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) (z0 : Pt) (rq : Y → X × Θ)
    (E : Y × Pf Y D Dig Non m → Prop) : Att S.π some none (X × Θ) (Pf Y D Dig Non m) Unit :=
  .step (fun f => Matrix.of fun y _ => if y = f (S.ev z0) then 1 else 0) (fun _ => {z0}) (fun _ => ∅) (fun _ => {z0}) (fun _ => ∅)
    S.π.iota ⟨fun f g y _ a _ => by simp [(S.van_iff _ _).1 a z0 (mem_singleton_self _)], fun _ _ _ _ => ⟨rfl, rfl⟩⟩
    (fun f => by ext; simp [mul_apply]) (fun _ => by simp [Pic.weight]) (.ask rq (.done E) : Att S.π some none _ (Pf Y D Dig Non m) Y)
/-- the field of size 2^128 -/
abbrev F128 := GaloisField 2 128
instance : Fintype F128 := Fintype.ofFinite _
open LowDegreeOracle.SimDistance.Curve LowDegreeOracle.CurveInstance in
/-- All hypotheses of zero_knowledge and hiding_level_chains hold for the masked curve over GF(2^128), with chains of 219,778 and
340,481 points, against every attacker that makes one call and then one request. -/
theorem curve_hidden (eW eP eZ) :
    ∃ S : Zk F128 (Module.Dual F128 (V F128)) (CurveInstance.Y F128) (Wz F128 219777 340480) (Dat F128) (CurveInstance.Dig F128)
      (CurveInstance.Dig F128) (CurveInstance.Co F128) (CurveInstance.Pt F128) (CurveInstance.Pt F128)
      (CurveInstance.Dig F128 × CurveInstance.Dig F128) Unit (Fin 4 → F128) (N → CurveInstance.Pt F128 × CurveInstance.Y F128)
      (Fin 1312 → Bool) (Labels (protoOracle F128)) (CurveInstance.Pt F128) (Curve.M 219777 340480) 0 0 (1 / 2 ^ 256),
      S.π = protoOracle F128 ∧ S.L = lay S.bits ∧ S.ev = pev (V F128) ∧ (∀ x ρ z y s, S.S0 x ρ z y s = shown eZ x (z, y)) ∧
      (∃ nd hn al be, ∀ r, S.prover r = prov nd hn al be eW eP eZ r.1 r.2) ∧ S.l + S.height ≤ 2 ^ 20 ∧
      ∀ z0 rq E, let P := callAsk S z0 rq E
        P.asks = 1 ∧ P.wsum + P.asks * S.w ≤ 2 ^ 23 ∧ 2 ^ 23 ≤ S.π.n0 ∧ (P.Tested S.good fun _ _ => True) ∧
        P.tsum + P.asks * (√(S.π.iota * S.q) + √(Curve.M 219777 340480 : ℕ)) ≤ 2 ^ 48 ∧
        |P.acc S.real True (S.start ()) - P.acc S.sim True (S.start ())| ≤ 1 / 2 ^ 47 := by
  obtain ⟨S, hπ, hL, hv, hS, h0, hι, hl, hq, hg, hp⟩ := curve_hides (K := F128) cardN eW eP eZ
    (by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 128 (by norm_num)) 219777 340480 (by norm_num)
  rw [cardN] at hq
  have l : S.l + S.height ≤ 2 ^ 20 := by omega
  refine ⟨S, hπ, hL, hv, hS, hp, l, fun z0 rq E => ?_⟩
  intro P
  have a : P.asks = 1 := rfl
  have w : P.wsum + P.asks * S.w ≤ 2 ^ 23 := by
    show S.π.iota + 0 + 1 * (2 * (S.π.iota * S.q) + _) ≤ _
    rw [hι, hq]; norm_num
  have r : 2 ^ 23 ≤ S.π.n0 := by rw [h0]; norm_num
  have t : P.Tested S.good fun _ _ => True := ⟨fun _ _ _ => hg _ _, trivial⟩
  refine ⟨a, w, r, t, (and_iff_left_of_imp fun q => hiding_level_chains S l P () w r (by rw [a]; norm_num) t (by norm_num) q).2 ?_⟩
  have s : ∀ x : ℝ, x ≤ 2 ^ 40 → √x ≤ 2 ^ 20 := fun x h => Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
  rw [a, show P.tsum = √S.π.iota + 0 from rfl, hι, hq]
  have := s ((2 : ℕ) : ℝ) (by norm_num)
  have := s ((2 : ℕ) * (2048 * 665 + 2 : ℕ)) (by norm_num)
  have := s (Curve.M 219777 340480 : ℕ) (by norm_num)
  rw [Nat.cast_one]
  linarith
/-- If every good trace has a gate at a point whose slot holds the digest of a value of f, no attacker of weight below the number of
digests meets the hypothesis of zero_knowledge with a request. -/
theorem chain_untested (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) (τ : Y → Dig) (onto : Function.Surjective τ) (slot : Cu → Dig)
    (chain : ∀ r f, S.good r f → ∃ p w y, slot w = τ (S.π.r f p) ∧ ∀ g, S.π.r g = Pi.single w y → ¬ S.good r (f + g))
    (P : Att S.π some none (X × Θ) (Pf Y D Dig Non m) M) (m0 : M) (few : P.wsum < Fintype.card Dig) (room : P.wsum ≤ S.π.n0)
    (asks : P.asks ≠ 0) : ¬ P.Tested S.good fun _ _ => True :=
  P.chain_untested τ onto slot S.good chain few room le_rfl asks
    ⟨∅, Nat.zero_le _, fun _ => ⟨m0, trivial, fun _ _ _ => (S.π.onto _).imp fun _ h => ⟨h, trivial⟩⟩⟩
open LowDegreeOracle.SimDistance.Curve LowDegreeOracle.CurveInstance in
/-- The same curve, where a trace is good if its rows are true and chain: one is at the cube point p0, and the others are at the
point that holds its digest. No attacker with a request meets the hypothesis of zero_knowledge. The attacker that calls the two
points and requests the trace of their values passes the test under every f, and meets those of zero_knowledge_declined. The view
of this curve is simulated for bad traces too. -/
theorem curve_declined (eW eP eZ) (p0 : Fin 1312 → Bool) :
    ∃ S : Zk F128 (Module.Dual F128 (V F128)) (CurveInstance.Y F128) (Wz F128 219777 340480) (Dat F128) (CurveInstance.Dig F128)
      (CurveInstance.Dig F128) (CurveInstance.Co F128) (CurveInstance.Pt F128) (CurveInstance.Pt F128)
      (CurveInstance.Dig F128 × CurveInstance.Dig F128) Unit (Fin 4 → F128) (N → CurveInstance.Pt F128 × CurveInstance.Y F128)
      (Fin 1312 → Bool) (Labels (protoOracle F128)) (CurveInstance.Pt F128) (Curve.M 219777 340480) 0 0 (1 / 2 ^ 256),
      S.π = protoOracle F128 ∧ S.L = lay S.bits ∧ (∃ nd hn al be, ∀ r, S.prover r = prov nd hn al be eW eP eZ r.1 r.2) ∧
      ∃ coin : CurveInstance.Dig F128 ↪ (Fin 1312 → Bool),
        let Proof := Pf (CurveInstance.Y F128) (Dat F128) (CurveInstance.Dig F128) (CurveInstance.Dig F128) (Curve.M 219777 340480)
        let trace := fun y y' (n : N) => if n = none then (pt F128 p0, y) else (pt F128 (coin (τ y)), y')
        (∀ r f, S.good r f ↔ r.2 = trace (S.π.r f p0) (S.π.r f (coin (τ (S.π.r f p0))))) ∧
        (∀ (M : Type) [Fintype M] (_ : M) (P : Att S.π some none _ Proof M), P.wsum ≤ 2 ^ 125 → P.asks ≠ 0 → ¬ P.Tested S.good fun _ _ => True) ∧
        ∃ (t : S.Test) (r0 f0 : _) (h0 : S.good r0 f0), ∀ x E,
          let P : Att S.π some none _ Proof Unit := .call (fun _ => p0) (.call (fun a => coin (τ a.2)) (t.ask (fun a => (x, trace a.1.2 a.2)) (.done E)))
          t.Guards P ∧ P.asks = 1 ∧ P.wsum + P.asks * S.w ≤ 2 ^ 23 ∧ 2 ^ 23 ≤ S.π.n0 ∧
          |P.acc (S.declining r0 f0 h0).real True (S.start ()) - P.acc (S.declining r0 f0 h0).sim True (S.start ())| ≤ 1 / 2 ^ 47 := by
  have hK : Fintype.card F128 = 2 ^ 128 := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 128 (by norm_num)
  obtain ⟨S, hπ, hL, -, -, h0, hι, hl, hq, hg, hp⟩ := curve_hides (K := F128) cardN eW eP eZ hK 219777 340480 (by norm_num)
  rw [cardN] at hq
  have cd : Fintype.card (CurveInstance.Dig F128) = 2 ^ 256 := by exact_mod_cast cardDig hK
  obtain ⟨coin⟩ : Nonempty (CurveInstance.Dig F128 ↪ (Fin 1312 → Bool)) := Function.Embedding.nonempty_of_card_le (by
    rw [cd, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; gcongr <;> norm_num)
  obtain ⟨n1, hn1⟩ := Fintype.exists_ne_of_one_lt_card (α := N) (by rw [cardN]; norm_num) none
  let trace := fun (y y' : CurveInstance.Y F128) (n : N) => if n = none then (pt F128 p0, y) else (pt F128 (coin (τ y)), y')
  have inj : ∀ {y z y' z'}, trace y z = trace y' z' → y = y' ∧ z = z' := fun e =>
    ⟨by simpa [trace] using congrArg Prod.snd (congrFun e none), by simpa [trace, hn1] using congrArg Prod.snd (congrFun e n1)⟩
  let S' := S.narrow (fun r f => r.2 = trace (S.π.r f p0) (S.π.r f (coin (τ (S.π.r f p0))))) hg zero_le_one
  let t : S'.Test := ⟨fun _ => ∅, fun r => {p0, coin (τ (r.2 none).2)}, 2, fun r f g _ b => by
    have b0 : S.π.r g p0 = 0 := b p0 (by simp)
    have b1 : S.π.r g (coin (τ (r.2 none).2)) = 0 := b _ (by simp)
    show r.2 = _ ↔ r.2 = _
    simp only [map_add, Pi.add_apply, b0, add_zero]
    constructor <;> intro e <;> rw [show (r.2 none).2 = S.π.r f p0 from by rw [e]; simp [trace]] at b1 <;> simpa [b1] using e,
    fun _ => by rw [weight_some, card_empty, mul_zero, zero_add]; exact card_le_two⟩
  refine ⟨S', hπ, hL, hp, coin, fun _ _ => Iff.rfl, fun M _ m0 P w a => chain_untested S' τ (fun d => ⟨Fin.append d (0 : Fin 6 → F128), funext fun i =>
      Fin.append_left d _ i⟩) (Function.invFun coin) (fun r f e => ⟨p0, _, 1,
      Function.leftInverse_invFun coin.injective _, fun g v e' => ?_⟩) P m0 (by rw [cd]; exact w.trans_lt (by norm_num)) (w.trans h0.ge) a,
    t, (0, trace 0 0), 0, by show _ = trace _ _; simp, fun x E => ?_⟩
  · obtain ⟨a, b⟩ := inj (e.symm.trans e')
    have z := (congrFun v _).trans (@Pi.single_eq_same _ _ (_) (_) _ _)
    rw [← a, map_add, Pi.add_apply, show S.π.r g (coin (τ (S.π.r f p0))) = 1 from z] at b
    exact one_ne_zero (left_eq_add.1 b)
  · intro P
    have gd : t.Guards P := .step _ _ _ _ _ _ _ _ _ (.step _ _ _ _ _ _ _ _ _ (.ask _ (.done _)))
    have a : P.asks = 1 := rfl
    have w : P.wsum + P.asks * S'.w ≤ 2 ^ 23 := by
      show 1 + (1 + (2 + 0)) + 1 * (2 * (S.π.iota * S.q) + _) ≤ _
      rw [hι, hq]; norm_num
    have r : 2 ^ 23 ≤ S'.π.n0 := le_trans (by norm_num) h0.ge
    refine ⟨gd, a, w, r, hiding_level_chains (S'.declining _ _ _) (show S.l + S.height ≤ _ by omega) P () w r (a.trans_le (by norm_num))
      (gd.tested _ _) (by norm_num) ?_⟩
    have s : ∀ x : ℝ, x ≤ 2 ^ 40 → √x ≤ 2 ^ 20 := fun x h => Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
    show √(1 : ℕ) + (√(1 : ℕ) + (√(2 : ℕ) + 0)) + (1 : ℕ) * (√(S.π.iota * S.q) + _) ≤ _
    rw [hι, hq]
    have := s ((1 : ℕ) : ℝ) (by norm_num)
    have := s ((2 : ℕ) : ℝ) (by norm_num)
    have := s ((2 : ℕ) * (2048 * 665 + 2 : ℕ)) (by norm_num)
    have := s (Curve.M 219777 340480 : ℕ) (by norm_num)
    rw [Nat.cast_one] at *
    linarith
end QueryPcdResults
#print axioms QueryPcdResults.real_world
#print axioms QueryPcdResults.leak_told
#print axioms QueryPcdResults.tested_run
#print axioms QueryPcdResults.hiding_level
#print axioms QueryPcdResults.hiding_capped
#print axioms QueryPcdResults.hiding_level_chains
#print axioms QueryPcdResults.counts_form
#print axioms QueryPcdResults.small_start
#print axioms QueryPcdResults.curve_hides
#print axioms QueryPcdResults.curve_hidden
#print axioms QueryPcdResults.chain_untested
#print axioms QueryPcdResults.curve_declined
