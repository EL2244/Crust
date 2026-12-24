import AllLive.Proof.Join.Top
import AllLive.Statement.Quantum
/-! # All steps, joined in root form -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Real
open Finset hiding image
set_option exponentiation.threshold 600

/-- The root of `p` is at most the root of `a` plus `x`. -/
structure RootLe (p a x : ℝ) : Prop where (le : √p ≤ √a + x) (a0 : 0 ≤ a) (x0 : 0 ≤ x)
theorem RootLe.start {p a : ℝ} (h : p ≤ a) (a0 : 0 ≤ a) : RootLe p a 0 := ⟨by rw [add_zero]; exact sqrt_le_sqrt h, a0, le_rfl⟩
theorem RootLe.near {p p' a x x' e : ℝ} (h : RootLe p' a x) (n : Near p p' x' e) (e0 : 0 ≤ e) (x0 : 0 ≤ x') :
    RootLe p (a + e) (x + x') := by
  refine ⟨n.trans ?_, add_nonneg h.a0 e0, add_nonneg h.x0 x0⟩
  rw [← add_assoc]; refine add_le_add_left ?_ _
  have s := sqrt_nonneg a; have t : √a ≤ √(a + e) := sqrt_le_sqrt (by linarith)
  have u : p' ≤ (√a + x) ^ 2 := (sqrt_le_iff.1 h.le).2
  have := sq_sqrt h.a0; have := sq_sqrt (add_nonneg h.a0 e0); have := h.x0
  exact sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
theorem RootLe.add {p p' a x e : ℝ} (h : RootLe p' a x) (n : p ≤ p' + e) (e0 : 0 ≤ e) : RootLe p (a + e) x := by
  simpa using h.near (x' := 0) (e := e) (by unfold Near; rw [add_zero]; exact sqrt_le_sqrt n) e0 le_rfl
theorem RootLe.of_le {p p' a x : ℝ} (h : RootLe p' a x) (n : p ≤ p') : RootLe p a x := ⟨(sqrt_le_sqrt n).trans h.le, h.a0, h.x0⟩
/-- No term of the gains is negative. -/
def Signed (v : Gains) : Prop := ∀ k n m (μ : ℝ), 0 ≤ μ → 0 ≤ v.hideX k n μ ∧ 0 ≤ v.hideE k n μ ∧ 0 ≤ v.search k n μ ∧
  0 ≤ v.collide k n μ ∧ 0 ≤ v.factor k n m ∧ ∀ j, 0 ≤ v.freshX k n j μ ∧ 0 ≤ v.freshE k n j μ
theorem signed_quantum (q d h : ℕ) : Signed (.quantum q d h) := fun k n m μ _ => by
  simp only [Gains.quantum]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun j => ⟨?_, ?_⟩⟩ <;> positivity

theorem real_le (h : BoxSteps) {G : Setting} {S : Finset G.Party} {α : ℝ} (F : Figures G.r #G.Cᶜ α) (A : Adversary G)
    (ok : G.r.Ok) (few : #G.C < G.r.T) (dis : Disjoint S G.C) (card : #S = G.r.h) (hα : 2 ≤ α) (qs : 1 ≤ G.qs) :
    (staged G.C G.qs S (startOnce S true) .real).chance ((outer G).run A) ≤
      exp (Λ G F / α) * (es ^ ((G.r.N + 2) * G.qa) * (ε₃ G + advKey S A + advTarget S A)) ^ (1 - 1 / α) := by
  set B := (outer G).run A
  set σ := startOnce S true
  have snd : Sound σ := sound_once S
  have e1 := one_le_es
  set m := G.qs * G.r.K with hm
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.mul_le_mul qs ok.attempts
  have qa : G.qa = m := by simp [Setting.qa, hm]
  have a1 := h.keys _ _ S G.qs B ok few dis card true
  have a2 := h.solves _ _ S G.qs B ok few dis card
  dsimp only at a2
  have a3 := h.loops h.rate _ _ S G.qs B ok few dis card σ snd
  have δ1 : runsOut < 1 := runsOut_le.trans_lt (by norm_num)
  have a4 : (staged G.C G.qs S σ .even).chance B ≤ (es ^ 2) ^ m * (ε₃ G + advKey S A + advTarget S A) := by
    rw [div_pow] at a3
    refine (le_of_runs (chance_le_one _ _) (one_le_pow₀ (one_le_pow₀ e1)) (by positivity) runsOut_nonneg δ1 a3).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 1 / 2 ^ 540 + (m : ℝ) * runsOut ≤ ε₃ G := by
      have := mul_le_mul_of_nonneg_left runsOut_le (show (0 : ℝ) ≤ m by positivity)
      have t : (1 : ℝ) / 2 ^ 540 ≤ 0.1 / 2 ^ 350 := by norm_num
      have : (0.1 : ℝ) / 2 ^ 350 ≤ m * (0.1 / 2 ^ 350) := le_mul_of_one_le_left (by positivity) m1
      unfold ε₃; rw [qa]; have : (m : ℝ) / 2 ^ 350 = m * (0.9 / 2 ^ 350) + m * (0.1 / 2 ^ 350) := by ring
      linarith
    unfold advKey advTarget; linarith
  have a5 := h.evens _ _ S G.qs B ok few dis card σ snd
  have a6 : (staged G.C G.qs S σ .coins).chance B ≤ es ^ ((G.r.N + 2) * G.qa) * (ε₃ G + advKey S A + advTarget S A) := by
    refine a5.trans ((mul_le_mul_of_nonneg_left a4 (by positivity)).trans_eq ?_)
    rw [qa, ← mul_assoc, ← pow_mul, ← pow_add, ← Real.rpow_natCast]; congr 2; rw [← hm]; push_cast; ring
  have a7 := h.rejects _ _ S G.qs B ok few dis card σ α F snd hα
  have exp0 : 0 ≤ 1 - 1 / α := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have lam : (2 * G.qs * F.release + #G.Cᶜ * (G.qs * G.r.K) * F.bit : ℝ) = Λ G F := by simp [Λ, Setting.qa]
  rw [lam] at a7
  exact a7.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (chance_nonneg _ _) a6 exp0) (exp_pos _).le)

theorem rooted_of (h : OuterSteps) (h' : BoxSteps) {G : Setting} {S : Finset G.Party} {α : ℝ} (F : Figures G.r #G.Cᶜ α)
    (A : Adversary G) {v : Gains} {M : ℕ} (ok : G.r.Ok) (few : #G.C < G.r.T) (dis : Disjoint S G.C) (card : #S = G.r.h)
    (hα : 2 ≤ α) (π0 : 0 < G.r.π) (qs : 1 ≤ G.qs) (sg : Signed v) (hv : v.Bounds isOra A) (s : Sends isOra A M) :
    (game G).chance A ≤ rooted G S A v M F := by
  obtain ⟨e, he⟩ : ∃ e, ownCalls G M = mine G M + 1 * e :=
    ⟨(G.r.N ^ 2 + 30 * G.r.N + 700) * (M + 2), by unfold ownCalls mine Row.work effort; ring⟩
  have w : (v.under id e).Bounds isOra A := under_mono hv fun _ => le_rfl
  have snd := sound_once S
  -- the box
  have c1 := h'.freshens _ _ S G.qs _ ok few dis card _ snd _ (under_mono (c' := id) (n₀' := e) (h.relays G A ok few v M hv s) fun _ => le_rfl)
  have c2 := (h'.stages _ _ S G.qs _ ok few dis card (startOnce S true)).trans (real_le h' F A ok few dis card hα qs)
  have μ0 : 0 ≤ inputMass := by have := one_le_es; unfold inputMass; positivity
  have n' : 8 * (G.qs * G.r.K) + 8 + 1 * e + 1 * mine G M = 8 * (G.qs * G.r.K) + 8 + ownCalls G M := by omega
  simp only [Gains.under, id, n', show max 1 2 = 2 from rfl] at c1
  have f0 := (sg 2 (8 * (G.qs * G.r.K) + 8 + ownCalls G M) 0 _ μ0).2.2.2.2.2 (G.qs * G.r.K)
  have c3 := ((RootLe.start c2 ((chance_nonneg _ _).trans c2)).near c1 f0.2 f0.1).le
  rw [zero_add] at c3
  have c4 : (held G.C G.qs (startOnce S true) false false).chance ((outer G).run A) ≤ rootedCore G S A v M F :=
    (h'.wholes _ _ S G.qs _ ok few dis card _).trans (sqrt_le_iff.1 c3).2
  have b1 := Real.rpow_le_rpow (chance_nonneg _ _) ((h.flats G A ok few (startOnce S true)).trans
    ((h.boxes G A ok few _).trans c4)) (z := 1 - 1 / 2 ^ 14) (by norm_num)
  have b2 := (h.exacts h.samples h.masks G A ok few (startOnce S true)).trans (mul_le_mul_of_nonneg_left b1 (exp_pos _).le)
  have b3 := h.onces h.fewBad G A ok few S false (redrawn true false) true π0
  rw [card] at b3
  replace b3 := b3.trans (div_le_div_of_nonneg_right (add_le_add_right b2 _) (pow_pos π0 _).le)
  -- the outer steps
  set σ := startDealt G.r
  have z (b : ℕ) {n : ℝ} (hn : 0 < n) := sg 1 (ownCalls G M) 0 (b / n) (by positivity)
  have hid {Γ Γ' : Play G} {b : ℕ} {n a x : ℝ} (l : RootLe (Γ'.chance A) a x) (k : Hidden Γ Γ' A (v.under id e) M b n) (hn : 0 < n) :
      RootLe (Γ.chance A) (a + (v.hideE 1 (ownCalls G M) (b / n) + b ^ 2 / (2 * n))) (x + v.hideX 1 (ownCalls G M) (b / n)) :=
    l.near (by rw [he]; exact k) (add_nonneg (z b hn).2.1 (by positivity)) (z b hn).1
  have y := sg 1 (ownCalls G M) (2 ^ 512) (1 / 2 ^ 512) (by positivity)
  have y' := (sg 1 (ownCalls G M) 0 (1 / 2 ^ 256) (by positivity)).2.2.1
  have a15 := h.factors G A ok few _ M w s σ
  have a14 := h.parts G A ok few _ M w s σ
  obtain ⟨p, -, a11, a12⟩ := h.seals G A ok few _ M w s σ
  have a2 := h.loads G A ok few _ M w s
  simp only [Gains.under, id, ← he] at a15 a14 a12 a2
  rw [max_eq_right y', add_assoc, ← mul_add] at a2
  have fl : 0 ≤ G.κ.fails := ENNReal.toReal_nonneg
  have l1 := ((((RootLe.start b3 ((chance_nonneg _ _).trans b3)).add a15 y.2.2.2.2.1).add a14 y.2.2.2.1).of_le
    (h.redraws G A ok few σ)).near a12 (z G.qc (by positivity)).2.1 (z G.qc (by positivity)).1
  have l2 := hid ((l1.add a11 (by positivity)).of_le (h.draws G A ok few σ)) (h.tokens G A ok few _ M w s σ) (by positivity)
  have l3 := hid (l2.add (h.names G A ok few σ) (by positivity)) (h.keys G A ok few _ M w s σ) (by positivity)
  have l4 := hid (hid (l3.of_le (h.starts G A ok few)) (h.blinds G A ok few _ M w s) (by positivity))
    (h.seeds G A ok few _ M w s) (by positivity)
  have l5 := (l4.add ((h.fakes G A ok few).trans (add_le_add_right (le_max_right 0 _) _)) (le_max_left ..)).add a2 (by positivity)
  have l6 := (hid l5 (h.bytes G A ok few _ M w s) (by positivity)).le
  refine (sqrt_le_iff.1 (l6.trans_eq ?_)).2
  have t : (G.qc : ℝ) ^ 2 / (2 * 2 ^ 384) = G.qc ^ 2 / 2 ^ 385 := by rw [pow_succ' 2 384]
  simp only [plainTerms, rootTerms, secrets, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, t, honest]
  congr 1
  · congr 1; abel
  · abel
theorem quantum_of (h : OuterSteps) (h' : BoxSteps) : QuantumBound := fun _ _ _ F A q d c _ ok few dis card hα π0 qs caps s =>
  rooted_of h h' F _ ok few dis card hα π0 qs (signed_quantum q d c) ((meets _ _ _ _ _).2 A q d c caps) s
end AllLive.Proof
