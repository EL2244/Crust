import MoulinMajority.WithoutKeyFile.StandardKem.OwnKeys.Statement
import MoulinMajority.WithoutKeyFile.StandardKem.Main
import MoulinMajority.WithoutKeyFile.AnyDepth.Main
import MoulinMajority.StandardKem.OwnKeys.Values
/-! # Proofs for a key of ML-KEM for each committee -/
open MoulinMajority.ManyKeys MoulinMajority.WithoutKeyFile.OnBytes MoulinMajority.WithoutKeyFile.OnBytes.SolverCalls MoulinMajority.WithoutKeyFile.OnBytes.KemSolverCalls
noncomputable section
namespace MoulinMajority.WithoutKeyFile.StandardKem.OwnKeys
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Reduction
open MoulinMajority.StandardKem (toStandard standard spread standard_same)
open MoulinMajority.StandardKem.OwnKeys (Counts)
open MoulinMajority.AnyDepth (own guessed)
open MoulinMajority.WithoutKeyFile.AnyDepth (fixedTerms further hard)
open MoulinMajority.StandardKem.OwnKeys.Values
set_option exponentiation.threshold 6000
variable {G : Setup} {k : Kit G}

theorem further_le (hk : k.Ok) {level n M A Y ε} (hs : Common.Sends Play.isOra A M)
    (hY : ∀ κ < G.maxKeys, Clean.advantage G κ (reduced (k := k) fun i => (·.2.1.2) <$> front k n A i) ≤ Y)
    (hε : ∀ m < k.m, ∀ p, k.host p = p → standard k.K (solver k level n m p A) ≤ ε) : further k level n A ≤ priced k level n M Y ε := by
  refine add_le_add (add_le_add (add_le_add ?_ (term_le hk hs hε)) le_rfl) le_rfl
  refine (sum_le_card_nsmul _ _ (1.07 * Y ^ (511 / 512 : ℝ)) fun κ hκ => ?_).trans_eq (by rw [card_range, nsmul_eq_mul])
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Clean.hard_nonneg ..) (hY κ (mem_range.1 hκ)) (by norm_num)) (by norm_num)
theorem atPrograms : AtPrograms := fun G k level n M hk hc A h c1 c2 hs _ _ hY hε =>
  ((MoulinMajority.WithoutKeyFile.AnyDepth.Main.combined level G k n M hk hc).2 A h c1 c2 hs).trans (add_le_add (further_le hk hs hY hε) le_rfl)
theorem atCircuits : AtCircuits := fun G k level n M hk hc A q d h c1 c2 hs b => by
  have light κ := Algorithms.light_in_front.2 G k n hk κ
  have one {I' Q' β T : Type} {R' : Q' → Type} {L : Layer (Party G → Bytes) Play.Reply OnBytes.Aim I' R' β} {o' F} {data : L.σ → T} {fits w}
      (r : MoulinMajority.Algorithms.IsAlgorithm L Play.isOra o' F data fits w) (b) : ∃ D, Moulin.TwoPhase.Circuit L o' A 2 q d (w * (M + 2) + 2 * h) b D ∧
        ∀ i, Quantum.SameOnTables o' (F A.shadow i) (D i) := by
    obtain ⟨s, a, r⟩ := r
    obtain ⟨D, c, t⟩ := (Moulin.TwoPhase.below _ _ _ _ _ _ _ _ _ L _ _ _ _ (fun _ => fits) a _ 2 (fun N => w * (N + 2)) 4 r A q d h M c1 hs).1 b
    exact ⟨D, c, fun i σ g x st => (s A.shadow i σ g x).trans (t i σ g x st)⟩
  choose S s1 s2 using fun κ => one (light κ).1 false
  choose T t1 t2 using fun κ => one (light κ).2 b
  choose a r using fun m p => Algorithms.one_kem_key G k m p hk level n
  choose U u1 u2 using fun m p => (Moulin.TwoPhase.below _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => True) (a m p) _ 2 KemSolverCalls.own 4 (r m p) A q d h M c1 hs).2
    _ _ _ _ toStandard rfl (inferInstanceAs (IsEmpty Empty)) False
  refine ⟨S, T, U, fun κ => ⟨s1 κ, t1 κ⟩, fun m p => ⟨u1 m p, u2 m p⟩, fun Y ε hY hε =>
    ((MoulinMajority.WithoutKeyFile.AnyDepth.Main.combined level G k n M hk hc).1 A q d h c1 c2 hs).trans (bound_mono (further_le hk hs (fun κ hκ => ?_)
      fun m hm p hp => (standard_same _ (u2 m p)).trans_le (hε m hm p hp)))⟩
  exact (congrArg₂ (· + ·) (MoulinMajority.Algorithms.same_advantage.1 _ _ (s2 κ)) (MoulinMajority.Algorithms.same_advantage.2.1 _ _ (t2 κ))).trans_le (hY κ hκ)

theorem fixed_le {m H : ℕ} (c : Counts k m H) (hm : m ≤ 2 ^ 39) (hH : H ≤ 2 ^ 30) : fixedTerms k ≤ 1 / 2 ^ 101 := by
  obtain ⟨c1, c2, c3, c4, f, e, -⟩ := c
  have q : (G.maxRuns : ℝ) ≤ 2 ^ 64 := by exact_mod_cast c1
  have r : (G.maxKeys : ℝ) ≤ 2 ^ 23 := by exact_mod_cast c2
  have a : (k.m : ℝ) ≤ 2 ^ 39 := by exact_mod_cast c3.trans hm
  have b : (#{p | k.host p = p} : ℝ) ≤ 2 ^ 30 := by exact_mod_cast c4.trans hH
  have f0 : 0 ≤ k.K.fail := ENNReal.toReal_nonneg
  have e0 : 0 ≤ k.K.clash := ENNReal.toReal_nonneg
  unfold fixedTerms checkError
  exact le_trans (by gcongr : _ ≤ (2 : ℝ) ^ 23 / 2 ^ 133 + 6 * (2 ^ 64 / 2 ^ 329) + 3 * 2 ^ 23 / 2 ^ 146 +
    2 ^ 39 * 2 ^ 30 * (1 / 2 ^ 174 + 2 ^ 39 * (2 ^ 30 + 1) * (1 / 2 ^ 255))) (by norm_num)
theorem term_at {m H : ℕ} (c : Counts k m H) {ε : ℝ} (e : 0 ≤ ε) :
    kemTerm k (2 ^ 73) ε ≤ m * H * (ε + 2 ^ 38 * (2 ^ 73 + 2) * (1 / 2 ^ 255)) := by
  obtain ⟨-, -, c3, c4, -, -, s⟩ := c
  have a : (k.m : ℝ) ≤ m := by exact_mod_cast c3
  have b : (#{p | k.host p = p} : ℝ) ≤ H := by exact_mod_cast c4
  have s0 : 0 ≤ spread k.K := ENNReal.toReal_nonneg
  unfold kemTerm
  rw [Nat.cast_pow, Nat.cast_ofNat]
  gcongr
theorem priced_le {m H : ℕ} (c : Counts k m H) (hm : m ≤ 2 ^ 39) (hH : H ≤ 2 ^ 30) {Y y ε : ℝ} (y0 : 0 ≤ Y) (hy : Y ^ (511 / 512 : ℝ) ≤ y) (e : 0 ≤ ε) :
    priced k 0 0 (2 ^ 73) Y ε ≤ 2 ^ 23 * (1.07 * y) + m * H * (ε + 2 ^ 38 * (2 ^ 73 + 2) * (1 / 2 ^ 255)) + 1 / 2 ^ 101 := by
  have r : (G.maxKeys : ℝ) ≤ 2 ^ 23 := by exact_mod_cast c.2.1
  have y1 := Real.rpow_nonneg y0 (511 / 512 : ℝ)
  unfold priced
  rw [if_pos (by norm_num), add_zero]
  exact add_le_add (add_le_add (by gcongr) (OwnKeys.term_at c e)) (fixed_le c hm hH)
theorem figures : Figures := fun G k => by
  have zero : (0 : ℝ) ^ (511 / 512 : ℝ) ≤ 0 := (Real.zero_rpow (by norm_num)).le
  have deep := root_at (j := 59) (c := 1.1 / 2 ^ 59) (by norm_num) (by norm_num)
  have flat := root_at (j := 96) (c := 1.15 / 2 ^ 96) (by norm_num) (by norm_num)
  have hash := MoulinMajority.AnyDepth.classicalValues.2.2.1
  have s0 : 0 ≤ spread k.K := ENNReal.toReal_nonneg
  refine ⟨fun c => ⟨fun _ e => (OwnKeys.term_at c e).trans (by push_cast; linarith), ?_, ?_, ?_⟩,
    fun c => ⟨fun _ e => (OwnKeys.term_at c e).trans (by push_cast; linarith), ?_, ?_, ?_⟩,
    fun c => ⟨fun _ e => (OwnKeys.term_at c e).trans (by push_cast; linarith), ?_, ?_, ?_⟩, fun a b => ?_, fun a b => ?_⟩
  · exact value_le (r := 0.96 / 2 ^ 41) (priced_le c (by norm_num) (by norm_num) le_rfl zero le_rfl) (by norm_num) (by norm_num) (by norm_num)
  · exact value_le (r := 0.99 / 2 ^ 15) (priced_le c (by norm_num) (by norm_num) (by norm_num) deep (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  · exact (add_le_add (priced_le c (by norm_num) (by norm_num) (by norm_num) flat (by norm_num)) hash).trans (by norm_num)
  · exact value_le (r := 1.423 / 2 ^ 39) (priced_le c (by norm_num) (by norm_num) le_rfl zero le_rfl) (by norm_num) (by norm_num) (by norm_num)
  · exact value_le (r := 1.41 / 2 ^ 12) (priced_le c (by norm_num) (by norm_num) (by norm_num) deep (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  · exact (add_le_add (priced_le c (by norm_num) (by norm_num) (by norm_num) flat (by norm_num)) hash).trans (by norm_num)
  · exact value_le (r := 1.419 / 2 ^ 38) (priced_le c le_rfl le_rfl le_rfl zero le_rfl) (by norm_num) (by norm_num) (by norm_num)
  · exact value_le (r := 1.415 / 2 ^ 11) (priced_le c le_rfl le_rfl (by norm_num) deep (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  · exact (add_le_add (priced_le c le_rfl le_rfl (by norm_num) flat (by norm_num)) hash).trans (by norm_num)
  · unfold kemTerm; rw [a, b]; push_cast; linarith
  · unfold kemTerm; rw [a, b]; push_cast; linarith
end MoulinMajority.WithoutKeyFile.StandardKem.OwnKeys
