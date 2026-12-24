import MoulinHelped.StandardKem.OwnKeys.Statement
import MoulinHelped.StandardKem.Main
import MoulinHelped.AnyDepth.Main
import MoulinMajority.StandardKem.OwnKeys.Values
/-! # Proofs for a key of ML-KEM for each committee -/
open MoulinHelped.ManyKeys MoulinHelped.OnBytes
noncomputable section
namespace MoulinHelped.StandardKem.OwnKeys
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Reduction
open MoulinMajority.AnyDepth (own guessed)
open MoulinHelped.AnyDepth (fixedTerms further hard)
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
  ((MoulinHelped.AnyDepth.Main.combined level G k n M hk hc).2 A h c1 c2 hs).trans (add_le_add (further_le hk hs hY hε) le_rfl)
theorem atCircuits : AtCircuits := fun G k level n M hk hc A q d h c1 c2 hs b => by
  have light κ := Algorithms.light_in_front.2 G k n hk κ
  have one {I' Q' β T : Type} {R' : Q' → Type} {L : Layer (Party G → Bytes) Play.Reply OnBytes.Aim I' R' β} {o' F} {data : L.σ → T} {fits w}
      (r : Algorithms.IsAlgorithm L Play.isOra o' F data fits w) (b) : ∃ D, Moulin.TwoPhase.Circuit L o' A 2 q d (w * (M + 2) + 2 * h) b D ∧
        ∀ i, Quantum.SameOnTables o' (F A.shadow i) (D i) := by
    obtain ⟨s, a, r⟩ := r
    obtain ⟨D, c, t⟩ := (Moulin.TwoPhase.below _ _ _ _ _ _ _ _ _ L _ _ _ _ (fun _ => fits) a _ 2 (fun N => w * (N + 2)) 4 r A q d h M c1 hs).1 b
    exact ⟨D, c, fun i σ g x st => (s A.shadow i σ g x).trans (t i σ g x st)⟩
  choose S s1 s2 using fun κ => one (light κ).1 false
  choose T t1 t2 using fun κ => one (light κ).2 b
  choose a r using (Algorithms.kem_linear G k level n hk).2
  choose U u1 u2 using fun m p => (Moulin.TwoPhase.below _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => True) (a m p) _ 2 (fun N => 2 ^ 47 * (N + 2)) 4 (r m p) A q d h M c1 hs).2
    _ _ _ _ toStandard rfl (inferInstanceAs (IsEmpty Empty)) False
  refine ⟨S, T, U, fun κ => ⟨s1 κ, t1 κ⟩, fun m p => ⟨u1 m p, u2 m p⟩, fun Y ε hY hε =>
    ((MoulinHelped.AnyDepth.Main.combined level G k n M hk hc).1 A q d h c1 c2 hs).trans (bound_mono (further_le hk hs (fun κ hκ => ?_)
      fun m hm p hp => (standard_same _ (u2 m p)).trans_le (hε m hm p hp)))⟩
  exact (congrArg₂ (· + ·) (Algorithms.same_advantage.1 _ _ (s2 κ)) (Algorithms.same_advantage.2.1 _ _ (t2 κ))).trans_le (hY κ hκ)

theorem fixed_le {m H : ℕ} (c : Counts k m H) (hm : m ≤ 2 ^ 39) (hH : H ≤ 2 ^ 30) : fixedTerms k ≤ 1 / 2 ^ 101 := by
  obtain ⟨c1, c2, c3, c4, f, e, -⟩ := c
  have q : (G.maxRuns : ℝ) ≤ 2 ^ 64 := by exact_mod_cast c1
  have r : (G.maxKeys : ℝ) ≤ 2 ^ 23 := by exact_mod_cast c2
  have a : (k.m : ℝ) ≤ 2 ^ 39 := by exact_mod_cast c3.trans hm
  have b : (#{p | k.host p = p} : ℝ) ≤ 2 ^ 30 := by exact_mod_cast c4.trans hH
  have f0 : 0 ≤ k.K.fail := ENNReal.toReal_nonneg
  have e0 : 0 ≤ k.K.clash := ENNReal.toReal_nonneg
  unfold fixedTerms checkError
  exact le_trans (by gcongr : _ ≤ (2 : ℝ) ^ 23 / 2 ^ 133 + 6 * (2 ^ 64 / 2 ^ 329 + 2 ^ 64 / 2 ^ 169) + 3 * 2 ^ 23 / 2 ^ 146 +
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

/-- Committee ρ has the parties ρ N to ρ N + N - 1, and the first of them are corrupt. -/
def blocks (N T f : ℕ) : Setup where
  n := 2 ^ 23 * N
  maxRuns := 2 ^ 64
  maxKeys := 2 ^ 23
  maxBatches := 2 ^ 64
  maxReshares := 0
  maxAttempts := 2 ^ 64
  corrupt := {j | j.val % N < f}
  committee j := j.val / N
  point j := j.val % N + 1
  threshold _ := T
  params _ := .c32
  f _ := f
open ByteMove.Wit in
theorem met_all : Met := fun N T f h0 h1 h2 h4 h3 => by
  have N0 : 0 < N := by omega
  have lt (j : Party (blocks N T f)) : j.val / N < 2 ^ 23 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact j.2)
  have all (ρ) (hρ : ρ < 2 ^ 23) : #((blocks N T f).members ρ) = N :=
    (congrArg card (filter_congr fun j _ => (and_iff_left (Nat.mod_lt _ N0)).symm)).trans (block_card hρ le_rfl N0)
  have bad (ρ) (hρ : ρ < 2 ^ 23) : #((blocks N T f).members ρ ∩ (blocks N T f).corrupt) = f :=
    (congrArg card (filter_and ..).symm).trans (block_card (c := f) hρ (by omega) N0)
  have none (ρ) (hρ : ¬ ρ < 2 ^ 23) : (blocks N T f).members ρ = ∅ :=
    eq_empty_of_forall_notMem fun j hj => hρ ((mem_filter.1 hj).2 ▸ lt j)
  have hosts : #{p : Party (blocks N T f) | id p = p} = 2 ^ 23 * N :=
    (congrArg card (filter_true_of_mem fun _ _ => rfl)).trans (card_fin _)
  have sp : spread plainKem = 1 / 2 ^ 256 := (spreadFloor _).2.1 fun _ _ _ e => List.ofFn_injective (List.append_cancel_right e)
  refine ⟨blocks N T f, ⟨plainKem, id, 2 ^ 23 * (N * (N - 1))⟩, ⟨⟨fun j => ?_, fun ρ => ⟨fun i hi j hj e => ?_, ?_, ?_⟩⟩, fun j => ?_, fun _ => rfl, fun y c => ?_⟩,
    ⟨le_rfl, le_rfl, le_rfl, by norm_num⟩, fun _ => rfl, fun ρ hρ => ⟨rfl, all ρ hρ, bad ρ hρ⟩, rfl, rfl, rfl, rfl, rfl, rfl, hosts,
    le_rfl, le_rfl, le_rfl, hosts.le, plain_fail.trans_le (by norm_num), plain_clash.trans (by norm_num), sp.trans_le (by norm_num)⟩
  · have := Nat.mod_lt j.val N0
    exact ⟨Nat.le_add_left .., show j.val % N + 1 ≤ 128 by omega⟩
  · have a : i.val / N = ρ := (mem_filter.1 (mem_coe.1 hi)).2
    have b : j.val / N = ρ := (mem_filter.1 (mem_coe.1 hj)).2
    have u := Nat.div_add_mod i.val N
    have v := Nat.div_add_mod j.val N
    have w : i.val < j.val := e
    rw [a] at u; rw [b] at v
    show i.val % N + 1 < j.val % N + 1
    omega
  · by_cases hρ : ρ < 2 ^ 23
    · exact (bad ρ hρ).le
    · rw [none ρ hρ, empty_inter]; exact Nat.zero_le _
  · by_cases hρ : ρ < 2 ^ 23
    · exact .inr ⟨⟨h0, h1⟩, (max_le h2 h4).trans_eq (all ρ hρ).symm, rfl⟩
    · exact .inl (none ρ hρ)
  · exact (Nat.mod_lt j.val N0).trans_eq (all _ (lt j)).symm
  · show (List.ofFn c ++ List.replicate 1536 0).length = 1568
    simp only [List.length_append, List.length_ofFn, List.length_replicate]
end MoulinHelped.StandardKem.OwnKeys
