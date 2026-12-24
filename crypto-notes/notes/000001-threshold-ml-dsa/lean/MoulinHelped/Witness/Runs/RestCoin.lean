import MoulinHelped.Proof.AlgShift
import MoulinHelped.Proof.Programs.All
import MoulinHelped.Witness.Runs.HandsBVal
import MoulinHelped.Witness.Runs.HandsLate2
import MoulinHelped.Witness.Runs.KeyAlgLined
import MoulinHelped.Witness.Runs.ReadyEarly
import MoulinHelped.Witness.Runs.ReqRun
import MoulinHelped.Witness.Runs.RestPlan
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

def coinBit (j : ℕ) : Bool := j < 552 && !(460 ≤ j && j < 506)
def coinSign (n : ℕ) : Moulin.Fp := if 247808 ≤ n ∧ coinBit (n - 247808) then sqrtLow 1 else -sqrtLow 1
def coinC : Coin := (fun u => ⟨(∑ l ∈ range 46, 2 ^ l * (coinBit (46 * u + l)).toNat) % 2 ^ 46, Nat.mod_lt _ (by positivity)⟩,
  fun j => coinBit (552 + j))
theorem gn_coinC : coinC.gn = 2 ^ 41 := by decide +kernel

theorem coin_root_sq : sqrtLow 1 * sqrtLow 1 = 1 := by simpa using (Up.root_spec 1).2
theorem coin_root_ne : sqrtLow 1 ≠ 0 := fun h => by simpa [h] using coin_root_sq
theorem coinSign_sq (n : ℕ) : coinSign n ^ 2 = 1 := by
  unfold coinSign; split <;> simp [sq, coin_root_sq]
theorem coinSign_ne (n : ℕ) : coinSign n ≠ 0 := fun h => by simpa [h] using coinSign_sq n

theorem progSign_coin {y : Vals} {v : Dealt} {n : ℕ} (hy : (y n).1 = v false n ^ 2) (hv : v false n = coinSign n) :
    progSignAt y v n = if 247808 ≤ n ∧ coinBit (n - 247808) then 1 else -1 := by
  unfold progSignAt signsOf
  rw [read_smul]
  show (sqrtLow (y n).1)⁻¹ * v false n = _
  rw [hy, hv, coinSign_sq, coinSign]
  split
  · exact inv_mul_cancel₀ coin_root_ne
  · rw [mul_neg, inv_mul_cancel₀ coin_root_ne]

theorem bitAt_coin {E : ℕ → Moulin.Fp} (hE : ∀ n < 62716 * 4, E n = if 247808 ≤ n ∧ coinBit (n - 247808) then 1 else -1) {j : ℕ}
    (hj : j < 764) : bitAt 4 E 0 j = coinBit j := by
  unfold bitAt isOne
  rw [hE _ (by omega), show 61952 * 4 + 764 * 0 + j - 247808 = j by omega]
  by_cases h : coinBit j = true
  · rw [if_pos ⟨by omega, h⟩]; simp [h]
  · rw [if_neg fun h' => h h'.2]; simp [h, Prog.neg_one_ne_one']

theorem coinOf_coin {E : ℕ → Moulin.Fp} (hE : ∀ n < 62716 * 4, E n = if 247808 ≤ n ∧ coinBit (n - 247808) then 1 else -1) :
    coinOf 4 E 0 = coinC ∧ gateVal 4 E 0 = 0 := by
  refine ⟨Prod.ext (funext fun u => Fin.ext ?_) (funext fun j => bitAt_coin hE (by omega)), ?_⟩
  · have h : numAt 4 E 0 (46 * u) 46 = ∑ l ∈ range 46, 2 ^ l * (coinBit (46 * u + l)).toNat :=
      sum_congr rfl fun l hl => by rw [bitAt_coin hE (by have := mem_range.1 hl; omega)]
    exact congrArg (· % 2 ^ 46) h
  · unfold gateVal numAt
    refine sum_eq_zero fun l hl => ?_
    have := mem_range.1 hl
    rw [show 0 / 2 = 0 from rfl, bitAt_coin hE (by omega)]
    simp [coinBit, show ¬ (676 + l < 552) by omega]

attribute [local irreducible] batchProgram in
theorem coin_out {r : Row} {y : Vals} {live : ℕ → ℕ} {v : Dealt} (hl : ∀ i, live i < 2 * 4)
    (hy : ∀ n < 62716 * 4, (y n).1 = v false n ^ 2 ∧ v false n = coinSign n) {out : Outputs Affine}
    (h : ∀ last, (batchProgram r (cell true) (signsOf y) 4 live).Sem v last → ∃ ys P, P ∧ last ys P out) :
    (out.revealed 0).isSome ∧ read v (out.shared (.noise 0) 0) = ((2 ^ 41 : ℕ) : Moulin.Fp) ∧
      ∀ j, read v (out.shared (.noise 0) (1 + j)) = hotOf 0 j := by
  obtain ⟨ys, P, hP, hl⟩ := h _ (Prog.semBatch_of Prog.semCoins' r y 4 live v le_rfl (by norm_num) dvd_rfl hl)
  have hE : ∀ n < 62716 * 4, progSignAt y v n = if 247808 ≤ n ∧ coinBit (n - 247808) then 1 else -1 :=
    fun n hn => progSign_coin (hy n hn).1 (hy n hn).2
  obtain ⟨-, htold, hcond, hval⟩ := hl fun n hn => by rw [hE n hn]; split <;> simp
  obtain ⟨hc, hg⟩ := coinOf_coin hE
  have hgood : goodOf ys 0 = 1 := by rw [(hcond.1 hP).2 0 (by norm_num), hg, if_pos (by norm_num)]
  have hsel : selOf ys 0 = some 0 := by simp [selOf, hgood]
  have ht : toldOf 4 ys 0 := ⟨by norm_num, by rw [hsel]; rfl⟩
  have hz : (zOf 4 ys (progSignAt y v) (.ofNat 8 (0 / 4))).2 (.ofNat 4 0) = (coinC, 0) := by
    show (coinOf 4 (progSignAt y v) 0, (((selOf ys 0).elim 0 (gateVal 4 (progSignAt y v)) : ℕ) : Moulin.Fp)) = _
    rw [hc, hsel, Option.elim_some, hg, Nat.cast_zero]
  refine ⟨(htold 0).2 ht, ?_, fun j => ?_⟩
  · rw [hval hP]; simp only [withSpare, batchFirst, if_pos ht, hz, gn_coinC, add_zero]
  · rw [hval hP, add_comm 1 j]; simp only [withSpare, batchFirst, if_pos ht, hz]

theorem held_curve_at (t : Task G) (o : Party G → PartyState G) (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hA : Find.Agree t o)
    (hsd : ∀ b, ∀ j ∈ t.parties, j ∈ t.dealtTo b) (h : Affine) :
    ∃ α : ℕ → Moulin.Fp, (∀ j ∈ t.parties, t.plan.eval t j (o j) h = ∑ m ∈ range (t.f + 1), (G.point j : Moulin.Fp) ^ m * α m) ∧
      α 0 = read (Find.totals t o) h := by
  obtain ⟨c, hc⟩ := Find.points_onCurve hG ht hn hA
  refine ⟨fun m => h.linear (fun b n => (c b m n).1) + if m = 0 then h 0 else 0, fun j hj => ?_, ?_⟩
  · have e : (fun b n => (t.plan.points t j (o j) b n).1) =
        ∑ m ∈ range (t.f + 1), (G.point j : Moulin.Fp) ^ m • fun (b : Bool) n => (c b m n).1 := by
      funext b n; rw [hc b j (hsd b j hj), vals_curve_fst]; simp [Finset.sum_apply]
    show h (fun b n => (t.plan.points t j (o j) b n).1) = _
    rw [e, congrFun (AffineMap.decomp h)]
    simp [map_sum, mul_add, sum_add_distrib]
  · rw [Find.totals_eq hG ht hn hc, read, congrFun (AffineMap.decomp h) fun b n => (c b 0 n).1]
    simp

theorem tb_seats (key : KeyInfo) : ∀ b, ∀ j ∈ (tb key).parties, j ∈ (tb key).dealtTo b := by
  intro b j _
  have hold : (tb key).parties = univ := rfl
  cases b
  · show j ∈ (tb key).dealers
    simp only [Task.dealers, tb_holders, Fin.sort_univ]
    rw [List.take_of_length_le (by simp [Task.f, trio])]
    exact List.mem_finRange j
  · show j ∈ (if (tb key).receivers = ∅ then (tb key).parties else (tb key).receivers).sort (· ≤ ·)
    rw [if_pos (show (tb key).receivers = ∅ from rfl), hold, Fin.sort_univ]; exact List.mem_finRange j

theorem tb_core (key : KeyInfo) : ((tb key).core false).Nonempty := by
  refine ⟨⟨0, by simp [trio]⟩, ?_⟩
  have hold : (tb key).parties = univ := rfl
  simp only [Task.core, Task.dealtTo, Task.dealers, Task.degree, hold, tb_holders, Fin.sort_univ, List.mem_toFinset]
  rw [List.filter_eq_self.2 (fun x _ => by simp only [decide_eq_true_eq]; exact notMem_empty x)]
  refine List.mem_iff_getElem.2 ⟨0, ?_, ?_⟩
  · simp [trio]
  · simp

attribute [local irreducible] batchProgram in
theorem tb_run (key : KeyInfo) (e : ℕ → Affine) (live : ℕ → ℕ) :
    (tb key).plan.program e live = batchProgram (tb key).row (cell true) e 4 live := rfl

theorem batch_coins : BatchCoins := by
  intro key hkey
  obtain ⟨δ, hδ⟩ := exists_dith
  have hok := tb_ok key hkey
  have hon : (trio 1).members key.committee = univ := by rw [hkey]; exact trio_on_zero
  obtain ⟨T, hb, hT⟩ := make_values_gen shifts (trio_ok 1) rfl (tb key) hok (planned _ (trio_ok 1) _ hok rfl) (tb_core key)
    (by intro j _; show j ∈ (trio 1).members key.committee; rw [hon]; exact mem_univ _)
    (by show _ ≤ _ + _ + 16 + _ + _; omega) δ coinSign coinSign_ne
  have hnonce : ∀ j, (batchReplies 0).nonces j = .inl (3 + j.val) ∧ ∀ j' i, (batchReplies 0).nonces j' = .inl i → i < 6 := by
    intro j
    refine ⟨rfl, fun j' i h => ?_⟩
    simp only [batchReplies, if_true, Sum.inl.injEq] at h
    have := j'.2; simp [trio] at this; omega
  have haud : #(batchReplies 2).audited = (tb key).attempts ∧ (batchReplies 2).audited ⊆ range (2 * (tb key).attempts) := by
    refine ⟨by simp [batchReplies, Task.attempts], ?_⟩
    simp only [batchReplies, show (2 : ℕ) ≠ 0 by omega, if_false, if_true]
    exact range_subset.2 (by simp [Task.attempts]; omega)
  obtain ⟨N, κ, hbe⟩ := BatchEarly.of planned hkey hδ hnonce haud hb
  have hA := agree_ownOf (tb key) T (dithOf (tb key) δ)
  let i₀ : Party (trio 1) := ⟨0, by decide⟩
  obtain ⟨r₂, out, -, hκ, hsq, -, -, hsem⟩ := pass_sem planned (trio_ok 1) hok rfl hA
    (replies_true (tb key) _ batchReplies (N := N) fun _ => haud) (hbe.done i₀)
  rw [tb_run] at hsem
  obtain ⟨htold, h0, hj⟩ := coin_out (r := (tb key).row) (live_lt (tb key) r₂ (by show 0 < 4; norm_num))
    (fun n hn => ⟨(hsq n hn).1, hT n hn⟩) hsem
  have hκj : ∀ j, κ j = (tb key).plan.ended (tb key) out r₂ := fun j => (kappa_common hbe j i₀).trans hκ
  obtain ⟨X, hX⟩ := out_curve (tb key) (own' (tb key) T δ) (trio_ok 1) hok rfl hA (tb_seats key)
    (engine_kept (tb key) i₀ rfl _ _ (hbe.done i₀)) (.nonce 0)
  choose α hα hα0 using fun k => held_curve_at (tb key) (own' (tb key) T δ) (trio_ok 1) hok rfl hA (tb_seats key)
    (out.shared (.noise 0) k)
  refine ⟨T, δ, N, κ, hbe, fun j => by rw [hκj j]; exact htold, X, fun m k => (α k m, 0), fun j => ?_, fun j => ?_,
    (hα0 0).trans h0, fun j => (hα0 _).trans (hj j)⟩
  · have h := hX j (mem_univ _)
    rw [tb_f, ← kappa_common hbe j i₀] at h
    exact h
  · funext k
    have h := hα k j (mem_univ _)
    rw [tb_f] at h
    show (κ j).out j (own' (tb key) T δ j) (.noise 0) k = _
    rw [hκj j]
    exact Prod.ext (by rw [vals_curve_fst]; exact h) (by rw [vals_curve_snd]; simp [Plan.ended])
end MoulinHelped.Witness
