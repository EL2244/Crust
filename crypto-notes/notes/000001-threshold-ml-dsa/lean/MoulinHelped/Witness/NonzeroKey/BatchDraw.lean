import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import MoulinHelped.Proof.PostPlan
import MoulinHelped.Proof.Simulation.LinkPlan
import MoulinHelped.Witness.Runs.BatchNfRun
import MoulinHelped.Witness.Runs.MoreSigTable
open Moulin.Engine Moulin.Sampler MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.Keyed
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.Witness.More
open Moulin.Sampler (draw value weights)
variable {G : Setup}

theorem one_draw : (1 : ℤ) ∈ (draw 13.2 155 16).support := by
  have r1 (k : ℕ) : Moulin.Sampler.r 13.2 k ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (by positivity))
  have Z : Moulin.Sampler.Z 13.2 155 ≤ 311 := by
    have := sum_le_card_nsmul (Icc 1 155) (Moulin.Sampler.r 13.2) 1 fun k _ => r1 k
    rw [Nat.card_Icc] at this; unfold Moulin.Sampler.Z; norm_num at this; linarith
  have Z1 := Engine.one_le_Z (s := 13.2) (K := 155)
  have half : 1 / 2 ≤ Moulin.Sampler.r 13.2 1 := le_trans (by norm_num) (Real.add_one_le_exp _)
  have m : 0 < Moulin.Sampler.m 13.2 155 16 1 := Nat.floor_pos.2 (by rw [le_div_iff₀ (by linarith)]; norm_num; linarith)
  have lt : 2 * Moulin.Sampler.c 13.2 155 16 1 < 256 ^ 16 := by
    have h := (one_div_pos.2 (one_pos.trans_le Z1)).trans_le (Engine.zero_mem (n := 16)).1
    exact Nat.lt_of_sub_pos (Nat.cast_pos.1 ((div_pos_iff_of_pos_right (by positivity)).1 h))
  have c := Engine.c_succ (s := 13.2) (K := 155) (n := 16) (k := 1) (by norm_num)
  have s : Engine.sizeOf 13.2 155 16 (Moulin.Sampler.c 13.2 155 16 (1 + 1)) = 1 := by
    refine card_eq_one.2 ⟨1, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨by simp, by omega⟩, fun k hk => ?_⟩⟩
    obtain ⟨h1, h2⟩ := mem_filter.1 hk
    by_contra n
    have := Engine.c_anti (s := 13.2) (K := 155) (n := 16) (show 1 + 1 ≤ k by have := (mem_Icc.1 h1).1; omega)
    omega
  rw [PMF.mem_support_iff, Engine.draw_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  refine div_pos (Nat.cast_pos.2 (card_pos.2 ⟨2 * Moulin.Sampler.c 13.2 155 16 (1 + 1), mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩⟩)) (by positivity)
  rw [Engine.signed, if_neg (by omega), Nat.mul_div_cancel_left _ two_pos, s]; rfl
theorem weight_value (p : PMF ℤ) (h0 : 0 ∈ p.support) (h1 : 1 ∈ p.support) {k : ℕ} {ws : List ℕ} (hk : k ∈ ws) :
    (k : ℤ) ∈ (value p ws).support := by
  have step (a : PMF ℤ) (x u : ℤ) (l : ℕ) (hx : x ∈ a.support) (hu : u ∈ p.support) :
      x + l * u ∈ (do let v ← a; let y ← p; pure (v + l * y) : PMF ℤ).support :=
    (PMF.mem_support_bind_iff ..).2 ⟨x, hx, (PMF.mem_support_bind_iff ..).2 ⟨u, hu, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  have all (l : List ℕ) : ∀ (a : PMF ℤ) (x : ℤ), x ∈ a.support →
      let b := l.foldl (fun acc (k : ℕ) => do let v ← acc; let y ← p; pure (v + k * y)) a
      x ∈ b.support ∧ (k ∈ l → x + k ∈ b.support) := by
    induction l with
    | nil => exact fun a x hx => ⟨hx, nofun⟩
    | cons e l ih =>
      intro a x hx
      have z := ih _ x (by simpa only [mul_zero, add_zero] using step a x 0 e hx h0)
      refine ⟨z.1, fun m => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact (ih _ _ (by simpa only [mul_one] using step a x 1 k hx h1)).1
      · exact z.2 m
  have := (all ws (pure 0) 0 ((PMF.mem_support_pure_iff ..).2 rfl)).2 hk
  rw [zero_add] at this
  exact this
def dith (r : Row) : Pair := (fun i => if i.val = 512 ∧ 20704416796806 ∈ weights r.d1.1 r.d1.2 then 20704416796806 else 0, 0)
def δ₁ (r : Row) : ℕ → Pair := nth fun _ : Fin 64 => dith r
theorem δ₁_mem (r : Row) : δ₁ r ∈ (nth <$> each 64 fun _ => dither r).support := by
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨_, Chain.mem_each fun _ => ?_, rfl⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨(dith r).1, Chain.mem_each fun i => ?_, (PMF.mem_support_bind_iff ..).2
    ⟨0, Chain.mem_each fun _ => Chain.zero_value _ Chain.zero_draw _, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  simp only [dith]
  split_ifs with h
  · exact weight_value _ Chain.zero_draw one_draw h.2
  · exact Chain.zero_value _ Chain.zero_draw _
theorem tb_weight (key : KeyInfo) : 20704416796806 ∈ weights (tb key).roundingRow.d1.1 (tb key).roundingRow.d1.2 := by
  have e : (tb key).roundingRow.d1 = narrowChain 1 Class.c32.row.d1 := by simp only [Task.roundingRow, Setup.roundingRow, Setup.f, trio]
  rw [e]; decide +kernel
theorem rounded_dith (key : KeyInfo) (k : ℕ) :
    ((flat (rounded (tb key) 0 (dith (tb key).roundingRow)) k : ℤ) : Fq) = if k = 512 then 1 else 0 := by
  have e : (((20704416796806 : ℤ) + (-((20704416796806 : ℤ) : Moulin.Fp)).valMinAbs : ℤ) : Fq) = 1 := by decide +kernel
  simp only [flat, nth_eq, rounded, residue, both, dith, tb_weight, and_true, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.zero_apply,
    mul_zero, zero_sub, Int.cast_zero, neg_zero, ZMod.valMinAbs_zero, add_zero, dite_eq_ite, ite_self]
  split_ifs with h1 h2 h3
  all_goals first | exact e | omega | simp

theorem exists_flat (hS : Shifts) (hG : G.Ok) (hC : G.corrupt = ∅) (t : Task G) (ht : t.Ok) (hF : t.plan.Fits t) (δ : Row → ℕ → Pair)
    {T : Table G} (hT : More.Plain T) (v : Vals) : ∃ T' : Table G, (∀ i j, T' i j .rounding = 0) ∧
      (∀ n, Find.totals t (own' t T' δ) false n = Find.totals t (own' t T δ) false n) ∧
      ∀ j ∈ t.dealtTo true, t.plan.points t j (own' t T' δ j) true = MoulinMajority.cut (t.plan.count t true) v := by
  obtain ⟨shift, hu, hmove⟩ := hS G t true hG ht
  let S : SessionView G := ⟨t, t.plan, fun j => (⟨fun _ => none, (own' t T δ j).received, ∅⟩, dithOf t δ j)⟩
  obtain ⟨hpts, -⟩ := hmove S rfl hF (fun i _ j _ _ => ⟨rfl, rfl⟩) T v
  have hC' : ∀ j, j ∉ G.corrupt := fun j => by rw [hC]; exact notMem_empty j
  have same : ∀ i j u, u ≠ .point true → u ≠ .deal true → (T + shift v) i j u = T i j u := fun i j u h1 h2 => by
    show T i j u + shift v i j u = _
    rw [hu v i j u h1 h2, add_zero]
  have keys (U : Table G) (j) : (own' t U δ j).streams = (S.holds U j).streams := by
    funext i; simp [SessionView.holds, own', ownOf, S, hC' i]
  have hand (j) : (own' t (T + shift v) δ j).received true = (own' t T δ j).received true := by
    funext i
    show t.plan.entry t i (own' t (T + shift v) δ i) true j = t.plan.entry t i (own' t T δ i) true j
    rw [entry_congr t t.plan i (keys _ i), (hpts i (hC' i)).1, entry_congr t t.plan i (keys T i)]
  refine ⟨T + shift v, fun i j => (same i j .rounding nofun nofun).trans (hT i j .rounding nofun nofun), fun n => ?_, fun j hj => ?_⟩
  · have hf (j i : Party G) (u : Use) (hu' : u = .point false ∨ u = .deal false) :
        ((own' t (T + shift v) δ j).streams i).1 u = ((own' t T δ j).streams i).1 u ∧
        ((own' t (T + shift v) δ j).streams i).2 u = ((own' t T δ j).streams i).2 u := by
      rcases hu' with rfl | rfl <;> exact ⟨same _ _ _ (by simp) (by simp), same _ _ _ (by simp) (by simp)⟩
    simp only [Find.totals]
    rw [through_congr' G.point (s := t.core false) (g := fun j => t.plan.points t j (own' t T δ j) false) fun j _ =>
      points_congr' t t.plan j false (hf j) (funext fun i => congrFun
        (entry_congr' t t.plan i (o := own' t (T + shift v) δ i) (o' := own' t T δ i) false fun l u h => (hf i l u h).1) j)]
  · rw [points_congr' t t.plan j (o' := S.holds (T + shift v) j) true (fun i u _ => by rw [keys]; exact ⟨rfl, rfl⟩) (hand j),
      (hpts j (hC' j)).2 hj, points_congr' t t.plan j (o := S.holds T j) (o' := own' t T δ j) true
        (fun i u _ => by rw [keys]; exact ⟨rfl, rfl⟩) rfl, hT.kept, zero_add]
    simp [vanishing, hC, S]

def v₁ : Vals := fun n => (0, if n % 2816 = 512 then 3 else 0)
theorem tb_rounders (key : KeyInfo) : (tb key).rounders = univ := by
  simp only [Task.rounders, tb_holders, Fin.sort_univ]
  rw [List.take_of_length_le (by simp [Task.f, Setup.f, trio])]
  exact List.toFinset_finRange _
section
variable {key : KeyInfo} {T : Table (trio 1)} (hr : ∀ i j, T i j .rounding = 0)
  (hp : ∀ j, (tb key).plan.points (tb key) j (own' (tb key) T δ₁ j) true = MoulinMajority.cut ((tb key).plan.count (tb key) true) v₁)
include hr hp
omit hp in
theorem flat_pad (j : Party (trio 1)) : padOver j (tb key).rounders (own' (tb key) T δ₁ j).streams .rounding = 0 := by
  simp [padOver, own', ownOf, hr, nth_zero']
theorem flat_share (i : Party (trio 1)) : (tb key).plan.additiveShare (tb key) i (own' (tb key) T δ₁ i) = 0 := funext fun n => by
  rw [Plan.additiveShare, Plan.weightedMask, Plan.cx_plain rfl, hp, flat_pad hr]
  simp [MoulinMajority.cut, v₁]
theorem flat_fields (n : ℕ) : ∑ i ∈ (tb key).rounders, ((tb key).plan.roundingMessage (tb key) i (own' (tb key) T δ₁ i) n).2 = 0 := by
  by_cases hn : n < 2816 * 8
  swap
  · refine sum_eq_zero fun i hi => ?_
    rw [Plan.roundingMessage, if_pos hi]
    exact if_neg hn
  have one : ∑ i ∈ (tb key).rounders, (weightIn (tb key).rounders i).2 = 1 := by
    rw [← Prod.snd_sum, sum_congr rfl fun i hi => show weightIn _ i = _ from if_pos hi, tb_rounders,
      weights_sum ⟨⟨0, by decide⟩, mem_univ _⟩ trio_point_inj (fun a _ => trio_point_le a) 0]
    rfl
  have e (i) (hi : i ∈ (tb key).rounders) : ((tb key).plan.roundingMessage (tb key) i (own' (tb key) T δ₁ i) n).2 =
      (if n % 2816 = 512 then 1 else 0) - (weightIn (tb key).rounders i).2 * if n % 2816 = 512 then 3 else 0 := by
    have d : (own' (tb key) T δ₁ i).dither (n / 2816) = dith (tb key).roundingRow := by
      show dithOf (tb key) δ₁ i _ = _
      rw [dithOf, if_pos ⟨hi, by show 4 ≠ 0; norm_num⟩, δ₁, nth_eq, dif_pos (by omega)]
    rw [Plan.roundingMessage, if_pos hi, flat_pad hr, add_zero, Plan.weightedMask, Plan.cx_plain rfl, hp]
    refine (if_pos hn).trans ?_
    show ((flat ((tb key).plan.roundedShare _ _ _ _) _ : ℤ) : Fq) - _ * (if n < 5632 * 4 + (tb key).macCount.2 + 16 then _ else _) = _
    rw [if_pos (by omega), Plan.roundedShare, flat_share hr hp, d, ← rounded_dith key]
    rfl
  rw [sum_congr rfl e, sum_sub_distrib, ← sum_mul, one, one_mul, sum_const, tb_rounders, Finset.card_fin]
  split_ifs
  · show (3 : ℕ) • (1 : Fq) - 3 = 0; simp
  · simp
end
end MoulinHelped.Witness.Keyed
