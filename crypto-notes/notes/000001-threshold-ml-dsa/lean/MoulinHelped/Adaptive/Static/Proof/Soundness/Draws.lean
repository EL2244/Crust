-- Counterpart under static corruption: `MoulinHelped.Proof.Soundness.Draws`.
import MoulinHelped.Adaptive.Static.Proof.Packed.StopDraw
import MoulinHelped.Adaptive.Static.Proof.Packed.StopFam
open Moulin.Engine MoulinMajority MoulinMajority.Check MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Moulin.Proof
open Common (mean)
open Moulin.Base (mean_mono mean_le mean_congr mean_const mean_map mean_sum mean_flat_add)
open MoulinMajority.Check.Stop (reach)
open scoped ENNReal
variable {G : Setup}
attribute [local irreducible] instFintypeF4 instFintypeF8

theorem Stop.mean_le_of_shifts {β F : Type} [Fintype β] [Nonempty β] [AddGroup β] [Fintype F] [Nonempty F] (D : F → β)
    (g : β → ℝ≥0∞) (R : ℝ≥0∞) (h : ∀ T, ∑ δ, g (T + D δ) ≤ R) :
    mean (PMF.uniformOfFintype β) g ≤ R / Fintype.card F := by
  have hc : (Fintype.card F : ℝ≥0∞) * mean (PMF.uniformOfFintype β) g =
      mean (PMF.uniformOfFintype β) (fun T => ∑ δ, g (T + D δ)) := by
    rw [mean_sum]
    calc (Fintype.card F : ℝ≥0∞) * mean (PMF.uniformOfFintype β) g
        = ∑ _δ : F, mean (PMF.uniformOfFintype β) g := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = _ := Finset.sum_congr rfl fun δ _ => (mean_flat_add (D δ) g).symm
  rw [ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast Fintype.card_ne_zero)) (.inl (ENNReal.natCast_ne_top _)), mul_comm, hc]
  exact mean_le _ fun T _ => h T

theorem Stop.draws_of (keeps : Keeps) (shifts : Shifts) (fp : Stop.FamilyP) (fq : Stop.FamilyQ) (st : Stages)
    (kept : Halt.KeptShifts) (fly : Halt.BlindFly) (reads : Halt.BadReads) (moved : Halt.MovedBad) (counted : Halt.Counted) :
    Stop.Draws := by
  intro G α ρ U aim k x z K hG hρ hz hk
  have hK := keeps G ρ hG hρ
  have hS := Stop.stays keeps reads
  have keep : ∀ (x' : Move G) (z' : World G × U.σ), z'.1.Sane ρ →
      ∀ r ∈ (Stop.host ρ U aim x' z').support, r.2.1.Sane ρ ∧ Moves ρ z'.1 x' (r.1, r.2.1) :=
    fun x' z' hz' r hr => ⟨hK.2.1 x' z'.1 (r.1, r.2.1) hz' (hK.2.2 U _ x' z' r hr), hK.2.2 U _ x' z' r hr⟩
  rcases Stop.drawShape keeps hG hρ hz hk (U := U) (aim := aim) (x := x) with hno | ⟨I, said, W, hlaw, hI, hW, hcase⟩
  · rw [mean_congr _ fun r hr => if_neg (hno r hr), mean_const]
    exact zero_le
  have hsup : ∀ T, (said T, W T, z.2) ∈ (Stop.host ρ U aim x z).support := fun T => by
    rw [hlaw, PMF.support_map]
    exact ⟨T, PMF.mem_support_uniformOfFintype T, rfl⟩
  have hWs : ∀ T, (W T).Sane ρ := fun T => (keep x z hz _ (hsup T)).1
  rw [hlaw, mean_map, mean_map, mean_congr _ fun T _ => if_pos ⟨I, (hW T).1⟩,
    mean_congr _ fun T _ => if_pos ⟨I, (hW T).1⟩, mean_const, mul_one]
  have ridk : ∀ (x' : Move G) (z' : World G × U.σ), z'.1.Sane ρ ∧ z'.1.ridAt k = some I →
      ∀ r ∈ (Stop.host ρ U aim x' z').support, r.2.1.Sane ρ ∧ r.2.1.ridAt k = some I := fun x' z' hz' r hr =>
    ⟨(keep x' z' hz'.1 r hr).1, (hS G ρ x' z'.1 (r.1, r.2.1) I 0 hG hρ hz'.1 (keep x' z' hz'.1 r hr).2).2 k hz'.2⟩
  rcases hcase with hhand | hdead | hshift
  · have h0 : ∀ T, Stop.reach (Stop.host ρ U aim) (fun z' => ∃ I' ∈ z'.1.ridAt k, ∃ v < 4,
        z'.1.Hit ρ I' v) (K (said T)) (W T, z.2) = 0 := fun T =>
      Stop.reach_zero (Inv := fun z' : World G × U.σ => z'.1.Sane ρ ∧ z'.1.ridAt k = some I)
        ridk (fun z' hz' ⟨I', hI', v, _, hh⟩ => by
          obtain rfl : I = I' := Option.some.inj (hz'.2.symm.trans hI')
          obtain ⟨a, ha, -⟩ := hh.1
          exact hhand ha)
        (K (said T)) (W T, z.2) ⟨hWs T, (hW T).1⟩
    rw [mean_congr _ fun T _ => h0 T, mean_const]
    exact zero_le
  · have h0 : ∀ T, Stop.reach (Stop.host ρ U aim) (fun z' => ∃ I' ∈ z'.1.ridAt k, ∃ v < 4, z'.1.Hit ρ I' v) (K (said T))
        (W T, z.2) = 0 := fun T =>
      Stop.reach_zero
        (Inv := fun z' : World G × U.σ => (z'.1.Sane ρ ∧ z'.1.ridAt k = some I) ∧ ∀ v, z'.1.Safe ρ I v)
        (fun x' z' hz' r hr => ⟨ridk x' z' hz'.1 r hr, fun v =>
          (hS G ρ x' z'.1 (r.1, r.2.1) I v hG hρ hz'.1.1 (keep x' z' hz'.1.1 r hr).2).1 (hz'.2 v)⟩)
        (fun z' hz' ⟨I', hI', v, _, hh⟩ => by
          obtain rfl : I = I' := Option.some.inj (hz'.1.2.symm.trans hI')
          exact hh.2 (hz'.2 v))
        (K (said T)) (W T, z.2) ⟨⟨hWs T, (hW T).1⟩, fun v => .inl (hdead T)⟩
    rw [mean_congr _ fun T _ => h0 T, mean_const]
    exact zero_le
  have step1 : ∀ T, Stop.reach (Stop.host ρ U aim) (fun z' => ∃ I' ∈ z'.1.ridAt k, ∃ v < 4, z'.1.Hit ρ I' v) (K (said T))
      (W T, z.2) ≤ ∑ v ∈ range 4, Stop.reach (Stop.host ρ U aim) (fun z' => z'.1.Hit ρ I v) (K (said T)) (W T, z.2) := fun T =>
    (Stop.reach_mono (Inv := fun z' : World G × U.σ => z'.1.Sane ρ ∧ z'.1.ridAt k = some I)
      (B' := fun z' => ∃ v ∈ range 4, z'.1.Hit ρ I v) ridk
      (fun z' hz' ⟨I', hI', v, hv, hh⟩ => by
        obtain rfl : I = I' := Option.some.inj (hz'.2.symm.trans hI')
        exact ⟨v, mem_range.2 hv, hh⟩)
      (K (said T)) (W T, z.2) ⟨hWs T, (hW T).1⟩).trans
    (Stop.reach_sum (range 4) (fun v (z' : World G × U.σ) => z'.1.Hit ρ I v) _ _)
  rcases hshift with ⟨hk0, hshift⟩ | ⟨hk, hshift⟩
  swap
  · have ho : Ok I.1 := ⟨hG, hI, hk⟩
    obtain ⟨shift, hsh⟩ := kept G _ ho
    obtain ⟨m0, m1, m3, mv⟩ := moved G _ ho
    obtain ⟨few, fig⟩ := counted G _ ho
    have one {X : Type} [Fintype X] [AddCommGroup X] (v N : ℕ) (e : X → Vals) (h0 : e 0 = 0) (he : ∀ δ, Halt.Hidden I.1 v (e δ))
        (bad : ∀ x γ, Test I.1 γ 3 → ∃ (c : X) (B : Finset X), #B ≤ N ∧ ∀ δ, Halt.Bad I.1 (Halt.moved I.1 x (e δ)) γ v → c + δ ∈ B) :
        mean (PMF.uniformOfFintype (Table G)) (fun T => Stop.reach (Stop.host ρ U aim)
          (fun z' => z'.1.Hit ρ I v) (K (said T)) (W T, z.2)) ≤ N / Fintype.card X := by
      refine Stop.mean_le_of_shifts (fun δ => shift (e δ)) _ _ fun T => ?_
      have e' := fun δ => hshift shift hsh v _ (he δ) T
      simp only [(e' _).1, (e' _).2]
      exact Halt.family keeps st hG hρ hk hsh he z.2 fly reads h0 bad (K (said T)) (fun δ => (e' δ).1 ▸ hWs _) (hW T).2.1
        fun a => (hW T).2.2 v a
    have zP (n) : Halt.spikeP I.1 n 0 = 0 := by funext e; simp [Halt.spikeP, narrow, nth]
    have zQ : Halt.spikeQ I.1 0 = 0 := by funext e; simp [Halt.spikeQ, narrow, nth]
    refine (mean_mono _ fun T _ => step1 T).trans ((mean_sum _ _ _).trans_le (le_trans ?_ fig))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    refine add_le_add (add_le_add (add_le_add
      (one 0 _ (fun u : Kp × Kp => Halt.spikeP I.1 0 u.1 + Halt.spikeP I.1 8 u.2) (by simp [zP]) m0 fun x γ h => ?_)
      (one 1 _ (Halt.spikeP I.1 16) (zP 16) (fun u => (m1 u).1) fun x γ h => ?_))
      (one 2 _ (Halt.spikeP I.1 24) (zP 24) (fun u => (m1 u).2) fun x γ h => ?_))
      (one 3 _ (Halt.spikeQ I.1) zQ m3 fun x γ h => ?_)
    all_goals obtain ⟨f0, f1, f2, f3⟩ := few x γ h; obtain ⟨v0, v1, v2, v3⟩ := mv x γ h
    exacts [⟨_, _, f0, fun δ => (v0 δ).1⟩, ⟨_, _, f1, fun δ => (v1 δ).1⟩, ⟨_, _, f2, fun δ => (v2 δ).1⟩, ⟨_, _, f3, fun δ => (v3 δ).1⟩]
  have hF := hρ I.1 hI hk0
  have bP : ∀ v < 3, mean (PMF.uniformOfFintype (Table G)) (fun T => Stop.reach (Stop.host ρ U aim)
      (fun z' => z'.1.Hit ρ I v) (K (said T)) (W T, z.2)) ≤ Stop.roots (ρ I.1) v / Fintype.card Kp := by
    intro v hv
    obtain ⟨shift, hsh⟩ := Stop.shiftOk shifts hG hI false
    refine Stop.mean_le_of_shifts (fun δ : Kp => shift (Stop.spike (ρ I.1) v (δ, 0))) _ _ fun T => ?_
    have e := fun δ : Kp => hshift shift hsh (Stop.spike (ρ I.1) v (δ, 0)) T
    simp only [(e _).1, (e _).2]
    exact fp G α ρ U aim I v shift hG hρ hI hk0 hv hsh (K (said T)) (W T) z.2
      (fun δ => (e δ).1 ▸ hWs _) (hW T).2.1 (fun a => (hW T).2.2 v a)
  have bQ : mean (PMF.uniformOfFintype (Table G)) (fun T => Stop.reach (Stop.host ρ U aim)
      (fun z' => z'.1.Hit ρ I 3) (K (said T)) (W T, z.2)) ≤ Stop.roots (ρ I.1) 3 / Fintype.card Kq := by
    obtain ⟨shift, hsh⟩ := Stop.shiftOk shifts hG hI false
    refine Stop.mean_le_of_shifts (fun δ : Kq => shift (Stop.spike (ρ I.1) 3 (0, δ))) _ _ fun T => ?_
    have e := fun δ : Kq => hshift shift hsh (Stop.spike (ρ I.1) 3 (0, δ)) T
    simp only [(e _).1, (e _).2]
    exact fq G α ρ U aim I shift hG hρ hI hk0 hsh (K (said T)) (W T) z.2
      (fun δ => (e δ).1 ▸ hWs _) (hW T).2.1 (fun a => (hW T).2.2 3 a)
  calc _ ≤ mean (PMF.uniformOfFintype (Table G)) (fun T => ∑ v ∈ range 4, Stop.reach (Stop.host ρ U aim)
        (fun z' => z'.1.Hit ρ I v) (K (said T)) (W T, z.2)) := mean_mono _ fun T _ => step1 T
    _ = ∑ v ∈ range 4, mean (PMF.uniformOfFintype (Table G)) (fun T => Stop.reach (Stop.host ρ U aim)
        (fun z' => z'.1.Hit ρ I v) (K (said T)) (W T, z.2)) := mean_sum _ _ _
    _ ≤ _ := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      exact add_le_add (add_le_add (add_le_add (bP 0 (by norm_num)) (bP 1 (by norm_num))) (bP 2 (by norm_num))) bQ
    _ ≤ _ := Stop.figure hF.sized
end MoulinHelped.Adaptive
