import MoulinMajority.Proof.KemFail
import MoulinMajority.Proof.KemStep
open Common.Hop
noncomputable section
namespace MoulinMajority.KemHyb
open Classical Finset Function Shared.Games Common Shared.Gauss.Tool.Hyb
open Common (Game Nothing Layer)
open scoped ENNReal
variable {G : Setup} {k : Kit G}

theorem table_le (p : Prog (KemCall G) KemCall.Reply Bool) (s : KemState G) (hs : Good k s) :
    Hop.val (law k false fun _ => true) (fun b _ => indB b) p s ≤
      Hop.val (law k true fun _ => true) (fun b _ => indB b) p s + pot k s := by
  induction p generalizing s with
  | ret a => simp only [Shared.Gauss.Tool.Hyb.val_ret]; exact le_self_add
  | draw q f ih =>
    simp only [Shared.Gauss.Tool.Hyb.val_draw]
    exact (avg_mono _ fun b => ih b s hs).trans (le_of_eq (by rw [avg_add, Shared.Gauss.Tool.Hyb.avg_const]))
  | ask y f ih =>
    rcases y with h | ⟨h, ct⟩ <;> simp only [Shared.Gauss.Tool.Hyb.val_ask]
    · rw [law_enc_table (table := false) (table' := true)]
      by_cases c : s.2.length < k.m ∧ k.host h = h
      · let H := univ.filter (fun h => k.host h = h)
        let P : ℝ≥0∞ := ((k.m - (s.2.length + 1) : ℕ) : ℝ≥0∞) * ∑ h ∈ H, miss k (s.1 h)
        let μ := law k true (fun _ => true) (.enc h) s
        let Ft := fun r : (KemCall.enc h).Reply × KemState G => Hop.val (law k true fun _ => true) (fun b _ => indB b) (f r.1) r.2
        let Fb := fun r : (KemCall.enc h).Reply × KemState G => indB (decide ¬ Good k r.2)
        have pt : ∀ r ∈ μ.support, pot k r.2 = P := fun r hr => by
          obtain ⟨e1, e2⟩ := law_enc_one c hr
          simp only [pot, e1, e2, P, H]
        have hm : h ∈ H := by simp [H, c.2]
        have ps : pot k s = P + ∑ h ∈ H, miss k (s.1 h) := by
          simp only [pot, P, H]
          rw [show k.m - s.2.length = (k.m - (s.2.length + 1)) + 1 by omega]
          push_cast; ring
        have one : avg μ (fun r => Hop.val (law k false fun _ => true) (fun b _ => indB b) (f r.1) r.2) ≤
            avg μ fun r => Ft r + P + Fb r := avg_le_support fun r hr => by
          by_cases g : Good k r.2
          · simp only [Fb, g, not_true_eq_false, decide_false, indB, Bool.false_eq_true, if_false, add_zero]
            exact (ih _ _ g).trans_eq (by rw [pt r hr])
          · simp only [Fb, g, not_false_eq_true, decide_true, indB, if_true]
            exact (val_le_one _ _ (fun _ _ => ind_le _) _ _).trans le_add_self
        refine one.trans ?_
        rw [avg_add, avg_add, Shared.Gauss.Tool.Hyb.avg_const, ps, ← add_assoc]
        gcongr
        exact (bad_mass hs c).trans (Finset.single_le_sum (f := fun h => miss k (s.1 h)) (fun _ _ => zero_le) hm)
      · simp only [law, if_neg c, avg_pure]
        exact ih _ _ hs
    · rw [law_dec_good (own' := fun _ => true) hs]
      simp only [law, avg_pure]
      exact ih _ _ hs

theorem avg_mul_left' {β : Type} (q : PMF β) (c : ℝ≥0∞) (φ : β → ℝ≥0∞) : avg q (fun a => c * φ a) = c * avg q φ := by
  unfold avg; simp only [mul_left_comm _ c]; exact ENNReal.tsum_mul_left
theorem avg_fsum {β ι : Type} (q : PMF β) (S : Finset ι) (φ : ι → β → ℝ≥0∞) :
    avg q (fun a => ∑ i ∈ S, φ i a) = ∑ i ∈ S, avg q (φ i) := by
  unfold avg; simp only [Finset.mul_sum]; exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
theorem avg_at {ι β : Type} [Fintype ι] [Fintype β] [Nonempty β] (i : ι) (φ : β → ℝ≥0∞) :
    avg (unif (ι → β)) (fun x => φ (x i)) = avg (unif β) φ := by
  rw [← avg_update i]
  simp only [update_self, Shared.Gauss.Tool.Hyb.avg_const]

theorem avg_at' {ι β : Type} [Fintype ι] [Fintype β] [Nonempty β] {fi : Fintype (ι → β)} {ne : Nonempty (ι → β)} (i : ι)
    (φ : β → ℝ≥0∞) : avg (@PMF.uniformOfFintype (ι → β) fi ne) (fun x => φ (x i)) = avg (unif β) φ := by
  have e := Subsingleton.elim fi Pi.instFintype
  subst e
  exact avg_at i φ

variable (k) in
theorem miss_mean : avg (unif Dig) (miss k) = (unif (Dig × Coins)).toOuterMeasure
    {x | k.K.dec (k.K.gen x.1).2 (k.K.enc (k.K.gen x.1).1 x.2).1 ≠ (k.K.enc (k.K.gen x.1).1 x.2).2} := by
  rw [PMF.toOuterMeasure_apply]
  have e : avg (unif (Dig × Coins)) (fun x => indB (bad k x.1 x.2)) = avg (unif Dig) (miss k) :=
    avg_prod (fun x : Dig × Coins => indB (bad k x.1 x.2))
  rw [← e]
  unfold avg
  refine tsum_congr fun x => ?_
  by_cases hx : k.K.dec (k.K.gen x.1).2 (k.K.enc (k.K.gen x.1).1 x.2).1 = (k.K.enc (k.K.gen x.1).1 x.2).2
  · simp [bad, hx, indB]
  · simp [bad, hx, indB]

theorem ring_le (B : (Party G → Bytes) → Prog (KemCall G) KemCall.Reply Bool) :
    Game.chance (kemGame k) B ≤ Game.chance (hybrid k fun _ => true) B + k.m * #{h | k.host h = h} * k.K.fail := by
  rw [kemGame, hybrid, chance_ring, chance_ring]
  have hp : avg (unif (Party G → Dig)) (fun x => pot k (x, [])) =
      (k.m : ℝ≥0∞) * (#{h | k.host h = h} : ℕ) * avg (unif Dig) (miss k) := by
    simp only [pot, List.length_nil, Nat.sub_zero]
    rw [avg_mul_left', avg_fsum]
    simp only [avg_at', Finset.sum_const, nsmul_eq_mul]
    ring
  have fin1 : avg (unif (Party G → Dig)) (fun x => Hop.val (law k true fun _ => true) (fun b _ => indB b)
      (B (keysOf k x)) (x, [])) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one _ fun _ => val_le_one _ _ (fun _ _ => ind_le _) _ _)
  have fin2 : avg (unif Dig) (miss k) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one _ fun _ => avg_le_one _ fun _ => ind_le _)
  have fin3 : (k.m : ℝ≥0∞) * (#{h | k.host h = h} : ℕ) * avg (unif Dig) (miss k) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)) fin2
  have le := avg_mono (unif (Party G → Dig)) fun x => table_le (k := k) (B (keysOf k x)) (x, []) (by simp [Good])
  rw [avg_add, hp] at le
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin1, fin3⟩) le).trans_eq ?_
  rw [ENNReal.toReal_add fin1 fin3, Kem.fail, ← miss_mean, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]
end MoulinMajority.KemHyb
