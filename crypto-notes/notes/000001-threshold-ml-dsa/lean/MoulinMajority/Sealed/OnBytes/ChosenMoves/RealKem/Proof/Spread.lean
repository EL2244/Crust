import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Plan
/-! # The spread and the chance of failure at one key, and their means -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {K : MoulinMajority.Kem}

theorem ofFn_asCt {b : Bytes} (h : b.length = 1568) : List.ofFn (asCt b) = b :=
  List.ext_getElem (by rw [List.length_ofFn, h]) fun n u v => by rw [List.getElem_ofFn, asCt, List.getD_eq_getElem _ _ v]
theorem asCt_ofFn (c : Ct) : asCt (List.ofFn c) = c := funext fun n => by
  rw [asCt, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact n.2), List.getElem_ofFn]
theorem getD_ofFn (k : Short) : (fun n : Fin 32 => (List.ofFn k).getD n 0) = k := funext fun n => by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact n.2), List.getElem_ofFn]
theorem Sized.ofFn (h : Sized K) (d : Dig) (m : Short) : List.ofFn (encaps K (K.gen d).1 m).1 = (K.enc (K.gen d).1 m).1 := ofFn_asCt (h d m)
theorem head_pad (m : Short) : head (pad m) = m := funext fun n => dif_pos n.2

variable (K)
/-- The largest chance of one ciphertext under the key of the seed d. -/
def spreadAt (d : Dig) : ℝ≥0∞ := ⨆ ct, (unif Coins).toOuterMeasure {c | (K.enc (K.gen d).1 c).1 = ct}
/-- The coins m fail under the key of the seed d. -/
def Fails (d : Dig) (m : Short) : Prop := decaps K d (encaps K (K.gen d).1 m).1 ≠ (encaps K (K.gen d).1 m).2
def failAt (d : Dig) : ℝ≥0∞ := avg (unif Short) fun m => indB (decide (Fails K d m))
def spreads (x : Party G → Dig) : ℝ≥0∞ := ∑ j, spreadAt K (x j)
def fails (x : Party G → Dig) : ℝ≥0∞ := ∑ j, failAt K (x j)
theorem indB_le (b : Bool) : indB b ≤ 1 := by cases b <;> simp [indB]
theorem avg_one {β : Type} (p : PMF β) {F : β → ℝ≥0∞} (h : ∀ b, F b ≤ 1) : avg p F ≤ 1 :=
  (avg_le_avg fun b _ => h b).trans_eq (avg_const ..)
theorem spreadAt_le (d : Dig) : spreadAt K d ≤ 1 := iSup_le fun _ => by
  rw [PMF.toOuterMeasure_apply, ← (unif Coins).tsum_coe]
  exact ENNReal.tsum_le_tsum fun c => Set.indicator_le_self _ _ c
theorem failAt_le (d : Dig) : failAt K d ≤ 1 := avg_one _ fun _ => indB_le _
theorem spreads_ne (x : Party G → Dig) : spreads K x ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top (spreadAt_le K _)
theorem spread_eq : spread K = (avg (unif Dig) (spreadAt K)).toReal := rfl
theorem spread_nonneg : 0 ≤ spread K := ENNReal.toReal_nonneg
theorem ofReal_spread : ENNReal.ofReal (spread K) = avg (unif Dig) (spreadAt K) :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (avg_one _ (spreadAt_le K)))
theorem avg_total (φ : Dig → ℝ≥0∞) : avg (unif (Party G → Dig)) (fun x => ∑ j, φ (x j)) = G.n * avg (unif Dig) φ := by
  rw [KemHyb.avg_fsum]
  simp only [KemHyb.avg_at', Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
theorem avg_spreads : avg (unif (Party G → Dig)) (spreads K) = .ofReal (G.n * spread K) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ofReal_spread]; exact avg_total _
theorem meanR_spreads : meanR (unif (Party G → Dig)) (fun x => (spreads K x).toReal) = G.n * spread K := by
  rw [meanR, show (fun x : Party G → Dig => ENNReal.ofReal (spreads K x).toReal) = spreads K from funext fun x => ENNReal.ofReal_toReal (spreads_ne K x),
    avg_spreads, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (spread_nonneg K))]
variable {K}
theorem avg_fails (h : Sized K) : avg (unif (Party G → Dig)) (fails K) = .ofReal (G.n * K.fail) := by
  have e : failAt K = KemHyb.miss (kit K G 0) := funext fun d => by
    rw [failAt, KemHyb.miss]
    refine congrArg (avg (unif Short)) (funext fun m => congrArg indB ?_)
    rw [KemHyb.bad]
    exact decide_eq_decide.2 (by rw [Fails, decaps, h.ofFn]; exact Iff.rfl)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, MoulinMajority.Kem.fail]
  refine (avg_total _).trans (congrArg _ ?_)
  rw [e]
  refine (KemHyb.miss_mean (kit K G 0)).trans (ENNReal.ofReal_toReal ?_).symm
  rw [← show avg _ _ = _ from KemHyb.miss_mean (kit K G 0), ← e]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (avg_one _ (failAt_le K))
/-- The chance of one string of bytes, and of one ciphertext. -/
theorem avg_bytes (d : Dig) (b : Bytes) : avg (unif Short) (fun m => indB (decide ((K.enc (K.gen d).1 m).1 = b))) ≤ spreadAt K d := by
  refine le_trans (le_of_eq ?_) (le_iSup (fun ct => (unif Coins).toOuterMeasure {c | (K.enc (K.gen d).1 c).1 = ct}) b)
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun m => ?_
  by_cases u : (K.enc (K.gen d).1 m).1 = b <;> simp [u, indB]
theorem avg_ct (h : Sized K) (d : Dig) (c : Ct) : avg (unif Short) (fun m => indB (decide ((encaps K (K.gen d).1 m).1 = c))) ≤ spreadAt K d := by
  refine le_trans (avg_le_avg fun m _ => ?_) (avg_bytes d (List.ofFn c))
  by_cases u : (encaps K (K.gen d).1 m).1 = c
  · rw [decide_eq_true u, decide_eq_true (by rw [← u, h.ofFn])]
  · rw [decide_eq_false u]; exact zero_le
theorem ct_le (h : Sized K) (d : Dig) (c : Ct) : ((unif Short).map fun m => (encaps K (K.gen d).1 m).1) c ≤ spreadAt K d := by
  refine le_trans (le_of_eq ?_) (avg_ct h d c)
  rw [PMF.map_apply]
  refine tsum_congr fun m => ?_
  by_cases u : (encaps K (K.gen d).1 m).1 = c
  · simp [u, indB]
  · simp [u, Ne.symm u, indB]
theorem spreadAt_le_spreads (x : Party G → Dig) (j : Party G) : spreadAt K (x j) ≤ spreads K x :=
  Finset.single_le_sum (f := fun j => spreadAt K (x j)) (fun _ _ => zero_le) (Finset.mem_univ j)
theorem failAt_le_fails (x : Party G → Dig) (j : Party G) : failAt K (x j) ≤ fails K x :=
  Finset.single_le_sum (f := fun j => failAt K (x j)) (fun _ _ => zero_le) (Finset.mem_univ j)
theorem sent_eq (x : Party G → Dig) {j : Party G} (h : j ∉ G.corrupt) : (keyData K x).sent j = (unif Short).map fun m => (encaps K (K.gen (x j)).1 m).1 :=
  (dif_pos j.2).trans (congrArg (PMF.map · _) (funext fun _ => if_neg h))
theorem sent_bad (x : Party G → Dig) {j : Party G} (h : j ∈ G.corrupt) : (keyData K x).sent j = (unif Short).map pad :=
  (dif_pos j.2).trans (congrArg (PMF.map · _) (funext fun _ => if_pos h))
theorem opens_eq (x : Party G → Dig) (j : Party G) (c : Ct) : (keyData K x).opens j c = some (decaps K (x j) c) := dif_pos j.2
theorem sent_le (h : Sized K) (x : Party G → Dig) (j : Party G) (n : j ∉ G.corrupt) (c : Ct) : (keyData K x).sent j c ≤ .ofReal (spreads K x).toReal := by
  rw [sent_eq x n, ENNReal.ofReal_toReal (spreads_ne K x)]; exact (ct_le h _ c).trans (spreadAt_le_spreads x j)
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
