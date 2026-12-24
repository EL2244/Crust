import Moulin.Proof.Layer.Prim.PairTop
import MoulinMajority.Proof.KemLaw
open Common.Hop
noncomputable section
namespace MoulinMajority.KemHyb
open Classical Finset Function Shared.Games Common Shared.Gauss.Tool.Hyb
open Common (Game Nothing Layer)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

def bad (d : Dig) (c : Coins) : Bool := decide (k.K.dec (k.K.gen d).2 (k.K.enc (k.K.gen d).1 c).1 ≠ (k.K.enc (k.K.gen d).1 c).2)
def miss (d : Dig) : ℝ≥0∞ := avg (unif Coins) fun c => indB (bad k d c)
def Good (s : KemState G) : Prop := ∀ e ∈ s.2, e.2.2 = List.ofFn (k.K.dec (k.K.gen (s.1 e.1)).2 e.2.1)
def pot (s : KemState G) : ℝ≥0∞ := ((k.m - s.2.length : ℕ) : ℝ≥0∞) * ∑ h ∈ univ.filter (fun h => k.host h = h), miss k (s.1 h)

variable {k}
theorem avg_le_support {β : Type} {q : PMF β} {F F' : β → ℝ≥0∞} (e : ∀ a ∈ q.support, F a ≤ F' a) : avg q F ≤ avg q F' := by
  unfold avg
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ q.support
  · exact mul_le_mul' le_rfl (e a ha)
  · simp only [PMF.mem_support_iff, ne_eq, not_not] at ha
    simp [ha]

theorem law_dec_good {own own' : ℕ → Bool} {h : Party G} {ct : Bytes} {s : KemState G} (hs : Good k s) :
    law k false own (.dec h ct) s = law k true own' (.dec h ct) s := by
  cases e : s.2.find? (fun y => decide (y.1 = h ∧ y.2.1 = ct)) with
  | none => simp only [law, e, Option.filter_none]
  | some v =>
    have hv := List.find?_some e
    have hm := List.mem_of_find?_eq_some e
    simp only [decide_eq_true_eq] at hv
    simp only [law, e, Option.filter_some, if_true, Bool.false_eq_true, if_false, Option.map_none, Option.map_some,
      Option.getD_none, Option.getD_some, hs v hm, hv.1, hv.2]

theorem law_enc_table {table table' : Bool} {own : ℕ → Bool} {h : Party G} {s : KemState G} :
    law k table own (.enc h) s = law k table' own (.enc h) s := rfl

theorem law_enc_one {own : ℕ → Bool} {h : Party G} {s : KemState G} (c : s.2.length < k.m ∧ k.host h = h)
    {r : (KemCall.enc h).Reply × KemState G} (hr : r ∈ (law k true own (.enc h) s).support) :
    r.2.1 = s.1 ∧ r.2.2.length = s.2.length + 1 := by
  simp only [law, if_pos c] at hr
  obtain ⟨m, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  simp

theorem bad_mass {h : Party G} {s : KemState G} (hs : Good k s) (c : s.2.length < k.m ∧ k.host h = h) :
    avg (law k true (fun _ => true) (.enc h) s) (fun r => indB (decide ¬ Good k r.2)) ≤ miss k (s.1 h) := by
  simp only [law, if_pos c, Shared.Gauss.Tool.Hyb.avg_map, if_true]
  rw [avg_prod]
  refine avg_mono _ fun c1 => (avg_mono _ fun c2 => ?_).trans (Shared.Gauss.Tool.Hyb.avg_const _ _).le
  by_cases b : bad k (s.1 h) c1 = true
  · rw [b]; exact ind_le _
  · have g : Good k (s.1, s.2 ++ [(h, (k.K.enc (k.K.gen (s.1 h)).1 c1).1, List.ofFn (k.K.enc (k.K.gen (s.1 h)).1 c1).2)]) := by
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact hs e he
      · rw [List.mem_singleton] at he
        subst he
        simp only [bad, decide_eq_true_eq, not_not] at b
        simp [b]
    simp only [g, not_true_eq_false, decide_false, indB, Bool.false_eq_true, if_false, zero_le]
end MoulinMajority.KemHyb
