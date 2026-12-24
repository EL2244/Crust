import ExactSeeds.Shares.Proof.HonestDefs
import ExactSeeds.Shares.Proof.BoxHopSide
import ExactSeeds.Shares.Proof.CheckLuck
/-! The messages of all senders sum to the true replies, and the values of Verdict cancel. -/
noncomputable section
namespace ExactSeeds.Shares.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof.Runs (Scene liveOf)
open scoped ENNReal
open SeedEngine (signed Points Meets)
open SeedEngine.Proof.Pad (sum_signed)
variable {X : Setup} {u : X.G.Sight} {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {a : ℕ} {k : Check} {c : Rg} {j v : X.G.H}

/-- A corrupt party computes the same from the named points and known streams as from its points and all streams. -/
theorem message_corrupt (hj : j ∈ X.C) : message X.A X.t (m.named j) m.streams u j =
    message X.A X.t (X.points m st j) (μ.mix X.C m.streams) u j := by
  have e (x) : hand (X.points m st j) (μ.mix X.C m.streams) x (some j) = hand (m.named j) m.streams x (some j) :=
    Total.hand_corrupt (μ := μ) hj x
  have pair (l : X.G.H) : ¬ ∀ i ∈ s(j, l), i ∉ X.C := fun n => n j (by simp) hj
  have blind (x i v c n) : drawn (X.G.ptsK c) (some j) (fun U => (μ.mix X.C m.streams).blind x U i v c n) =
      drawn (X.G.ptsK c) (some j) fun U => m.streams.blind x U i v c n :=
    Points.point_congr _ _ fun U n => by simp only [Streams.mix, if_neg (Total.ne_plus hj n)]
  have pad (r g l) : (μ.mix X.C m.streams).pad r g s(j, l) = m.streams.pad r g s(j, l) := if_neg (pair l)
  have shut (g v l) : (μ.mix X.C m.streams).verdict g v s(j, l) = m.streams.verdict g v s(j, l) := if_neg (pair l)
  have ver (v) : toward X.A X.t (X.points m st j) (μ.mix X.C m.streams) u v j = toward X.A X.t (m.named j) m.streams u v j := by
    funext c
    simp only [toward, blinded, sealing, e, blind, shut]
  simp only [message, weighted, padding, e, pad, ver]
theorem spoken_eq : X.spoken μ m st u j = message X.A X.t (X.points m st j) (μ.mix X.C m.streams) u j := by
  unfold spoken
  split_ifs with hj
  exacts [message_corrupt hj, rfl]
theorem sum_round (h : X.Grown u) (f : Fit u.req) : (∑ j ∈ u.req.O, X.spoken μ m st u j).1 = (X.vals μ m st).reply u := by
  funext a x
  simp only [spoken_eq, Prod.fst_sum, Finset.sum_apply, message, Vals.reply, Sight.keep]
  split_ifs with q
  · rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (senders_panel h f q).1, sum_add_distrib]
    simp only [padding, inter_univ]
    rw [sum_signed _ fun p => (μ.mix X.C m.streams).pad (u.round + 1 : ℕ) u.g p a x, add_zero, Vals.truth,
      ← Total.interpolates h f q, map_sum]
    rfl
  · exact sum_eq_zero fun j _ => if_neg (by rw [show u.senders X.t a x = ∅ from if_neg q]; exact notMem_empty j)
/-- The values of Verdict toward one target sum to zero over the online set if the tested wires are zero. -/
theorem sum_toward_all (f : Fit u.req) (q : u.check X.t = some (k, a)) (w : u.Tests X.t c)
    (n : ∀ i, (X.vals μ m st).tested u k a c i = 0) :
    ∑ j ∈ u.req.O, toward X.A X.t (X.points m st j) (μ.mix X.C m.streams) u v j c = 0 := by
  simp only [toward, if_pos w, q, Option.map_some, Option.getD_some, sum_add_distrib, sealing, inter_univ]
  rw [sum_signed _ fun p => (μ.mix X.C m.streams).verdict u.g v p c, add_zero]
  simp only [blinded, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  exact (Total.sum_tested f q (Points.shares_point (Total.slotK X c) _ fun U =>
    (μ.mix X.C m.streams).blind (u.seen a).tag U (position k) v c i) i).trans (by rw [n i, mul_zero])
theorem sum_verdict (h : X.Grown u) (f : Fit u.req) (q : u.check X.t = some (k, a)) (w : u.Tests X.t c)
    (n : ∀ i, (X.vals μ m st).tested u k a c i = 0) (hv : v ∈ u.req.O \ X.C) :
    (∑ j ∈ u.req.O, X.spoken μ m st u j).2 v c + toward X.A X.t (X.points m st v) (μ.mix X.C m.streams) u v v c = 0 := by
  have hv := (mem_sdiff.1 hv).1
  rw [← sum_toward_all (v := v) f q w n, Prod.snd_sum, Finset.sum_apply, Finset.sum_apply, ← sum_erase_add _ _ hv,
    ← sum_erase_add _ _ hv]
  simp only [spoken_eq, message, notMem_erase, if_false, Pi.zero_apply, add_zero]
  congr 1
  exact sum_congr rfl fun j hj => by rw [if_pos (mem_erase.2 ⟨(mem_erase.1 hj).1.symm, hv⟩)]
/-- What an honest party computes reads only the wires and streams of the run. -/
theorem message_congr (h : X.Grown u) (s : Alike u (X.vals μ m st) (X.vals μ m' st'))
    (n : ∀ a < u.req.attempts.length, (∀ c w, Reads u a c w → ∀ l, m.named l c w = m'.named l c w) ∧
      m.streams.blind (u.seen a).tag = m'.streams.blind (u.seen a).tag)
    (p : m.streams.pad = m'.streams.pad ∧ m.streams.verdict = m'.streams.verdict) (hj : j ∉ X.C) :
    message X.A X.t (X.points m st j) (μ.mix X.C m.streams) u j = message X.A X.t (X.points m' st' j) (μ.mix X.C m'.streams) u j ∧
      ∀ v, toward X.A X.t (X.points m st j) (μ.mix X.C m.streams) u v j =
        toward X.A X.t (X.points m' st' j) (μ.mix X.C m'.streams) u v j := by
  have e := own_congr (j := j) h s n p
  have t : Hop.tab μ μ = μ := rfl
  refine ⟨?_, fun v => ?_⟩
  · have a := Hop.send_eq X μ μ m st u hj
    rw [e, Hop.send_eq X μ μ m' st' u hj, t] at a
    exact a.symm
  · have a := Hop.realTo_eq X μ μ m st u hj v
    rw [e, Hop.realTo_eq X μ μ m' st' u hj v, t] at a
    exact a.symm
theorem meets_le (c : Rg) : mean (unif (X.G.K c)) (fun z => ind (Meets (X.G.node c) z)) ≤ 15 / (Fintype.card (X.G.K c) : ℝ≥0∞) := by
  refine le_trans (mean_ind_mono _ (E' := fun z => z ∈ (((range 15).image (X.G.node c) : Finset _) : Set (X.G.K c)))
    fun z _ ⟨i, hi, n⟩ => ?_) (mean_unif_set _ 15 ?_)
  · rw [isUnit_iff_ne_zero, not_not, sub_eq_zero] at n
    exact mem_coe.2 (mem_image.2 ⟨i, mem_range.2 hi, n.symm⟩)
  · rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast card_image_le.trans (card_range 15).le
/-- A uniform coin meets a node with a chance of at most the cost of the round. -/
theorem stops_le (u : X.G.Sight) : mean (unif (X.G.Dg × X.G.Coins)) (fun y => ind (u.Stops X.t y.2)) ≤ cost u := by
  rw [mean_unif_prod]
  simp only [mean_const]
  refine le_trans (mean_ind_mono _ (E' := fun y => ∃ c ∈ univ, u.level X.t c ≠ none ∧ Meets (X.G.node c) (y c).2)
    fun y _ ⟨c, r⟩ => ⟨c, mem_univ c, r⟩) ((mean_ind_exists_le ..).trans (sum_le_sum fun c _ => ?_))
  split_ifs with l
  · exact (mean_ind_mono _ fun y _ r => r.2).trans
      ((Checks.mean_z fun z => ind (Meets (X.G.node c) z)).trans_le (meets_le c))
  · exact Checks.mean_never _ fun y r => l r.1
end ExactSeeds.Shares.Proof.Setup
