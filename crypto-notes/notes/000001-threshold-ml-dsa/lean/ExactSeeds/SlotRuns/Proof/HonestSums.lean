import ExactSeeds.SlotRuns.Proof.HonestOwn
/-! The messages of all senders give the true replies, and the values of Verdict cancel. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof.Runs (Scene liveOf)
open scoped ENNReal
open SeedEngine (signed Points Meets)
open SeedEngine.Proof.Pad (sum_signed)
variable {X : Setup} {u : X.G.Sight} {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {a : ℕ} {k : Check} {c : Rg} {j v : X.G.H}

/-- At a place that is not packed the messages sum to the reply. -/
theorem sum_round (h : X.Grown u) (f : Fit u.req) (a : Fin X.G.most) {x : X.G.Spot} (n : ¬ (u.Holds X.t a x ∧ x.Packed)) :
    (∑ j ∈ u.req.O, X.spoken μ m st u j).1 a x = (X.vals μ m st).reply u a x := by
  simp only [spoken_eq, Prod.fst_sum, Finset.sum_apply, message, Vals.reply, Sight.keep]
  split_ifs with q
  · have n : ¬ x.Packed := fun p => n ⟨q, p⟩
    have e := sum_terms (X := X.clean) (μ := μ) (m := m) (st := st) h f q n
    rw [sdiff_empty, sum_congr rfl fun j hj => own_round ⟨hj, n⟩] at e
    simp only [n, not_false_eq_true, and_true]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (senders_panel h f q).1, sum_add_distrib]
    simp only [padding, inter_univ]
    rw [sum_signed _ fun p => (μ.mix X.C m.streams).pad (u.round + 1 : ℕ) u.g p a x, add_zero, e]
    simp only [offset, padding, inter_empty, sum_empty, sum_const_zero, sub_zero, add_zero]
    rfl
  · exact sum_eq_zero fun j _ => if_neg fun d => by
      rw [show u.senders X.t a x = ∅ from if_neg q] at d
      exact notMem_empty j d.1
/-- The points of a bundle give on each slot the joined true replies. -/
theorem decode_bundle (h : X.Grown u) (f : Fit u.req) {n} (b : (u.bundle X.t c n).Nonempty) (s) :
    (X.G.slots c).decode u.req.O (fun j => (X.spoken μ m st u j).2.2 c n) s =
      u.joined X.t c n (fun a x => X.G.up c ((X.vals μ m st).truth (u.seen a) u.one (.plain c x))) s := by
  obtain ⟨g, d, e1, e2⟩ := packet_poly (X := X.clean) (μ := μ) (m := m) (st := st) h f b
  have pos : 0 < #u.req.O := by
    have := X.fits.profile.online
    rw [f.1]; omega
  have d' : g.natDegree ≤ #u.req.O - 1 := by
    by_cases z : g = 0
    · simp [z]
    · exact Nat.le_sub_one_of_lt ((Polynomial.natDegree_lt_iff_degree_lt z).2 d)
  have one : (X.G.pts c).Shares ((X.G.slots c).a s) u.req.O (#u.req.O - 1) (fun j => (X.clean.own μ m st u j).p c n) _ :=
    ⟨g, d', e1 s, fun j hj => (e2 j hj).trans (if_neg (notMem_empty j))⟩
  refine SeedEngine.Proof.Packing.decode_eq _ ((one.add (SeedEngine.Proof.Packing.shares_cover (X.G.slots c)
    (family := {B ∈ X.G.family | B ⊆ u.req.O}) (fun B hB => ⟨(mem_filter.1 hB).2, (spare_of_bundle b).keys B (mem_filter.1 hB).1⟩)
    ((μ.mix X.C m.streams).cover (u.round + 1 : ℕ) u.g · c n) s)).congr (fun j hj => ?_) (add_zero _)) (by omega)
  rw [spoken_eq, ← own_packet]
  exact (if_pos ⟨hj, b⟩).symm
/-- A coordinate reads the value on its own element, and zero on the others. -/
theorem coord_theta : ∀ (c : Rg), ∀ b < X.G.width c, ∀ b' < X.G.width c, ∀ y : c.V,
    X.G.coord c b (X.G.theta c b' * X.G.up c y) = if b = b' then y else 0
  | .two, b, l, b', l', y => X.fits.engine.coords b l b' l' y
  | .short, b, l, b', l', y | .long, b, l, b', l', y => by
    rw [if_pos ((Nat.lt_one_iff.1 l).trans (Nat.lt_one_iff.1 l').symm)]
    exact one_mul y
/-- The joined values of a slot give the value of a packed place at its coordinate. -/
theorem coord_joined {y} (q : y ∈ u.packed X.t c) (τ : Fin X.G.most → Place X.Γ.σ c → c.V) :
    X.G.coord c (u.pos X.t c y).2 (u.joined X.t c (u.pos X.t c y).1 (fun a x => X.G.up c (τ a x)) (u.home c y)) = τ y.1 y.2 := by
  have V := X.fits.engine.pos c (u.packed X.t c) (u.home c)
  rw [Sight.joined, map_sum]
  refine (sum_eq_single_of_mem y ?_ fun x hx ne => ?_).trans ?_
  · exact mem_filter.2 ⟨mem_filter.2 ⟨q, rfl⟩, rfl⟩
  swap
  · exact (coord_theta c _ (V y q).1 _ (V y q).1 _).trans (if_pos rfl)
  · obtain ⟨hx, e⟩ := mem_filter.1 hx
    obtain ⟨hx, e'⟩ := mem_filter.1 hx
    exact (coord_theta c _ (V y q).1 _ (V x hx).1 _).trans (if_neg fun d => ne ((V x hx).2 y q e (Prod.ext e' d.symm)))
/-- At a packed place the coordinate of the decoded bundle is the reply. -/
theorem packed_round (h : X.Grown u) (f : Fit u.req) {a : Fin X.G.most} {x} (q : (a, x) ∈ u.packed X.t c) :
    X.G.coord c (u.pos X.t c (a, x)).2 ((X.G.slots c).decode u.req.O (fun j => (X.spoken μ m st u j).2.2 c (u.pos X.t c (a, x)).1)
      (u.home c (a, x))) = (X.vals μ m st).reply u a (.plain c x) := by
  rw [decode_bundle h f ⟨_, mem_filter.2 ⟨q, rfl⟩⟩, coord_joined q]
  exact (if_pos (mem_filter.1 q).2.1).symm
/-- The values of Verdict toward one target sum to zero over the online set if the tested wires are zero. -/
theorem sum_toward_all (h : X.Grown u) (f : Fit u.req) (q : u.check X.t = some (k, a)) (w : u.Tests X.t c)
    (n : ∀ i, (X.vals μ m st).tested u k a c i = 0) :
    ∑ j ∈ u.req.O, toward X.A X.t (X.points m st j) (μ.mix X.C m.streams) u v j c = 0 := by
  have e1 := sum_toward (X := X.clean) (μ := μ) (m := m) (st := st) h f q w n v
  have e2 (i) := (sum_factors (X := X.clean) (μ := μ) (m := m) (st := st) (c := c) h f q i).trans (n i)
  simp only [sdiff_empty] at e1 e2
  simp only [own_toward q w, sum_add_distrib, sealing, inter_univ]
  rw [sum_signed _ fun p => (μ.mix X.C m.streams).verdict u.g v p c, add_zero, e1, ← map_sum, sum_comm]
  simp only [← mul_sum, e2, offsetTo, sealing, inter_empty, sum_empty, sum_const_zero, sub_zero, mul_zero, map_zero, add_zero]
theorem sum_verdict (h : X.Grown u) (f : Fit u.req) (q : u.check X.t = some (k, a)) (w : u.Tests X.t c)
    (n : ∀ i, (X.vals μ m st).tested u k a c i = 0) (hv : v ∈ u.req.O \ X.C) :
    (∑ j ∈ u.req.O, X.spoken μ m st u j).2.1 v c + toward X.A X.t (X.points m st v) (μ.mix X.C m.streams) u v v c = 0 := by
  have hv := (mem_sdiff.1 hv).1
  rw [← sum_toward_all (v := v) h f q w n, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Finset.sum_apply, ← sum_erase_add _ _ hv,
    ← sum_erase_add _ _ hv]
  simp only [spoken_eq, message, notMem_erase, if_false, Pi.zero_apply, add_zero]
  congr 1
  exact sum_congr rfl fun j hj => by rw [if_pos (mem_erase.2 ⟨(mem_erase.1 hj).1.symm, hv⟩)]
theorem meets_le (c : Rg) : mean (unif (X.G.K c)) (fun z => ind (Meets (X.G.node c) z)) ≤ 15 / (Fintype.card (X.G.K c) : ℝ≥0∞) := by
  refine le_trans (mean_ind_mono _ (E' := fun z => z ∈ (((range 15).image (X.G.node c) : Finset _) : Set (X.G.K c)))
    fun z _ ⟨i, hi, n⟩ => ?_) (mean_unif_set _ 15 ?_)
  · rw [isUnit_iff_ne_zero, not_not, sub_eq_zero] at n
    exact mem_coe.2 (mem_image.2 ⟨i, mem_range.2 hi, n.symm⟩)
  · rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast card_image_le.trans (card_range 15).le
/-- The coin of a level in one ring is uniform. -/
theorem mean_coin (F : X.G.K c → ℝ≥0∞) : mean (unif X.G.Coins) (fun y => F (y c).2) = mean (unif (X.G.K c)) F := by
  rw [← mean_unif_congr (Equiv.piSplitAt c fun c => X.G.Wt c × X.G.K c).symm, mean_unif_prod]
  simp [Equiv.piSplitAt, mean_unif_prod]
/-- A uniform coin meets a node with a chance of at most the cost of the round. -/
theorem stops_le (u : X.G.Sight) : mean (unif (X.G.Dg × X.G.Coins)) (fun y => ind (u.Stops X.t y.2)) ≤ cost u := by
  rw [mean_unif_prod]
  simp only [mean_const]
  refine le_trans (mean_ind_mono _ (E' := fun y => ∃ c ∈ univ, u.level X.t c ≠ none ∧ Meets (X.G.node c) (y c).2)
    fun y _ ⟨c, r⟩ => ⟨c, mem_univ c, r⟩) ((mean_ind_exists_le ..).trans (sum_le_sum fun c _ => ?_))
  split_ifs with l
  · exact (mean_ind_mono _ fun y _ r => r.2).trans ((mean_coin fun z => ind (Meets (X.G.node c) z)).trans_le (meets_le c))
  · exact mean_le _ fun y _ => (ind_neg fun r => l r.1).le
end ExactSeeds.SlotRuns.Proof.Setup
