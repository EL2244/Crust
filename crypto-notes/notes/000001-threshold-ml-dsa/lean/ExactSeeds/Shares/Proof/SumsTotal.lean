import ExactSeeds.Shares.Proof.Sched
import ExactSeeds.Shares.Proof.SumsShares
import ExactSeeds.Proof.RulesStep
/-! The sums of the terms of honest parties. -/
noncomputable section
namespace ExactSeeds.Shares.Proof.Setup.Total
open Classical Finset Function Common Engine Relation
open SeedEngine (Points Sets signed)
open SeedEngine.Points (Shares shares_fill shares_point fill_mem phi_slot)
variable {X : Setup} {u : X.G.Sight} {a : ℕ} {z : X.G.Spot} {k : Check} {c : Rg}
  {μ : X.G.Streams} {m : X.Mem} {st : X.St} {j l : X.G.H}

theorem slotK (X : Setup) (c : Rg) : (X.G.ptsK c).Slot 0 := fun j => by
  simpa [Engine.ptsK] using ((X.fits.engine.zero c j).map (X.G.emb c))
theorem slot (X : Setup) : ∀ z : X.G.Spot, z.pts.Slot 0
  | .plain c _ => X.fits.engine.zero c
  | .level c .. => slotK X c
  | .opened c => slotK X c
/-- The hands of the holders share the hand of values. -/
theorem shared (s : X.G.Seen) : Shared (fun j => hand (X.points m st j) (X.bare μ m) s.tag (some j)) ((X.vals μ m st).hand s) where
  wire c _ := (shares_fill (X.fits.engine.zero c) _ _ _ _).mono X.G.plus.2.le
  mask x := shares_point (slot X x) _ _
theorem ne_plus (h : l ∈ X.C) {U : Sets X.G.H X.Γ.f} (n : l ∉ U.1) : U ≠ X.G.plus := fun e => n (e ▸ X.fits.corrupt h)
/-- A corrupt party holds the named points, and reads known masks only. -/
theorem hand_corrupt (h : l ∈ X.C) (x : X.G.Tag) : hand (X.points m st l) (X.bare μ m) x (some l) = hand (m.named l) m.streams x (some l) := by
  unfold hand
  congr 1
  · funext c w
    exact fill_mem (X.fits.engine.zero c) _ _ (X.fits.corrupt h)
  · funext y
    refine Points.point_congr _ _ fun U n => ?_
    simp only [bare, Streams.mix, if_neg (ne_plus h n)]
/-- Among the pads of an honest party, those with honest parties are left out. -/
theorem sum_known {A : Type} [AddCommGroup A] (h : j ∉ X.C) (S : Finset X.G.H) (p p' : Sym2 X.G.H → A)
    (e : ∀ x, p x = if ∀ i ∈ x, i ∉ X.C then 0 else p' x) :
    ∑ l ∈ S ∩ univ, signed j l (p s(j, l)) = ∑ l ∈ S ∩ X.C, signed j l (p' s(j, l)) := by
  rw [← sum_subset (inter_subset_inter_left (subset_univ X.C))]
  · refine sum_congr rfl fun l hl => ?_
    rw [e, if_neg fun n => n l (by simp) (mem_inter.1 hl).2]
  · intro l hl n
    have n : l ∉ X.C := fun c => n (mem_inter.2 ⟨(mem_inter.1 hl).1, c⟩)
    rw [e, if_pos (by simp [h, n])]
    simp [signed]
theorem padding_bare (h : j ∉ X.C) (a z) : padding X.t (X.bare μ m) u univ j a z = padding X.t m.streams u X.C j a z :=
  sum_known h _ (fun x => (X.bare μ m).pad _ _ x a z) (fun x => m.streams.pad _ _ x a z) fun x => by
    simp only [bare, Streams.mix]
    split_ifs <;> rfl
theorem sealing_bare (h : j ∉ X.C) (v c) : sealing (X.bare μ m) u univ v j c = sealing m.streams u X.C v j c :=
  sum_known h _ (fun x => (X.bare μ m).verdict _ v x c) (fun x => m.streams.verdict _ v x c) fun x => by
    simp only [bare, Streams.mix]
    split_ifs <;> rfl

theorem degree_lt (f : Fit u.req) : (if X.Γ.fast then 3 * X.Γ.f else 2 * X.Γ.f) < #u.req.O := by
  have h := X.fits.profile
  rw [f.1]
  split_ifs with e
  · exact h.fast e
  · exact h.online.1
/-- The senders of a place exceed the degree of its term. -/
theorem interpolates (h : X.Grown u) (f : Fit u.req) (q : u.Holds X.t a z) : ∑ j ∈ u.senders X.t a z,
    z.pts.weight 0 (u.senders X.t a z) j * (u.seen a).term X.A (hand (X.points m st j) (X.bare μ m) (u.seen a).tag (some j)) u.one z =
      (u.seen a).term X.A ((X.vals μ m st).hand (u.seen a)) u.one z := by
  have s := shared (μ := μ) (m := m) (st := st) (u.seen a)
  have p := (senders_panel h f q).2
  have all (e : u.senders X.t a z = u.req.O) := (s.term X.A (u.seen a) u.one z).interpolate (P := u.senders X.t a z)
    (Set.subset_univ _) (e ▸ degree_lt f)
  match z with
  | .plain .two (.top k i) => exact (s.term_top X.A _ _ k i).interpolate (Set.subset_univ _) p
  | .plain .long x => exact (s.term_long X.A _ _ x).interpolate (Set.subset_univ _) p
  | .plain .two (.mark _) | .plain .short (.fetch ..) | .plain .short (.shift _) | .level .. | .opened _ =>
    exact all (if_pos q)
theorem sum_terms (h : X.Grown u) (f : Fit u.req) {a : Fin X.G.most} (q : u.Holds X.t a z) :
    ∑ j ∈ u.senders X.t a z \ X.C, (X.own μ m st u j).t a z =
      (X.vals μ m st).truth (u.seen a) u.one z + offset X.C X.A X.t m u a z := by
  have e : ∑ l ∈ u.senders X.t a z ∩ X.C, weighted X.A X.t (m.named l) m.streams u l a z +
      ∑ j ∈ u.senders X.t a z \ X.C, weighted X.A X.t (X.points m st j) (X.bare μ m) u j a z =
      (X.vals μ m st).truth (u.seen a) u.one z := by
    rw [Vals.truth, ← interpolates h f q, map_sum, ← sum_inter_add_sum_sdiff (u.senders X.t a z) X.C]
    congr 1
    exact sum_congr rfl fun l hl => by rw [hand_corrupt (mem_inter.1 hl).2, weighted]
  rw [← e, offset, sum_congr rfl fun j hj => show (X.own μ m st u j).t a z = weighted X.A X.t (X.points m st j) (X.bare μ m) u j a z +
    padding X.t m.streams u X.C j a z by
      rw [← padding_bare (μ := μ) (mem_sdiff.1 hj).2]; exact if_pos (mem_sdiff.1 hj).1, sum_add_distrib]
  abel

theorem not_early (q : u.check X.t = some (k, a)) (n : X.Γ.fast = false) : k ≠ .early := by
  rintro rfl
  have s : X.Γ.short u.req = false := by simp [Profile.short, n]
  unfold Sight.check at q
  split at q
  · rename_i k' a' g e
    cases q
    exact absurd (ExactSeeds.Proof.step_early_short e).1 (by simp [s])
  · simp [s] at q
  · cases q
/-- A product of a blind and a tested wire interpolates over the online set. -/
theorem sum_tested (f : Fit u.req) (q : u.check X.t = some (k, a)) {b : X.G.H → X.G.K c} {b₀} (s : Sh (X.G.ptsK c) X.Γ.f b b₀) (i) :
    ∑ j ∈ u.req.O, (X.G.ptsK c).weight 0 u.req.O j * (b j * (u.seen a).tested X.A
      (hand (X.points m st j) (X.bare μ m) (u.seen a).tag (some j)) u.one k u.last c i) = b₀ * (X.vals μ m st).tested u k a c i :=
  (Shares.mul s ((shared (u.seen a)).tested X.A (u.seen a) u.one k u.last c i (not_early q))).interpolate (Set.subset_univ _)
    ((degree_lt f).trans_le' (by split_ifs <;> omega))
theorem sum_factors (f : Fit u.req) (q : u.check X.t = some (k, a)) (i) :
    ∑ j ∈ u.req.O \ X.C, (X.own μ m st u j).κ c i = (X.vals μ m st).tested u k a c i := by
  have e := sum_tested (μ := μ) (m := m) (st := st) f q ((Shares.phi (X.G.ptsK c) 0 0 _ X.G.plus.1).mono X.G.plus.2.le) i
  rw [phi_slot (slotK X c), one_mul] at e
  rw [← e, ← sum_subset (sdiff_subset (s := u.req.O) (t := X.C))]
  · refine sum_congr rfl fun j _ => ?_
    simp only [own, q, Option.map_some, Option.getD_some]
    split_ifs with p
    · rw [Points.phi_mem _ _ p]
    · rfl
  · intro j hj n
    have n : j ∈ X.C := by simpa [hj] using n
    rw [Points.phi_mem _ _ (X.fits.corrupt n), zero_mul, mul_zero]
theorem sum_toward (f : Fit u.req) (q : u.check X.t = some (k, a)) (w : u.Tests X.t c)
    (n : ∀ i, (X.vals μ m st).tested u k a c i = 0) (l : X.G.H) :
    ∑ j ∈ u.req.O \ X.C, (X.own μ m st u j).b l c = offsetTo X.C X.A X.t m u l c := by
  have e : ∑ j ∈ u.req.O ∩ X.C, blinded X.A (m.named j) m.streams u k a l j c +
      ∑ j ∈ u.req.O \ X.C, blinded X.A (X.points m st j) (X.bare μ m) u k a l j c = 0 := by
    have e : ∑ j ∈ u.req.O, blinded X.A (X.points m st j) (X.bare μ m) u k a l j c = 0 := by
      simp only [blinded, mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun i _ => ?_
      exact (sum_tested f q (shares_point (slotK X c) _ fun U => (X.bare μ m).blind (u.seen a).tag U (position k) l c i) i).trans
        (by rw [n i, mul_zero])
    rw [← e, ← sum_inter_add_sum_sdiff u.req.O X.C]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj := (mem_inter.1 hj).2
    simp only [blinded, hand_corrupt hj]
    congr 1
    refine sum_congr rfl fun i _ => congrArg (· * _) (Points.point_congr _ _ fun U n => ?_)
    simp only [bare, Streams.mix, if_neg (ne_plus hj n)]
  simp only [own, toward, offsetTo, if_pos w, q, Option.map_some, Option.getD_some, sum_add_distrib]
  rw [sum_congr rfl fun j hj => sealing_bare (μ := μ) (m := m) (u := u) (mem_sdiff.1 hj).2 l c, eq_neg_of_add_eq_zero_right e]
  abel
end ExactSeeds.Shares.Proof.Setup.Total
