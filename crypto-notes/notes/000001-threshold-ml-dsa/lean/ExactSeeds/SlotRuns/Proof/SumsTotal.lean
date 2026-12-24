import ExactSeeds.SlotRuns.Proof.Sched
import ExactSeeds.SlotRuns.Proof.SumsShares
import ExactSeeds.SlotRuns.Proof.SumsTruth
import SeedEngine.Proof.Slots
import SeedEngine.Proof.CoversWords
import ExactSeeds.Proof.RulesStep
/-! The sums of the terms of honest parties. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup.Total
open Classical Finset Function Common Engine Relation
open SeedEngine (Points Sets signed)
open SeedEngine.Proof
open SeedEngine.Points (Shares shares_fill shares_point fill_mem phi_slot)
variable {X : Setup} {u : X.G.Sight} {a : ℕ} {z : X.G.Spot} {k : Check} {c : Rg}
  {μ : X.G.Streams} {m : X.Mem} {st : X.St} {j l : X.G.H}

theorem slotK (X : Setup) (c : Rg) (n : X.G.Sl) : (X.G.ptsK c).Slot (X.G.slotK c n) := fun j => by
  simpa [Engine.ptsK, Engine.slotK] using (((X.G.slots c).slot n j).map (X.G.emb c))
theorem slot (X : Setup) (n : X.G.Sl) : ∀ z : X.G.Spot, z.pts.Slot (z.slot n)
  | .plain c _ => (X.G.slots c).slot n
  | .level c .. => slotK X c n
  | .opened c _ => slotK X c n
/-- The hands of the holders share the hands of values. -/
theorem shared (s : X.G.Seen) : Spread (fun j => hand (X.points m st j) (X.bare μ m) s.tag (some j)) ((X.vals μ m st).hand s) :=
  fun n => ⟨fun c _ => (shares_fill ((X.G.slots c).slot n) _ _ _ _).mono X.G.plus.2.le, fun x => shares_point (slot X n x) _ _⟩
theorem ne_plus (h : l ∈ X.C) {U : Sets X.G.H X.Γ.f} (n : l ∉ U.1) : U ≠ X.G.plus := fun e => n (e ▸ X.fits.corrupt h)
/-- A corrupt party holds the named points, and reads known masks only. -/
theorem hand_corrupt (h : l ∈ X.C) (x : X.G.Tag) : hand (X.points m st l) (X.bare μ m) x (some l) = hand (m.named l) m.streams x (some l) := by
  funext n
  unfold hand
  congr 1
  · funext c w
    exact fill_mem ((X.G.slots c).slot n) _ _ (X.fits.corrupt h)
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
theorem interpolates (h : X.Grown u) (f : Fit u.req) (q : u.Holds X.t a z) (n : X.G.Sl) : ∑ j ∈ u.senders X.t a z,
    z.pts.weight (z.slot n) (u.senders X.t a z) j *
      (u.seen a).term X.A (hand (X.points m st j) (X.bare μ m) (u.seen a).tag (some j)) u.one z n =
      (u.seen a).term X.A ((X.vals μ m st).hand (u.seen a)) u.one z n := by
  have s := shared (μ := μ) (m := m) (st := st) (u.seen a)
  have p := (senders_panel h f q).2
  have all (e : u.senders X.t a z = u.req.O) := (s.term X.A (u.seen a) u.one n z).interpolate (P := u.senders X.t a z)
    (Set.subset_univ _) (e ▸ degree_lt f)
  match z with
  | .plain .two (.top k i) => exact (s.part_top X.A _ k i n).interpolate (Set.subset_univ _) p
  | .plain .long x => exact (s.part_long X.A _ x n).interpolate (Set.subset_univ _) p
  | .plain .two (.mark _) => exact all (senders_all q (.inr ⟨_, .inr rfl⟩))
  | .plain .short (.shift _) => exact all (senders_all q (.inr ⟨_, .inl rfl⟩))
  | .plain .short (.fetch ..) | .level .. | .opened .. => exact all (senders_all q (.inl trivial))
theorem sum_terms (h : X.Grown u) (f : Fit u.req) {a : Fin X.G.most} (q : u.Holds X.t a z) (n : ¬ z.Packed) :
    ∑ j ∈ u.senders X.t a z \ X.C, (X.own μ m st u j).t a z =
      (X.vals μ m st).truth (u.seen a) u.one z + offset X.C X.A X.t m u a z := by
  have e : ∑ l ∈ u.senders X.t a z ∩ X.C, weighted X.A X.t (m.named l) m.streams u l a z +
      ∑ j ∈ u.senders X.t a z \ X.C, weighted X.A X.t (X.points m st j) (X.bare μ m) u j a z =
      (X.vals μ m st).truth (u.seen a) u.one z := by
    rw [Vals.truth, ← sum_congr rfl fun n _ => interpolates (μ := μ) (m := m) (st := st) h f q n, sum_comm, map_sum,
      ← sum_inter_add_sum_sdiff (u.senders X.t a z) X.C]
    congr 1
    exact sum_congr rfl fun l hl => by rw [hand_corrupt (mem_inter.1 hl).2, weighted]
  rw [← e, offset, sum_congr rfl fun j hj => show (X.own μ m st u j).t a z = weighted X.A X.t (X.points m st j) (X.bare μ m) u j a z +
    padding X.t m.streams u X.C j a z by
      rw [← padding_bare (μ := μ) (mem_sdiff.1 hj).2]; exact if_pos ⟨(mem_sdiff.1 hj).1, n⟩, sum_add_distrib]
  abel

/-- On values, the part of a packed place at its home is the image of its true reply. -/
theorem part_home {V : X.Vals} (s : X.G.Seen) (one : Bool) {x} (p : X.G.packs c x) :
    s.part X.A (V.hand s) c x (s.home c x) = X.G.up c (V.truth s one (.plain c x)) := by
  obtain ⟨v, e⟩ := Truth.form_up (V := V) s X.Γ.fast c x
  rw [V.truth_plain, e, Truth.pr_up, ← e, ← sum_part, V.hand_eq]
  exact (sum_eq_single _ (fun n _ ne => part_away X.A s _ p ne.symm) (by simp)).symm
theorem packet_corrupt (hj : j ∈ X.C) (n) :
    packet X.A X.t (X.points m st j) (X.bare μ m) u j c n = packet X.A X.t (m.named j) m.streams u j c n := by
  simp only [packet, hand_corrupt hj]
  refine congrArg _ (sum_congr rfl fun B hB => congrArg (· * _) ?_)
  have hB : j ∈ B := by simp only [mem_filter] at hB; exact hB.2
  simp only [bare, Streams.mix, if_neg fun d : Disjoint B X.C => disjoint_left.1 d hB hj]
theorem packet_poly (f : Fit u.req) {n} (b : (u.bundle X.t c n).Nonempty) : ∃ g : Polynomial (X.G.P c), g.degree < #u.req.O ∧
    (∀ s, g.eval ((X.G.slots c).a s) =
      u.joined X.t c n (fun a x => X.G.up c ((X.vals μ m st).truth (u.seen a) u.one (.plain c x))) s) ∧
    ∀ j ∈ u.req.O, g.eval ((X.G.pts c).x j) =
      if j ∈ X.C then packet X.A X.t (m.named j) m.streams u j c n else (X.own μ m st u j).p c n := by
  have sp := spare_of_bundle b
  have pos : 0 < X.G.kappa := Fintype.card_pos_iff.2 ⟨X.G.base⟩
  refine ⟨Cover.through (X.G.pts c) u.req.O fun j => packet X.A X.t (X.points m st j) (X.bare μ m) u j c n,
    Cover.degree_through .., fun s => ?_, fun j hj => ?_⟩
  · rw [← Cover.decode_eq]
    have one (s) : (X.G.pts c).Shares ((X.G.slots c).a s) u.req.O (2 * X.Γ.f) (fun j => u.joined X.t c n (fun a x =>
        (u.seen a).part X.A (hand (X.points m st j) (X.bare μ m) (u.seen a).tag (some j)) c x s) s)
        (u.joined X.t c n (fun a x => X.G.up c ((X.vals μ m st).truth (u.seen a) u.one (.plain c x))) s) :=
      Shares.sum _ fun y hy => by
        obtain ⟨hb, rfl⟩ := mem_filter.1 hy
        have p := (mem_filter.1 (mem_filter.1 hb).1).2.2
        beta_reduce
        rw [← part_home _ _ p]
        obtain ⟨g, g₁, g₂, g₃⟩ := ((shared (μ := μ) (m := m) (st := st) (u.seen y.1)).part_packable X.A _
          (X.fits.engine.packs c y.2 p).2 (u.home c y)).const_mul (X.G.theta c (u.pos X.t c y).2)
        exact ⟨g, g₁, g₂, fun j _ => g₃ j trivial⟩
    exact congrFun (SeedEngine.Proof.packed _ _ _ _ (X.G.slots c) X.Γ.f u.req.O _ _ _ _ (by rw [f.1, sp.all]; exact sp.room)
      (fun B hB => ⟨(mem_filter.1 hB).2, sp.keys B (mem_filter.1 hB).1⟩) one) s
  · rw [Cover.through_point _ _ hj]
    split_ifs with k
    exacts [packet_corrupt k n, rfl]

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
/-- A product of a blind and a part of a tested wire interpolates over the online set. -/
theorem sum_tested (f : Fit u.req) (q : u.check X.t = some (k, a)) {n} {b : X.G.H → X.G.K c} {b₀}
    (s : Sh (X.G.ptsK c) (X.G.slotK c n) X.Γ.f b b₀) (i) :
    ∑ j ∈ u.req.O, (X.G.ptsK c).weight (X.G.slotK c n) u.req.O j * (b j * (u.seen a).tested X.A
      (hand (X.points m st j) (X.bare μ m) (u.seen a).tag (some j)) u.one k u.last c i n) =
      b₀ * (u.seen a).tested X.A ((X.vals μ m st).hand (u.seen a)) u.one k u.last c i n :=
  (Shares.mul s ((shared (u.seen a)).tested X.A (u.seen a) u.one k u.last c i n (not_early q))).interpolate (Set.subset_univ _)
    ((degree_lt f).trans_le' (by split_ifs <;> omega))
theorem sum_factors (f : Fit u.req) (q : u.check X.t = some (k, a)) (i) :
    ∑ j ∈ u.req.O \ X.C, (X.own μ m st u j).κ c i = (X.vals μ m st).tested u k a c i := by
  have e (n) := sum_tested (μ := μ) (m := m) (st := st) f q
    ((Shares.phi (X.G.ptsK c) (X.G.slotK c n) (X.G.slotK c n) _ X.G.plus.1).mono X.G.plus.2.le) i
  simp only [phi_slot (slotK X c _), one_mul] at e
  rw [Vals.tested, ← sum_congr rfl fun n _ => e n, sum_comm, ← sum_subset (sdiff_subset (s := u.req.O) (t := X.C))]
  · refine sum_congr rfl fun j _ => ?_
    simp only [own, q, Option.map_some, Option.getD_some]
    refine sum_congr rfl fun n _ => ?_
    split_ifs with p
    · rw [Points.phi_mem _ _ p]
    · rfl
  · intro j hj n
    have n : j ∈ X.C := by simpa [hj] using n
    exact sum_eq_zero fun _ _ => by rw [Points.phi_mem _ _ (X.fits.corrupt n), zero_mul, mul_zero]
theorem sum_toward (f : Fit u.req) (q : u.check X.t = some (k, a)) (w : u.Tests X.t c)
    (n : ∀ i, (X.vals μ m st).tested u k a c i = 0) (l : X.G.H) :
    ∑ j ∈ u.req.O \ X.C, (X.own μ m st u j).b l c = offsetTo X.C X.A X.t m u l c := by
  have e : ∑ j ∈ u.req.O ∩ X.C, blinded X.A (m.named j) m.streams u k a l j c +
      ∑ j ∈ u.req.O \ X.C, blinded X.A (X.points m st j) (X.bare μ m) u k a l j c = 0 := by
    have e : ∑ j ∈ u.req.O, blinded X.A (X.points m st j) (X.bare μ m) u k a l j c = 0 := by
      simp only [blinded, mul_sum]
      rw [sum_comm, sum_congr rfl fun s _ => sum_comm, sum_comm]
      refine sum_eq_zero fun i _ => ?_
      refine (sum_congr rfl fun s _ => sum_tested (μ := μ) (m := m) (st := st) f q
        (shares_point (slotK X c s) _ fun U => (X.bare μ m).blind (u.seen a).tag U (position k) l c i) i).trans ?_
      rw [← mul_sum]
      exact mul_eq_zero_of_right _ (n i)
    rw [← e, ← sum_inter_add_sum_sdiff u.req.O X.C]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj := (mem_inter.1 hj).2
    simp only [blinded, hand_corrupt hj]
    refine sum_congr rfl fun s _ => congrArg _ (sum_congr rfl fun i _ => congrArg (· * _) (Points.point_congr _ _ fun U n => ?_))
    simp only [bare, Streams.mix, if_neg (ne_plus hj n)]
  simp only [own, toward, offsetTo, if_pos w, q, Option.map_some, Option.getD_some, sum_add_distrib, ← map_sum]
  rw [sum_congr rfl fun j hj => sealing_bare (μ := μ) (m := m) (u := u) (mem_sdiff.1 hj).2 l c, eq_neg_of_add_eq_zero_right e, map_neg]
  abel
end ExactSeeds.SlotRuns.Proof.Setup.Total
