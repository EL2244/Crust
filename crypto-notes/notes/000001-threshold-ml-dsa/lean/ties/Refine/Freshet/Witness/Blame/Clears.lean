import Refine.Freshet.Witness.Blame.Sends
import Refine.Freshet.Proof.Prepare.Judges.Expose
/-! # An honest dealer in the test on spares -/
noncomputable section
namespace Refine.Freshet.Prepare.Blame
open Common Rust Spec Classical Honest
open Polynomial
open Refine.RangeKeys (range_map_get cut_get cut_length take_get! lagrange_length get_inj)
open Refine.RangeKeys.Bridge (points_get small_nodup)
open Refine.RangeKeys.Code (Lengths)
open Refine.RangeKeys.Honest (cut_flatMap length_flatMap)
open Refine.RangeKeys.Spec (Vals cut seedBytes lagrange points inner)
open Sharing
variable {O : Oracles} {g : Group} {y : Drawn}

/-- Off the slots, a polynomial of degree e less its values at the slots is a multiple of one of degree f - 1. -/
theorem quotient (hs : g.s.Ok) {Q : Fq[X]} (hQ : Q.natDegree ≤ g.s.degree) : ∃ p : Fq[X], p.natDegree ≤ g.s.f - 1 ∧
    ∀ a : ℕ, 1 ≤ a ∧ a ≤ 128 → ∏ u ∈ Finset.range g.s.slots, ((a : Fq) - slot u) ≠ 0 ∧
      (Q.eval (a : Fq) - inner ((List.range g.s.slots).map fun u => Q.eval (slot u))
      (lagrange (slotPoints g.s) a)) * (∏ u ∈ Finset.range g.s.slots, ((a : Fq) - slot u))⁻¹ = p.eval (a : Fq) := by
  obtain ⟨f1, -, -, -, -, s1, -, -, dg, -⟩ := hs.sizes
  have n1 := (List.nodup_append.1 (slots_nodup hs List.nodup_nil nofun)).1
  have at_ : ∀ u < g.s.slots, (slotPoints g.s)[u]! = slot u := fun u hu => range_map_get _ hu
  obtain ⟨L, l1, l2, l3⟩ := Refine.RangeKeys.interpolant (slotPoints g.s) ((List.range g.s.slots).map fun u => Q.eval (slot u)) n1
    (g.s.slots - 1) (by rw [slotPoints_length]; omega)
  have dvd : ∏ u ∈ Finset.range g.s.slots, (X - C (slot u)) ∣ Q - L := by
    refine Finset.prod_dvd_of_coprime (fun u hu v hv ne => isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.2 fun e => ne ?_)))
      fun u hu => dvd_iff_isRoot.2 ?_
    · have hu := Finset.mem_range.1 (Finset.mem_coe.1 hu); have hv := Finset.mem_range.1 (Finset.mem_coe.1 hv)
      exact get_inj n1 (by rwa [slotPoints_length]) (by rwa [slotPoints_length]) (by rw [at_ u hu, at_ v hv, e])
    · have hu := Finset.mem_range.1 hu
      have := l2 u (by omega)
      rw [at_ u hu, range_map_get _ hu] at this
      rw [IsRoot, eval_sub, this, sub_self]
  obtain ⟨p, hp⟩ := dvd
  have mon : (∏ u ∈ Finset.range g.s.slots, (X - C (slot u))).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  refine ⟨p, ?_, fun a ha => ?_⟩
  · by_cases c : p = 0
    · rw [c, natDegree_zero]; omega
    have := (natDegree_sub_le Q L).trans (max_le hQ (l1.trans (by omega)))
    rw [hp, mon.natDegree_mul' c, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _] at this
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at this
    omega
  · have e := congrArg (eval (a : Fq)) hp
    rw [eval_sub, eval_mul, eval_prod] at e
    simp only [eval_sub, eval_X, eval_C] at e
    have n3 := (List.nodup_append.1 (slots_nodup hs (List.nodup_singleton a) fun _ h => List.mem_singleton.1 h ▸ ha)).2.2
    have ne : ∏ u ∈ Finset.range g.s.slots, ((a : Fq) - slot u) ≠ 0 := Finset.prod_ne_zero_iff.2 fun u hu => sub_ne_zero.2 fun c =>
      n3 (slot u) (List.mem_map_of_mem (List.mem_range.2 (Finset.mem_range.1 hu))) _ (List.mem_map_of_mem List.mem_cons_self) c.symm
    rw [inner_comm (by rw [lagrange_length, slotPoints_length, List.length_map, List.length_range]), l3, e,
      mul_comm _ (p.eval _), mul_assoc, mul_inv_cancel₀ ne, mul_one]
    exact ⟨ne, rfl⟩
/-- The true values alone meet the test, if the false ones are few beside all senders, or beside those that meet it. -/
theorem meets_true (hs : g.s.Ok) {x : List ℕ} (hx : g.s.Rising x) {Q : Fq[X]} (hQ : Q.natDegree ≤ g.s.degree) {v : Vals} {T : ℕ → Prop}
    (hv : ∀ m < x.length, T m → v[m]! = Q.eval ((x[m]! : ℕ) : Fq)) :
    let z := (List.range g.s.slots).map fun u => Q.eval (slot u); let b := ((List.range x.length).filter (¬ T ·)).length
    (2 * b + g.s.f ≤ x.length ∨ ∃ G : List ℕ, G.Nodup ∧ b + g.s.f ≤ G.length ∧ ∀ m ∈ G, m < x.length ∧ Meets g x v z m) →
      ∀ m < x.length, Meets g x v z m ↔ v[m]! = Q.eval ((x[m]! : ℕ) : Fq) := by
  intro z b h m hm
  have f1 := hs.sizes.1
  have small : ∀ i ∈ x, 1 ≤ i ∧ i ≤ 128 := fun i hi => ⟨(hx.2 i hi).1, (hx.2 i hi).2.trans hs.2⟩
  obtain ⟨p, deg, hp⟩ := quotient hs hQ
  unfold Meets at h ⊢
  dsimp only at h ⊢
  generalize hr : ((List.range x.length).map fun j => (v[j]! - inner z (lagrange (slotPoints g.s) (points x)[j]!)) *
    (∏ u ∈ Finset.range g.s.slots, ((points x)[j]! - slot u))⁻¹) = rest at h ⊢
  have both : ∀ j < x.length, p.eval (points x)[j]! = rest[j]! ↔ v[j]! = Q.eval ((x[j]! : ℕ) : Fq) := fun j hj => by
    obtain ⟨ne, e⟩ := hp _ (small _ (Laying.pick_mem hj))
    rw [← hr, range_map_get _ hj, points_get, ← e, mul_left_inj' (inv_ne_zero ne), sub_left_inj, eq_comm]
  have right : ∀ j < x.length, T j → p.eval (points x)[j]! = rest[j]! := fun j hj t => (both j hj).2 (hv j hj t)
  suffices e : nearest x rest (g.s.f - 1) = some p by simpa [e] using both m hm
  rcases h with h | ⟨G, nd, many, fit⟩
  · refine decodes x _ _ p (rising_nodup hx) small (by rw [← hr]; simp) deg (le_trans ?_ h)
    have := (List.monotone_filter_right (List.range x.length) (p := fun k => decide (p.eval ((x[k]! : ℕ) : Fq) ≠ rest[k]!) && k < x.length)
      (q := (¬ T ·)) fun k hk => by
        rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hk
        exact decide_eq_true fun t => hk.1 (points_get x k ▸ right k hk.2 t)).length_le
    rw [List.filter_congr (q := fun k => decide (p.eval ((x[k]! : ℕ) : Fq) ≠ rest[k]!)) fun k hk => by simp [List.mem_range.1 hk]] at this
    omega
  · obtain ⟨k, hk⟩ := List.exists_mem_of_length_pos (l := G) (by omega)
    obtain ⟨p', hp', -⟩ := (fit k hk).2
    have deg' : p'.natDegree ≤ g.s.f - 1 := by
      have := hp'
      unfold nearest at this
      dsimp only at this
      split at this <;> cases this
      exact ‹_ ∧ _›.2
    have few : (G.filter (¬ T ·)).length ≤ b := (List.subperm_of_subset (nd.filter _) fun a ha =>
      List.mem_filter.2 ⟨List.mem_range.2 (fit a (List.mem_of_mem_filter ha)).1, (List.mem_filter.1 ha).2⟩).length_le
    have split := List.length_eq_length_filter_add (l := G) (f := (¬ T ·))
    have pn : (points x).Nodup := small_nodup (rising_nodup hx) fun i hi => (small i hi).2
    have nd' : ((G.filter fun a => !decide (¬ T a)).map ((points x)[·]!)).Nodup := (nd.filter _).map_on fun a ha c hc e =>
      get_inj pn (by simpa [points] using (fit a (List.mem_of_mem_filter ha)).1)
        (by simpa [points] using (fit c (List.mem_of_mem_filter hc)).1) e
    rw [eq_of_natDegree_lt_card_of_eval_eq' p p' ((G.filter fun a => !decide (¬ T a)).map ((points x)[·]!)).toFinset (fun a ha => ?_)
      (by rw [List.toFinset_card_of_nodup nd', List.length_map]; omega)]
    · exact hp'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
    obtain ⟨lt, p'', e, fits⟩ := fit k (List.mem_of_mem_filter hk)
    rw [right k lt (by simpa using (List.mem_filter.1 hk).2), ← fits, Option.some.inj (hp'.symm.trans e)]

/-- The sums of the parties and those at the slots lie on one polynomial of degree e. -/
theorem sums_poly (hs : g.s.Ok) {sh : Shape} (L : Lots O g y sh) {t : Sorted} (ok : t.Ok g sh) (deal : Bytes) {r : ℕ} (hr : r < 2) :
    ∃ Q : Fq[X], Q.natDegree ≤ g.s.degree ∧
      (∀ l : ℕ, (spotSums O g sh deal (me y) (gather g (y.dealing.highAt g (me y) l) t.spare))[r]! = Q.eval (l : Fq)) ∧ ∀ u < g.s.slots,
      (spotSums O g sh deal (me y) (t.spare.flatMap fun a => (lotOf O g y a).atSlot g.s u))[r]! = Q.eval (slot u) := by
  have w0 : 0 < g.s.width := by have := hs.sizes; unfold Setting.width; omega
  have piece (l : ℕ) : ∀ a ∈ t.spare, (cut (y.dealing.highAt g (me y) l) (g.s.width * a) g.s.width).length = g.s.width := fun a ha => by
    have := lot_room (spare_lt ok a ha); rw [cut_length, (points_length L.ok ..).2]; omega
  let v : ℕ ⊕ Fin g.s.slots → Vals := Sum.elim (fun l => gather g (y.dealing.highAt g (me y) l) t.spare)
    fun u => t.spare.flatMap fun a => (lotOf O g y a).atSlot g.s u
  have hl : ∀ x, (v x).length = g.s.width * t.spare.length := by
    rintro (l | u)
    exacts [length_flatMap (piece l), length_flatMap fun _ _ => atSlot_length ..]
  obtain ⟨W, hW⟩ : ∃ W : Vals, ∀ v, spotSums O g sh deal (me y) v =
      (List.range 2).map fun r => score v g.s.width (W.drop (weightCount v.length g.s.width * r)) := ⟨_, fun _ => rfl⟩
  obtain ⟨Q, q1, q2⟩ := score_poly (d := g.s.degree) (Sum.elim (fun l : ℕ => (l : Fq)) fun u : Fin g.s.slots => slot u) v hl
    (fun k hk => by
      have hy : k / g.s.width < t.spare.length := (Nat.div_lt_iff_lt_mul w0).2 (by rwa [Nat.mul_comm])
      obtain ⟨P, p1, p2, p3⟩ := L.high _ (spare_lt ok _ (Laying.pick_mem hy)) (k % g.s.width) (Nat.mod_lt _ w0)
      have get : ∀ f : ℕ → Vals, (∀ a ∈ t.spare, (f a).length = g.s.width) →
          (t.spare.flatMap f)[k]! = (f t.spare[k / g.s.width]!)[k % g.s.width]! := fun f hf => by
        rw [← cut_flatMap hf hy, cut_get _ _ _ _ (Nat.mod_lt _ w0), Nat.div_add_mod]
      refine ⟨P, p1, ?_⟩
      rintro (l | u)
      · exact (get _ (piece l)).trans ((cut_get _ _ _ _ (Nat.mod_lt _ w0)).trans (p2 l))
      · exact (get _ fun _ _ => atSlot_length ..).trans (p3 u u.isLt).symm) g.s.width
    (W.drop (weightCount (g.s.width * t.spare.length) g.s.width * r))
  refine ⟨Q, q1, fun l => ?_, fun u hu => ?_⟩
  · rw [hW, range_map_get _ hr, gather, length_flatMap (piece l)]; exact q2 (.inl l)
  · rw [hW, range_map_get _ hr, length_flatMap fun _ _ => atSlot_length ..]; exact q2 (.inr ⟨u, hu⟩)
/-- The opened values of a dealer are the seeds of its spares and the openings of its spare key lots. -/
theorem opens_at {sh : Shape} {t : Sorted} (ok : t.Ok g sh) {low : Vals} (len : low.length = sh.low g) {m : ℕ} (hm : m < t.spare.length) :
    let v := seedsOf low t.spare ++ seedsOf (low.drop (sh.openingsAt g)) (t.spare.take (sh.keys * sh.spareKeys))
    cut v (17 * m) 17 = cut low (17 * t.spare[m]!) 17 ∧
      (t.spare[m]! < sh.keyLots → cut v (17 * (t.spare.length + m)) 17 = cut low (sh.openingsAt g + 17 * t.spare[m]!) 17) := by
  obtain ⟨r1, r2, r3, r4⟩ := spare_room ok
  have l1 : ∀ a ∈ t.spare, (cut low (17 * a) 17).length = 17 := fun a ha => by have := r1 a ha; rw [cut_length, len]; omega
  have l2 : ∀ a ∈ t.spare.take (sh.keys * sh.spareKeys), (cut (low.drop (sh.openingsAt g)) (17 * a) 17).length = 17 :=
    fun a ha => by have := r2 a ha; rw [cut_length, List.length_drop, len]; omega
  refine ⟨?_, fun c => ?_⟩
  · rw [seedsOf, Refine.RangeKeys.Honest.cut_left _ _ (by rw [length_flatMap l1]; omega), cut_flatMap l1 hm]
  · have hm' := r4 m hm c
    rw [Nat.mul_add, ← cut_drop, seedsOf, List.drop_left' (length_flatMap l1), seedsOf, cut_flatMap l2 (r3.symm ▸ hm'), take_get! _ _ _ hm',
      cut_drop]

theorem narrowed_at {j : Judging} {S : List ℕ} {l : ℕ} (hl : l ∈ S) :
    (j.narrowed S).sums[S.idxOf l]! = j.sums[j.senders.idxOf l]! := by
  rw [Judging.narrowed, Refine.RangeKeys.Honest.map_at _ (List.idxOf_lt_length_of_mem hl), at_idxOf hl]
theorem examine_near (hs : g.s.Ok) {j : Judging} (ok : j.Ok g) {k : ℕ} (hk : k < j.counted.dealers.length)
    (L : Lots O g y y.joined.session.shape) (esh : j.counted.dealt.shape = y.joined.session.shape)
    (esid : j.counted.dealt.sid = y.joined.session.sid) (ei : j.counted.dealers[k]! = me y)
    (fr : j.counted.digests g (me y) = y.dealing.digests) (bk : j.counted.dealt.backs[me y - 1]! = y.dealing.back) (dec : Decoded g j k y) :
    let e := j.examine O g k; let liars := j.senders.filter fun l => ¬ Gave O g j k l (y.dealing.highAt g (me y) l)
    e.caught = false ∧ (liars.length ≤ g.s.f → ((liars.length + 2 * g.s.f ≤ j.senders.length → e.passes = true) ∧
      (e.passes = true → e.misfits = liars)) ∧ (2 * liars.length + g.s.f ≤ j.senders.length → e.misfits = liars)) := by
  intro e liars
  unfold e Judging.examine
  extract_lets c sh i spare o places lot good z misfits
  have ei : i = me y := ei
  have esh : sh = y.joined.session.shape := esh
  rw [← esh] at L
  have tok : c.sorted[me y - 1]!.Ok g sh := ok.1.2.2.2.2.2 _ (ei ▸ Laying.pick_mem hk)
  have es : spare = c.sorted[me y - 1]!.spare := by rw [← ei]
  have piece : ∀ b, b + 17 ≤ sh.opened → cut j.seeds (o + b) 17 = _ := fun b hb => (cut_cut _ hb).symm.trans (congrArg (cut · b 17) dec)
  have l0 : y.dealing.low[0]!.length = sh.low g := row_at L.ok.1 (Nat.succ_pos _)
  have sl : spare.length = sh.spares := es ▸ tok.2.1
  have el : ∀ m < spare.length, lot m = lotOf O g y spare[m]! := fun m hm => by
    simp only [lot]
    rw [piece _ (by unfold Shape.opened; omega), (opens_at tok l0 (es ▸ hm)).1, lotOf, ← es, ← esh, ← esid, ei]
  have hg : good := fun m hm => by
    have hm := List.mem_range.1 hm
    have ha : spare[m]! < sh.lots g := spare_lt tok _ (es ▸ Laying.pick_mem hm)
    rw [el m hm, ei, fr]
    refine ⟨by rw [Counted.body, bk, L.bodies _ ha], fun c => ⟨L.digests _ c, ?_⟩⟩
    have := (spare_room tok).2.2.2 m (es ▸ hm) (es ▸ c)
    rw [piece _ (by unfold Shape.opened; omega), es, (opens_at tok l0 (es ▸ hm)).2 (es ▸ c), L.vals _ (es ▸ c)]
  refine ⟨decide_eq_false (not_not.2 hg), fun few => ?_⟩
  have rise := ok.2.2.1
  let T (m : ℕ) := Gave O g j k j.senders[m]! (y.dealing.highAt g (me y) j.senders[m]!)
  have all : j.senders = (List.range j.senders.length).map (j.senders[·]!) :=
    Refine.RangeKeys.list_ext! (by simp) fun m hm => (range_map_get (j.senders[·]!) hm).symm
  have eliars : liars = ((List.range j.senders.length).filter (¬ T ·)).map (j.senders[·]!) := by
    unfold liars
    conv_lhs => rw [all, List.filter_map]
    rfl
  let Fit (m : ℕ) := ∀ r < 2, Meets g j.senders (j.sums.map (·[2 * k + r]!)) (z r) m
  have fits (h : 2 * liars.length + g.s.f ≤ j.senders.length ∨
      ∃ G : List ℕ, G.Nodup ∧ liars.length + g.s.f ≤ G.length ∧ ∀ m ∈ G, m < j.senders.length ∧ Fit m) :
      misfits = liars := by
    rw [eliars]
    refine congrArg (List.map _) (List.filter_congr fun m hm => decide_eq_decide.2 (not_congr ?_))
    have at' : ∀ m < j.senders.length, T m ↔ ∀ r < 2, (j.sums.map (·[2 * k + r]!))[m]! =
        (spotSums O g sh c.deal (me y) (gather g (y.dealing.highAt g (me y) j.senders[m]!) c.sorted[me y - 1]!.spare))[r]! := fun m hm => by
      simp only [T, Gave, Refine.RangeKeys.Honest.map_at _ (ok.2.2.2.1 ▸ hm), show j.counted.dealers[k]! = me y from ei]
      rw [getElem!_pos j.senders m hm, (rising_nodup rise).idxOf_getElem, ← getElem!_pos j.senders m hm]
      have len : (cut j.sums[m]! (2 * k) 2).length = 2 := by rw [cut_length, row_at ok.2.2.2 hm]; omega
      exact ⟨fun e r hr => by rw [← cut_get _ _ 2 _ hr, e], fun e => Refine.RangeKeys.list_ext! (len.trans (spot_len ..).symm) fun r hr => by
        rw [cut_get _ _ 2 _ (len ▸ hr), e r (len ▸ hr)]⟩
    rw [at' m (List.mem_range.1 hm)]
    refine forall₂_congr fun r hr => ?_
    obtain ⟨Q, q1, q2, q3⟩ := sums_poly hs L tok c.deal hr
    have ez : z r = (List.range g.s.slots).map fun u => Q.eval (slot u) := List.map_congr_left fun u hu => by
      rw [← q3 u (List.mem_range.1 hu), ← es, ← flat_places spare, ei,
        List.flatMap_congr fun m hm => congrArg (·.atSlot g.s u) (el m (List.mem_range.1 hm))]
    rw [ez, q2]
    refine meets_true hs rise q1 (T := T) (fun m hm t => q2 _ ▸ (at' m hm).1 t r hr) ?_ m (List.mem_range.1 hm)
    rw [eliars, List.length_map] at h
    exact h.imp_right fun ⟨G, a, b, d⟩ => ⟨G, a, b, fun m hm => ⟨(d m hm).1, ez ▸ (d m hm).2 r hr⟩⟩
  refine ⟨⟨fun many => decide_eq_true ⟨hg, by rw [fits (.inl (by omega))]; omega⟩, fun p => ?_⟩, fun many => fits (.inl many)⟩
  have p := (of_decide_eq_true p).2
  have split := List.length_eq_length_filter_add (l := List.range j.senders.length) (f := (¬ Fit ·))
  rw [show misfits = ((List.range j.senders.length).filter (¬ Fit ·)).map (j.senders[·]!) from rfl, List.length_map] at p
  rw [List.length_range] at split
  exact fits (.inr ⟨(List.range j.senders.length).filter fun m => !decide (¬ Fit m), List.nodup_range.filter _, by omega, fun m hm =>
    ⟨List.mem_range.1 (List.mem_of_mem_filter hm), by simpa using (List.mem_filter.1 hm).2⟩⟩)

theorem examine_true (hs : g.s.Ok) {j : Judging} (ok : j.Ok g) {k : ℕ} (hk : k < j.counted.dealers.length)
    (L : Lots O g y y.joined.session.shape) (esh : j.counted.dealt.shape = y.joined.session.shape)
    (esid : j.counted.dealt.sid = y.joined.session.sid) (ei : j.counted.dealers[k]! = me y)
    (fr : j.counted.digests g (me y) = y.dealing.digests) (bk : j.counted.dealt.backs[me y - 1]! = y.dealing.back) (dec : Decoded g j k y) :
    let e := j.examine O g k; let liars := j.senders.filter fun l => ¬ Gave O g j k l (y.dealing.highAt g (me y) l)
    e.caught = false ∧ (liars.length ≤ g.s.f → (liars.length + 2 * g.s.f ≤ j.senders.length → e.passes = true) ∧
      (e.passes = true → e.misfits = liars)) :=
  (examine_near hs ok hk L esh esid ei fr bk dec).imp_right fun h few => (h few).1
/-- Senders that all gave the sums of an honest dealer's points hold no misfit among themselves. -/
theorem narrowed_true (hs : g.s.Ok) (hL : Lengths O.toRange) {j : Judging} (ok : j.Ok g) {k : ℕ} (hk : k < j.counted.dealers.length)
    {out c x req replies} (f : Facing O g y out c x) (o : Opens O g c req replies j) (ei : j.counted.dealers[k]! = me y)
    (dec : Decoded g j k y) {S : List ℕ} (sub : S.Sublist j.senders) (many : g.s.f < S.length)
    (gave : ∀ l ∈ S, Gave O g j k l (y.dealing.highAt g (me y) l)) : ((j.narrowed S).examine O g k).misfits = [] := by
  have h := inv hs hL f
  have r := read_of o
  obtain ⟨N, dealt⟩ := r.dealt
  obtain ⟨fr, bk⟩ := h.mine (r.mem.1 (ei ▸ Laying.pick_mem hk)).2
  have dealt' : (j.narrowed S).counted.dealt = { c with named := N } := dealt
  obtain ⟨-, b⟩ := examine_near hs (Judges.narrowed_ok ok sub) hk (lots_of h.seat.drew) (by rw [dealt', ← h.seat.shape])
    (by rw [dealt', ← h.seat.sid]) ei (by rw [Counted.digests, dealt', ← h.front.digests, ← fr]) (by rw [dealt', ← h.front.back.1, ← bk]) dec
  have none : ((j.narrowed S).senders.filter fun l => ¬ Gave O g (j.narrowed S) k l (y.dealing.highAt g (me y) l)) = [] :=
    List.filter_eq_nil_iff.2 fun l hl c => of_decide_eq_true c (by
      rw [Gave, show (j.narrowed S).sums[(j.narrowed S).senders.idxOf l]! = _ from narrowed_at hl]; exact gave l hl)
  rw [none] at b
  exact (b (Nat.zero_le _)).2 (by show 2 * 0 + g.s.f ≤ S.length; omega)

theorem checked (hs : g.s.Ok) (hL : Lengths O.toRange) {j : Judging} (ok : j.Ok g) {k : ℕ} (hk : k < j.counted.dealers.length) :
    Checked O g j k (j.examine O g k) := by
  refine ⟨fun m => catches, fun y out c x req replies f o ei dec => ?_⟩
  have h := inv hs hL f
  have r := read_of o
  obtain ⟨N, dealt⟩ := r.dealt
  obtain ⟨fr, bk⟩ := h.mine (r.mem.1 (ei ▸ Laying.pick_mem hk)).2
  obtain ⟨a, b⟩ := examine_true hs ok hk (lots_of h.seat.drew) (by rw [dealt, ← h.seat.shape]) (by rw [dealt, ← h.seat.sid]) ei
    (by rw [Counted.digests, dealt, ← h.front.digests, ← fr]) (by rw [dealt, ← h.front.back.1, ← bk]) dec
  refine ⟨a, b, fun y' out' x' s f' e' held m => ?_, fun l hl w bind ⟨_, v, hv, sums⟩ => ?_⟩
  · have := (sent_of hs (inv hs hL f') r e').gave k hk
    rw [ei, held] at this
    exact of_decide_eq_true (List.mem_filter.1 m).2 this
  · rw [ei, dealt] at hv
    refine of_decide_eq_true (List.mem_filter.1 hl).2 ?_
    rw [Gave, ← sums, ei, bind v (fr ▸ hv)]

theorem spares : Spares := fun _ _ hs hL _ ok => ⟨fun _ => checked hs hL ok, fun _ he => ⟨settled hs hL ok he, fun _ _ => planned⟩⟩

end Refine.Freshet.Prepare.Blame
