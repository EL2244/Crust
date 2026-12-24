import Refine.SeedEngineFirm.Proof.Plans.Rings
/-! # The bundles of a round -/
noncomputable section
namespace Refine.SeedEngineFirm.Plans
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Build (word vec most card word_val word_eq vec_eq vec_val most_append most_le le_most)
open Build.Code (eq_ok of_eq unc idx sidx)
open Refine.SeedEngine.Batch.Check (upto)
open Proof.Vectors (Spaced counts_lt)
variable (W : Words64) {P : Plan} {r : ℕ}

/-- The packed places of a ring on some slots, the lanes of a slot among such places, and the places with their first lanes. -/
def packedOn (P : Plan) (ring : Ring) (first len : ℕ) (l : List ℕ) : List (ℕ × ℕ) := l.filterMap fun p => ((step P p).packed.filter fun s =>
  (step P p).ring = ring ∧ first ≤ s.val ∧ s.val < first + len).map fun s => (p, s.val)
def lanesAt (P : Plan) (a : List (ℕ × ℕ)) (s : ℕ) : ℕ := ((a.filter (·.2 = s)).map fun x => (step P x.1).count.val).sum
def withLanes (P : Plan) (a : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) := a.mapIdx fun k x => (x.1, x.2, lanesAt P (a.take k) x.2)
def fullest (P : Plan) (a : List (ℕ × ℕ)) (n : ℕ) : ℕ := (Finset.range n).sup (lanesAt P a)
/-- The bundle of the places s with most lanes. -/
def bundleOf (P : Plan) (ring : Ring) (slots : ℕ × ℕ) (s : List (ℕ × ℕ × ℕ)) (most : ℕ) (w : Option ℕ) : Load :=
  ⟨.packed s, ring, preparers P, wordCount (deg P) ring most, slots, w,
    ringBytes ring (if ring = .Bit ∨ ∃ n, ring = .Z n then deg P * wordCount (deg P) ring most else most)⟩
theorem bundleOn_eq (ring : Ring) (first len : ℕ) : bundleOn P r ring first len = let a := packedOn P ring first len (places P r)
    if fullest P a (first + len) = 0 then none else some (bundleOf P ring (first, len) (withLanes P a) (fullest P a (first + len)) none) := by
  have : ∀ (a : List (ℕ × ℕ)) n, fullest P a n = fullest P (a.take a.length) n := fun a n => by rw [List.take_length]
  dsimp only
  rw [this]; rfl
theorem lanesAt_snoc (a : List (ℕ × ℕ)) (x : ℕ × ℕ) (s : ℕ) :
    lanesAt P (a ++ [x]) s = lanesAt P a s + if x.2 = s then (step P x.1).count.val else 0 := by
  by_cases c : x.2 = s <;> simp [lanesAt, List.filter_append, c]
theorem withLanes_snoc (a : List (ℕ × ℕ)) (x : ℕ × ℕ) : withLanes P (a ++ [x]) = withLanes P a ++ [(x.1, x.2, lanesAt P a x.2)] := by
  simp only [withLanes, List.mapIdx_concat, List.take_left']
  congr 1
  exact List.ext_getElem (by simp) fun i h _ => by
    simp only [List.getElem_mapIdx]
    rw [List.take_append_of_le_length (by simp at h; omega)]
theorem firsts_sub (ring : Ring) (first len : ℕ) (l : List ℕ) : ((packedOn P ring first len l).map (·.1)).Sublist l :=
  Proof.Vectors.firsts_sublist _ _ fun p q c => by obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 c; rfl
theorem lanesAt_le (a : List (ℕ × ℕ)) (s : ℕ) : lanesAt P a s ≤ ((a.map (·.1)).map fun p => (step P p).count.val).sum := by
  rw [List.map_map]
  exact (List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _
theorem fullest_le (ring : Ring) (first len n : ℕ) (l : List ℕ) :
    fullest P (packedOn P ring first len l) n ≤ (l.map fun p => (step P p).count.val).sum :=
  Finset.sup_le fun s _ => (lanesAt_le _ s).trans (((firsts_sub ..).map _).sum_le_sum fun _ _ => Nat.zero_le _)
def triples (l : List (Usize × Usize × Usize)) : List (ℕ × ℕ × ℕ) := l.map fun a => (a.1.val, a.2.1.val, a.2.2.val)

include W
theorem packed_on_spec (l : Slice Usize) (ring : Ring) (first len : Usize) (h : ∀ p ∈ nats l.val, p < P.steps.val.length)
    (hc : ((nats l.val).map fun p => (step P p).count.val).sum < cap) (hs : first.val + len.val ≤ P.terms.slots.val) :
    firm.Plan.packed_on P l ring (first, len) ⦃ s m => triples s.val = withLanes P (packedOn P ring first.val len.val (nats l.val)) ∧
      m.val = fullest P (packedOn P ring first.val len.val (nats l.val)) (first.val + len.val) ⦄ := by
  have := umax W
  have := l.property
  unfold firm.Plan.packed_on firm.Plan.packed_on_loop
  simp only [unc]
  refine spec_bind (fromElem_spec _ _ rfl _) fun a ha => ?_
  refine each_loop l.val _ (fun k (x : alloc.vec.Vec _ × alloc.vec.Vec Usize × Usize) => let A := packedOn P ring first.val len.val (nats k)
    triples x.1.val = withLanes P A ∧ x.2.1.val.length = P.terms.slots.val ∧ (∀ s < P.terms.slots.val, x.2.1.val[s]!.val = lanesAt P A s) ∧
    x.2.2.val = fullest P A (first.val + len.val)) _ _ _ (by simp)
    ⟨rfl, by simp [ha], fun s hs => by simp [ha, hs, lanesAt, packedOn, nats], by simp [fullest, lanesAt, packedOn, nats]⟩ ?_ ?_
  · rintro i it it' ⟨st, la, m⟩ k p hi hp hk sub e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have lt := h _ (List.mem_map_of_mem (last_mem sub))
    have top := fun s => (lanesAt_le (P := P) _ s).trans_lt (((((firsts_sub (P := P) ring first.val len.val _).trans
      (sub.sublist.map _)).map _).sum_le_sum fun _ _ => Nat.zero_le _).trans_lt hc)
    have ls : st.val.length ≤ i.val := by
      have a := congrArg List.length h1
      have b := (firsts_sub (P := P) ring first.val len.val (nats k)).length_le
      simp only [triples, withLanes, List.length_map, List.length_mapIdx, nats_length] at a b
      omega
    simp only [firm.Plan.packed_on_loop.body, e, bind_tc_ok, unc, sidx _ _ hi, hp, idx _ _ lt, ← step.eq_1, ringEq_eq]
    have app : packedOn P ring first.val len.val (nats (k ++ [p])) = packedOn P ring first.val len.val (nats k) ++
        packedOn P ring first.val len.val [p.val] := by simp [packedOn, nats]
    rw [← nats.eq_1, app] at top
    rw [app]
    have no (c : packedOn P ring first.val len.val [p.val] = []) {β} : (ok (.cont (it', st, la, m)) : Result (ControlFlow _ β)) ⦃ r => ∃ s', r = .cont (it', s') ∧
        let A := packedOn P ring first.val len.val (nats k) ++ packedOn P ring first.val len.val [p.val]
        triples s'.1.val = withLanes P A ∧ s'.2.1.val.length = P.terms.slots.val ∧ (∀ s < P.terms.slots.val, s'.2.1.val[s]!.val = lanesAt P A s) ∧
        s'.2.2.val = fullest P A (first.val + len.val) ⦄ := (spec_ok _).2 ⟨_, rfl, by rw [c, List.append_nil]; exact ⟨h1, h2, h3, h4⟩⟩
    cases c : (step P p.val).packed with
    | none => exact no (by simp [packedOn, c])
    | some s =>
      refine ite_spec (fun c1 => ite_spec (fun c2 => ?_) fun c2 => no (by simp [packedOn, c]; scalar_tac)) fun c1 => no (by simp_all [packedOn])
      step as ⟨b, hb⟩
      refine ite_spec (fun c3 => ?_) fun c3 => no (by simp [packedOn, c]; scalar_tac)
      have c3 : s.val < first.val + len.val := hb ▸ c3
      have c2 : first.val ≤ s.val := c2
      have yes : packedOn P ring first.val len.val [p.val] = [(p.val, s.val)] := by simp [packedOn, c, of_decide_eq_true c1, c2, c3]
      have old := h3 s.val (by omega)
      have top := top s.val
      rw [yes] at top ⊢
      rw [lanesAt_snoc, if_pos rfl, cap_eq] at top
      rw [getElem!_pos la.val s.val (by omega)] at old
      dsimp only at top
      step as ⟨x0, e0⟩
      step as ⟨st', e1⟩
      step as ⟨x, back, hx, hb⟩
      step as ⟨y, hy⟩
      have ev : (back y).val = la.val.set s.val y := by rw [hb]; simp
      step as ⟨v, hv⟩
      have hv : v = y := by simp [hv, ev]
      step as ⟨z, hz⟩
      refine ⟨_, rfl, ?_, by simp [ev, h2], fun u hu => ?_, ?_⟩
      · rw [withLanes_snoc, ← h1, e1, ← old, e0]; simp [triples]
      · rw [lanesAt_snoc, ev]
        by_cases q : s.val = u
        · subst q; rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, if_pos rfl, hy, hx, old]
        · simp [q, ← h3 u hu]
      · rw [fullest, sup_step c3 (f := lanesAt P (packedOn P ring first.val len.val (nats k))) (fun u hu => by simp [lanesAt_snoc, hu.symm])
          (by simp [lanesAt_snoc]), lanesAt_snoc, if_pos rfl, hz, h4, hv, hy, hx, old, fullest]
  · rintro it it' ⟨st, la, m⟩ e ⟨h1, -, -, h4⟩
    simp only [firm.Plan.packed_on_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h4⟩
theorem bundle_of_spec (h : Valid P.terms) (s : alloc.vec.Vec _) (m : Usize) {ring : Ring} (hr : RingOk ring) (a b w : Usize) (hm : m.val < cap) :
    firm.Plan.bundle_of P (s, m) ring (a, b) w ⦃ x => IsLoad x (bundleOf P ring (a.val, b.val) (triples s.val) m.val
      (if P.run then some w.val else none)) ⦄ := by
  have := umax W
  have d := deg_bounds h
  have c := wordCount_le d.1 ring m.val
  rw [cap_eq] at hm
  have cv : (askFor ring (wordCount (degreeOf P.terms) ring m.val) (0, 1)).count.val = wordCount (deg P) ring m.val := word_max (by omega)
  unfold firm.Plan.bundle_of
  simp only [unc, ask_eq W h ring m (by omega), bind_tc_ok]
  refine spec_bind (Pₘ := fun x : Bool => x = true ↔ ring = .Bit ∨ ∃ n, ring = .Z n) (by cases ring <;> simp) fun q hq => ?_
  refine spec_bind (Pₘ := fun x : Usize => x.val = if ring = .Bit ∨ ∃ n, ring = .Z n then deg P * wordCount (deg P) ring m.val else m.val) ?_
    fun x hx => ?_
  · refine ite_spec (fun c => spec_bind (small_spec _ h) fun e he => ?_) fun c => (spec_ok _).2 (by rw [if_neg (mt hq.2 c)])
    have he : e.m.val = deg P := he.2.1
    have := Nat.mul_le_mul d.2 ‹wordCount _ _ _ ≤ _›
    have : e.m.val * (askFor ring (wordCount (degreeOf P.terms) ring m.val) (0, 1)).count.val ≤ Usize.max := by rw [he, cv]; unfold deg; omega
    step as ⟨y, hy⟩
    rw [hy, he, cv, if_pos (hq.1 c)]
  have := Nat.mul_le_mul d.2 c
  refine spec_bind (ringBytes_spec W _ _ hr (by rw [hx]; unfold deg; split <;> omega)) fun y hy => ?_
  cases P.run <;> exact (spec_ok _).2 ⟨classNo_ask _ 0 (0, 1), by simp only [bundleOf, cv, hy, hx]; rfl⟩
omit W in
theorem pairs_eq {α β : Type} [Inhabited α] (R : List α) (m : ℕ) (g : ℕ → α → Option β) :
    (List.range (R.length * m)).filterMap (fun k => g (k / R.length) R[k % R.length]!) = (List.range m).flatMap fun j => R.filterMap (g j) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, List.range_add, List.filterMap_append, ih, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.filterMap_map]
    congr 1
    have : R = (List.range R.length).map (R[·]!) := List.ext_getElem (by simp) fun i h _ => by simp [h]
    conv_rhs => rw [this, List.filterMap_map]
    refine List.filterMap_congr fun i hi => ?_
    have hi := List.mem_range.1 hi
    simp only [Function.comp, Nat.mul_add_div (show 0 < R.length by omega), Nat.div_eq_of_lt hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.add_zero]
/-- The vectors l with their numbers as words in a run. -/
def numbered (P : Plan) (l : List Load) : List Load := l.mapIdx fun i l => { l with word := if P.run then some i else none }
omit W in
theorem bundleOn_none {ring : Ring} (h : ∀ p ∈ places P r, (step P p).packed.isSome → (step P p).ring ≠ ring) (a b : ℕ) :
    bundleOn P r ring a b = none := by
  have : packedOn P ring a b (places P r) = [] := List.filterMap_eq_nil_iff.2 fun p hp => by
    cases e : (step P p).packed with
    | none => rfl
    | some s => simp [h p hp (by simp [e])]
  simp [bundleOn_eq, this, fullest, lanesAt]
omit W in
theorem sets_lt {slots span k : ℕ} (h : 0 < span) (hk : k < upto slots span) : span * k < slots := by
  have := (Nat.le_div_iff_mul_le h).1 (show k + 1 ≤ _ from hk)
  rw [Nat.add_mul, Nat.mul_comm k] at this
  omega
theorem bundles_spec (h : Spaced P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (l : Slice Usize) (hl : nats l.val = places P r) (n : Usize)
    (hn : n.val = span P) : firm.Plan.bundles P l P.terms.slots n ⦃ x => List.Forall₂ IsLoad x.val (bundles P r) ⦄ := by
  have := umax W
  have sl := slots_le h.terms.1
  have pos := h.terms.2
  have lt := (h.rounds r h1 h2).2
  have ok : ∀ p ∈ places P r, RingOk (step P p).ring := fun p hp => (h.steps _ (step_eq (lt p hp) ▸ List.getElem_mem _)).1
  have up : upto P.terms.slots.val (span P) ≤ 16 := (upto_le pos).trans sl.2
  unfold firm.Plan.bundles firm.Plan.bundles_loop
  refine spec_bind (bundle_rings_spec l (hl ▸ fun p hp => ⟨lt p hp, ok p hp⟩)) fun R ⟨q, hR, hq⟩ => ?_
  have lR : R.val.length ≤ 67 := hR ▸ (List.length_filter_le ..).trans (by simp [laneRings])
  step as ⟨b, hb⟩
  refine spec_bind (Pₘ := fun x : Usize => x.val = R.val.length * upto P.terms.slots.val (span P)) ?_ fun N hN => ?_
  · refine ite_spec (fun c => (spec_ok _).2 (by simp_all)) fun c => ?_
    step as ⟨a, ha⟩
    have := Nat.mul_le_mul lR up
    rw [hn] at ha
    have : R.len.val * a.val ≤ Usize.max := by rw [ha, alloc.vec.Vec.len_val]; exact this.trans (by omega)
    exact spec_mono (Usize.mul_spec this) fun y hy => by rw [hy, ha]; simp [upto]
  let g (k : ℕ) (ring : Ring) := bundleOn P r ring (span P * k) (min (span P) (P.terms.slots.val - span P * k))
  have all : bundles P r = numbered P ((List.range N.val).filterMap fun k => g (k / R.val.length) R.val[k % R.val.length]!) := by
    rw [hN, pairs_eq, bundles, numbered]
    congr 2
    funext k
    rw [hR, List.filterMap_filter]
    refine List.filterMap_congr fun ring _ => ?_
    split
    · rfl
    · exact bundleOn_none (fun p hp c e => ‹¬ _› (e ▸ hq p (hl ▸ hp) c)) ..
  rw [all]
  refine index_loop _ (fun k (x : alloc.vec.Vec firm.Load) => List.Forall₂ IsLoad x.val
    (numbered P ((List.range k).filterMap fun k => g (k / R.val.length) R.val[k % R.val.length]!))) _ _ _ _ (by simp) .nil
    (fun k it it' s hk e hs => ?_) fun it it' s e hs => ?_
  · have z : 0 < R.val.length := Nat.pos_of_ne_zero fun c => by simp [hN, c] at hk
    have kd : k.val / R.val.length < upto P.terms.slots.val (span P) := (Nat.div_lt_iff_lt_mul z).2 (by rw [Nat.mul_comm]; omega)
    have km := Nat.mod_lt k.val z
    have fl := sets_lt pos kd
    have ls : s.val.length ≤ k.val := by
      rw [hs.length_eq, numbered, List.length_mapIdx]; exact (List.length_filterMap_le ..).trans (by simp)
    simp only [firm.Plan.bundles_loop.body, e, bind_tc_ok, unc]
    step as ⟨i1, e1⟩
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at e1
    have : n.val * i1.val ≤ Usize.max := by rw [hn, e1]; omega
    step as ⟨f, ef⟩
    step as ⟨i3, e3⟩
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at e3
    step as ⟨ring, er⟩
    rw [hn, e1] at ef
    step as ⟨i4, e4⟩
    refine spec_bind (Pₘ := fun x : Usize => x.val = min (span P) (P.terms.slots.val - f.val)) ?_ fun len el => ?_
    · refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 (by scalar_tac)
      step as ⟨y, hy⟩
      scalar_tac
    have cnt := (counts_lt h h1 h2 (.refl _)).1
    refine spec_bind (packed_on_spec W l ring f len (hl ▸ lt) (hl ▸ cnt) (by omega)) ?_
    rintro ⟨v, m⟩ ⟨hv, hm⟩
    have eg : g (k.val / R.val.length) R.val[k.val % R.val.length]! = bundleOn P r ring f.val len.val := by
      rw [el, ef, er, getElem!_pos R.val _ km]; simp only [g, e3]
    rw [hl] at hv hm
    simp only [unc, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, eg, bundleOn_eq, ← hm, ← hv]
    refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, by rw [if_pos (by scalar_tac)]; simpa using hs⟩
    have c : 0 < m.val := c
    have rk : RingOk ring := by
      by_contra d
      have := bundleOn_none (P := P) (r := r) (ring := ring) (fun p hp _ e => d (e ▸ ok p hp)) f.val len.val
      simp [bundleOn_eq, ← hm, c.ne'] at this
    refine spec_bind (bundle_of_spec W h.terms.1 v m rk f len _ (hm ▸ (fullest_le ..).trans_lt cnt)) fun x hx => ?_
    step as ⟨o, ho⟩
    refine ⟨_, rfl, ?_⟩
    rw [if_neg c.ne', ho, numbered, List.mapIdx_concat]
    refine List.rel_append hs (.cons ?_ .nil)
    have := hs.length_eq
    rw [numbered, List.length_mapIdx] at this
    rw [← this]
    simpa [bundleOf] using hx
  · simp only [firm.Plan.bundles_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩

end Refine.SeedEngineFirm.Plans
