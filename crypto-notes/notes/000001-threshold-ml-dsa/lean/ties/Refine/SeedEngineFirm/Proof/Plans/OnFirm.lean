import Refine.SeedEngineFirm.Proof.Plans.Counts
/-! # Sizes and words on a firm plan -/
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
open Proof.Vectors (Spaced spaced)
open seed_engine.firm.words (Ask)
variable (W : Words64) {P : Plan} {r : ℕ}

theorem upto_add {m : ℕ} (h : 0 < m) (a b : ℕ) : upto (a + b) m ≤ upto a m + upto b m := by
  have ha := Nat.lt_mul_div_succ (a + m - 1) h
  have hb := Nat.lt_mul_div_succ (b + m - 1) h
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h).2 ?_)
  unfold upto
  rw [Nat.mul_succ] at ha hb
  rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_add]
  omega
theorem wordCount_sum {m : ℕ} (h : 0 < m) {ring : Ring} (hr : ring ∈ laneRings) (l : List ℕ) {x : ℕ} (hx : x ≤ l.sum) :
    wordCount m ring x ≤ (l.map (wordCount m ring)).sum := by
  have up : upto x m ≤ (l.map (upto · m)).sum := by
    refine (Nat.div_le_div_right (show x + m - 1 ≤ l.sum + m - 1 by omega)).trans (?_ : upto l.sum m ≤ _)
    clear hx
    induction l with
    | nil => exact upto_le h
    | cons a l ih => exact (upto_add h ..).trans (Nat.add_le_add_left ih _)
  simp only [laneRings, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hr
  rcases hr with (rfl | rfl | rfl) | ⟨n, -, rfl⟩ <;> first | exact up | exact hx.trans_eq (congrArg _ (List.map_id l).symm)
theorem laneRings_nodup : laneRings.Nodup := by
  refine List.nodup_append.2 ⟨by simp, List.nodup_range.map_on fun a ha b hb e => ?_, by simp [zRing]⟩
  have := List.mem_range.1 ha; have := List.mem_range.1 hb
  rw [← word_val (n := a) (by omega)]
  exact (zRing_val (by omega)).1 e
theorem sum_one {α : Type} {l : List α} (h : l.Nodup) (Q : α → Prop) (a : ℕ) (u : ∀ x y, Q x → Q y → x = y) :
    (l.map fun x => if Q x then a else 0).sum ≤ a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons]
    split
    · rw [List.sum_eq_zero fun y hy => ?_]; · rfl
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact if_neg fun c => (List.nodup_cons.1 h).1 (u x z ‹_› c ▸ hz)
    · simpa using ih (List.nodup_cons.1 h).2
theorem packed_once (w : ℕ → ℕ) {span : ℕ} (N : ℕ) (len : ℕ → ℕ) (hl : ∀ k, len k ≤ span) (L : List ℕ) :
    ((List.range N).map fun k => (laneRings.map fun ring => ((packedOn P ring (span * k) (len k) L).map (w ·.1)).sum).sum).sum ≤
      ((L.filter fun p => ¬ (step P p).packed = none).map w).sum := by
  induction L with
  | nil => simp [packedOn]
  | cons p L ih =>
    have e : ∀ ring a b, packedOn P ring a b (p :: L) = packedOn P ring a b [p] ++ packedOn P ring a b L := fun _ _ _ => List.filterMap_append (l := [p])
    simp only [e, List.map_append, List.sum_append, List.sum_map_add]
    cases c : (step P p).packed with
    | none => simpa [packedOn, c] using ih
    | some s =>
      rw [List.filter_cons_of_pos (by simp [c]), List.map_cons, List.sum_cons]
      refine Nat.add_le_add (le_trans (List.sum_le_sum fun k _ => ?_) (sum_one List.nodup_range
        (fun k => span * k ≤ s.val ∧ s.val < span * k + len k) (w p) fun x y hx hy => ?_)) ih
      · refine le_trans (List.sum_le_sum fun ring _ => ?_) (sum_one laneRings_nodup ((step P p).ring = ·) _ fun x y hx hy => hx.symm.trans hy)
        by_cases a : (step P p).ring = ring <;> by_cases b : span * k ≤ s.val ∧ s.val < span * k + len k <;> simp [packedOn, c, a, b, Option.filter]
      · have := hl x; have := hl y
        rw [← Nat.div_eq_of_lt_le (k := x) (n := span) (m := s.val) (by rw [Nat.mul_comm]; omega) (by rw [Nat.mul_comm, Nat.mul_succ]; omega)]
        exact Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.mul_comm, Nat.mul_succ]; omega)
/-- The words of a place, with room for its row. -/
def weight (P : Plan) (p : ℕ) : ℕ := wordCount (deg P) (step P p).ring (step P p).count.val + 8
theorem bundle_weight (h : Valid P.terms) {ring : Ring} (hr : ring ∈ laneRings) (a b : ℕ) :
    (bundleOn P r ring a b).elim 0 (·.count + 8) ≤ ((packedOn P ring a b (places P r)).map (weight P ·.1)).sum := by
  have d := deg_bounds h
  have same : ∀ x ∈ packedOn P ring a b (places P r), (step P x.1).ring = ring := fun x hx => by
    obtain ⟨p, -, c⟩ := List.mem_filterMap.1 hx
    obtain ⟨k, c', rfl⟩ := Option.map_eq_some_iff.1 c
    exact (of_decide_eq_true (Option.filter_eq_some_iff.1 c').2).1
  rw [bundleOn_eq]
  generalize packedOn P ring a b (places P r) = A at *
  dsimp only
  split
  · simp
  rename_i z
  have top : fullest P A (a + b) ≤ _ := Finset.sup_le fun s _ => lanesAt_le A s
  have := wordCount_sum (m := deg P) (by unfold deg; omega) hr _ top
  have ne : 0 < A.length := List.length_pos_of_ne_nil fun c => z (by simpa [c] using top)
  rw [List.map_congr_left (g := fun x => wordCount (deg P) ring (step P x.1).count.val + 8) fun x hx => by rw [weight, same x hx], List.sum_map_add]
  simp only [List.map_map, Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul, Option.elim_some, bundleOf] at this ⊢
  omega
theorem sum_filterMap {α β : Type} (L : List α) (f : α → Option β) (g : β → ℕ) :
    ((L.filterMap f).map g).sum = (L.map fun a => (f a).elim 0 g).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => cases e : f a <;> simp [e, ih]
theorem words_le (h : Spaced P) (run : P.run = true) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) : ((loads P r).map (·.count + 8)).sum ≤
    (P.steps.val.map fun s => wordCount (deg P) s.ring s.count.val + 8).sum := by
  have a := singles_le (P := P) (g := (·.count + 8)) (f := weight P) ((places P r).filter fun p => (step P p).packed = none)
    (fun p _ w => by unfold single weight; dsimp only; split_ifs <;> rfl) (bundles P r)
  have b : ((bundles P r).map (·.count + 8)).sum ≤ (((places P r).filter fun p => ¬ (step P p).packed = none).map (weight P)).sum := by
    refine le_trans ?_ (packed_once (weight P) (upto P.terms.slots.val (span P)) (fun k => min (span P) (P.terms.slots.val - span P * k))
      (fun _ => min_le_left ..) _)
    rw [bundles, show ∀ (L : List Load) (w : ℕ → Option ℕ), (L.mapIdx fun i l => { l with word := w i }).map (fun l : Load => l.count + 8) = L.map (·.count + 8)
      from fun L w => List.ext_getElem (by simp) fun i _ _ => by simp only [List.getElem_map, List.getElem_mapIdx],
      List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    refine List.sum_le_sum fun k _ => ?_
    rw [Function.comp, sum_filterMap]
    exact List.sum_le_sum fun ring hr => bundle_weight h.terms.1 hr ..
  have c := List.sum_map_filter_add_sum_map_filter_not (fun p => (step P p).packed = none) (weight P) (places P r)
  have d := Proof.Vectors.sum_nodup (weight P) (h.rounds r h1 h2).1 (h.rounds r h1 h2).2
  have e : (List.range P.steps.val.length).map (weight P) = P.steps.val.map fun s => wordCount (deg P) s.ring s.count.val + 8 :=
    List.ext_getElem (by simp) fun i a b => by simp only [List.getElem_map, List.getElem_range]; rw [step_eq, weight]
  rw [← loads_eq] at a
  rw [e] at d
  omega
theorem word_le (n : ℕ) : (word n).val ≤ n := Nat.mod_le ..
theorem load_slots (h : FirmOk P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {l : Load} (hl : l ∈ loads P r) :
    classOf l.ring < 4 ∧ 1 ≤ l.slots.2 ∧ l.slots.1 + l.slots.2 ≤ P.terms.slots.val ∧ l.slots.2 ≤ span P := by
  have pos := h.laid.span.1
  rcases Proof.Vectors.mem_fold _ _ hl with c | ⟨p, hp, w, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 c
    obtain ⟨k, hk, c⟩ := List.mem_flatMap.1 (List.getElem_mem hi)
    obtain ⟨ring, hr, c⟩ := List.mem_filterMap.1 c
    have := sets_lt pos (List.mem_range.1 hk)
    rw [bundleOn_eq] at c
    dsimp only at c
    split at c
    · cases c
    rw [← Option.some.inj c]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hr
    refine ⟨?_, by dsimp only [bundleOf]; omega⟩
    rcases hr with (rfl | rfl | rfl) | ⟨n, -, rfl⟩ <;> simp [bundleOf, classOf, zRing]
  · have lt := ((h.toFramed.mem_places h1 h2).1 (List.mem_filter.1 hp).1).1
    have q := Proof.Vectors.single_is (w := w) lt (of_decide_eq_true (List.mem_filter.1 hp).2)
    have := h.toFramed.slots_bounds
    rw [q.ring, q.slots]
    refine ⟨?_, le_rfl, this.1, pos⟩
    rcases (h.places _ (step_eq lt ▸ List.getElem_mem lt)).1 with (e | e | e | e) | (e | e) | ⟨n, -, ⟨e, -⟩ | ⟨e, -⟩⟩ <;> simp [e, classOf]
theorem asks_ok (h : FirmOk P) (h2 : r ≤ rounds P) : AsksOk P.terms (preparers P) (asks P r) := by
  have d := deg_bounds h.terms
  have sl := h.toFramed.slots_bounds
  have pos := h.laid.span.1
  have cd : span P + 2 * P.terms.f.val = (members (preparers P)).card := h.senders.2.2.2.2.1
  have one (ring c s) (a : classOf ring < 4 ∧ 1 ≤ s.2 ∧ s.1 + s.2 ≤ P.terms.slots.val ∧ s.2 ≤ span P) : let x := askFor ring c s
      x.«class» ≠ .Large ∧ 1 ≤ askSpan x ∧ x.slots.1.val + askSpan x ≤ P.terms.slots.val ∧ 2 * P.terms.f.val + askSpan x ≤ (members (preparers P)).card := by
    have := classNo_ask ring c s
    refine ⟨fun e => by rw [e, classNo] at this; omega, ?_⟩
    simp only [askSpan, askFor, word_val (show s.1 < 2 ^ 32 by omega), word_val (show s.2 < 2 ^ 32 by omega)]
    omega
  refine ⟨h.toFramed.preparers_lt, ?_, fun a ha => ?_⟩
  · have a : ((worded P r).map fun a => a.count.val + 8).sum < 2 ^ 31 := by
      cases run : P.run
      · simp [worded_batch run]
      have m := h.mode
      rw [if_pos run] at m
      unfold worded
      split
      · simp
      rw [List.map_map]
      refine lt_of_le_of_lt (le_trans ?_ (words_le (spaced h.laid) run (by omega) h2)) m.sizes.1
      exact (List.sum_le_sum fun l _ => Nat.add_le_add_right (word_le _) 8).trans
        ((List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _)
    have b : (((committed P r).map fun ring => askFor ring (wordCount (deg P) ring 1) (0, 1)).map fun a => a.count.val + 8).sum ≤ _ :=
      List.sum_le_card_nsmul _ 136 fun x hx => by
        obtain ⟨_, hy, rfl⟩ := List.mem_map.1 hx
        obtain ⟨ring, -, rfl⟩ := List.mem_map.1 hy
        exact Nat.add_le_add_right ((word_le _).trans (wordCount_le d.1 ring 1)) 8
    have := (committed_ok (r := r) h.laid).1
    simp only [List.length_map, smul_eq_mul] at b
    rw [asks, List.map_append, List.sum_append, cap_eq]
    omega
  rcases List.mem_append.1 ha with c | c
  · unfold worded at c
    split at c
    · cases c
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 c
    exact one _ _ _ (load_slots h (by omega) h2 (List.mem_filter.1 hl).1)
  · obtain ⟨ring, hr, rfl⟩ := List.mem_map.1 c
    refine one _ _ _ ⟨?_, le_rfl, sl.1, pos⟩
    unfold committed at hr
    cases e : commitIn P r with
    | none => rw [e, Option.elim_none] at hr; split at hr <;> simp_all [classOf]
    | some k =>
      have lt := (commitIn_lt P e).1
      rw [e, Option.elim_some, ringsOf, getElem!_pos (tallies P) k lt] at hr
      have := (h.tallies.2 _ (List.getElem_mem lt)).rings.2.subset hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl <;> simp [classOf]
theorem appended_lt (h : FirmOk P) (r : ℕ) : appended P r < cap := by
  have m := h.mode
  split at m
  · exact m.sizes.2 r
  · rw [m.alone.2.2.1, cap_eq]; decide
include W in
theorem replied_firm (h : FirmOk P) (r v : Usize) (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) (hv : v.val < 32) :
    Plan.replied P r v ⦃ x => x.val = repliedFirm P r.val v.val ⦄ := by
  have := umax W
  have F := h.toFramed
  have tl := (tails_le h.laid r.val).2
  have ap := appended_lt h r.val
  have seen : ∀ p < P.steps.val.length, (step P p).unseen.val = 0 := fun p hp => (h.places _ (step_eq hp ▸ List.getElem_mem hp)).2.1
  have none : ringsIn P r.val = [] := by simp [ringsIn, verdictIn, h.kind.2.2.2.2.1]
  rw [cap_eq] at ap
  unfold Plan.replied
  refine spec_bind (tail_of P W r (by simp [none]) (by simp [none, cap_eq])) fun z _ => ?_
  refine spec_bind (parts_in_spec W P r F (fun _ hp d => absurd (seen _ hp) d) h1 h2) fun u hu => ?_
  have hu : u.val = [] := by
    have : unseenSets P r.val = [] := List.foldlRecOn (motive := (· = [])) _ enterPart rfl fun l e s hs => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
      rw [enterPart, if_pos (seen _ ((F.mem_places h1 h2).1 hp).1), e]
    simpa [nats, this] using hu.1
  refine spec_bind (Pₘ := fun x : Usize => x.val = (tails P r.val).2 + appended P r.val) ?_ fun a ha => ?_
  · rw [if_pos (by exact h.kind.1)]
    refine spec_bind (tails_spec W h.laid r) ?_
    rintro ⟨b, c⟩ hb
    have hb : c.val = (tails P r.val).2 := congrArg (·.2) hb
    refine spec_bind (appended_spec P r) fun d hd => ?_
    step as ⟨y, hy⟩
    omega
  refine spec_bind (Pₘ := fun x => x = a) ?_ ?_
  · unfold Plan.replied_loop0
    refine index_loop _ (fun _ x => x = a) _ _ _ _ (by simp) rfl (fun i _ _ _ hi => by simp [hu] at hi) fun it it' s e hs => ?_
    simp only [Plan.replied_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
  intro a' ha'
  rw [ha']
  unfold Plan.replied_loop1
  step as ⟨i, hi⟩
  refine spec_bind (places_at i hi h1 h2) fun l hl => ?_
  refine spec_bind (list_loop (places P r.val) _ (fun l (x : Usize) => x.val = (l.map fun p => replied (step P p) v.val).sum + a.val)
    (fun x : Usize => x.val = repliedTo P r.val v.val + a.val) _ _ (len_nats hl) (by simp)
    (fun i it it' s hi e hs sub => ?_) fun it it' s e hs => ?_) fun s hs => spec_bind (sum_replied_spec r v F h1 h2 hv) fun t ht => ?_
  · simp only [Plan.replied_loop1.body, e, bind_tc_ok]
    refine place_at F r i h1 h2 hi fun p e1 hp _ => spec_bind (step_at p hp) ?_
    rintro _ rfl
    refine spec_bind (stepReplied_spec W _ v (F.sized hp) hv (seen _ hp)) fun b hb => ?_
    have a := F.replies_lt h1 h2 v.val sub
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← e1, ← hb] at a ⊢
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by omega⟩
  · simp only [Plan.replied_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
  · have := F.repliedTo_lt h1 h2 v.val
    rw [sumBytes_none h.kind.2.1] at ht
    step as ⟨y, hy⟩
    rw [repliedFirm]; omega

theorem _root_.Refine.SeedEngineFirm.onFirm_holds : OnFirm := fun W P h =>
  ⟨fun r j h1 h2 hj => ⟨by unfold Plan.sent; rw [if_pos (by exact h.kind.1)]; exact sent_firm_spec W h.laid r j h1 h2 hj, replied_firm W h r j h1 h2 hj⟩,
    fun n => held_of P n (by simp [checkRings, h.kind.2.2.2.1]), fun _ => asks_ok h⟩

end Refine.SeedEngineFirm.Plans
