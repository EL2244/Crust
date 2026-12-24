import Refine.SeedEngineFirm.Proof.Plans.Bundles
/-! # The vectors of a round -/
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

theorem size_eq {s : Step} (h : ∀ k, s.kind ≠ .Cut k) : size s = ringBytes s.ring s.count.val := by
  unfold size; split
  · exact (h _ ‹_›).elim
  · rfl
theorem units_le {n : Usize} (h : RingOk (.Z n) ∨ RingOk (.L n)) : units n.val ≤ 3 := by
  have := RingOk.bits h
  unfold units upto; omega
theorem count_lt (h : Spaced P) {p : ℕ} (hp : p < P.steps.val.length) : (step P p).count.val < cap :=
  (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := fun s : Step => s.count.val)
    (step_eq hp ▸ List.getElem_mem hp))).trans_lt h.sizes.2
/-- The vectors of the places L after those of init. -/
def withSingles (P : Plan) (L : List ℕ) (init : List Load) : List Load :=
  L.foldl (init := init) fun out p => out ++ [single P p (out.filter (·.word.isSome)).length]
theorem loads_eq : loads P r = withSingles P ((places P r).filter fun p => (step P p).packed = none) (bundles P r) := rfl
theorem single_le (h : Spaced P) {p : ℕ} (hp : p < P.steps.val.length) (w : ℕ) :
    (single P p w).bytes + (single P p w).count ≤ 2624 * (step P p).count.val := by
  obtain ⟨ok, -, cut⟩ := h.steps _ (step_eq hp ▸ List.getElem_mem hp)
  have d := deg_bounds h.terms.1
  have a := wordCount_le d.1 (step P p).ring (step P p).count.val
  have b := size_eq cut ▸ ringBytes_le ok (step P p).count.val
  unfold single
  dsimp only [deg]
  split_ifs with _ _ _ c <;> dsimp only <;> try omega
  · have u := upto_le (c := (step P p).count.val) (show 1 ≤ degreeOf P.terms by omega)
    have := Nat.mul_le_mul u d.2
    rw [c, wordCount]
    omega
  · split
    · have := Nat.mul_le_mul_right (step P p).count.val (units_le (.inl (‹_ = _› ▸ ok))); omega
    · have := Nat.mul_le_mul_right (step P p).count.val (Nat.mul_le_mul_right 256 (units_le (.inr (‹_ = _› ▸ ok)))); omega
    · split <;> omega
theorem singles_le {g : Load → ℕ} {f : ℕ → ℕ} (L : List ℕ) (h : ∀ p ∈ L, ∀ w, g (single P p w) ≤ f p) (init : List Load) :
    ((withSingles P L init).map g).sum ≤ (init.map g).sum + (L.map f).sum := by
  induction L generalizing init with
  | nil => simp [withSingles]
  | cons a L ih =>
    have := h a (by simp) (init.filter (·.word.isSome)).length
    refine (ih (fun p hp => h p (by simp [hp])) _).trans ?_
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
    omega
theorem bundles_le (h : Spaced P) : (bundles P r).length ≤ 1072 := by
  have up : upto P.terms.slots.val (span P) ≤ 16 := (upto_le h.terms.2).trans (slots_le h.terms.1).2
  rw [bundles, List.length_mapIdx, List.length_flatMap]
  refine (List.sum_le_card_nsmul _ 67 fun x hx => ?_).trans (by simp; omega)
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
  exact (List.length_filterMap_le ..).trans (by simp)
theorem bundles_sub : ∀ L init, init <+: withSingles P L init
  | [], _ => List.prefix_rfl
  | _ :: L, _ => (List.prefix_append ..).trans (bundles_sub L _)
theorem bundle_packed {l : Load} (h : l ∈ bundles P r) : l.Packed ∧ l.word.isSome = P.run := by
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 h
  obtain ⟨k, -, c⟩ := List.mem_flatMap.1 (List.getElem_mem hi)
  obtain ⟨ring, -, c⟩ := List.mem_filterMap.1 c
  rw [bundleOn_eq] at c
  dsimp only at c
  split at c
  · cases c
  · exact ⟨⟨_, by rw [← Option.some.inj c]; rfl⟩, by cases P.run <;> rfl⟩
theorem loads_lt (h : Spaced P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) :
    ((loads P r).map fun l => l.bytes + l.count).sum < 2 ^ 58 ∧ (loads P r).length < 2 ^ 33 := by
  have d := deg_bounds h.terms.1
  have c := counts_lt h h1 h2 (List.filter_sublist (p := fun p => (step P p).packed = none))
  have b := bundles_le (r := r) h
  rw [cap_eq] at c
  constructor
  · refine (singles_le (f := fun p => 2624 * (step P p).count.val) _ (fun p hp => single_le h ((h.rounds r h1 h2).2 p (List.mem_filter.1 hp).1)) _).trans_lt ?_
    rw [List.sum_map_mul_left]
    have : ((bundles P r).map fun l => l.bytes + l.count).sum ≤ _ := List.sum_le_card_nsmul _ (2 ^ 47) fun x hx => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
      obtain ⟨s, m, q⟩ := Proof.Vectors.packed_is h h1 h2 ((bundles_sub ..).subset hl) (bundle_packed hl).1
      have := q.full.2
      have u := upto_le (c := m) (show 1 ≤ deg P by unfold deg; omega)
      have e : l.count ≤ m := by
        rw [q.count]; rcases q.ring with (e | e | e) | ⟨n, e, -⟩ <;> rw [e] <;> first | exact u | exact le_rfl
      have ok : RingOk l.ring := q.ring.elim (·.ok) fun ⟨n, e, a, b⟩ => e ▸ okZ a b
      have := Nat.mul_le_mul d.2 e
      have := q.bytes ▸ ringBytes_le ok _
      rw [cap_eq] at *
      unfold deg at *
      split at this <;> omega
    rw [List.length_map, smul_eq_mul] at this
    omega
  · have := singles_le (P := P) (g := fun _ => 1) (f := fun _ => 1) ((places P r).filter fun p => (step P p).packed = none) (fun _ _ _ => le_rfl) (bundles P r)
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one, ← loads_eq] at this
    omega

include W
theorem single_spec (h : Spaced P) (p n : Usize) (hp : p.val < P.steps.val.length) (w : ℕ) (hw : P.run → n.val = w) :
    firm.Plan.single P p n ⦃ x => IsLoad x (single P p.val w) ⦄ := by
  have := umax W
  obtain ⟨ok, -, cut⟩ := h.steps _ (step_eq hp ▸ List.getElem_mem hp)
  have lt := count_lt h hp
  have d := deg_bounds h.terms.1
  have c := wordCount_le d.1 (step P p.val).ring (step P p.val).count.val
  rw [cap_eq] at lt
  have cv : (askFor (step P p.val).ring (wordCount (degreeOf P.terms) (step P p.val).ring (step P p.val).count.val) (0, 1)).count.val =
    wordCount (deg P) (step P p.val).ring (step P p.val).count.val := word_max (by omega)
  have sv : ∀ ring c, (((askFor ring c (0, 1)).slots.1.val, (askFor ring c (0, 1)).slots.2.val) : ℕ × ℕ) = (0, 1) := fun _ _ => by
    simp [askFor, word_zero, word_one]
  unfold firm.Plan.single single
  rw [idx _ _ hp, bind_tc_ok, ← step]
  generalize step P p.val = s at *
  refine spec_bind (Pₘ := fun x : Usize => x.val = size s) ?_ fun b hb => ?_
  · rw [size_eq cut]
    unfold Step.size
    split <;> first | exact ringBytes_spec W _ _ ok (by omega) | exact (cut _ ‹_›).elim
  rw [ask_eq W h.terms.1 _ _ (by omega), bind_tc_ok]
  refine spec_bind (Pₘ := fun x : Bool => x = true ↔ ∃ j, s.kind = .Input j ∨ s.kind = .Note j) (by cases s.kind <;> simp) fun q hq => ?_
  dsimp only
  refine ite_spec (fun c => ?_) fun c => ?_
  · rw [if_pos (hq.1 c)]
    exact (spec_ok _).2 ⟨classNo_ask .., by simp only [cv, sv, hb]; rfl⟩
  rw [if_neg (mt hq.2 c), is_bare_eq, bind_tc_ok]
  refine ite_spec (fun c => ?_) fun c => ?_
  · rw [if_pos (of_decide_eq_true c)]
    exact (spec_ok _).2 ⟨classNo_ask .., by simp only [cv, sv, hb]; rfl⟩
  rw [if_neg (mt decide_eq_true c)]
  refine ite_spec (fun c => ?_) fun c => ?_
  · rw [if_pos c, ringEq_eq, bind_tc_ok]
    refine ite_spec (fun e => spec_bind (small_spec _ h.terms.1) fun u hu => ?_) fun e => ?_
    · have hu : u.m.val = deg P := hu.2.1
      refine spec_bind (bytes_spec W _ _ (by rw [cv]; unfold deg; omega) (by rw [hu]; unfold deg; omega)) fun y hy => ?_
      rw [if_pos (of_decide_eq_true e)]
      exact (spec_ok _).2 ⟨classNo_ask .., by simp only [cv, sv, hy, hu, ← hw c]; rfl⟩
    · rw [if_neg (mt decide_eq_true e)]
      exact (spec_ok _).2 ⟨classNo_ask .., by simp only [cv, sv, hb, ← hw c]; rfl⟩
  rw [if_neg c]
  refine spec_bind (Pₘ := fun x : Usize => x.val = match s.ring with
    | .Z n => units n.val * s.count.val
    | .L n => units n.val * 256 * s.count.val
    | ring => if classOf ring = 0 then size s else wordCount (deg P) s.ring s.count.val) ?_
    fun y hy => (spec_ok _).2 ⟨classNo_ask _ 0 (0, 1), by simp only [sv, hb, hy]; rfl⟩
  unfold firm.padded
  rw [← hb, ← cv]
  cases e : s.ring <;> rw [e] at ok <;> simp only [classEq_eq, bind_tc_ok, classNo_ask] <;> try (simp [classOf, classNo])
  · refine spec_bind (units_spec _) fun u hu => ?_
    have := Nat.mul_le_mul_right s.count.val (hu ▸ units_le (.inl ok))
    step as ⟨y, hy⟩
    rw [hy, hu]
  · refine spec_bind (units_spec _) fun u hu => ?_
    have := hu ▸ units_le (.inr ok)
    step as ⟨v, hv⟩
    have := Nat.mul_le_mul_right s.count.val (show v.val ≤ 768 by omega)
    step as ⟨y, hy⟩
    rw [hy, hv, hu]
theorem loads_spec (h : Spaced P) (r : Usize) (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) :
    firm.Plan.loads P r ⦃ x => List.Forall₂ IsLoad x.val (loads P r.val) ⦄ := by
  have := umax W
  have lt := (h.rounds _ h1 h2).2
  have len := (counts_lt h h1 h2 (.refl _)).2
  have b := bundles_le (r := r.val) h
  rw [cap_eq] at len
  unfold firm.Plan.loads
  refine spec_bind (Pₘ := fun x : Usize => x.val = span P) (by unfold span; cases P.firm <;> simp) fun n hn => ?_
  step as ⟨i, hi⟩
  refine spec_bind (places_at i hi h1 h2) fun v hv => spec_bind (bundles_spec W h h1 h2 _ (by rwa [deref_val]) n hn) fun o ho => ?_
  step as ⟨i', hi'⟩
  refine spec_bind (places_at i' hi' h1 h2) fun v hv => ?_
  unfold firm.Plan.singles firm.Plan.singles_loop
  rw [loads_eq, ← hv]
  rw [← hv] at lt len
  refine each_loop v.val _ (fun k (x : alloc.vec.Vec firm.Load × Usize) => let L := withSingles P ((nats k).filter fun p => (step P p).packed = none) (bundles P r.val)
    List.Forall₂ IsLoad x.1.val L ∧ (P.run → x.2.val = (L.filter (·.word.isSome)).length) ∧ x.2.val ≤ x.1.val.length ∧
      x.1.val.length ≤ 1072 + k.length) _ _ _ (by simp) ⟨ho, fun c => ?_, by simp, by simpa [ho.length_eq] using b⟩ ?_ ?_
  · show _ = ((bundles P r.val).filter _).length
    rw [List.filter_eq_self.2 fun l hl => (bundle_packed hl).2.trans c, ← ho.length_eq]; simp
  · rintro j it it' ⟨s, w⟩ k p hj hp hk sub e ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4
    have lp := lt _ (List.mem_map_of_mem (last_mem sub))
    rw [nats_length] at len
    simp only [firm.Plan.singles_loop.body, e, bind_tc_ok, unc, sidx v.deref j (by simpa using hj), deref_val, hp, idx _ _ lp, ← step.eq_1,
      nats_append, List.filter_append, List.length_append]
    refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · have c : (step P p.val).packed = none := by simpa using c
      refine spec_bind (single_spec W h p w lp _ a2) fun x hx => ?_
      step as ⟨q, hq⟩
      have hq : q.val = x.word.isSome.toNat := by rw [hq]
      have := Bool.toNat_le x.word.isSome
      step as ⟨w', hw⟩
      step as ⟨s', hs⟩
      rw [show (nats [p]).filter (fun p => (step P p).packed = none) = [p.val] by simp [nats, c], withSingles, List.foldl_concat, ← withSingles]
      refine ⟨_, rfl, hs ▸ List.rel_append a1 (.cons hx .nil), fun run => ?_, by simp [hs]; omega, by simp [hs]; omega⟩
      rw [List.filter_append, List.length_append, hw, a2 run, hq, hx.2]
      cases x.word <;> rfl
    · rw [show (nats [p]).filter (fun p => (step P p).packed = none) = [] by simpa [nats] using c, List.append_nil]
      exact ⟨a1, a2, a3, by dsimp only; omega⟩
  · rintro it it' ⟨s, w⟩ e ⟨a1, -⟩
    simp only [firm.Plan.singles_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a1⟩

end Refine.SeedEngineFirm.Plans
