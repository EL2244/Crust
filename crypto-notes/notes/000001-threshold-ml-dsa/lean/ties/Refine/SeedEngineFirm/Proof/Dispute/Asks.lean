import Refine.SeedEngineFirm.Proof.Dispute.Expand
import Refine.SeedEngineFirm.Proof.Dispute.Folds
import Refine.SeedEngineFirm.Proof.Dispute.Rows
import Refine.SeedEngineFirm.Proof.Dispute.Gaps
import Refine.SeedEngineFirm.Proof.Dispute.Taken
import Refine.SeedEngineFirm.Proof.Replay
/-! # What both sides derive from a question -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

theorem OnTest.at (h : OnTest C I u v) (k : Usize) (hk : k.val = v.test) {β : Type} {f : Test → Result β} {post} (hf : f v.t ⦃ post ⦄) :
    (do let s ← asks.tests v.P; let t ← Slice.index_usize s k; f t) ⦃ post ⦄ :=
  spec_bind (tests_spec h.facts) fun _ e => spec_bind (slice_at e k (hk ▸ h.test.test.1)) fun t e => by rw [e, hk]; exact hf
theorem OnTest.coins (h : OnTest C I u v) {l : ℕ} (hl : l ≤ v.t.levels.val.length) :
    Slots.coins v.t u.views 0 l = coinsOf (v.views (v.t.weighed.val + l)) 0 C.whole := by
  rw [Slots.coins, h.sees.2.2.1 _ (by have := h.test.test.2.2; omega), h.test.test.2.1.ring]
theorem at_coins_spec (h : OnTest C I u v) (n : Usize) (hn : n.val = v.t.levels.val.length) : asks.at_coins I v.t n u.views u.without ⦃ x y =>
    let basis (k : ℕ → ℕ) := (List.range v.t.levels.val.length).map fun l =>
      (List.range (k (Slots.blocks v.t l))).map fun m => lag C.nodes (k (Slots.blocks v.t l)) m (v.z l)
    AllAre C x (basis id) ∧ AllAre C y (basis (2 * · - 1)) ⦄ := by
  have M := umax h.words
  have ok := h.test.test.2.1
  have top := ok.counts.1
  have ll := ok.levels.1
  have := h.test.test.2.2
  unfold asks.at_coins asks.at_coins_loop
  let basis (n : ℕ) (k : ℕ → ℕ) := (List.range n).map fun l =>
      (List.range (k (Slots.blocks v.t l))).map fun m => lag C.nodes (k (Slots.blocks v.t l)) m (v.z l)
  refine index_loop _ (fun k (s : alloc.vec.Vec (alloc.vec.Vec T) × alloc.vec.Vec (alloc.vec.Vec T)) =>
    AllAre C s.1 (basis k id) ∧ AllAre C s.2 (basis k (2 * · - 1))) _ _ _ _ (by simp) ⟨.nil, .nil⟩ ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨g1, g2⟩
    have lx : x.val.length = i.val := by simpa [basis] using g1.length_eq
    have ly : y.val.length = i.val := by simpa [basis] using g2.length_eq
    obtain ⟨b2, b8⟩ := ok.at (l := i.val) (by omega)
    obtain ⟨j, hj⟩ := h.test.drawn.2 i.val (by omega)
    simp only [asks.at_coins_loop.body, e, bind_tc_ok]
    step as ⟨k, ek⟩
    refine spec_bind (Slots.stream_spec _ _ _ _ (by omega)) fun st es => ?_
    rw [h.coins (by omega), ek] at es
    refine spec_bind (h.laws.coin st _ _ _ _ es hj) ?_
    rintro ⟨z, _⟩ ⟨ez, -⟩
    have blk : Batch.Proof.cell v.t.blocks i ⦃ r => r.val = Slots.blocks v.t i.val ⦄ :=
      spec_mono (vec_get _ i (by omega)) fun r e => by rw [e, Slots.blocks, nats_get]
    refine spec_bind blk fun m em => spec_bind (h.laws.whole.basis m z (by omega) ez.1) fun p ep => ?_
    step as ⟨x', ex⟩
    refine spec_bind blk fun m' em' => ?_
    step as ⟨d, ed⟩
    step as ⟨d', ed'⟩
    refine spec_bind (h.laws.whole.basis d' z (by omega) ez.1) fun p' ep' => ?_
    step as ⟨y', ey⟩
    refine ⟨_, rfl, ?_, ?_⟩ <;> simp only [AllAre, basis, ex, ey, List.range_succ, List.map_append]
    · exact List.rel_append g1 (.cons (by rw [em, ez.2] at ep; exact ep) .nil)
    · exact List.rel_append g2 (.cons (by rw [ed', ed, em', ez.2] at ep'; exact ep') .nil)
  · rintro it it' ⟨x, y⟩ e g
    simp only [asks.at_coins_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ g⟩
theorem OnTest.order_lt (h : OnTest C I u v) {i} (hi : i ∈ Slots.order v.t) : i < v.P.lines.val.length :=
  (List.mem_append.1 hi).elim (fun m => (h.test.test.2.1.small i m).1) fun m => (h.test.test.2.1.whole i m).1
theorem OnTest.counts (h : OnTest C I u v) : ((Slots.order v.t).map fun i => (line v.P i).count.val).sum < cap ∧ (Slots.order v.t).length < cap := by
  have a : ((Slots.order v.t).map fun i => (line v.P i).count.val).sum < cap :=
    (List.sum_le_sum fun i _ => by rw [Nat.mul_succ]; omega).trans_lt h.test.test.2.1.size
  refine ⟨a, lt_of_le_of_lt ?_ a⟩
  refine Eq.trans_le ?_ (List.sum_le_sum (l := Slots.order v.t) (f := fun _ => 1) fun i m => (h.test.test.2.1.lines i m).1)
  simp
theorem rows_new (h : OnTest C I u v) (l s : alloc.vec.Vec Usize) (w) (hl : nats l.val = Slots.order v.t) : rows.Rows.new I v.P l s w ⦃ r =>
    r.lines = l ∧ r.starts = s ∧ r.weights = w ∧ nats r.before.val = (List.range ((Slots.order v.t).length + 1)).map
      fun k => (((Slots.order v.t).take k).map fun i => (line v.P i).count.val).sum ⦄ := by
  have M := umax h.words
  have cap := cap_eq
  obtain ⟨c1, c2⟩ := h.counts
  unfold rows.Rows.new rows.Rows.new_loop
  simp only [lift, bind_tc_ok]
  refine spec_bind (index_loop _ (fun n (x : alloc.vec.Vec Usize) => nats x.val = (List.range (n + 1)).map
    (before (Slots.order v.t) fun i => (line v.P i).count.val)) (fun x => nats x.val = (List.range ((Slots.order v.t).length + 1)).map
    (before (Slots.order v.t) fun i => (line v.P i).count.val)) _ _ _ (by simp) (by simp [alloc.slice.Slice.into_vec, nats, before]) ?_ ?_)
    fun x e => (spec_ok _).2 ⟨rfl, rfl, rfl, e⟩
  · intro i it it' x hi e g
    rw [len_nats hl] at hi
    have lx : x.val.length = i.val + 1 := by simpa using congrArg List.length g
    simp only [rows.Rows.new_loop.body, e, bind_tc_ok]
    refine spec_bind (nats_at g i (by simp)) fun a ea => spec_bind (nats_at hl i hi) fun k ek => ?_
    refine spec_bind (line_at k (ek ▸ h.order_lt (List.getElem_mem hi))) fun L eL => ?_
    have nx := before_succ (Slots.order v.t) (fun i => (line v.P i).count.val) hi
    have := before_mono (Slots.order v.t) (fun i => (line v.P i).count.val) (show i.val + 1 ≤ _ from hi)
    rw [before_all _ _ le_rfl] at this
    simp only [List.getElem_map, List.getElem_range] at ea
    rw [← ea, ← ek, ← eL] at nx
    step as ⟨y, ey⟩
    step as ⟨x', ex⟩
    exact ⟨_, rfl, by rw [ex, nats_append, g, List.range_succ (n := _ + 1), List.map_append, List.map_singleton, nx, ← ey]; rfl⟩
  · intro it it' x e g
    simp only [rows.Rows.new_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, len_nats hl ▸ g⟩
theorem public_new (h : OnTest C I u v) (k : Usize) (hk : k.val = v.test) : asks.Public.new I u k ⦃ a => IsPublic C a v ⦄ := by
  have M := umax h.words
  have cap := cap_eq
  obtain ⟨j, hj⟩ := h.test.drawn.1
  have := h.test.test.2.2
  have c2 := h.counts.2
  rw [Slots.order, List.length_append, nats_length, nats_length] at c2
  unfold asks.Public.new
  rw [h.sees.1]
  refine h.at k hk ?_
  refine spec_bind (Slots.public_spec h.words h.laws.toLaws h.test.test.2.1 _ _ (by omega) (by rw [h.coins (by omega)]; exact hj)) ?_
  rintro ⟨w, s⟩ ⟨hw, hs⟩
  simp only [vecClone_eq core.clone.CloneUsize fun _ => rfl, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp; omega)) fun l el => ?_
  refine spec_bind (at_coins_spec h _ (by simp)) ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have el : nats l.val = Slots.order v.t := by rw [el, nats_append, deref_val]; rfl
  refine spec_bind (rows_new h l s w el) fun r ⟨e1, e2, e3, e4⟩ => (spec_ok _).2 ?_
  exact ⟨hk, e1 ▸ el, e2 ▸ hs, e3 ▸ hw, e4, hx, hy, by simp⟩

theorem opens_spec (t : Test) (s : Usize) : asks.opens t s ⦃ r => (r = true ↔ Slots.lastsIn t s.val ≠ []) ⦄ := by
  unfold asks.opens asks.opens_loop
  refine Batch.Proof.list_loop t.lasts.val _ (fun p (r : Bool) => r = true ↔ ∃ a ∈ p, a.slot.val = s.val) _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' r hk e g _
    simp only [asks.opens_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    refine ⟨_, rfl, ?_⟩
    simp only [Bool.or_eq_true, g, decide_eq_true_eq, UScalar.eq_equiv, ea, List.mem_append, List.mem_singleton, or_and_right, exists_or,
      exists_eq_left]
  · intro it it' r e g
    simp only [asks.opens_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [Slots.lastsIn] using g⟩
theorem lies_spec (h : On C I u b) (w i : Usize) : asks.lies I b.P w i ⦃ r =>
    (r = true ↔ w.val < b.P.nodes.val.length ∧ i.val < (node b.P w.val).count.val ∧ classOf (node b.P w.val).ring = C.cls) ⦄ := by
  unfold asks.lies
  dsimp only
  split
  · next c =>
    have c : w.val < b.P.nodes.val.length := by simpa using c
    refine spec_bind (node_at _ c) fun n e => ?_
    subst e
    split
    · next d =>
      refine spec_bind (node_at _ c) fun n e => ?_
      simp only [class_of_eq, h.laws.rings.1, bind_tc_ok, Proof.Vectors.class_eq, spec_ok, e, decide_eq_true_eq, classAt_inj]
      exact ⟨fun k => ⟨c, d, k⟩, fun k => k.2.2⟩
    · next d => exact (spec_ok _).2 ⟨by simp, fun k => (d k.2.1).elim⟩
  · next c => exact (spec_ok _).2 ⟨by simp, fun k => (c (by simpa using k.1)).elim⟩
theorem mu_spec [X : Ext] {aes} (A : Aes X aes) (h : On C I u v.toSeen) (hc : IsCache cache v.toSeen) (hF : C.whole = .F) {a} (ha : a ∈ summed v.P) :
    let S : Sum R := ⟨(List.range (node v.P a.mu.val).count.val).map fun k => (.lane a.mu.val k, tieWeight C v a.tie.val k), 0⟩
    asks.mu I u cache a ⦃ r c => IsCache c v.toSeen ∧ Option.Rel (IsSum C) r (if v.link.isSome then some S else none) ∧ S.Ok C v.toSeen ⦄ := by
  intro S
  have cap := cap_eq
  obtain ⟨t1, t2, t3⟩ := sum_tie h.facts ha
  obtain ⟨q1, -, -, -, mu, -⟩ := h.facts.sums.2 a ha
  obtain ⟨-, n0, n1, -⟩ := h.framed.nodes _ mu.1
  have ok : S.Ok C v.toSeen := ⟨by simp only [S, List.length_map, List.length_range]; omega, fun x m => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 m
    exact ⟨mu.1, List.mem_range.1 hk, by rw [mu.2.1, Dead.cls, hF]; rfl⟩⟩
  unfold asks.mu
  refine spec_bind (sum_new h.words h.laws) fun s ⟨g, g'⟩ => spec_bind (link_spec A h.words h.sees h.facts hc) ?_
  rintro ⟨_ | t, c⟩ ⟨k1, k2, k3⟩
  · simp only [uncurry_apply_pair, branch_none, from_residual_eq, bind_tc_ok, spec_ok]
    exact ⟨k1, by rw [if_neg (by simpa using k2)]; exact .none, ok⟩
  simp only [uncurry_apply_pair, branch_some, bind_tc_ok, h.sees.1]
  refine spec_bind (count_spec _ _ mu.1) fun n en => ?_
  refine spec_bind (tie_weights_spec A h (k3 t rfl) _ _ n q1 (t1.trans hF.symm) (by rw [en, t2, t3]; simp)) fun w ew => ?_
  refine spec_bind (sum_wire h.words h.laws g a.mu (a := w.deref) (by simpa using ew) (by simp [en]; omega) (by simp [en]; omega)
    (by simp [en, g']; omega)) fun r er => (spec_ok _).2 ⟨k1, ?_, ok⟩
  rw [if_pos (k2.1 rfl)]
  refine .some (er.1.1 |> fun k => by convert k using 2; exact List.ext_getElem (by simp [en]) fun i _ _ => by simp)
theorem sumOf_eq (a c : ℕ) : sumOf C v 0 a c = (if Slots.lastsIn v.t a = [] then none else some (side C v (decide (0#usize = 0#usize)) a)) ∧
    sumOf C v 1 a c = (if Slots.lastsIn v.t a = [] then none else some (side C v (decide (1#usize = 0#usize)) a)) ∧
    sumOf C v 2 a c = (if a < v.P.terms.slots.val then some (claim C v a) else none) ∧
    sumOf C v 3 a c = (if a < v.P.nodes.val.length ∧ c < (node v.P a).count.val ∧ classOf (node v.P a).ring = C.cls ∧ ¬ Basic v.P a
      then expand C v a c else none) ∧
    sumOf C v 4 a c = (if a < v.P.terms.n.val ∧ c < v.P.terms.slots.val ∧ v.link.isSome then some (gap C v a c) else none) ∧
    sumOf C v 5 a c = (if a < (summed v.P).length ∧ C.whole = .F ∧ v.link.isSome then let u := (summed v.P)[a]!
      some ⟨(List.range (node v.P u.mu.val).count.val).map fun k => (.lane u.mu.val k, tieWeight C v u.tie.val k), 0⟩ else none) ∧
    ∀ k, 5 < k → sumOf C v k a c = none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by simp only [sumOf, true_and]; rfl, fun k h => ?_⟩
  rw [sumOf, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem build_spec [X : Ext] {aes} (A : Aes X aes) {O} {J : Outer O} {o} (h : OnTest C I u v) {a : asks.Public T} (ha : IsPublic C a v)
    (hc : IsCache cache v.toSeen) (ho : IsOuter J o v.toSeen) (n : Array Usize 3#usize) : asks.Public.build I J a u cache o n ⦃ r c =>
      let y := sumOf C v (nats n.val)[0]! (nats n.val)[1]! (nats n.val)[2]!
      Option.Rel (IsSum C) r y ∧ (∀ S ∈ y, S.Ok C v.toSeen) ∧ IsCache c v.toSeen ⦄ := by
  unfold asks.Public.build
  step as ⟨k, ek⟩
  step as ⟨x, ex⟩
  step as ⟨y, ey⟩
  rw [nats_get (by simp), nats_get (by simp), nats_get (by simp), ← ek, ← ex, ← ey, h.sees.1]
  refine h.at _ ha.1 ?_
  have none {c} (hc : IsCache c v.toSeen) {y} (e : y = none) : (ok (none, c) : Result (Option (sums.Sum T) × sums.Cache)) ⦃ r c =>
      Option.Rel (IsSum C) r y ∧ (∀ S ∈ y, S.Ok C v.toSeen) ∧ IsCache c v.toSeen ⦄ := (spec_ok _).2 (e ▸ ⟨.none, by simp, hc⟩)
  have some {c} (hc : IsCache c v.toSeen) {y S} {f : Result (sums.Sum T)} (e : y = some S) (hf : f ⦃ r => IsSum C r S ∧ S.Ok C v.toSeen ⦄) :
      (do let s ← f; ok (some s, c)) ⦃ (r : Option (sums.Sum T)) (c : sums.Cache) =>
      Option.Rel (IsSum C) r y ∧ (∀ S ∈ y, S.Ok C v.toSeen) ∧ IsCache c v.toSeen ⦄ :=
    spec_bind hf fun s k => (spec_ok _).2 (e ▸ ⟨.some k.1, by simpa using k.2, hc⟩)
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := sumOf_eq (C := C) (v := v) x.val y.val
  unfold asks.LEFT
  split
  any_goals rename_i e
  · rw [e, s0]
    refine spec_bind (opens_spec _ _) fun t et => ?_
    split
    · next c => exact some hc (if_neg (et.1 c)) (side_spec h ha x _ (et.1 c))
    · next c => exact none hc (if_pos (not_not.1 (mt et.2 c)))
  · rw [e, s1]
    refine spec_bind (opens_spec _ _) fun t et => ?_
    split
    · next c => exact some hc (if_neg (et.1 c)) (side_spec h ha x _ (et.1 c))
    · next c => exact none hc (if_pos (not_not.1 (mt et.2 c)))
  · rw [e, s2]
    split
    · next c => exact some hc (if_pos c) (claim_spec h ha x c)
    · next c => exact none hc (if_neg c)
  · rw [e, s3]
    refine spec_bind (lies_spec h.toOn x y) fun t et => ?_
    split
    · next c =>
      obtain ⟨c1, c2, c3⟩ := et.1 c
      refine spec_bind (basic_spec h.framed x c1) fun d ed => ?_
      split
      · next c => exact none hc (if_neg fun k => k.2.2.2 (ed.1 c))
      · next c =>
        rw [if_pos ⟨c1, c2, c3, mt ed.2 c⟩]
        exact spec_mono (expand_spec A h.toOn hc ho x y c1 c2 c3) fun ⟨r, c'⟩ ⟨k1, k2, k3⟩ => ⟨k2, k3, k1⟩
    · next c => exact none hc (if_neg fun k => c (et.2 ⟨k.1, k.2.1, k.2.2.1⟩))
  · rw [e, s4]
    split
    · next c =>
      split
      · next d =>
        refine spec_bind (link_spec A h.words h.sees h.facts hc) ?_
        rintro ⟨_ | t, c'⟩ ⟨k1, k2, k3⟩
        · simp only [uncurry_apply_pair, branch_none, from_residual_eq, bind_tc_ok]
          exact none k1 (if_neg fun k => by simpa using k2.2 k.2.2)
        · simp only [uncurry_apply_pair, branch_some, bind_tc_ok]
          exact some k1 (if_pos ⟨c, d, k2.1 rfl⟩) (gap_spec A h.toOn (k3 t rfl) x y c d)
      · next d => exact none hc (if_neg fun k => d k.2.1)
    · next c => exact none hc (if_neg fun k => c k.1)
  · rw [e, s5]
    refine spec_bind (summed_spec _) fun s es => ?_
    dsimp only
    split
    · next c =>
      have c : x.val < (summed v.P).length := by simpa [es] using c
      simp only [h.laws.rings.1, bind_tc_ok, ringEq_eq, decide_eq_true_eq]
      split
      · next d =>
        refine spec_bind (summed_spec _) fun s es => spec_bind (slice_at es x c) fun z ez => ?_
        refine spec_mono (mu_spec A h.toOn hc d (ez ▸ bang_mem c)) ?_
        rintro ⟨r, c'⟩ ⟨k1, k2, k3⟩
        simp only [← ez, c, d, true_and]
        refine ⟨k2, fun S m => ?_, k1⟩
        split_ifs at m
        · exact Option.some.inj m ▸ k3
        · cases m
      · next d => exact none hc (if_neg fun k => d k.2.1)
    · next c => exact none hc (if_neg fun k => c (by simpa [es] using k.1))
  · refine none hc (s6 _ ?_)
    by_contra c
    have : k.val ≤ 5 := by omega
    interval_cases k.val <;> contradiction
theorem words_eq {N : Usize} (a b : Array Usize N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize a b = ok (decide (a = b)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqUsize a.to_slice b.to_slice
    fun x y => by simp)
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : r = decide (a = b) := by rw [Bool.eq_iff_iff, h, this]; simp
  rw [← e', ← e]
  simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
theorem public_sum [X : Ext] {aes} (A : Aes X aes) {O} {J : Outer O} {o} (h : OnTest C I u v) {a} (ha : IsPublic C a v) (hc : IsCache cache v.toSeen)
    (ho : IsOuter J o v.toSeen) (n : Array Usize 3#usize) : asks.Public.sum I J a u cache o n ⦃ r a' c =>
      let y := sumOf C v (nats n.val)[0]! (nats n.val)[1]! (nats n.val)[2]!
      Option.Rel (IsSum C) r y ∧ (∀ S ∈ y, S.Ok C v.toSeen) ∧ IsPublic C a' v ∧ IsCache c v.toSeen ⦄ := by
  obtain ⟨⟨r, c⟩, e, k1, k2, k3⟩ := spec_imp_exists (build_spec A h ha hc ho n)
  unfold asks.Public.sum asks.Public.holds
  have up : ∀ s, r = some s → IsPublic C { a with last := some (n, s) } v := fun s e => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := ha
    refine ⟨a1, a2, a3, a4, a5, a6, a7, fun s m => ?_⟩
    obtain rfl := Option.some.inj m
    subst e
    generalize sumOf C v _ _ _ = y at k1
    cases k1
    exact ⟨_, rfl, ‹_›⟩
  cases l : a.last with
  | none =>
    cases r <;> simp only [e, bind_tc_ok, uncurry_apply_pair, branch_none, branch_some, from_residual_eq, spec_ok, Bool.false_eq_true, if_false]
    exacts [⟨k1, k2, ha, k3⟩, ⟨k1, k2, up _ rfl, k3⟩]
  | some p =>
    obtain ⟨m, s⟩ := p
    simp only [uncurry_apply_pair, words_eq, bind_tc_ok, decide_eq_true_eq]
    by_cases q : m = n
    · subst q
      obtain ⟨y, hy, g⟩ := ha.2.2.2.2.2.2.2 _ l
      simp only [if_true, bind_tc_ok, spec_ok]
      exact ⟨by rw [show sumOf C v _ _ _ = some y from hy]; exact .some g, k2, ha, hc⟩
    · cases r <;>
        simp only [q, e, bind_tc_ok, uncurry_apply_pair, branch_none, branch_some, from_residual_eq, spec_ok, Bool.false_eq_true, if_false]
      exacts [⟨k1, k2, ha, k3⟩, ⟨k1, k2, up _ rfl, k3⟩]

end Refine.SeedEngineFirm.Dispute
