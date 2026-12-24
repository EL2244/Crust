import Refine.SeedEngineFirm.Proof.Dispute.Turns
import Refine.SeedEngine.Proof.Plan.Decode
/-! # The sum places in step 5 of the search -/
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
variable {a : walk.Walk T} {W : Walk R} {O : Type} {J : Outer O} {o : O} {d : walk.Desk} {x : Slice (Option (alloc.vec.Vec U8))} {y : List Bytes}

theorem _root_.List.sum_range_eq_sum' (n : ℕ) (f : ℕ → R) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
theorem _root_.List.sum_map_filter' {α : Type} (l : List α) (p : α → Bool) (f : α → R) :
    ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases c : p a <;> simp [c, ih]
theorem rank_at (P : Plan) {j : ℕ} (hj : j < (listed (preparers P)).length) : rank P (listed (preparers P))[j] = j := by
  have s := listed_sorted (preparers P)
  have e : ∀ h, listed (preparers P % 2 ^ h) = (listed (preparers P)).filter (· < h) := fun h => by
    simp only [listed, List.filter_filter]; exact List.filter_congr fun i _ => Nat.testBit_mod_two_pow ..
  rw [rank, ← listed_length, e]
  generalize listed (preparers P) = l at *
  have k := List.pairwise_iff_getElem.1 s
  conv_lhs => enter [1, 2]; rw [← List.take_append_drop j l]
  rw [List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil, List.length_take_of_le hj.le]
  · intro x m
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    rw [List.getElem_drop]
    rcases Nat.eq_zero_or_pos i with rfl | p
    · simp
    · simpa using (k j (j + i) hj (by simp at hi; omega) (by omega)).le
  · intro x m
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    rw [List.getElem_take]
    simpa using k i j (by simp at hi; omega) hj (by simp at hi; omega)
theorem fold_has (P : Plan) (p : ℕ) : ∀ (L : List ℕ) (init : List Load), (p ∈ L ∨ ∃ w, single P p w ∈ init) →
    ∃ w, single P p w ∈ L.foldl (init := init) fun out p => out ++ [single P p (out.filter (·.word.isSome)).length]
  | [], _, h => h.resolve_left (by simp)
  | k :: L, init, h => fold_has P p L _ (by
    rcases h with h | ⟨w, h⟩
    · rcases List.mem_cons.1 h with rfl | h
      exacts [.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _)⟩, .inl h]
    · exact .inr ⟨w, List.mem_append_left _ h⟩)
/-- A sum place travels as a plain vector of residues, and has a reply. -/
theorem sum_place {len} (h : Facts b len) {a} (ha : a ∈ summed b.P) : let s := step b.P a.place.val
    s.ring = .Residue ∧ 0 < s.count.val ∧ s.count.val < cap ∧ (∃ u ∈ s.public, IsShown b.P u.val .Residue s.count.val) ∧
    ∃ c, carrier b.P a.place.val = some c ∧ ¬ c.load.Packed := by
  have B : BatchOk b.P := by simpa [h.plan.2.1] using h.plan.2.2.2.2.2.mode
  obtain ⟨-, ⟨hp, kind, ring, -⟩, -⟩ := B.search.sums.2.2.1 a ha
  obtain ⟨-, -, -, bare, -⟩ := h.sums.2 a ha
  have F := h.plan.1.toFramed
  obtain ⟨-, c0, c1, r1, r2, -, -, -, -, -, -, -, -, -, sh, -, pk, -, last⟩ := F.steps _ hp
  have np : (step b.P a.place.val).packed = none := by
    cases e : (step b.P a.place.val).packed with
    | none => rfl
    | some k => have := (pk k e).2.2.2.2.2; simp [kind] at this
  simp only [kind] at last
  refine ⟨ring, c0, c1, ?_, ?_⟩
  · obtain ⟨u, e⟩ : ∃ u, (step b.P a.place.val).public = some u := by
      cases e : (step b.P a.place.val).public with
      | none => simp [e] at last
      | some u => exact ⟨u, rfl⟩
    exact ⟨u, e, ring ▸ (sh u e).1⟩
  obtain ⟨w, m⟩ := fold_has b.P a.place.val ((places b.P (step b.P a.place.val).round.val).filter fun p => (step b.P p).packed = none)
    (bundles b.P (step b.P a.place.val).round.val) (.inl (List.mem_filter.2 ⟨by rw [F.rounds _ r1 r2]; simpa using hp, by simpa using np⟩))
  cases e : carrier b.P a.place.val with
  | some c => exact ⟨c, rfl, fun k => by simpa [np] using (carrier_facts h hp e).2.2.2.2.2.1.1 k⟩
  | none =>
    rw [carrier_eq] at e
    obtain ⟨i, hi, ei⟩ := List.getElem_of_mem m
    have := List.findSome?_eq_none_iff.1 e (single b.P a.place.val w, i) (List.mem_zipIdx_iff_getElem?.2 ((List.getElem?_eq_getElem hi).trans (congrArg _ ei)))
    refine absurd this ?_
    have : (single b.P a.place.val w).carry = .plain a.place.val := by
      unfold single
      simp only [kind, bare, h.plan.2.1, reduceCtorEq, or_self, exists_false, if_false, Bool.false_eq_true]
    rw [firstIn, this]; simp
theorem log_at {P : Plan} {log : Slice (alloc.vec.Vec (alloc.vec.Vec U8))} (h : Full P ⟨log⟩) (r j : Usize) (hr : r.val ≤ rounds P)
    (hj : j.val < (members (preparers P)).card) : Slice.index_usize log r ⦃ m => Batch.Proof.cell m j ⦃ z => bytes z.val = logOf ⟨log⟩ r.val j.val ⦄ ⦄ := by
  have l : log.val.length = rounds P + 1 := h.1
  step as ⟨m, em⟩
  have lm : m.val.length = _ := h.2.1 m (em ▸ List.getElem_mem _)
  step as ⟨z, ez⟩
  simp [logOf, ez, ← em, List.getElem?_eq_getElem (show r.val < log.val.length by omega), List.getElem?_eq_getElem (show j.val < m.val.length by omega)]
theorem sent_sum_spec (h : On C I d.v b) (hl : Full b.P ⟨d.log⟩) {s} (hs : s ∈ summed b.P) (me j : Usize) (hj : j.val < (listed (preparers b.P)).length)
    (em : me.val = (listed (preparers b.P))[j.val]) (sd : Sends (step b.P s.place.val) me.val) : walk.ties.sent_sum d s.place me j ⦃ r => ∃ z m,
      r = some z ∧ ((carrier b.P s.place.val).bind fun u => vectorOf (logOf ⟨d.log⟩) b.P s.place.val u me.val) = some m ∧
      IsVec (deg b.P) 1 .Residue (step b.P s.place.val).count.val z m ∧ m.There ⦄ := by
  have W := h.words
  have cp := cap_eq
  obtain ⟨ring, c0, c1, -, c, ec, np⟩ := sum_place h.facts hs
  have hp := (h.facts.sums.2 s hs).2.1
  obtain ⟨r1, r2⟩ := round_facts h.facts hp
  obtain ⟨e1, -, -, e4, -⟩ := carrier_facts h.facts hp ec
  have mm := em ▸ List.getElem_mem hj
  obtain ⟨len, some'⟩ := hl.2.2 _ mm
  have rk : rank b.P me.val = j.val := em ▸ rank_at _ hj
  replace len := len _ r1 r2
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (some' _ hp c ec (e4 ▸ sd))
  unfold walk.ties.sent_sum
  simp only [h.plan]
  refine spec_bind (step_at _ hp) fun st es => spec_bind (carrier_spec W h.facts _ hp) fun o ho => ?_
  rw [ec] at ho
  cases ho with
  | @some a _ ha =>
  obtain ⟨loads, i, f⟩ := a
  have ⟨k1, k2, _, k3⟩ := ha
  dsimp only at k1 k2
  have ll := k1.length_eq
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, uncurry_apply_pair, es]
  refine spec_bind (((loads_holds W b.P h.facts.plan.1).2.2 _ r1 r2).2 loads.deref i (by simpa [← e1] using k1) (by simp; omega) |>.1 me
    (mem_listed.1 mm).1) fun a ea => spec_bind (log_at hl _ j r2 (h.few ▸ hj)) fun _ hz => spec_bind hz fun z ez => spec_bind ha.load fun l el => ?_
  have eb : l.bytes.val = c.load.bytes := (congrArg Load.bytes el.2).symm
  have room : loadAt c.loads c.i me.val + c.load.bytes ≤ z.val.length := by
    have : z.val.length = (bytes z.val).length := by simp [bytes]
    rw [this, ez, ← rk, len, sentFirm, ← e1]
    refine le_trans ?_ (Nat.le_add_right ..)
    conv_rhs => rw [loadAt, List.take_length, ← List.take_append_drop c.i c.loads, List.drop_eq_getElem_cons k3]
    rw [List.filter_append, List.filter_cons_of_pos (by rw [← getElem!_pos c.loads _ k3]; exact e4 ▸ sd), Carrier.load, getElem!_pos c.loads _ k3]
    simp [loadAt]
  rw [← e1, k2] at ea
  step as ⟨e, ee⟩
  step as ⟨s1, es1⟩
  refine spec_bind (Refine.SeedEngine.Batch.Proof.decode_spec W (deg b.P) _ _ s1 (by simp [ring, RingOk, PlainRing]) (by omega)) fun r hr => ?_
  have eq : bytes s1.val = ((logOf ⟨d.log⟩ (step b.P s.place.val).round.val (rank b.P me.val)).drop (loadAt c.loads c.i me.val)).take c.load.bytes := by
    rw [rk, ← ez, es1]; simp [bytes, List.slice, ea, ee, eb, List.map_take, List.map_drop]
  simp only [vectorOf, if_neg np, ← eq] at hm
  rw [hm] at hr
  cases r with
  | Err _ => cases hr
  | Ok z' =>
    refine (spec_ok _).2 ⟨z', m, rfl, by simp only [ec, Option.bind_some, vectorOf, if_neg np, ← eq, hm], ring ▸ hr, ?_⟩
    rw [ring] at hm
    obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 hm
    simp [Vec.There, residuesOf]

/-- A vector of a sum place under the weights of its tie. -/
def weigh (C : Dead R T) (v : View R) (a : Summed × ℕ) (m : Vec) : R :=
  ∑ i ∈ Finset.range (node v.P a.1.mu.val).count.val, laneWeight C v (a.2, i) * C.lane .Residue m i
def weightsOf (C : Dead R T) (v : View R) (a : Summed × ℕ) : List R := (List.range (node v.P a.1.mu.val).count.val).map fun i => laneWeight C v (a.2, i)
theorem weighing_spec (h : On C I u v.toSeen) (hF : C.whole = .F) {base} (hb : IsBase C v.P base) {a} (ha : a ∈ (summed v.P).zipIdx) {z m} {n : Usize}
    (en : n.val = (step v.P a.1.place.val).count.val) (hz : IsVec (deg v.P) 1 .Residue n.val z m) (t : m.There) {w : Slice T}
    (hw : C.Are w.val (weightsOf C v a)) : I.lanes base z n 0#usize w ⦃ r => C.Is r (weigh C v a m) ⦄ := by
  have hs := List.fst_mem_of_mem_zipIdx ha
  obtain ⟨-, c0, c1, -⟩ := sum_place h.facts hs
  obtain ⟨-, -, t3⟩ := sum_tie h.facts hs
  have lw : w.val.length = n.val := by rw [Are.length hw, en, ← t3]; simp [weightsOf]
  refine spec_mono (h.laws.lanes base .Residue 1 n 0#usize z m w hb ((h.laws.classes _ (.inl (by simp [PlainRing])) (by rw [Dead.cls, hF]; rfl)).2
    (by simp [IsWhole])) (.inl rfl) hz t (by omega) (by omega) (by simp [lw]) hw.1) fun r hr => ⟨hr.1, hr.2.trans ?_⟩
  rw [hw.2, lw, en, ← t3]
  exact sum_congr rfl fun i hi => by simp [weightsOf, Dead.lane, IsWhole, mem_range.1 hi]
theorem weight_zero (h : On C I u b) {base} (hb : IsBase C b.P base) (U : U32) (j : Usize) (hU : U.val < 2 ^ b.P.terms.n.val) (hj : j.val < b.P.terms.n.val) :
    field.Base.weight base U j (Array.repeat 8#usize 0#u64) ⦃ a => I.small base a ⦃ r => C.Is r (C.weight b.P.terms U.val j.val 0) ⦄ ⦄ := by
  have L := h.laws
  have S := L.smalls h.valid _ hb
  have := L.shape.2.1
  refine spec_mono (S.weight U j _ 0 hU hj (S.near _ _ ⟨_, L.zero.1, ?_⟩)) fun a ha => ?_
  · rw [← List.replicate_add, show C.parts + (8 - C.parts) = 8 by omega]; simp [nats]
  · rw [L.weight, L.picks.2.2]; exact L.small _ _ _ hb (S.near _ _ ha).1
/-- What a holder has sent at a sum place, with its mask. -/
def sentAt (C : Dead R T) (v : View R) (log : ℕ → ℕ → Bytes) (h : ℕ) (a : Summed × ℕ) (mu : R) : R :=
  ((carrier v.P a.1.place.val).bind fun u => vectorOf log v.P a.1.place.val u h).elim 0 (weigh C v a) +
    C.weight v.P.terms (step v.P a.1.place.val).senders.val h 0 * mu
theorem less_sent_spec (h : On C I d.v v.toSeen) (hl : Full v.P ⟨d.log⟩) (hF : C.whole = .F) {a} (ha : a ∈ (summed v.P).zipIdx) (me j : Usize)
    (hj : j.val < (listed (preparers v.P)).length) (em : me.val = (listed (preparers v.P))[j.val]) {w : Slice T} (hw : C.Are w.val (weightsOf C v a))
    {mu own p q} (hm : C.Is mu p) (ho : C.Is own q) : walk.ties.less_sent I d a.1.place (me, j) w mu own ⦃ r => ∃ z, r = some z ∧
      C.Is z (q - if Sends (step v.P a.1.place.val) me.val then sentAt C v (logOf ⟨d.log⟩) me.val a p else 0) ⦄ := by
  have L := h.laws
  have hs := List.fst_mem_of_mem_zipIdx ha
  have hp := (h.facts.sums.2 _ hs).2.1
  have mm := em ▸ List.getElem_mem hj
  have m32 := (mem_listed.1 mm).1
  unfold walk.ties.less_sent
  simp only [uncurry_apply_pair, L.rings.1, bind_tc_ok, lift]
  refine spec_bind h.base fun base hb => ?_
  simp only [h.plan]
  refine spec_bind (step_at _ hp) ?_
  rintro _ rfl
  step as ⟨i, ei⟩
  have bit : (i &&& 1#u32) = 0#u32 ↔ ¬ Sends (step v.P a.1.place.val) me.val := by
    rw [UScalar.eq_equiv, UScalar.val_and, ei, Sends, Nat.testBit, Nat.and_comm]; simp
  split
  · next c => exact (spec_ok _).2 ⟨_, rfl, by rwa [if_neg (bit.1 c), sub_zero]⟩
  next c =>
  have sd := not_not.1 (mt bit.2 c)
  refine spec_bind (sent_sum_spec h hl hs me j hj em sd) ?_
  rintro _ ⟨z, m, rfl, e, hz, t⟩
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  refine spec_bind (weight_zero h hb _ me ?_ (h.member mm)) fun _ k => spec_bind k fun t0 h0 => spec_bind (L.whole.times' h0 hm) fun t1 h1 => ?_
  · rw [← (h.framed.steps _ hp).2.2.2.2.2.2.1]; exact Nat.and_lt_two_pow _ h.staffed.2.2.2.1
  refine spec_bind (weighing_spec h hF hb ha rfl hz t hw) fun t2 h2 => spec_bind (L.whole.minus' ho h2) fun t3 h3 =>
    spec_bind (L.whole.minus' h3 h1) fun t4 h4 => (spec_ok _).2 ⟨_, rfl, ?_⟩
  rwa [if_pos sd, sentAt, e, Option.elim_some, ← sub_sub]
theorem weighed_reply_spec [X : Ext] {aes} (A : Aes X aes) (h : On C I u v.toSeen) (hc : IsCache cache v.toSeen) (hF : C.whole = .F) (hk : v.link.isSome)
    {a} (ha : a ∈ (summed v.P).zipIdx) : walk.ties.weighed_reply I u cache a.1 ⦃ r c => IsCache c v.toSeen ∧ ∃ w z, r = some (w, z) ∧
      C.Are w.val (weightsOf C v a) ∧ C.Is z (weigh C v a (shownAt v.P v.x a.1.place.val)) ⦄ := by
  have hs := List.fst_mem_of_mem_zipIdx ha
  obtain ⟨-, -, -, ⟨p, ep, wp⟩, -⟩ := sum_place h.facts hs
  obtain ⟨t1, t2, t3⟩ := sum_tie h.facts hs
  obtain ⟨q1, hp, -, -, mu, -⟩ := h.facts.sums.2 _ hs
  have ea : (summed v.P)[a.2]! = a.1 := by
    obtain ⟨hi, e⟩ := List.mem_zipIdx' ha
    rw [getElem!_pos (summed v.P) _ hi, e]
  unfold walk.ties.weighed_reply
  refine spec_bind (link_spec A h.words h.sees h.facts hc) ?_
  rintro ⟨r, c⟩ ⟨k1, k2, k3⟩
  obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.1 (k2.2 hk)
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, uncurry_apply_pair, h.laws.rings.1]
  simp only [h.plan]
  refine spec_bind (count_spec _ _ mu.1) fun n en => spec_bind (tie_weights_spec A h (k3 t rfl) _ _ n q1 (t1.trans hF.symm) (by rw [en, t2, t3]; simp))
    fun w ew => spec_bind (step_at _ hp) ?_
  rintro _ rfl
  have ew : C.Are w.val (weightsOf C v a) := by simpa [weightsOf, laneWeight, ea, en] using ew
  have sh := h.sees.2.2.2
  simp only [Option.mem_def.1 ep, bind_tc_ok]
  refine spec_bind (public_spec u.store p (sh.1 ▸ wp.1)) fun z ez => spec_bind (h.plan ▸ h.base) fun base hb => ?_
  have hz := sh.at wp.1 wp.2.2.2
  have lw : (alloc.vec.Vec.len w).val = (step v.P a.1.place.val).count.val := by rw [vec_len_val, Are.length ew, ← t3]; simp [weightsOf]
  rw [getElem!_pos u.store.publics.val _ (sh.1 ▸ wp.1), ← ez, wp.2.1, wp.2.2.1, ← lw] at hz
  refine spec_bind (weighing_spec h hF hb ha lw hz (h.facts.shown _ wp.1) (w := w.deref) (by simpa using ew)) fun y hy => (spec_ok _).2 ⟨k1, w, y, rfl, ew, ?_⟩
  simpa [shownAt, Option.mem_def.1 ep] using hy
theorem sum_weights_spec [X : Ext] {aes} (A : Aes X aes) (h : On C I u v.toSeen) (hc : IsCache cache v.toSeen) (hk : v.link.isSome)
    (s : Slice Summed) (hs : s.val = if C.whole = .F then summed v.P else []) (k : alloc.vec.Vec T) {y} (hy : C.Are k.val y) (ly : y.length < 2 ^ 40) :
    walk.ties.sum_weights I u cache s k ⦃ r c k' => IsCache c v.toSeen ∧ (∃ w, r = some w ∧ AllAre C w (s.val.zipIdx.map (weightsOf C v))) ∧
      C.Are k'.val (y ++ s.val.zipIdx.map fun a => weigh C v a (shownAt v.P v.x a.1.place.val)) ⦄ := by
  have := umax h.words
  have cp := cap_eq
  have ls : s.val.length < cap := by rw [hs]; split; exacts [h.facts.sums.1, by simp; omega]
  unfold walk.ties.sum_weights walk.ties.sum_weights_loop
  refine index_loop _ (fun i (z : sums.Cache × alloc.vec.Vec T × alloc.vec.Vec (alloc.vec.Vec T)) => IsCache z.1 v.toSeen ∧
    AllAre C z.2.2 ((s.val.zipIdx.take i).map (weightsOf C v)) ∧ C.Are z.2.1.val (y ++ (s.val.zipIdx.take i).map fun a =>
      weigh C v a (shownAt v.P v.x a.1.place.val))) _ _ _ _ (by simp) ⟨hc, .nil, by simpa using hy⟩ ?_ ?_
  · rintro i it it' ⟨c, k, out⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < s.val.length := by simpa using hi
    have hF : C.whole = .F := by by_contra n; simp [hs, n] at hi
    have l2 := h2.length_eq
    have l3 := Are.length h3
    simp only [List.length_map, List.length_take, List.length_zipIdx, List.length_append] at l2 l3
    simp only [walk.ties.sum_weights_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    refine spec_bind (weighed_reply_spec A h h1 hF hk (a := (a, i.val)) (by
      rw [← show s.val = summed v.P by rw [hs, if_pos hF], ea]; exact List.mem_zipIdx_iff_getElem?.2 (by simp))) ?_
    rintro ⟨_, c'⟩ ⟨k1, w, z, rfl, k2, k3⟩
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, uncurry_apply_pair]
    step as ⟨out', eo⟩
    step as ⟨k', ek⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.getElem_zipIdx, ← ea, zero_add, List.map_append, List.map_append, ← List.append_assoc]
    exact ⟨k1, by unfold AllAre; rw [eo]; exact List.rel_append h2 (.cons k2 .nil), ek ▸ Are.push h3 k3⟩
  · rintro it it' ⟨c, k, out⟩ e ⟨h1, h2, h3⟩
    simp only [walk.ties.sum_weights_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at h2 h3
    exact (spec_ok _).2 ⟨_, rfl, h1, ⟨_, rfl, h2⟩, h3⟩
theorem gaps_within {P : Plan} {ring a} (m : a ∈ gaps P ring) : a.1 < P.terms.n.val ∧ a.2 < P.terms.slots.val := by
  simpa using List.mem_product.1 (List.mem_filter.1 (show (a.1, a.2) ∈ _ from m)).1
theorem gaps_length (h : On C I u b) (ring : Ring) : (gaps b.P ring).length < 1024 := by
  obtain ⟨_, _, _, _, _, _, _⟩ := h.valid
  refine (List.length_filter_le ..).trans_lt ?_
  rw [List.length_product, List.length_range, List.length_range]
  exact (Nat.mul_le_mul (show _ ≤ 31 by omega) (show _ ≤ 31 by omega)).trans_lt (by omega)
theorem constants_spec [X : Ext] {aes} (A : Aes X aes) (h : OnTest C I u v) (ha : Idle C a v W) (hc : IsCache cache v.toSeen) (ho : IsOuter J o v.toSeen)
    (hk : v.link.isSome) (p : Slice (Usize × Usize)) (hp : p.val.map (fun a => (a.1.val, a.2.val)) = gaps v.P C.whole) :
    walk.ties.Walk.constants I J a u cache o p ⦃ r a' c => Idle C a' v W ∧ IsCache c v.toSeen ∧
      ∃ k, r = some k ∧ C.Are k.val ((gaps v.P C.whole).map fun a => (gap C v a.1 a.2).constant) ⦄ := by
  have lg := gaps_length h.toOn C.whole
  have lp : p.val.length = (gaps v.P C.whole).length := by simp [← hp]
  unfold walk.ties.Walk.constants walk.ties.Walk.constants_loop
  refine index_loop _ (fun i (z : walk.Walk T × sums.Cache × alloc.vec.Vec T) => Idle C z.1 v W ∧ IsCache z.2.1 v.toSeen ∧
    C.Are z.2.2.val (((gaps v.P C.whole).take i).map fun a => (gap C v a.1 a.2).constant)) _ _ _ _ (by simp) ⟨ha, hc, are_nil⟩ ?_ ?_
  · rintro i it it' ⟨a, c, out⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < p.val.length := by simpa using hi
    have l3 := Are.length h3
    simp only [List.length_map, List.length_take] at l3
    have eg : (gaps v.P C.whole)[i.val] = (p.val[i.val].1.val, p.val[i.val].2.val) := by simp [← hp]
    obtain ⟨g1, g2⟩ := gaps_within (List.getElem_mem (lp ▸ hi : i.val < (gaps v.P C.whole).length))
    simp only [walk.ties.Walk.constants_loop.body, e, bind_tc_ok, walk.ties.Walk.constant, bind_assoc]
    step as ⟨i1, _, e1⟩
    step as ⟨_, i2, e2⟩
    refine spec_bind (public_sum A h h1.1.1 h2 ho _) ?_
    rintro ⟨r, q, c'⟩ ⟨k1, -, k3, k4⟩
    rw [eg, ← e1] at g1
    rw [eg, ← e2] at g2
    have : asks.GAP.val = 4 := by unfold asks.GAP; rfl
    rw [show nats (Array.make 3#usize [asks.GAP, i1, i2]).val = [4, i1.val, i2.val] by simp [nats, this]] at k1
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, sumOf] at k1
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos trivial, if_pos ⟨g1, g2, hk⟩] at k1
    cases k1 with
    | @some s _ hs =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, uncurry_apply_pair]
    step as ⟨out', eo⟩
    refine ⟨_, rfl, h1.known k3, k4, ?_⟩
    rw [eo, List.take_succ_eq_append_getElem (lp ▸ hi), List.map_append, eg]
    exact Are.push h3 (by rw [show p.val[i.val] = (i1, i2) from Prod.ext (by rw [← e1]) (by rw [← e2])]; exact hs.2.2.2.1)
  · rintro it it' ⟨a, c, out⟩ e ⟨h1, h2, h3⟩
    simp only [walk.ties.Walk.constants_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, _, rfl, by rwa [List.take_of_length_le (by simp [lp])] at h3⟩

end Refine.SeedEngineFirm.Dispute
