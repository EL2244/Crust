import Refine.MoulinUnaided.Proof.Program.Access
import Refine.MoulinBlock.Proof.Program.Sites
import Refine.MoulinBlock.Proof.Program.Sets
import Refine.MoulinBlock.Proof.Program.Listing
/-! # The values that a placement hands to a program -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinBlock.Prog
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout
open Refine.MoulinBlock.Prog.Pl (add_is mul_is sub_is div_is rem_is sizes lines_val outer_val attempt_signs
  noise_masks_val unmet_val no_tn at_try setsOf_eq tryRows)
open _root_.MoulinUnaided.Proof.Placing (nth_facts)
variable [moulin_unaided.Ext] {k : Kind} {V : View} {R : Run} {p : program.Program} {pl : placement.Placement}

theorem sets_try {a j : ℕ} (h : a < 238) (hj : j < 3) : setsOf[1 + 3 * a + j]? =
    [(1, 3201, fun _ => RowId.gate (tn a)), (1, 120, fun _ => .cell (tn a)), (256, 3, fun r => .digit (tn a) (.ofNat _ r))][j]? := by
  simp only [setsOf]
  rw [show 1 + 3 * a + j = 3 * a + j + 1 by omega, List.cons_append, List.getElem?_cons_succ,
    List.getElem?_append_left (by rw [flatMap_len _ (c := 3) fun _ => rfl]; omega), flatMap_get _ (c := 3) (fun _ => rfl) h hj]
/-- The slot of the copies that mask n of attempt a's test row meets. -/
def copySpot (a n : ℕ) : ℕ := 16384 * (3 * ((a + 3) / 12 / 6) + n % 3) + (1363 * ((a + 3) % 12) + n / 3)
theorem copy_slot_spec (hk : k = .block) {S : mac.Placed} {a : ℕ} (ha : a < 238) (h : Sited k S 1 3201 fun _ => .gate (tn a))
    {g n : Usize} (hg : g.val = 6) (hn : n.val < 2816) : placement.copy_slot S g n ⦃ x => x.val = copySpot a n ⦄ := by
  unfold placement.copy_slot copySpot
  refine spec_bind (place_spec hk h (r := 0#usize) (by simp) (by omega)) fun v hv => ?_
  have hv : v.val = 16384 * ((a + 3) / 12) + (1363 * ((a + 3) % 12) + n.val / 3) := by
    subst hk; rw [hv]; simp only [Kind.rowAt, Tn.start, no_tn ha, Kind.c]; omega
  have low : 1363 * ((a + 3) % 12) + n.val / 3 < 16384 := by omega
  refine spec_bind (div_is slots_val (by decide)) fun i hi => spec_bind (div_is hg (by decide)) fun i1 h1 => ?_
  have h1 : i1.val = (a + 3) / 12 / 6 := by rw [h1, hi, hv]; congr 1; omega
  refine spec_bind (mul_is (n := 3 * ((a + 3) / 12 / 6)) (by rw [h1, Pl.masks_val]) (by omega)) fun i2 h2 => ?_
  refine spec_bind (rem_is Pl.masks_val (by decide)) fun i3 h3 => ?_
  refine spec_bind (add_is (n := 3 * ((a + 3) / 12 / 6) + n % 3) (by rw [h2, h3]) (by omega)) fun i4 h4 => ?_
  refine spec_bind (mul_is (n := 16384 * (3 * ((a + 3) / 12 / 6) + n % 3)) (by rw [h4, slots_val]) (by omega)) fun i5 h5 => ?_
  refine spec_bind (rem_is slots_val (by decide)) fun i6 h6 => ?_
  exact add_is (by rw [h5, h6, hv, Nat.mul_add_mod, Nat.mod_eq_of_lt low]) (by omega)
theorem copyAt_spot (hk : k = .block) {a n : ℕ} (ha : a < 238) (hn : n < 2816) :
    copyAt k (copySpot a n) = some (Tn.triple (tn a), Tn.slot (tn a), .ofNat _ n) := by
  refine Pl.copyAt_eq hk ?_
  simp only [Tn.triple, Tn.slot, Fin.val_ofNat, no_tn ha, Nat.mod_eq_of_lt hn, copySpot]
  rw [Nat.mod_eq_of_lt (show (a + 3) / 12 / 6 < 4 by omega)]

/-! ## The ways to read a table -/
section Tables
variable (hk : k = .block) (h : PlacementIs k pl) (g : Good R p) (one : oneAt p = oneOf k)
include g
theorem slots_spec {s : Slice U32} {n : ℕ} {a : ℕ → ℕ} (len : s.val.length = n) (ha : ∀ i < n, s.val[i]!.val = a i)
    (lt : ∀ i < n, a i < p.wires.val) (room : Room p (n + 1)) :
    placement.Placement.slots p s ⦃ r => Listed R p r.2 (n + 1) ∧ At r.2 r.1 n a ⦄ := by
  have small : n < 2 ^ 31 := by unfold Room at room; omega
  unfold placement.Placement.slots placement.Placement.slots_loop
  refine spec_bind (push_loop (fun (w : U32) (x : ℕ) => w.val = x) (fun v : alloc.vec.Vec U32 => v.val) (fun i : Fin n => a i) _
    (by simpa using len) rfl (fun i it it' v hi e hv => ?_) fun it it' v e => ?_) fun v hv => ?_
  · simp only [placement.Placement.slots_loop.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec s i (show i.val < s.val.length from len ▸ hi)) fun x hx => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v' h' => spec.ret ⟨v', x, rfl, h', ?_⟩
    rw [hx, ← getElem!_pos s.val _ (len ▸ hi)]; exact ha i hi
  · simp only [placement.Placement.slots_loop.body, e, bind_tc_ok]; rfl
  · exact list_at g (by simpa using hv.1) (fun i hi => by simpa using hv.2 ⟨i, hi⟩ hi) lt room
include one
theorem slot_wire {a : ℕ} (ha : a < 16384 * k.cts) : a < p.wires.val := by
  have := (g.toFormed.den_base (R := R) (w := oneAt p) le_rfl).2.2
  unfold oneOf at one; omega
theorem free_wire {i : ℕ} (hi : i < k.needs) : Nat.nth k.Free i < p.wires.val :=
  slot_wire g one (nth_facts (hi.trans_le (Block.Joined.Placing.counts (k := k)).2.1)).2.1
include hk h
theorem twins_spec {first last : Usize} {n st : ℕ} (hf : first.val = st) (hl : last.val = st + n)
    (le : st + n ≤ k.blind + 2816 * k.tries) (room : Room p (2 * n + 2)) :
    placement.Placement.impl.twins pl p first last ⦃ r => Listed R p r.2 (2 * n + 2) ∧
      At r.2 r.1.val[0]! n (fun i => k.twinAt (st + i) 0) ∧ At r.2 r.1.val[1]! n fun i => k.twinAt (st + i) 1 ⦄ := by
  have len : pl.twins.val.length = k.blind + 2816 * k.tries := by simpa using congrArg List.length h.twins
  have small : n < 2 ^ 30 := by unfold Room at room; omega
  have z := sizes hk
  have cell (t) (ht : t < k.blind + 2816 * k.tries) :
      pl.twins.val[t]!.val[0]!.val = k.twinAt t 0 ∧ pl.twins.val[t]!.val[1]!.val = k.twinAt t 1 := by
    have := congrArg (·[t]?) h.twins
    simp only [List.getElem?_map, List.getElem?_range ht, Option.map_some, List.getElem?_eq_getElem (len ▸ ht)] at this
    rw [getElem!_pos pl.twins.val t (len ▸ ht)]; exact Prod.mk.inj (Option.some.inj this)
  have lt (i) (hi : i < n) (s) (hs : s < 2) : k.twinAt (st + i) s < p.wires.val := slot_wire g one (by
    have := Block.Joined.Placing.at_below (k := k) (s := .twin (st + i) s) ⟨by omega, hs⟩
    simp only [Block.Joined.Placing.Site.at] at this; omega)
  unfold placement.Placement.impl.twins placement.Placement.impl.twins_loop
  refine spec_bind (sub_is (n := n) (by omega)) fun a ha => spec_bind (sub_is (n := n) (by omega)) fun a' ha' => ?_
  refine spec_bind (index_loop _ (fun t (s : alloc.vec.Vec U32 × alloc.vec.Vec U32) => st ≤ t ∧
      nats s.1.val = (List.range (t - st)).map (fun i => k.twinAt (st + i) 0) ∧
      nats s.2.val = (List.range (t - st)).map fun i => k.twinAt (st + i) 1)
    (fun s => nats s.1.val = (List.range n).map (fun i => k.twinAt (st + i) 0) ∧
      nats s.2.val = (List.range n).map fun i => k.twinAt (st + i) 1) _ _ _ (by omega) ⟨by omega, by simp [hf, nats], by simp [hf, nats]⟩
    ?_ ?_) ?_
  · rintro t it it' ⟨l, r⟩ ht e' ⟨h0, h1, h2⟩
    have l1 := nats_len h1; have l2 := nats_len h2
    dsimp only at l1 l2 h1 h2
    simp only [placement.Placement.impl.twins_loop.body, e', bind_tc_ok]
    refine spec_bind (index_at _ (by omega)) ?_
    rintro _ rfl
    step as ⟨x, hx⟩
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun l' hl => ?_
    refine spec_bind (index_at _ (by omega)) ?_
    rintro _ rfl
    step as ⟨y, hy⟩
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun r' hr => spec.ret ⟨(l', r'), rfl, by omega, ?_, ?_⟩
    all_goals
      have c := cell t (by omega)
      rw [show t.val + 1 - st = (t.val - st) + 1 by omega, List.range_succ, List.map_append]
    · rw [← h1]; simp only [hl, nats, List.map_append, List.map_singleton, show st + (t.val - st) = t.val by omega, ← c.1, hx]
      simp
    · rw [← h2]; simp only [hr, nats, List.map_append, List.map_singleton, show st + (t.val - st) = t.val by omega, ← c.2, hy]
      simp
  · rintro it it' ⟨l, r⟩ e' ⟨-, h1, h2⟩
    simp only [placement.Placement.impl.twins_loop.body, e', bind_tc_ok]
    rw [show last.val - st = n by omega] at h1 h2
    exact spec.ret ⟨_, rfl, h1, h2⟩
  · rintro ⟨l, r⟩ ⟨h1, h2⟩
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (list_at g (by simpa using nats_len h1) (fun i hi => by simpa using nats_get h1 hi) (fun i hi => lt i hi 0 (by omega))
      (by unfold Room at room ⊢; omega)) ?_
    rintro ⟨w, p1⟩ ⟨s1, a1⟩
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (list_at s1.good (by simpa using nats_len h2) (fun i hi => by simpa using nats_get h2 hi)
      (fun i hi => (lt i hi 1 (by omega)).trans_le s1.later.wires) (s1.room (by unfold Room at room ⊢; omega))) ?_
    rintro ⟨w', p2⟩ ⟨s2, a2⟩
    exact spec.ret ⟨(s1.trans s2).weaken (by omega), a1.mono s2.later, a2⟩
theorem free_spec {a b : Usize} {n st : ℕ} (ha : a.val = st) (hb : b.val = st + n) (le : st + n ≤ k.needs) (room : Room p (n + 1)) :
    (do let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U32) pl.free ⟨a, b⟩
        placement.Placement.slots p s) ⦃ r => Listed R p r.2 (n + 1) ∧ At r.2 r.1 n fun i => Nat.nth k.Free (st + i) ⦄ := by
  have len := nats_len h.free
  refine spec_bind (range_at _ (by omega) (by omega)) fun s hs => ?_
  refine slots_spec g (by omega) (fun i hi => ?_) (fun i hi => free_wire g one (by omega)) room
  rw [hs.2 i (by omega), nats_get h.free (by omega), ha]
end Tables

variable (hk : V.k = .block) (h : PlacementIs V.k pl) (g : Good R p) (one : oneAt p = oneOf V.k)
include h in
theorem rows_spec : pl.rows = ok pl.sets := by
  refine clone_vec _ _ fun S => ?_
  show mac.Placed.Insts.CoreCloneClone.clone S = _
  have u (v) := clone_vec core.clone.CloneUsize v fun _ => rfl
  have w (v) := clone_vec core.clone.CloneU32 v fun _ => rfl
  simp only [mac.Placed.Insts.CoreCloneClone.clone, mac.Stacks.Insts.CoreCloneClone.clone, u, w, Std.lift, bind_tc_ok]
include hk h in
theorem copies_spec : placement.Placement.impl.copies pl ⦃ y =>
    nats y.1.val = (copies V.k).map (fun x => V.k.address (.mask (.copy x.1 x.2.1 x.2.2))) ∧
      nats y.2.val = (copies V.k).map (·.2.2.val) ⦄ := by
  have len := nats_len h.met
  have z := sizes hk; have hc := h.copies; have sv := slots_val; have unmet := unmet_val
  unfold placement.Placement.impl.copies placement.Placement.impl.copies_loop
  refine index_loop _ (fun t (s : alloc.vec.Vec U32 × alloc.vec.Vec Usize) =>
      nats s.1.val = ((List.range t).filterMap (copyAt V.k)).map (fun x => V.k.address (.mask (.copy x.1 x.2.1 x.2.2))) ∧
      nats s.2.val = ((List.range t).filterMap (copyAt V.k)).map (·.2.2.val)) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro t it it' ⟨l, r⟩ ht e ⟨h1, h2⟩
    have ht : t.val < pl.met.val.length := by simpa using ht
    have few : ((List.range t.val).filterMap (copyAt V.k)).length ≤ t.val := (List.length_filterMap_le _ _).trans (by simp)
    have l1 := congrArg List.length h1; have l2 := congrArg List.length h2
    simp only [nats, List.length_map] at l1 l2
    have m := nats_get h.met (len ▸ ht)
    dsimp only at h1 h2
    simp only [placement.Placement.impl.copies_loop.body, e, bind_tc_ok]
    refine spec_bind (index_at _ ht) ?_
    rintro _ rfl
    rw [List.range_succ, List.filterMap_append]
    rcases e' : copyAt V.k t.val with _ | x
    · have : pl.met.val[t.val]! = placement.UNMET := UScalar.eq_of_val_eq (by rw [m, e', unmet]; rfl)
      simp only [this, bne_self_eq_false, Bool.false_eq_true, if_false]
      exact spec.ret ⟨_, rfl, by simpa [e'] using h1, by simpa [e'] using h2⟩
    · rw [e'] at m
      have := x.2.2.2
      have ne : (pl.met.val[t.val]! != placement.UNMET) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro z; rw [z, unmet] at m; simp only [Option.elim, U32.max_eq] at m; omega
      simp only [ne, if_true]
      step as ⟨i2, h3⟩
      rw [sv] at h3
      step as ⟨i3, h4⟩
      refine spec_bind (slot_spec (by omega)) fun w hw => ?_
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun l' hl => ?_
      refine spec_bind (index_at _ ht) ?_
      rintro _ rfl
      simp only [Std.lift, bind_tc_ok]
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun r' hr => spec.ret ⟨(l', r'), rfl, ?_, ?_⟩
      · have := (Pl.copyAt_some e').2
        have ad : V.k.address (.mask (.copy x.1 x.2.1 x.2.2)) = w.val := by
          show 16384 * (V.k.copies + 3 * x.1.val + x.2.2.val % 3) + (1363 * x.2.1.val + x.2.2.val / 3) = _
          rw [hw, h4, h3, hc]; omega
        rw [List.map_append, ← h1]; simp [hl, nats, e', ad]
      · rw [List.map_append, ← h2]; simp only [hr, nats, List.map_append, List.map_singleton, castSize, m]; simp [e']
  · rintro it it' ⟨l, r⟩ e ⟨h1, h2⟩
    simp only [placement.Placement.impl.copies_loop.body, e, bind_tc_ok]
    rw [show (alloc.vec.Vec.len pl.met).val = pl.met.val.length by simp, len] at h1 h2
    exact spec.ret ⟨_, rfl, h1, h2⟩
include hk h in
/-- The copies that masks j, j + 3 and so on of an attempt's test row meet lie in a row. -/
theorem first_copy_spec {a j : Usize} (ha : a.val < 238) (hj : j.val < 3) : pl.first_copy a j ⦃ f =>
    ∀ t, j.val + 3 * t < 2816 →
      (copies V.k)[f.val + t]? = some (Tn.triple (tn a), Tn.slot (tn a), .ofNat _ (j.val + 3 * t)) ⦄ := by
  have len : pl.met.val.length = 16384 * 12 := nats_len h.met
  have run (t) (ht : j.val + 3 * t < 2816) : copyAt V.k (copySpot a j + t) =
      some (Tn.triple (tn a), Tn.slot (tn a), .ofNat _ (j.val + 3 * t)) := by
    rw [← copyAt_spot hk ha ht]; congr 1; unfold copySpot; omega
  unfold placement.Placement.first_copy
  refine spec_bind (mul_is (n := 3 * a) rfl (by omega)) fun i hi => spec_bind (add_is (n := 1 + 3 * a) (by rw [hi]; rfl) (by omega)) fun i1 h1 => ?_
  obtain ⟨lt, site, -⟩ := forall₂_get h.sets (j := i1.val) (y := (1, 3201, fun _ => .gate (tn a))) (by rw [h1]; exact sets_try (j := 0) ha (by omega))
  refine spec_bind (index_at _ lt) ?_
  rintro _ rfl
  refine spec_bind (copy_slot_spec hk ha site h.group (by omega)) fun i2 h2 => ?_
  have low (t) (ht : j.val + 3 * t < 2816) : copySpot a j + t < 16384 * 12 := by unfold copySpot; omega
  have low0 := low 0 (by omega)
  refine spec_bind (index_at _ (by rw [h.numbers.1]; omega)) ?_
  rintro _ rfl
  refine spec.ret fun t ht => ?_
  rw [castSize, h.numbers.2 _ (by omega) (by rw [h2, ← Nat.add_zero (copySpot _ _), run 0 (by omega)]; rfl), h2,
    ← filterMap_run _ t fun s hs => by rw [run s (by omega)]; rfl]
  exact filterMap_get _ (run t ht) (low t ht)
include hk h g one
theorem mac_masks_spec (room : Room p 2947) : pl.mac_masks p ⦃ y => Listed R p y.2 2947 ∧
    Names V y.2 y.1 2946 fun i => .plain (.inl (.inr (.inr (.ofNat _ (i / 3), .ofNat _ i)))) ⦄ := by
  have z := sizes hk
  have len := nats_len h.plain
  unfold placement.Placement.mac_masks
  refine spec_mono (slots_spec g (n := 2946) (a := Nat.nth V.k.Empty) (by simpa [len] using z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun i hi => by simpa using nats_get h.plain (by omega)) (fun i hi => slot_wire g one ?_) room) fun y hy =>
    ⟨hy.1, hy.2.congr fun t ht => ?_, fun _ _ => .inr (.inl ⟨_, rfl⟩)⟩
  · have := (nth_facts (i := i) ((by omega : _ < V.k.plains).trans_le (Block.Joined.Placing.counts (k := V.k)).1)).2.1
    omega
  · show _ = Nat.nth V.k.Empty (if V.k = .keygen then _ else if V.k = .reshare then 2949 + 3 * (t / 3 % 982) + t % 3 - 2943
      else 2949 + 3 * (t / 3 % 982) + t % 3 - 2949)
    rw [if_neg (by simp [hk]), if_neg (by simp [hk])]
    exact congrArg _ (by omega)
theorem line_sources_spec (room : Room p 4953954) :
    pl.line_sources p ⦃ y => Listed R p y.2 4953954 ∧ FreeAt V y.2 y.1 4953953 0 ⦄ := by
  have z := sizes hk
  have len := nats_len h.free
  unfold placement.Placement.line_sources
  refine spec_bind (h.profile ▸ outer_val) fun i hi => ?_
  step as ⟨s, hs⟩
  refine slots_spec g (by simp [hs]; omega) (fun t ht => ?_) (fun i hi => free_wire g one (by omega)) room
  rw [Nat.zero_add, ← nats_get h.free (show t < V.k.needs by omega), hs]
  simp only [List.getElem!_eq_getElem?_getD, List.slice, List.drop_zero, List.getElem?_take, hi, Nat.sub_zero, if_pos ht]
theorem entry_masks_spec (room : Room p 1340802) : pl.entry_masks p ⦃ y => Listed R p y.2 1340802 ∧
    Names V y.2 y.1.val[0]! 670400 (fun l => .mask (.left (.line (.ofNat _ l)))) ∧
    Names V y.2 y.1.val[1]! 670400 fun l => .mask (.right (.line (.ofNat _ l))) ⦄ := by
  have z := sizes hk
  have no (t) (ht : t < 670400) : 0 + t = Factors.no (.line (.ofNat _ t)) := by
    rw [Nat.zero_add]; exact (Nat.mod_eq_of_lt ht).symm
  unfold placement.Placement.entry_masks
  refine spec_bind (h.profile ▸ lines_val) fun i hi => ?_
  exact spec_mono (twins_spec hk h g one (st := 0) (n := 670400) rfl hi (by omega) room) fun y hy =>
    ⟨hy.1, ⟨hy.2.1.congr fun t ht => by rw [no t ht]; rfl, fun _ _ => hk⟩, hy.2.2.congr fun t ht => by rw [no t ht]; rfl, fun _ _ => hk⟩
theorem last_signs_spec (room : Room p 1340418) : pl.last_signs p ⦃ y => Listed R p y.2 1340418 ∧
    Names V y.2 y.1.val[0]! 670208 (fun v => .sign (.sg (.ofNat _ v))) ∧
    Names V y.2 y.1.val[1]! 670208 fun v => .mask (.sg (.ofNat _ v)) ⦄ := by
  have z := sizes hk
  have len : pl.twins.val.length = V.k.blind + 2816 * V.k.tries := by simpa using congrArg List.length h.twins
  unfold placement.Placement.last_signs
  refine spec_bind (h.profile ▸ lines_val) fun i hi => ?_
  refine spec_mono (twins_spec hk h g one (st := 670400) (n := 670208) hi (by simp [len]; omega) (by omega) room) fun y hy =>
    ⟨hy.1, ⟨hy.2.1.congr fun t ht => ?_, fun _ _ => hk⟩, hy.2.2.congr fun t ht => ?_, fun _ _ => hk⟩
  all_goals
    simp only [Kind.address, Kind.fixed, Option.getD_some, Fin.val_ofNat]
    congr 1; omega
variable {a : Usize}
theorem attempt_free (ha : a.val < 238) {first count : Usize} (hf : first.val + count.val ≤ 1929)
    (room : Room p (count.val + 1)) : pl.attempt_bits p a first count ⦃ y => Listed R p y.2 (count.val + 1) ∧
      FreeAt V y.2 y.1 count.val (tryAt (tn a) + first.val) ⦄ := by
  have z := sizes hk
  unfold placement.Placement.attempt_bits
  refine spec_bind (h.profile ▸ outer_val) fun i hi => spec_bind attempt_signs fun i1 h1 => ?_
  refine spec_bind (add_is (n := 1929) (by rw [h1, noise_masks_val]) (by decide)) fun i2 h2 => ?_
  refine spec_bind (mul_is (n := 1929 * a) (by rw [h2]) (by omega)) fun i3 h3 => ?_
  refine spec_bind (add_is (n := tryAt (tn a)) (by rw [hi, h3, tryAt, no_tn ha]) (by rw [tryAt, no_tn ha]; omega)) fun i4 h4 => ?_
  have t : tryAt (tn a) = 4953953 + 1929 * a := by rw [tryAt, no_tn ha]
  refine spec_bind (add_is (n := tryAt (tn a) + first) (by rw [h4]) (by omega)) fun s hs => ?_
  refine spec_bind (add_is (n := tryAt (tn a) + first + count) (by rw [hs]) (by omega)) fun e he => ?_
  exact free_spec hk h g one hs he (by omega) room
theorem attempt_bits_spec (ha : a.val < 238) {first count : Usize} (hf : first.val + count.val ≤ 764)
    (room : Room p (count.val + 1)) : pl.attempt_bits p a first count ⦃ y => Listed R p y.2 (count.val + 1) ∧
      FreeAt V y.2 y.1 count.val (tryAt (tn a) + first.val) ⦄ := attempt_free hk h g one ha (by omega) room
theorem noise_masks_spec (ha : a.val < 238) (room : Room p 1166) :
    pl.noise_masks p a ⦃ y => Listed R p y.2 1166 ∧ FreeAt V y.2 y.1 1165 (tryAt (tn a) + 764) ⦄ := by
  unfold placement.Placement.noise_masks
  refine spec_bind attempt_signs fun i hi => ?_
  have := attempt_free (count := gadgets.NOISE_MASKS) hk h g one ha (first := i) (by rw [hi, noise_masks_val]) (by rw [noise_masks_val]; exact room)
  rwa [hi, noise_masks_val] at this
end Refine.MoulinBlock.Prog
