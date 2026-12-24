import Refine.MoulinUnaided.Proof.Program.Listing
/-! # The values that a placement hands to a program -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
variable [Ext] {k : Kind} {V : View} {R : Run} {p : program.Program} {pl : placement.Placement}

/-! ## Lists -/
theorem flatMap_len {α : Type} (f : ℕ → List α) {c : ℕ} (hc : ∀ a, (f a).length = c) (m : ℕ) :
    ((List.range m).flatMap f).length = c * m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hc, Nat.mul_succ]
theorem flatMap_get {α : Type} (f : ℕ → List α) {c : ℕ} (hc : ∀ a, (f a).length = c) {m a j : ℕ} (ha : a < m) (hj : j < c) :
    ((List.range m).flatMap f)[c * a + j]? = (f a)[j]? := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt ha
  rw [show a + d + 1 = (a + 1) + d by omega, List.range_add, List.flatMap_append, List.range_succ, List.flatMap_append,
    List.getElem?_append_left (by simp [flatMap_len f hc, hc]; omega), List.getElem?_append_right (by simp [flatMap_len f hc])]
  simp [flatMap_len f hc]
theorem forall₂_get {α β : Type} [Inhabited α] {Q : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ Q l l') {j : ℕ} {y : β}
    (hj : l'[j]? = some y) : j < l.length ∧ Q l[j]! y := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  have hl := h.length_eq ▸ lt
  exact ⟨hl, by rw [getElem!_pos l j hl]; exact (List.forall₂_iff_get.1 h).2 j hl lt⟩
theorem nats_some {v : alloc.vec.Vec Usize} {L : List ℕ} (h : nats v.val = L) {i : Usize} {a : ℕ} (e : L[i.val]? = some a) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v i ⦃ x => x.val = a ⦄ := by
  subst h
  simp only [nats, List.getElem?_map, Option.map_eq_some_iff] at e
  obtain ⟨y, e, rfl⟩ := e
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact spec_mono (index_at v lt) fun x h => by rw [h, getElem!_pos v.val _ lt]
theorem range_at (v : alloc.vec.Vec U32) {a b : Usize} (h : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U32) v ⟨a, b⟩ ⦃ s =>
      s.val.length = b.val - a.val ∧ ∀ i < b.val - a.val, s.val[i]! = v.val[a.val + i]! ⦄ := by
  step as ⟨s, hs, hl⟩
  refine ⟨by simpa using hl, fun i hi => ?_⟩
  rw [hs, List.slice]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, if_pos hi]
theorem filterMap_get {α : Type} (f : ℕ → Option α) {b N : ℕ} {y : α} (h : f b = some y) (hb : b < N) :
    ((List.range N).filterMap f)[((List.range b).filterMap f).length]? = some y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hb
  rw [show b + d + 1 = (b + 1) + d by omega, List.range_add, List.filterMap_append, List.range_succ, List.filterMap_append]
  simp [h]
theorem filterMap_run {α : Type} (f : ℕ → Option α) {a : ℕ} : ∀ t, (∀ s < t, (f (a + s)).isSome) →
    ((List.range (a + t)).filterMap f).length = ((List.range a).filterMap f).length + t
  | 0, _ => rfl
  | t + 1, h => by
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (h t (by omega))
    rw [← Nat.add_assoc, List.range_succ, List.filterMap_append, List.length_append, filterMap_run f t fun s hs => h s (by omega)]
    simp [e, Nat.add_assoc]
theorem clone_vec {α : Type} (i : core.clone.Clone α) (v : alloc.vec.Vec α) (h : ∀ x, i.clone x = ok x) :
    alloc.vec.CloneVec.clone i v = ok v := by
  obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (s := v.slice) (clone := i.clone) fun x _ => h x)
  simp [alloc.vec.CloneVec.clone, e, ← h]

/-! ## Numbers of the model -/
theorem batch_of (h : 0 < k.blocks) : ∃ nb, k = .batch nb := by cases k <;> simp_all [Kind.blocks]
theorem tn_no {a : ℕ} (h : a < 32) : Tn.no (tn a) = a := by simp only [Tn.no, tn, Fin.val_ofNat]; omega
theorem blocks_le (hk : k.Valid) : k.blocks ≤ 8 := by cases k <;> simp_all [Kind.blocks, Kind.Valid]
theorem block_of {b : ℕ} (hk : k.Valid) (h : b < k.blocks) : k.Block (.ofNat 8 b) := by
  have := blocks_le hk
  obtain ⟨nb, rfl⟩ := batch_of (k := k) (by omega)
  exact ⟨nb, rfl, by rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h⟩
theorem tn_uses {a : ℕ} (hk : k.Valid) (h : a < 4 * k.blocks) : k.Block (tn a).1 := block_of hk (by omega)
theorem spotNo_at (i : Fin 5895) : spotNo (spotAt i) = i := by
  unfold spotAt
  split_ifs <;> exact Fin.ext (by simp only [spotNo, Fin.val_ofNat]; omega)
theorem tritNo_at {i : ℕ} (h : i < 5632) : tritNo (tritAt i) = i := by
  unfold tritNo tritAt
  split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.val_ofNat] <;> omega
theorem block_val : moulin_core.dist.BLOCK ⦃ r => r.val = 11264 ⦄ := by
  unfold moulin_core.dist.BLOCK moulin_core.hadamard.ORDER moulin_core.hadamard.PALEY moulin_core.hadamard.SYLVESTER
  step*
theorem attempts_val : moulin_core.dist.ATTEMPTS ⦃ r => r.val = 4 ⦄ := by
  unfold moulin_core.dist.ATTEMPTS
  refine spec_bind block_val fun i hi => ?_
  have : moulin_core.dist.COORDINATES.val = 2816 := by unfold moulin_core.dist.COORDINATES; rfl
  step as ⟨j, hj⟩
  rw [hj, hi, this]
theorem with_macs_val : placement.KEY_WITH_MACS ⦃ r => r.val = 5895 ⦄ := by
  unfold placement.KEY_WITH_MACS placement.KEY_VECTOR
  step*
theorem copyAt_some {a : ℕ} {x} (h : copyAt k a = some x) :
    (Mask.copy x.1 x.2).Uses k ∧ 16384 * (x.2.val % 3) + (1363 * x.1.val + x.2.val / 3) = a := by
  unfold copyAt at h
  split at h
  · rename_i e; obtain rfl := Option.some.inj h; exact e.choose_spec
  · cases h
theorem copy_inj {s s' x x' : ℕ} (h1 : s < 12) (h2 : s' < 12) (h3 : x < 2816) (h4 : x' < 2816)
    (e : 16384 * (x % 3) + (1363 * s + x / 3) = 16384 * (x' % 3) + (1363 * s' + x' / 3)) : s = s' ∧ x = x' := by
  obtain ⟨a, b⟩ := MoulinUnaided.Proof.Placing.two (m := 16384) (by omega) (by omega) e
  obtain ⟨c, d⟩ := MoulinUnaided.Proof.Placing.two (m := 1363) (by omega) (by omega) b
  omega
theorem copyAt_eq {σ : Fin 12} {x : Fin 2816} (h : (Mask.copy σ x).Uses k) {a : ℕ}
    (e : 16384 * (x.val % 3) + (1363 * σ.val + x.val / 3) = a) : copyAt k a = some (σ, x) := by
  rcases f : copyAt k a with _ | ⟨s, y⟩
  · unfold copyAt at f
    split at f
    · cases f
    · rename_i n; exact absurd ⟨(σ, x), h, e⟩ n
  · obtain ⟨a, b⟩ := copy_inj s.2 σ.2 y.2 x.2 ((copyAt_some f).2.trans e.symm)
    rw [Fin.ext a, Fin.ext b]

/-! ## The four ways to read a table -/
section Tables
variable (hk : k.Valid) (h : PlacementIs k pl) (g : Good R p) (one : oneAt p = oneOf k)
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
include hk one
theorem slot_wire {a : ℕ} (ha : a < 16384 * k.cts) : a < p.wires.val := by
  have := (g.toFormed.den_base (R := R) (w := oneAt p) le_rfl).2.2
  unfold oneOf at one; omega
include h
theorem plain_spec {first count : Usize} {n : ℕ} (hn : count.val = n) (hf : first.val + n ≤ k.plains) (room : Room p (n + 1)) :
    placement.Placement.impl.plain pl p first count ⦃ r => Listed R p r.2 (n + 1) ∧
      At r.2 r.1 n fun i => Nat.nth k.Empty (first.val + i) ⦄ := by
  have len := nats_len h.plain
  unfold placement.Placement.impl.plain
  step as ⟨e, he⟩
  refine spec_bind (range_at _ (by omega) (by omega)) fun s hs => ?_
  refine slots_spec g (by omega) (fun i hi => ?_) (fun i hi => slot_wire hk g one ?_) room
  · rw [hs.2 i (by omega), nats_get h.plain (by omega)]
  · have := (MoulinUnaided.Proof.Placing.nth_facts (i := first.val + i) ((by omega : _ < k.plains).trans_le (MoulinUnaided.Proof.Placing.counts hk).1)).2.1
    unfold Kind.cts; omega
theorem free_spec {region first count : Usize} {n st : ℕ} (hn : count.val = n) (hr : (freeStarts k)[region.val]? = some st)
    (hf : st + first.val + n ≤ k.needs) (room : Room p (n + 1)) :
    placement.Placement.impl.free pl p region first count ⦃ r => Listed R p r.2 (n + 1) ∧
      At r.2 r.1 n fun i => Nat.nth k.Free (st + first.val + i) ⦄ := by
  have len := nats_len h.free
  have need : MoulinUnaided.Proof.Placing.needs k = k.needs := by cases k <;> simp only [MoulinUnaided.Proof.Placing.needs, Kind.needs]; omega
  unfold placement.Placement.impl.free
  refine spec_bind (nats_some h.free_starts hr) fun a ha => ?_
  step as ⟨b, hb⟩
  step as ⟨e, he⟩
  refine spec_bind (range_at _ (by omega) (by omega)) fun s hs => ?_
  refine slots_spec g (by omega) (fun i hi => ?_) (fun i hi => slot_wire hk g one ?_) room
  · rw [hs.2 i (by omega), nats_get h.free (by omega), hb, ha]
  · exact (MoulinUnaided.Proof.Placing.nth_facts (i := st + first.val + i) ((by omega : _ < MoulinUnaided.Proof.Placing.needs k).trans_le (MoulinUnaided.Proof.Placing.counts hk).2.1)).2.1
theorem twins_spec {region count : Usize} {n st : ℕ} (hn : count.val = n) (hr : (twinStarts k)[region.val]? = some st)
    (hf : st + n ≤ k.blind + 11264 * k.blocks) (room : Room p (2 * n + 2)) :
    placement.Placement.impl.twins pl p region count ⦃ r => Listed R p r.2 (2 * n + 2) ∧
      At r.2 r.1.val[0]! n (fun i => k.twinAt (st + i) 0) ∧ At r.2 r.1.val[1]! n fun i => k.twinAt (st + i) 1 ⦄ := by
  have len : pl.twins.val.length = k.blind + 11264 * k.blocks := by simpa using congrArg List.length h.twins
  have small : n < 2 ^ 30 := by unfold Room at room; omega
  have cell (t) (ht : t < k.blind + 11264 * k.blocks) :
      pl.twins.val[t]!.val[0]!.val = k.twinAt t 0 ∧ pl.twins.val[t]!.val[1]!.val = k.twinAt t 1 := by
    have := congrArg (·[t]?) h.twins
    simp only [List.getElem?_map, List.getElem?_range ht, Option.map_some, List.getElem?_eq_getElem (len ▸ ht)] at this
    rw [getElem!_pos pl.twins.val t (len ▸ ht)]; exact Prod.mk.inj (Option.some.inj this)
  have lt (i) (hi : i < n) (s) (hs : s < 2) : k.twinAt (st + i) s < p.wires.val := slot_wire hk g one (by
    have := MoulinUnaided.Proof.Placing.at_below hk (s := .twin (st + i) s) ⟨by omega, hs⟩
    unfold Kind.cts; simp only [MoulinUnaided.Proof.Placing.Site.at] at this; omega)
  unfold placement.Placement.impl.twins placement.Placement.impl.twins_loop
  refine spec_bind (nats_some h.twin_starts hr) fun a ha => ?_
  refine spec_bind (nats_some h.twin_starts hr) fun a' ha' => ?_
  step as ⟨e, he⟩
  refine spec_bind (index_loop _ (fun t (s : alloc.vec.Vec U32 × alloc.vec.Vec U32) => st ≤ t ∧
      nats s.1.val = (List.range (t - st)).map (fun i => k.twinAt (st + i) 0) ∧
      nats s.2.val = (List.range (t - st)).map fun i => k.twinAt (st + i) 1)
    (fun s => nats s.1.val = (List.range n).map (fun i => k.twinAt (st + i) 0) ∧
      nats s.2.val = (List.range n).map fun i => k.twinAt (st + i) 1) _ _ _ (by omega) ⟨by omega, by simp [ha, nats], by simp [ha, nats]⟩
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
    rw [show e.val - st = n by omega] at h1 h2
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
end Tables

theorem free_block {nb b : ℕ} (h : b < nb) : (freeStarts (.batch nb))[b]? = some (21 * 11264 * b) := by
  simp only [freeStarts]; rw [List.getElem?_append_left (by simpa using h)]; simp [h]
theorem free_try {nb a j : ℕ} (h : a < 4 * nb) (hj : j < 2) :
    (freeStarts (.batch nb))[nb + 2 * a + j]? = some (21 * 11264 * nb + 1929 * a + 764 * j) := by
  simp only [freeStarts]
  rw [List.getElem?_append_right (by simp; omega), List.length_map, List.length_range, show nb + 2 * a + j - nb = 2 * a + j by omega,
    flatMap_get _ (c := 2) (fun _ => rfl) h hj]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals rfl
theorem twin_block {nb b : ℕ} (h : b < 2 * nb) : (twinStarts (.batch nb))[b]? = some (11264 * b) := by
  simp [twinStarts, h]
theorem sets_try {nb a j : ℕ} (h : a < 4 * nb) (hj : j < 3) : (setsOf (.batch nb))[1 + 3 * a + j]? =
    [(1, 3201, fun _ => RowId.gate (tn a)), (1, 120, fun _ => .cell (tn a)), (256, 3, fun r => .digit (tn a) (.ofNat _ r))][j]? := by
  simp only [setsOf]
  rw [show 1 + 3 * a + j = 3 * a + j + 1 by omega, List.cons_append, List.getElem?_cons_succ,
    List.getElem?_append_left (by rw [flatMap_len _ (c := 3) fun _ => rfl]; omega), flatMap_get _ (c := 3) (fun _ => rfl) h hj]

variable (hk : V.k.Valid) (h : PlacementIs V.k pl) (g : Good R p) (one : oneAt p = oneOf V.k)
include h in
theorem rows_spec : pl.rows = ok pl.sets := by
  refine clone_vec _ _ fun S => ?_
  show mac.Placed.Insts.CoreCloneClone.clone S = _
  have u (v) := clone_vec core.clone.CloneUsize v fun _ => rfl
  have w (v) := clone_vec core.clone.CloneU32 v fun _ => rfl
  simp only [mac.Placed.Insts.CoreCloneClone.clone, mac.Stacks.Insts.CoreCloneClone.clone, u, w, Std.lift, bind_tc_ok]
include h in
theorem attempts_spec : pl.attempts ⦃ a => a.val = 4 * V.k.blocks ⦄ := spec.ret h.laid.attempts
include hk h in
theorem copies_spec : placement.Placement.impl.copies pl ⦃ y =>
    nats y.1.val = (copies V.k).map (fun x => V.k.address (.mask (.copy x.1 x.2))) ∧ nats y.2.val = (copies V.k).map (·.2.val) ⦄ := by
  have len := nats_len h.met
  have small : pl.met.val.length ≤ 16384 * 3 := by rw [len]; split <;> omega
  have all : (List.range pl.met.val.length).filterMap (copyAt V.k) = copies V.k := by
    rw [len]
    split
    · refine (List.filterMap_eq_nil_iff.2 fun a _ => ?_).symm
      rcases e : copyAt V.k a with _ | x
      · rfl
      · obtain ⟨i, hi, -⟩ := (copyAt_some e).1
        have := MoulinUnaided.Proof.Placing.block_lt hi; omega
    · rfl
  have c := copies_small hk; have hc := h.copies; have sv := slots_val
  have unmet : placement.UNMET.val = U32.max := by unfold placement.UNMET; simp [U32.rMax, U32.max_eq]
  unfold placement.Placement.impl.copies placement.Placement.impl.copies_loop
  refine index_loop _ (fun t (s : alloc.vec.Vec U32 × alloc.vec.Vec Usize) =>
      nats s.1.val = ((List.range t).filterMap (copyAt V.k)).map (fun x => V.k.address (.mask (.copy x.1 x.2))) ∧
      nats s.2.val = ((List.range t).filterMap (copyAt V.k)).map (·.2.val)) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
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
      have := x.2.2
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
      · have := (copyAt_some e').2
        have ad : V.k.address (.mask (.copy x.1 x.2)) = w.val := by
          show 16384 * (V.k.copies + x.2.val % 3) + (1363 * x.1.val + x.2.val / 3) = _
          rw [hw, h4, h3, hc]; omega
        rw [List.map_append, ← h1]; simp [hl, nats, e', ad]
      · rw [List.map_append, ← h2]; simp only [hr, nats, List.map_append, List.map_singleton, castSize, m]; simp [e']
  · rintro it it' ⟨l, r⟩ e ⟨h1, h2⟩
    simp only [placement.Placement.impl.copies_loop.body, e, bind_tc_ok]
    rw [show (alloc.vec.Vec.len pl.met).val = pl.met.val.length by simp, all] at h1 h2
    exact spec.ret ⟨_, rfl, h1, h2⟩
include hk h in
/-- The copies that masks j, j + 3 and so on of an attempt's test row meet lie in a row. -/
theorem first_copy_spec {a j : Usize} (ha : a.val < 4 * V.k.blocks) (hj : j.val < 3) : pl.first_copy a j ⦃ f =>
    ∀ t, j.val + 3 * t < 2816 → (copies V.k)[f.val + t]? = some (Tn.slot (tn a), .ofNat _ (j.val + 3 * t)) ⦄ := by
  have b8 := blocks_le hk
  obtain ⟨nb, e⟩ := batch_of (k := V.k) (by omega)
  have hb : V.k.blocks = nb := by rw [e]; rfl
  have len : pl.met.val.length = 16384 * 3 := by rw [nats_len h.met, if_neg (by omega)]
  have sv := slots_val
  have uses (x : Fin 2816) : (Mask.copy (Tn.slot (tn a)) x).Uses V.k := ⟨tn a, tn_uses hk ha, rfl⟩
  have σ : (Tn.slot (tn a)).val = (a.val + 3) % 12 := by rw [Tn.slot, Fin.val_ofNat, Ord.tn_no (by omega)]
  have run (t) (ht : j.val + 3 * t < 2816) : copyAt V.k (16384 * j.val + 1363 * ((a.val + 3) % 12) + t) =
      some (Tn.slot (tn a), .ofNat _ (j.val + 3 * t)) := by
    refine copyAt_eq (uses _) ?_
    rw [σ, Fin.val_ofNat, Nat.mod_eq_of_lt ht]; omega
  unfold placement.Placement.first_copy
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  obtain ⟨lt, site, -⟩ := forall₂_get h.sets (j := i2.val) (y := (1, 3201, fun _ => .gate (tn a)))
    (by rw [e, h2, h1]; exact sets_try (j := 0) (hb ▸ ha) (by omega))
  refine spec_bind (index_at _ lt) ?_
  rintro _ rfl
  refine spec_bind (place_spec hk site (by simp) (by dsimp only; omega)) fun i3 h3 => ?_
  have c3 : V.k.c = 3 := by rw [e]; rfl
  have h3 : i3.val = 16384 * ((a.val + 3) / 12) + 1363 * ((a.val + 3) % 12) := by
    rw [h3, c3, Nat.div_eq_of_lt hj]; simp only [Kind.rowAt, Tn.start, Ord.tn_no (show a.val < 32 by omega), Nat.add_zero]
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  have h5 : i5.val = 16384 * j.val + 1363 * ((a.val + 3) % 12) := by rw [h5, hi, h4, sv, h3]; omega
  refine spec_bind (index_at _ (by rw [h.numbers.1]; omega)) ?_
  rintro _ rfl
  refine spec.ret fun t ht => ?_
  rw [castSize, h.numbers.2 _ (by omega) (by rw [h5, ← Nat.add_zero (_ + _), run 0 (by omega)]; rfl), h5,
    ← filterMap_run _ t fun s hs => by rw [run s (by omega)]; rfl]
  exact filterMap_get _ (run t ht) (by omega)
include hk h g one
theorem mac_masks_spec (hm : V.k ≠ .keygen) (room : Room p 2947) : pl.mac_masks p ⦃ y => Listed R p y.2 2947 ∧
    Names V y.2 y.1 2946 fun i => .plain (.inl (.inr (.inr (.ofNat _ (i / 3), .ofNat _ i)))) ⦄ := by
  have len := nats_len h.plain
  have kv : placement.KEY_VECTOR.val = 2946 := by unfold placement.KEY_VECTOR; rfl
  have two : V.k.plains = 2946 ∧ V.k ≠ .reshare ∨ V.k.plains = 2952 ∧ V.k = .reshare := by
    rcases e : V.k with _ | _ | _ <;> simp_all [Kind.plains]
  unfold placement.Placement.mac_masks
  refine spec_bind (Usize.sub_spec (by simp [kv, len]; omega)) fun i hi => ?_
  have hi : i.val = V.k.plains - 2946 := by rw [hi.1, kv, ← len]; simp
  refine spec_mono (plain_spec hk h g one kv (by omega) room) fun y hy => ⟨hy.1, hy.2.congr fun t ht => ?_, fun _ _ => .inr (.inl ⟨_, rfl⟩)⟩
  show _ = Nat.nth V.k.Empty (if V.k = .keygen then _ else if V.k = .reshare then 2949 + 3 * (t / 3 % 982) + t % 3 - 2943
    else 2949 + 3 * (t / 3 % 982) + t % 3 - 2949)
  rw [if_neg hm]
  congr 1
  rcases two with ⟨e, e'⟩ | ⟨e, e'⟩
  · rw [if_neg e']; omega
  · rw [if_pos e']; omega
theorem dealt_masks_spec (hm : V.k = .keygen) (room : Room p 5896) : pl.dealt_masks p ⦃ y => Listed R p y.2 5896 ∧
    Names V y.2 y.1 5895 fun i => V.k.base (.inl (spotAt (.ofNat _ i))) ⦄ := by
  unfold placement.Placement.dealt_masks
  refine spec_bind with_macs_val fun i hi => ?_
  refine spec_mono (plain_spec hk h g one hi (by rw [hm]; simp [Kind.plains]) room) fun y hy =>
    ⟨hy.1, hy.2.congr fun t ht => ?_, fun _ _ => by rw [hm]; exact .inl rfl⟩
  rw [hm]
  simp only [Kind.base, Kind.address, Kind.plainNo, if_true, spotNo_at, Fin.val_ofNat, Nat.mod_eq_of_lt ht]
  simp
theorem sum_masks_spec (hm : V.k.Deals) (room : Room p 7) : pl.sum_masks p ⦃ y => Listed R p y.2 7 ∧
    Names V y.2 y.1 6 fun l => V.k.base (.inr (.ofNat _ l)) ⦄ := by
  have len := nats_len h.plain
  have ds : placement.DEAL_SUMS.val = 6 := by unfold placement.DEAL_SUMS; rfl
  unfold placement.Placement.sum_masks
  refine spec_bind with_macs_val fun i hi => ?_
  rcases hm with hm | hm
  · have : alloc.vec.Vec.len pl.plain > i := by show i.val < _; rw [hi]; simp [len, hm, Kind.plains]
    rw [if_pos this]
    refine spec_bind with_macs_val fun j hj => ?_
    refine spec_mono (plain_spec hk h g one ds (by rw [hm, hj]; simp [Kind.plains]) room) fun y hy =>
      ⟨hy.1, hy.2.congr fun t ht => ?_, fun _ _ => by rw [hm]; exact .inl rfl⟩
    rw [hm, hj]
    simp only [Kind.base, Kind.address, Kind.plainNo, if_true, Fin.val_ofNat, Nat.mod_eq_of_lt ht]
  · have : ¬ alloc.vec.Vec.len pl.plain > i := by show ¬ i.val < _; rw [hi]; simp [len, hm, Kind.plains]
    rw [if_neg this]
    refine spec_mono (plain_spec hk h g one ds (by rw [hm]; simp [Kind.plains]) room) fun y hy =>
      ⟨hy.1, hy.2.congr fun t ht => ?_, fun _ _ => by rw [hm]; exact .inr (.inr ⟨rfl, _, rfl⟩)⟩
    rw [hm]
    simp [Kind.base, Kind.address, Kind.plainNo, Nat.mod_eq_of_lt ht]
theorem gram_masks_spec (hm : V.k = .keygen) (room : Room p 2818) : pl.gram_masks p ⦃ y => Listed R p y.2 2818 ∧
    Names V y.2 y.1.val[0]! 1408 (fun t => .mask (.left (.gm (.ofNat _ (t / 128)) (.ofNat _ t)))) ∧
    Names V y.2 y.1.val[1]! 1408 fun t => .mask (.right (.gm (.ofNat _ (t / 128)) (.ofNat _ t))) ⦄ := by
  have gv : placement.GRAM.val = 128 := by unfold placement.GRAM; rfl
  unfold placement.Placement.gram_masks
  step as ⟨i, hi⟩
  have no (t) (ht : t < 1408) : 0 + t = Factors.no (.gm (.ofNat _ (t / 128)) (.ofNat _ t)) := by
    simp only [Factors.no, Fin.val_ofNat]; omega
  exact spec_mono (twins_spec hk h g one (n := 1408) (st := 0) (by omega) (by rw [hm]; rfl) (by rw [hm]; decide) room) fun y hy =>
    ⟨hy.1, ⟨hy.2.1.congr fun t ht => by rw [no t ht]; rfl, fun _ _ => hm⟩, hy.2.2.congr fun t ht => by rw [no t ht]; rfl, fun _ _ => hm⟩
theorem trit_sources_spec (hm : V.k = .keygen) (room : Room p 11266) : pl.trit_sources p ⦃ y => Listed R p y.2 11266 ∧
    Names V y.2 y.1.val[0]! 5632 (fun i => .source (tritAt i)) ∧ Names V y.2 y.1.val[1]! 5632 fun i => .mask (.tw (tritAt i)) ⦄ := by
  have cv : moulin_core.dist.COORDINATES.val = 2816 := by unfold moulin_core.dist.COORDINATES; rfl
  unfold placement.Placement.trit_sources
  step as ⟨i, hi⟩
  refine spec_bind (twins_spec hk h g one (n := 5632) (st := 1408) (by omega) (by rw [hm]; rfl) (by rw [hm]; decide) room) ?_
  rintro ⟨a, p'⟩ ⟨h1, h2, h3⟩
  simp only [Std.uncurry_apply_pair]
  step as ⟨m, hm0⟩
  step as ⟨s, hs⟩
  have e0 : m = a.val[0]! := by rw [hm0]; simp
  have e1 : s = a.val[1]! := by rw [hs]; simp
  refine ⟨h1, ⟨(e1 ▸ h3).congr fun t ht => ?_, fun _ _ => hm⟩, (e0 ▸ h2).congr fun t ht => ?_, fun _ _ => hm⟩
  all_goals simp only [Kind.address, Kind.fixed, tritNo_at ht, Option.getD_some]
theorem quotient_bits_spec (hm : V.k = .keygen) (room : Room p 30721) : pl.quotient_bits p ⦃ y => Listed R p y.2 30721 ∧
    Names V y.2 y.1 30720 fun i => .sign (.qm (.ofNat _ (i / 20)) (.ofNat _ i)) ⦄ := by
  have qv : placement.QUOTIENT_BITS.val = 20 := by unfold placement.QUOTIENT_BITS; rfl
  unfold placement.Placement.quotient_bits
  step as ⟨i, hi⟩
  refine spec_mono (free_spec hk h g one (n := 30720) (st := 0) (by omega) (by rw [hm]; rfl) (by rw [hm]; decide) room) fun y hy =>
    ⟨hy.1, hy.2.congr fun t ht => ?_, fun _ _ => hm⟩
  simp only [Kind.address, Kind.fixed, Option.getD_none, Kind.signNo, Fin.val_ofNat]
  congr 1; simp; omega
theorem candidate_bits_spec (hm : V.k = .keygen) {c : Usize} (hc : c.val < 6) (room : Room p 45) :
    pl.candidate_bits p c ⦃ y => Listed R p y.2 45 ∧
      Names V y.2 y.1 44 fun j => .sign (.bit (.cand (.key ⟨c, hc⟩)) (.ofNat _ (j / 2)) (.ofNat _ j)) ⦄ := by
  have cv : moulin_core.dist.CANDIDATE_BITS.val = 44 := by unfold moulin_core.dist.CANDIDATE_BITS; rfl
  unfold placement.Placement.candidate_bits
  step as ⟨i, hi⟩
  rw [cv] at hi
  refine spec_mono (free_spec hk h g one (st := 30720) cv (by rw [hm]; rfl) (by rw [hm]; simp only [Kind.needs]; omega) room)
    fun y hy => ⟨hy.1, hy.2.congr fun t ht => ?_, fun _ _ => hm⟩
  simp only [Kind.address, Kind.fixed, Option.getD_none, Kind.signNo, Fin.val_ofNat, NumId.g]
  congr 1; omega
theorem test_masks_spec (hm : V.k = .keygen) (room : Room p 650) :
    pl.test_masks p ⦃ y => Listed R p y.2 650 ∧ FreeAt V y.2 y.1 649 30984 ⦄ :=
  spec_mono (free_spec hk h g one (n := 649) (st := 30984) (by unfold placement.KEY_TEST_MASKS; rfl) (by rw [hm]; rfl)
    (by rw [hm]; decide) room) fun y hy => ⟨hy.1, hy.2.congr fun _ _ => rfl⟩
variable {b a : Usize}
theorem entry_masks_spec (hb : b.val < V.k.blocks) (room : Room p 22530) : pl.entry_masks p b ⦃ y => Listed R p y.2 22530 ∧
    Names V y.2 y.1.val[0]! 11264 (fun g => .mask (.left (.lc (.ofNat _ b) (.ofNat _ g)))) ∧
    Names V y.2 y.1.val[1]! 11264 fun g => .mask (.right (.lc (.ofNat _ b) (.ofNat _ g))) ⦄ := by
  have b8 := blocks_le hk
  obtain ⟨nb, e⟩ := batch_of (k := V.k) (by omega)
  have hn : V.k.blocks = nb := by rw [e]; rfl
  have no (t) (ht : t < 11264) : 11264 * b.val + t = Factors.no (.lc (.ofNat _ b) (.ofNat _ t)) := by
    simp only [Factors.no, Fin.val_ofNat]; omega
  unfold placement.Placement.entry_masks
  refine spec_bind block_val fun i hi => ?_
  exact spec_mono (twins_spec hk h g one hi (by rw [e]; exact twin_block (by omega)) (by omega) room) fun y hy =>
    ⟨hy.1, ⟨hy.2.1.congr fun t ht => by rw [no t ht]; rfl, fun _ _ => block_of hk hb⟩,
      hy.2.2.congr fun t ht => by rw [no t ht]; rfl, fun _ _ => block_of hk hb⟩
omit g one in
theorem blocks_then {β : Type} {f : Usize → Result β} {Q : β → Prop} (hf : ∀ x : Usize, x.val = V.k.blocks → f x ⦃ y => Q y ⦄) :
    (do let i ← pl.attempts; let i1 ← moulin_core.dist.ATTEMPTS; let i2 ← i / i1; f i2) ⦃ y => Q y ⦄ := by
  refine spec_bind (attempts_spec h) fun i hi => spec_bind attempts_val fun j hj => ?_
  step as ⟨x, hx⟩
  exact hf x (by rw [hx, hi, hj]; omega)
theorem last_signs_spec (hb : b.val < V.k.blocks) (room : Room p 22530) : pl.last_signs p b ⦃ y => Listed R p y.2 22530 ∧
    Names V y.2 y.1.val[0]! 11264 (fun g => .sign (.sg (.ofNat _ b) (.ofNat _ g))) ∧
    Names V y.2 y.1.val[1]! 11264 fun g => .mask (.sg (.ofNat _ b) (.ofNat _ g)) ⦄ := by
  have b8 := blocks_le hk
  obtain ⟨nb, e⟩ := batch_of (k := V.k) (by omega)
  have hn : V.k.blocks = nb := by rw [e]; rfl
  have bl : V.k.blind = 11264 * nb := by rw [e]; rfl
  unfold placement.Placement.last_signs
  refine blocks_then hk h fun x hx => ?_
  step as ⟨j, hj⟩
  refine spec_bind block_val fun i hi => ?_
  refine spec_mono (twins_spec hk h g one hi (by rw [e]; exact twin_block (by omega)) (by omega) room) fun y hy =>
    ⟨hy.1, ⟨hy.2.1.congr fun t ht => ?_, fun _ _ => block_of hk hb⟩, hy.2.2.congr fun t ht => ?_, fun _ _ => block_of hk hb⟩
  all_goals
    simp only [Kind.address, Kind.fixed, Option.getD_some, Fin.val_ofNat]
    congr 1; omega
/-- The source of sign j of entry g of block b. -/
def runSign (b j g : ℕ) : Sign :=
  if j < 14 then .e (.ofNat _ b) (.ofNat _ g) (.ofNat _ j) else .lc (.ofNat _ b) (.ofNat _ g) (.ofNat _ (j - 14))
theorem block_run_spec (hb : b.val < V.k.blocks) {j : Usize} (hj : j.val < 21) (room : Room p 11265) :
    pl.block_run p b j ⦃ y => Listed R p y.2 11265 ∧ Names V y.2 y.1 11264 fun g => .sign (runSign b j g) ⦄ := by
  have b8 := blocks_le hk
  obtain ⟨nb, e⟩ := batch_of (k := V.k) (by omega)
  have hn : V.k.blocks = nb := by rw [e]; rfl
  unfold placement.Placement.block_run
  refine spec_bind block_val fun i hi => ?_
  step as ⟨i1, h1⟩
  refine spec_bind block_val fun i2 h2 => ?_
  rw [hi] at h1
  refine spec_mono (free_spec hk h g one h2 (by rw [e]; exact free_block (hn ▸ hb)) (by rw [e]; simp only [Kind.needs]; omega) room)
    fun y hy => ⟨hy.1, hy.2.congr fun t ht => ?_, fun _ _ => by unfold runSign; split <;> exact block_of hk hb⟩
  unfold runSign
  split <;> simp only [Kind.address, Kind.fixed, Option.getD_none, Kind.signNo, Fin.val_ofNat] <;> congr 1 <;> omega
theorem attempt_bits_spec (ha : a.val < 4 * V.k.blocks) {first count : Usize} (hf : first.val + count.val ≤ 764)
    (room : Room p (count.val + 1)) : pl.attempt_bits p a first count ⦃ y => Listed R p y.2 (count.val + 1) ∧
      FreeAt V y.2 y.1 count.val (V.k.tryAt (tn a) + first.val) ⦄ := by
  have b8 := blocks_le hk
  obtain ⟨nb, e⟩ := batch_of (k := V.k) (by omega)
  have hn : V.k.blocks = nb := by rw [e]; rfl
  unfold placement.Placement.attempt_bits
  refine blocks_then hk h fun x hx => ?_
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  refine spec_mono (free_spec hk h g one rfl (by rw [e, h4, h3, hx, hn]; exact free_try (j := 0) (hn ▸ ha) (by omega))
    (by rw [e]; simp only [Kind.needs]; omega) room) fun y hy => ⟨hy.1, hy.2.congr fun t ht => ?_⟩
  rw [Kind.tryAt, Ord.tn_no (by omega), hn]; rfl
theorem noise_masks_spec (ha : a.val < 4 * V.k.blocks) (room : Room p 1166) :
    pl.noise_masks p a ⦃ y => Listed R p y.2 1166 ∧ FreeAt V y.2 y.1 1165 (V.k.tryAt (tn a) + 764) ⦄ := by
  have b8 := blocks_le hk
  obtain ⟨nb, e⟩ := batch_of (k := V.k) (by omega)
  have hn : V.k.blocks = nb := by rw [e]; rfl
  unfold placement.Placement.noise_masks
  refine blocks_then hk h fun x hx => ?_
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  refine spec_mono (free_spec hk h g one (n := 1165) (by unfold gadgets.NOISE_MASKS; rfl)
    (by rw [e, h5, h4, h3, hx, hn]; exact free_try (j := 1) (hn ▸ ha) (by omega))
    (by rw [e]; simp only [Kind.needs]; simp; omega) room) fun y hy => ⟨hy.1, hy.2.congr fun t ht => ?_⟩
  rw [Kind.tryAt, Ord.tn_no (by omega), hn]; rfl
end Refine.MoulinUnaided.Prog
