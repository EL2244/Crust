import Refine.GlazeJoined.Statement.PoolCalls
import Refine.GlazeJoined.Proof.Blocks
import Refine.MoulinUnaided.Proof.Driver
import Refine.MoulinUnaided.Proof.StoredCode
/-! # How a member's state in src/listing.rs reads, and its small calls -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeJoined.Pooled.Sn
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust moulin_mpc glaze_joined
open Refine.MoulinUnaided.Wire (Wide asks ok_bind err_bind check_eq same_spec vec_at vec_clone Ends)
open Refine.Glaze (F Four cshake stream digest two eight four fp fourOf strs text Runs Canon Holds drawF draws)
open Refine.Mldsa (read Gives)
attribute [local irreducible] Glaze.Runs

/-- The sizes of a request that is placed and built. -/
structure Sane (a : Ask) : Prop where
  (few : 2 ≤ a.set.length ∧ a.set.length ≤ 128) (up : a.set.IsChain (· < ·)) (low : ∀ i ∈ a.set, i < 128) (blocks : a.blocks ≤ 2 ^ 16)
  (per : 1 ≤ a.per ∧ a.per ≤ 2 ^ 10) (T : 2 ≤ a.T ∧ a.T ≤ a.set.length) (secret : a.secret ≤ 64) (quartets : 4 * a.quartets ≤ 2 ^ 22)
  (hash : (1 ≤ a.L.block.hash ∧ a.L.block.hash ≤ 64) ∧ 1 ≤ a.L.key.hash ∧ a.L.key.hash ≤ 64) (proof : a.L.keyProof ≤ 2 ^ 20)
theorem Sane.nodup {a} (h : Sane a) : a.set.Nodup := (List.isChain_iff_pairwise.1 h.up).imp ne_of_lt
theorem Sane.entry {a} (h : Sane a) : a.L.block.hash * a.blocks ≤ 2 ^ 22 ∧ a.entry ≤ 2 ^ 23 := by
  have := Nat.mul_le_mul h.hash.1.2 h.blocks; have := h.hash.2.2
  unfold Ask.entry; omega
theorem Sane.attempts {a} (h : Sane a) : a.blocks * a.per ≤ 4 * a.quartets := by unfold Ask.quartets; omega
structure SettingIs (a : Ask) (s : listing.Setting) : Prop where
  (set : nats s.set.val = a.set) (group : bytes s.group.val = a.group) (sn : bytes s.«name».val = a.sn) (blocks : s.blocks.val = a.blocks)
  (per : s.per_block.val = a.per) (T : s.threshold.val = a.T) (layout : LayoutIs s.layout a.L) (secret : s.secret.val = a.secret)
  (tossed : s.tossed = false)
theorem SettingIs.len {a s} (h : SettingIs a s) : s.set.val.length = a.set.length := by rw [← h.set]; simp [nats]
theorem SettingIs.at {a s} (h : SettingIs a s) {p : ℕ} (hp : p < a.set.length) : (s.set.val[p]!).val = a.set[p]! := by
  have := h.len
  simp only [← h.set, nats] at hp ⊢
  rw [getElem!_pos s.set.val _ (by simpa using hp), getElem!_pos (List.map _ s.set.val) _ hp, List.getElem_map]
def Quads (v : List Fours) : Prop := ∀ x ∈ v, Words x.val
/-- What holds of the pool in each turn. -/
structure Kept (a : Ask) (id : ℕ) (r : pool.Ready) : Prop where
  (set : nats r.set.val = a.set) (party : r.party.val = id) (blocks : r.blocks.val = a.blocks) (seeds : r.seeds.val.length = a.blocks)
  (nodes : r.nodes.val.length = a.set.length) (ties : r.ties.val.length = a.set.length)
  (other : bytes r.early.val = zeros 64 ∧ r.halves.val = [] ∧ ∀ y ∈ r.roots.val, y.val = [])
  (e : Words r.e.val) (nu : Words r.nu.val) (mu : Quads r.mu.val) (own : Quads r.own_links.val) (links : Quads r.links.val) (tied : Quads r.ties.val)
structure Base (a : Ask) (x : listing.Lister) (m : Member) : Prop where
  (setting : SettingIs a x.setting) (mem : m.key.id ∈ a.set) (place : x.place.val = m.place a) (kappa : ints x.kappa.val = m.kappa)
  (kept : Kept a m.key.id x.pool)
theorem Base.seat {a x m} (h : Base a x m) : x.place.val < a.set.length := h.place ▸ List.idxOf_lt_length_of_mem h.mem
structure Full (a : Ask) (r : pool.Ready) : Prop where
  (caps : r.caps.val.length = a.blocks) (leaves : r.leaves.val.length = a.blocks ∧ ∀ y ∈ r.leaves.val, y.val.length = a.per * a.L.block.hash)
  (e : r.e.val.length = 4 * a.quartets) (mu : r.mu.val.length = a.quartets)
variable (a : Ask) (x : listing.Lister) (m : Member)
structure Fresh : Prop where
  (base : Base a x m) (turn : x.turn = .List) (coins : bytes x.coins.val = m.coins) (secret : x.secret.val.length = a.secret)
  (pool : readyOf x.pool = { m.pool with nodes := .replicate a.set.length [], seeds := strs x.pool.seeds.val })
  (empty : x.pool.caps.val = [] ∧ x.pool.leaves.val = [] ∧ x.pool.own_links.val = [] ∧ x.pool.links.val = [])
structure Listed (t : listing.Turn) : Prop where
  (base : Base a x m) (full : Full a x.pool) (turn : x.turn = t) (pool : readyOf x.pool = { m.pool with nodes := .replicate a.set.length [] })
  (links : x.pool.links.val = [])
def AtToss : Prop := Listed a x m .Toss ∧ x.pool.own_links.val = [] ∧ bytes x.key_seed.val = m.keySeed ∧ text x.entry = m.entry ∧
  text x.secret = m.secret ∧ m.secret.length = a.secret
def AtLink : Prop := Listed a x m .Link ∧ x.pool.own_links.val = [] ∧ bytes x.key_seed.val = m.keySeed ∧ text x.list = m.list ∧
  m.list.length = a.set.length * a.entry ∧ bytes x.digest.val = m.dg
def AtSettle : Prop := Listed a x m .Settle ∧ x.pool.own_links.val.length = a.quartets ∧ text x.list = m.list ∧ m.list.length = a.set.length * a.entry
def AtReady : Prop := Base a x m ∧ Full a x.pool ∧ x.turn = .Ready ∧ readyOf x.pool = m.pool ∧ x.pool.own_links.val.length = a.quartets ∧
  x.pool.links.val.length = a.quartets ∧ ∀ l ∈ verified (m.place a) a.set.length a.T, x.pool.nodes.val[l]!.val.length = a.L.block.hash * a.blocks

variable {a x m} [X : glaze_joined.Ext] (w : Wide)
omit X in
theorem w64 (w : Wide) : Glaze.Words64 := by
  unfold Wide at w
  rcases System.Platform.numBits_eq with h | h
  · rw [Usize.max, Usize.numBits, UScalarTy.numBits, h] at w; norm_num at w
  · exact h
theorem check_is (e : error.Abort) (b : Bool) : error.check e b = ok (if b then .Ok () else .Err e) := by
  cases b <;> simp [error.check, ct.open]
theorem take_eq (x : listing.Lister) {t} (h : x.turn = t) : x.take t = ok (.Ok (), { x with turn := .Over }) := by
  unfold listing.Lister.take listing.Turn.Insts.CoreCmpPartialEqTurn.eq
  simp [h, check_eq]
section
variable {s : listing.Setting} (ok' : Sane a) (h : SettingIs a s)
include w ok' h
theorem quartets_spec : s.quartets ⦃ r => r.val = a.quartets ⦄ := by
  have := Nat.mul_le_mul ok'.blocks ok'.per.2; have : Usize.max = 2 ^ 64 - 1 := w
  unfold listing.Setting.quartets
  refine spec_bind (Usize.mul_spec (by rw [h.blocks, h.per]; omega)) fun i hi => ?_
  refine spec_mono (core.num.Usize.div_ceil_spec _ _ (by simp)) fun r hr => ?_
  rw [hr, hi, h.blocks, h.per]; rfl
theorem entry_spec : s.entry ⦃ r => r.val = a.entry ⦄ := by
  have := ok'.entry; have := ok'.hash.2.2; have : Usize.max = 2 ^ 64 - 1 := w
  have e1 := h.layout.block.hash; have e2 := h.layout.key.hash
  unfold listing.Setting.entry Ask.entry
  refine spec_bind (Usize.mul_spec (by rw [h.blocks, e1]; omega)) fun i hi => spec_bind (Usize.add_spec (by rw [hi, h.blocks, e1, e2]; omega)) fun j hj => ?_
  rw [hi, h.blocks, e1, e2] at hj
  exact spec_mono (Usize.add_spec (by rw [hj]; simp; omega)) fun r hr => by rw [hr, hj]; rfl
theorem tied_spec : s.tied ⦃ r => r.val = a.tied ⦄ := by
  have := ok'.proof; have : Usize.max = 2 ^ 64 - 1 := w
  have f : listing.FOUR.val = 22 := by unfold listing.FOUR; rfl
  unfold listing.Setting.tied Ask.tied
  exact spec_bind (key_proof_spec h.layout) fun i hi => spec_mono (Usize.add_spec (by omega)) fun r hr => by omega
end
theorem long_spec {s l} (h : Glaze.Named s l) (x : Slice (Slice U8)) (hx : ∀ b ∈ x.val, b.length < 2 ^ 61) :
    listing.long s x ⦃ r => bytes r.val = digest cshake l (parts x.val) ⦄ := wire_digest_spec h x hx
theorem commitment_spec (sid : Digest) (i : Usize) (y : Slice U8) (hy : y.length < 2 ^ 61) :
    listing.commitment sid i y ⦃ r => bytes r.val = tossCommit cshake (bytes sid.val) i.val (bytes y.val) ⦄ := by
  unfold listing.commitment
  simp only [lift, bind_tc_ok]
  refine spec_mono (long_spec (named _ (by simp)) _ (by simp; omega)) fun r hr => ?_
  simpa only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, Glaze.two_bytes, tossCommit] using hr
theorem holds_four {t : Fours} (h : Words t.val) : Holds t.val (List.ofFn (fourOf t)) := ⟨h, by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_ofFn, fourOf, four, getElem!_pos (t.val.map fp) _ h1]⟩
theorem write_four_spec (t : Fours) (h : Words t.val) : listing.write_four t ⦃ r => text r = packF (List.ofFn (fourOf t)) ∧ r.val.length = 22 ⦄ := by
  unfold listing.write_four
  simp only [lift, bind_tc_ok]
  exact spec_mono (put_fps_spec _ _ (by rw [to_slice_val]; exact holds_four h) (by simp)) fun r hr => ⟨hr.1, by simpa using hr.2⟩
theorem key_binding_spec (y : Digest) (i : Usize) (t : Fours) (h : Words t.val) :
    listing.key_binding y i t ⦃ r => bytes r.val = keyBinding cshake (bytes y.val) i.val (fourOf t) ⦄ := by
  unfold listing.key_binding
  simp only [lift, bind_tc_ok]
  refine spec_bind (write_four_spec t h) fun v hv => spec_mono (long_spec (named _ (by simp)) _ (by simp [hv.2])) fun r hr => ?_
  simpa only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, Glaze.two_bytes, keyBinding, deref_val, ← hv.1, text] using hr
/-- A part of a string of equal pieces. -/
theorem piece {y : Slice U8} {i j : Usize} (h : i.val ≤ j.val ∧ j.val ≤ y.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) y ⟨i, j⟩ ⦃ s =>
      bytes s.val = ((bytes y.val).drop i.val).take (j.val - i.val) ∧ s.length = j.val - i.val ⦄ := by
  step as ⟨s, hs, hl⟩
  exact ⟨by rw [hs, List.slice, bytes, bytes, List.map_take, List.map_drop], hl⟩
omit X in
/-- A place of a vector that is lent. -/
theorem lend {T : Type} [Inhabited T] (v : alloc.vec.Vec T) {i : Usize} (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (v.val[i.val]!, v.set i) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  obtain ⟨⟨x, b⟩, e, h1, h2⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec v i h)
  rw [e, getElem!_pos v.val _ h]; exact congrArg ok (Prod.ext h1 h2)
omit X in
theorem go_opt {α β : Type} (o : Option α) (g : α → Go β) : (liftM o >>= g).run = o >>= fun y => (g y).run := by cases o <;> rfl
omit X in
theorem go_ok {α β : Type} (y : α) (g : α → Go β) : (liftM (Except.ok y : Except Abort α) >>= g) = g y := rfl
omit X in
theorem go_err {α β : Type} (e : Abort) (g : α → Go β) : (liftM (Except.error e : Except Abort α) >>= g).run = some (.error e) := rfl
theorem cut_at (k n : ℕ) (b : Bytes) {p : ℕ} (h : p < n) : (cut k n b)[p]! = (b.drop (k * p)).take k := by
  rw [getElem!_pos _ _ (by simpa [cut] using h)]; simp [cut]

end Refine.GlazeJoined.Pooled.Sn
