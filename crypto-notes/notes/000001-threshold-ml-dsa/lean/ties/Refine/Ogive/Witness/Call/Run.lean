import Refine.Ogive.Witness.Call.Keys
import Refine.Ogive.Witness.Toss
import Refine.Ogive.Proof.Session.Request
import Refine.Ogive.Statement.Blocks
import Refine.Ogive.Statement.Lists
/-! # Party 1 makes a pool and a block, and lists its attempt -/
noncomputable section
namespace Refine.Ogive.Witness.Call
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
set_option maxRecDepth 100000
open Rime.Lemmas.Sampler (blk ties sampleVec)

theorem sample_some {v₁ v₂ : ℕ × ℕ} {X : Rime.Strings} (h : ∀ i < 64, ties (X.bit i) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) < 4) :
    ∃ y, Rime.gaussianSample v₁ v₂ X = some y := by
  have f : ((List.range 64).any fun i => decide (4 ≤ ties (X.bit i) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2))) = false :=
    List.any_eq_false.2 fun i hi => by have := h i (List.mem_range.1 hi); rw [decide_eq_true_eq]; omega
  simp only [Rime.gaussianSample, sampleVec, f]
  exact ⟨_, if_neg Bool.false_ne_true⟩
theorem bit_ones (i : ℕ) (hi : i < 64) : Rime.Strings.bit (fun _ _ => 255) i = fun p => decide (p < 5440) := funext fun p => by
  have : ∀ k < 8, (255 : ℕ).testBit k = true := by decide
  simp [Rime.Strings.bit, hi, this _ (Nat.mod_lt p (by decide))]
theorem ties_ones : ties (fun p => decide (p < 5440)) (blk (32 * row₁₃.V) 1) (blk row₁₃.V 1) < 4 := by decide +kernel
def head : Bytes := blockHead (ones 16) 0 1

theorem serves : pairs.Serves 15 ∧ pairs.places 15 = [1, 2, 3, 4] ∧ ∀ U ∈ pairs.held 1, pairs.blocks.idxOf U = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Terms.Serves, size, members_eq, Within]; decide
  · have h (i : ℕ) : has pairs.team i ↔ i = 1 ∨ i = 2 := by
      refine ⟨fun ⟨a, b, c⟩ => ?_, by rintro (rfl | rfl) <;> exact ⟨by decide, by decide, by decide⟩⟩
      by_contra n
      rw [show pairs.team = 3 from rfl, Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (show 2 ≤ i - 1 by omega)))] at c
      cases c
    rw [Terms.places, if_neg (by decide), members_eq, show (List.range' 1 16).filter (fun i => Nat.testBit 15 (i - 1)) = [1, 2, 3, 4] by decide]
    simp [h]
  · have : pairs.blocks = [3, 12] := by decide
    intro U hU
    rw [Terms.held, this, List.mem_filter, decide_eq_true_eq] at hU
    rcases List.mem_pair.1 hU.1 with rfl | rfl
    · exact absurd ⟨by decide, by decide, by decide⟩ hU.2
    · rw [this]; decide
/-- The pool of party 1, with its group G. -/
def pool (G : Link) (next : ℕ) (link : Option Bytes) : Pool :=
  ⟨ones 64, 1, ones 64, 15, [1, 2, 3, 4], 0, ones 64, [G], [0], 16, next, zeros 32, [], 0, link, zeros 32⟩
/-- Party 1 of a key with these terms, whose piece is zero. -/
structure First (s : Signer) : Prop where (τ : s.g.τ = pairs) (gid : s.g.gid = ones 64) (i : s.i = 1) (piece : s.piece = fun _ => 0)
variable {s : Signer} {G : Link}
theorem pool_toy (hs : First s) : ∃ m r G, s.toss toy (order pairs 15).bytes fresh = .ok (m, r) ∧ m.τ = pairs ∧ m.run = none ∧
    G.form = .pairs ∧ m.step toy s (List.replicate 192 1) = .ok (.kept (pool G 0 none)) := by
  refine ⟨⟨pairs, order pairs 15, 1, [1, 2, 3, 4], 0, 1, fresh, [], none⟩, fresh.take 48, s.link toy 2 (ones 64), ?_, rfl, rfl,
    by rw [Signer.link, hs.τ]; rfl, ?_⟩
  · have asks : Order.read pairs.form (order pairs 15).bytes = .ok (order pairs 15) := by
      unfold Order.read; rw [need_pos (by decide), ok_bind, pure_ok]
      rw [show List.take 64 (order pairs 15).bytes = ones 64 by decide +kernel, show num (order pairs 15).bytes 64 2 = 15 by decide +kernel,
        show num (order pairs 15).bytes 66 2 = 16 by decide +kernel]; rfl
    unfold Signer.toss
    simp only [hs.τ, hs.gid, hs.i, asks, ok_bind]
    rw [need_pos ⟨rfl, ⟨serves.1, by decide, by decide, fun e => absurd e (by decide)⟩, by simp only [has]; decide⟩, ok_bind,
      need_pos ⟨by decide, fun e => absurd e (by decide)⟩, ok_bind, pure_ok, if_neg (by decide),
      show (order pairs 15).set = 15 from rfl, serves.2.1]
    rfl
  · unfold Making.step
    rw [need_pos ⟨hs.gid, hs.i⟩, ok_bind, if_pos (show (order pairs 15).form ≠ .three by decide), Making.join, need_pos (by simp), ok_bind,
      need_pos (show part (List.replicate 192 1) (48 * 0) 48 = fresh.take 48 by decide), ok_bind, pure_ok]
    have z : s.scaled = 0 := by rw [Signer.scaled, hs.piece]; ext i <;> simp [Rime.scaled]
    simp only [Order.pid, show (order pairs 15).form = .pairs from rfl, H_toy "pool", z]
    rfl
theorem found (next link b f l n) : Keeper.pool ⟨s, [pool G next link], b, f, l, n⟩ (ones 16) = .ok 0 := by
  simp [Keeper.pool, Pool.id, nameOf, pool, ones]
theorem keep_toy (hs : First s) : (Keeper.new s).keep (pool G 0 none) = (⟨s, [pool G 0 none], [], [], [], [ones 16]⟩, .ok ()) := by
  simp [Keeper.keep, Keeper.new, pool, hs.gid, hs.i, Pool.id, nameOf, ones]
theorem row : pairs.row.L = 0 ∧ pairs.row.h = 960 ∧ pairs.row.Even ∧ pairs.row.w = 10 ∧ pairs.row.m = 1024 ∧ pairs.row ∈ rows :=
  ⟨rfl, by simp [Row.h, Row.Even, Row.w, show pairs.row.L = 0 from rfl], .inl rfl, rfl, rfl, pairs_fit.1⟩
/-- The pad that each seed gives. -/
def pad : List ℕ := upTo 768 fun p => field (ones 960) (10 * p) 10
theorem commitment_toy (hs : First s) (pid l sd) : commitment toy s.g pid 0 1 l sd = (ones 64, some [pad]) := by
  simp only [commitment, hs.τ, show pairs.form = .pairs from rfl, flow_at "commit" _ 255 (by decide), read_flat, Row.pads, Row.pad,
    Row.padBytes, row.2.1, row.2.2.1, row.2.2.2.1, if_true, ones]
  rfl
theorem draw_toy (hs : First s) (hG : G.form = .pairs) : ∃ y w, draw toy s.g G (ones 64) 0 = some (⟨y, ⟨0, 0, 0⟩, fun _ _ => 0⟩, w) := by
  obtain ⟨y, hy⟩ := sample_some (v₁ := (32 * pairs.row.V, 1)) (v₂ := (pairs.row.V, 1)) (X := fun _ _ => 255) fun i hi => by
    rw [bit_ones i hi]; exact ties_ones
  have n : ∃ x, nonce toy pairs.row s.g.A G (ones 64) 0 = some x := by
    rw [nonce, if_pos row.1, onCells, Link.flow, hG, flow_at "nonce" _ 255 (by decide)]
    simp only [read_flat]
    rw [show (fun _ : Fin 320 => fix 136 (List.replicate 136 (255 : Fin 256))) = fun _ _ => 255 by
      funext _ i; rw [fix, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos i.2]; rfl, hy]
    exact ⟨_, rfl⟩
  obtain ⟨x, n⟩ := n
  have c : coins toy G 0 = fun _ _ => 0 := funext fun m => funext fun i => by
    rw [coins, Link.flow, hG, flow_at "accept" _ 0 (by decide), read_flat, fix, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  unfold draw
  simp only [hs.τ, n, c, Option.bind_eq_bind, Option.bind_some]
  rw [if_neg (by decide)]; exact ⟨_, _, rfl⟩
theorem commit_toy (hs : First s) (hG : G.form = .pairs) (n) : ∃ y r, Keeper.commit toy ⟨s, [pool G 0 none], [], [], [], n⟩ head =
    (⟨s, [pool G 1 none], [⟨ones 16, 0, 1, ones 48, ones 64, [[⟨y, ⟨0, 0, 0⟩, fun _ _ => 0⟩]], none⟩], [], [], n⟩, .ok r) := by
  have r : readHead head = (ones 16, 0, 1) := by decide
  have ad : Keeper.admits ⟨s, [pool G 0 none], [], [], [], n⟩ head = .ok 0 := by
    unfold Keeper.admits
    simp only [r]
    rw [need_pos (by decide), ok_bind, found, ok_bind, need_pos (by simp [pool, Keeper.load]), ok_bind, pure_ok]
  obtain ⟨y, w, hy⟩ := draw_toy hs hG
  unfold Keeper.commit
  rw [ad]
  simp only [r, List.getElem!_cons_zero, commitment_toy hs, List.range_one, List.mapM_cons, List.mapM_nil, attempt, Nat.add_zero, pool, hy,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, F_toy _ _ _ (show TAG ≠ 7 by decide) (show 48 ≤ 136 by decide), hs.τ]
  exact ⟨y, _, rfl⟩
/-- The sums that open to x under these pads. -/
def veiled (x : List ℕ) : List ℕ := plus 1024 x (plus 1024 pad pad ++ plus 1024 pad pad)
theorem veiled_facts {x : List ℕ} (hx : x.length = 1536 ∧ ∀ v ∈ x, v < 1024) : (veiled x).length = 1536 ∧ (∀ v ∈ veiled x, v < 2 ^ 10) ∧
    minus 1024 (veiled x) (plus 1024 pad pad ++ plus 1024 pad pad) = x := by
  have lt (a b : List ℕ) : ∀ v ∈ plus 1024 a b, v < 1024 := fun v hv => by
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hv
    simp only [plus, List.getElem_zipWith]; omega
  have ly : (plus 1024 pad pad ++ plus 1024 pad pad).length = 1536 := by simp [plus, pad]
  have hy : ∀ v ∈ plus 1024 pad pad ++ plus 1024 pad pad, v < 1024 := fun v hv => (List.mem_append.1 hv).elim (lt _ _ v) (lt _ _ v)
  refine ⟨by rw [veiled, plus, List.length_zipWith, hx.1, ly]; rfl, lt _ _, ?_⟩
  unfold veiled
  generalize plus 1024 pad pad ++ plus 1024 pad pad = Y at ly hy
  refine List.ext_getElem (by simp [minus, plus, hx.1, ly]) fun i i1 i2 => ?_
  have a := hx.2 _ (List.getElem_mem i2)
  have b := hy _ (List.getElem_mem (show i < Y.length by omega))
  simp only [minus, plus, List.getElem_zipWith, subMod]; omega
def sums (x : List ℕ) : Bytes := pack 10 ((veiled x).take 768) ++ pack 10 ((veiled x).drop 768)
theorem sums_toy (hs : First s) {x : List ℕ} (hx : x.length = 1536 ∧ ∀ v ∈ x, v < 1024) :
    (sums x).length = 1920 ∧ readSums s.g (sums x) 1 = .ok (veiled x) := by
  obtain ⟨l, lt, -⟩ := veiled_facts hx
  have d (v : List ℕ) (hv : v.length = 768) (hb : ∀ y ∈ v, y < 2 ^ 10) : (pack 10 v).length = 960 ∧ pairs.row.dec (pack 10 v) = some v := by
    have e : (pack 10 v).length = 960 := by rw [pack_length, hv]
    refine ⟨e, ?_⟩
    simp only [Row.dec, row.2.1, row.2.2.1, row.2.2.2.1, e, if_true, ne_eq, not_true, if_false]
    refine congrArg some (List.ext_getElem (by simp [hv]) fun i _ hi => ?_)
    simp only [upTo, List.getElem_map, List.getElem_range]
    exact field_pack 10 v hi (hb _ (List.getElem_mem hi))
  obtain ⟨l1, d1⟩ := d ((veiled x).take 768) (by simp [l]) fun y hy => lt y (List.mem_of_mem_take hy)
  obtain ⟨l2, d2⟩ := d ((veiled x).drop 768) (by simp [l]) fun y hy => lt y (List.mem_of_mem_drop hy)
  have len : (sums x).length = 1920 := by rw [sums, List.length_append, l1, l2]
  refine ⟨len, ?_⟩
  have p1 : part (sums x) (960 * 0) 960 = pack 10 ((veiled x).take 768) := by rw [sums, part_head _ _ (by omega), part_all _ l1.symm]
  have p2 : part (sums x) (960 * 1) 960 = pack 10 ((veiled x).drop 768) := by
    rw [sums, show 960 * 1 = (pack 10 ((veiled x).take 768)).length + 0 by omega, part_skip, part_all _ l2.symm]
  unfold readSums
  simp only [hs.τ, row.2.1]
  rw [need_pos (by omega), ok_bind, show List.range (2 * 1) = [0, 1] from rfl]
  simp only [List.mapM_cons, List.mapM_nil, p1, p2, d1, d2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, must_some, ok_bind, pure_ok]
  simp
theorem open_toy (hs : First s) (d n) {x : List ℕ} (hx : x.length = 1536 ∧ ∀ v ∈ x, v < 1024) : ∃ r,
    Keeper.open toy ⟨s, [pool G 1 none], [⟨ones 16, 0, 1, ones 48, ones 64, [d], none⟩], [], [], n⟩ (head ++ ones 256 ++ sums x ++ zeros 32) =
      (⟨s, [pool G 1 (some (ones 32))], [⟨ones 16, 0, 1, ones 48, ones 64, [d], some (ones 256, veiled x, ones 64)⟩], [], [], n⟩, .ok r) := by
  obtain ⟨hl, hv⟩ := sums_toy hs hx
  generalize sums x = u at hl hv
  generalize hb : head ++ ones 256 ++ u ++ zeros 32 = b
  have lh : head.length = 19 := by decide
  have r : readHead b = (ones 16, 0, 1) := by
    rw [← hb, List.append_assoc, List.append_assoc, readHead, num, num, part_head _ _ (by decide), part_head _ _ (by decide),
      List.take_append_of_le_length (by decide)]; decide
  have c : part b 19 (64 * 4) = ones 256 := by
    rw [← hb, List.append_assoc, List.append_assoc]
    exact (part_skip head _ 0 _).trans (by rw [part_head _ _ (by simp), part_all _ (by simp)])
  have e : part b (19 + 64 * 4) (2 * 1 * 960) = u := by
    rw [← hb, List.append_assoc]
    have := part_skip (head ++ ones 256) (u ++ zeros 32) 0 (2 * 1 * 960)
    rw [part_head u _ (by omega), part_all u (by omega)] at this
    simpa [lh] using this
  have t : b.drop (19 + 64 * 4 + 2 * 1 * 960) = zeros 32 := by rw [← hb]; exact List.drop_left' (by simp [lh]; omega)
  have l : b.length = 19 + 64 * 4 + 2 * 1 * 960 + 32 := by rw [← hb]; simp [lh]; omega
  unfold Keeper.open Keeper.onBlock
  rw [if_neg (by omega)]
  simp only [r, takeOut, List.find?_cons, and_self, decide_true, Option.map_some, List.eraseP_cons, cond_true, found, ok_bind,
    List.getElem!_cons_zero, hs.τ, row.2.1, show ∀ a b, (pool G a b).places.length = 4 from fun _ _ => rfl, c, e, t, hv,
    content, show pairs.form = .pairs from rfl, H_toy "content", linkPad, F_toy _ _ _ (show LINK ≠ 7 by decide) (show 32 ≤ 136 by decide),
    xor_zeros']
  rw [need_pos trivial, ok_bind, need_pos (by rw [l, if_neg (by decide)]), ok_bind, need_pos (by exact part_ones (show 64 * 0 + 64 ≤ 256 by decide)),
    ok_bind, need_pos (.inr (.inl ⟨by decide, rfl⟩)), ok_bind, pure_ok, if_pos ⟨by decide, rfl⟩]
  exact ⟨_, rfl⟩
theorem take_toy (hs : First s) (k d n) {x : List ℕ} (hx : x.length = 1536 ∧ ∀ v ∈ x, v < 1024) : Keeper.take toy
    ⟨s, [pool G 1 k], [⟨ones 16, 0, 1, ones 48, ones 64, [d], some (ones 256, veiled x, ones 64)⟩], [], [], n⟩ (head ++ ones 192) =
      (⟨s, [pool G 1 k], [], [⟨ones 16, 15, 0, ones 64, pairs.row.opened x, d⟩], [], n⟩, .ok ()) := by
  have r : readHead (head ++ ones 192) = (ones 16, 0, 1) := by decide
  obtain ⟨l, -, back⟩ := veiled_facts hx
  have w (sds) : openedSums toy s.g (ones 64) [1, 2, 3, 4] 0 1 (ones 256) (veiled x) sds = .ok [pairs.row.opened x] := by
    unfold openedSums
    simp only [commitment_toy hs, must_some, List.length_cons, List.length_nil, List.range_succ, List.range_zero, List.nil_append,
      List.cons_append, List.mapM_cons, List.mapM_nil, part_ones (show 64 * 0 + 64 ≤ 256 by decide), part_ones (show 64 * 1 + 64 ≤ 256 by decide),
      part_ones (show 64 * 2 + 64 ≤ 256 by decide), part_ones (show 64 * 3 + 64 ≤ 256 by decide), need, if_true, ok_bind, pure_ok, hs.τ,
      row.2.2.2.2.1, upTo, List.map_cons, List.map_nil, addHalves, Nat.mul_zero, part_all _ l.symm]
    rw [if_neg (by decide)]
    exact congrArg (fun y => Except.ok [pairs.row.opened y]) back
  unfold Keeper.take Keeper.onBlock
  rw [if_neg (by decide)]
  simp only [r, takeOut, List.find?_cons, and_self, decide_true, Option.map_some, List.eraseP_cons, cond_true, found, ok_bind,
    List.getElem!_cons_zero, must_some]
  simp only [pool, w, ok_bind]
  rw [need_pos trivial, ok_bind, need_pos (by decide), ok_bind, pure_ok]
  rfl
def listing (mu : Bytes) (y : Attempt) : Listing :=
  ⟨ones 16, ones 16, ones 64, mu, 0, [y], .listed, [], ones 64, 0, .new (ones 64), .new⟩
def request (ctx msg : Bytes) : Bytes := listRequest (ones 16) 15 7 0 [⟨ones 16, 0, [], 0⟩] ctx msg
theorem list_toy (hs : First s) (ct w d n) {ctx : Bytes} (hc : ctx.length < 256) (msg) : ∃ r,
    Keeper.list toy ⟨s, [pool G 1 (some (ones 32))], [], [⟨ones 16, 15, 0, ct, w, d⟩], [], n⟩ (request ctx msg) s.g.did (ones 64) s.i 15 ctx msg =
      (⟨s, [pool G 1 (some (ones 32))], [], [], [listing (muOf s.g.tr ctx msg) ⟨ones 16, 15, 0, ct, w, d⟩], n⟩, .ok r) := by
  have m : Names 15 (ones 16, 0) ⟨ones 16, 15, 0, ct, w, d⟩ := ⟨rfl, rfl, rfl⟩
  unfold Keeper.list
  rw [request, Sess.readList_request _ _ _ _ _ _ _ (by simp) (by decide) (by decide) (by decide) (by simp) (by simp) (by omega), ok_bind,
    need_pos ⟨rfl, hs.gid.symm, rfl, rfl, rfl, rfl⟩, ok_bind]
  unfold Keeper.listed
  simp only [found, ok_bind, List.getElem!_cons_zero, hs.τ, listDigest, show pairs.form = .pairs from rfl, H_toy "list", List.map_cons,
    List.map_nil, List.mapM_cons, List.mapM_nil, List.find?_cons, m, decide_true, must_some, pure_ok, lessNamed, List.foldl_cons,
    List.foldl_nil, List.eraseP_cons, cond_true]
  rw [need_pos ⟨rfl, fun i hi => ⟨hi.1, hi.2.1, by
      have := hi.2.2
      rw [show 7 = 7 &&& 15 by decide, Nat.testBit_and, Bool.and_eq_true] at this
      exact this.2⟩, by simp only [size, members_eq]; decide, by simp, .inr rfl⟩, ok_bind, need_pos (by simp), ok_bind, need_pos (by simp), ok_bind]
  exact ⟨_, rfl⟩
end Refine.Ogive.Witness.Call
