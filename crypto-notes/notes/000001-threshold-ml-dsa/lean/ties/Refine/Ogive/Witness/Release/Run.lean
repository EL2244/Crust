import Refine.Ogive.Witness.Release.Pool
import Refine.Ogive.Witness.Party
import Refine.Ogive.Witness.Call.Run
/-! # Party 1 of three signers goes from its pool to Release and Reclaim -/
noncomputable section
namespace Refine.Ogive.Witness.Release
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
set_option maxRecDepth 100000
open Rime.Lemmas.Sampler (blk ties)
open Call (pad veiled veiled_facts sums field_pack listing)

theorem noise_ones (G toss j) : ∃ e, noise toy G toss j = some e := by
  have w : Gauss.words (2 ^ 31, 1) 1 = 665 := by decide +kernel
  have b (i) (hi : i < 64) : (fun x => decide (x < 665) && (num (ones 5320) (8 * x) 8).testBit i) = fun x => decide (x < 665) :=
    funext fun x => by
      by_cases hx : x < 665
      · rw [num, part_ones (by omega), show number (ones 8) = 2 ^ 64 - 1 by decide, Nat.testBit_two_pow_sub_one]; simp [hi]
      · simp [hx]
  have k : ((List.range (4 * (1 + 0))).filter fun g => Gauss.tied (4 * (1 + 0)) (fun x => decide (x < 665))
      (if g < 4 * 1 then blk (2 ^ 31) 1 else blk (2 ^ 31) 1) g).length < 4 := by decide +kernel
  rw [noise, link_H _ "score-pad", planes]
  simp only [w]
  rw [if_neg]
  · exact ⟨_, rfl⟩
  · simp only [Gauss.fails, Bool.not_eq_true, List.any_eq_false, List.mem_range, decide_eq_true_eq, not_le]
    exact fun i hi => b i hi ▸ k
/-- Party 1 of the three signers at the first row. -/
structure First (s : Signer) : Prop where (τ : s.g.τ = three) (gid : s.g.gid = ones 64) (i : s.i = 1)
variable {s : Signer} {a : Pool}
theorem row : three.row.L = 0 ∧ three.row.h = 960 ∧ three.row.Even ∧ three.row.w = 10 ∧ three.row.m = 1024 :=
  ⟨rfl, by simp [Row.h, Row.Even, Row.w, show three.row.L = 0 from rfl], .inl rfl, rfl, rfl⟩
theorem keep_toy (hs : First s) (ha : Fresh three 7 0 a) : (Keeper.new s).keep a = (⟨s, [a], [], [], [], [ones 16]⟩, .ok ()) := by
  simp [Keeper.keep, Keeper.new, ha.gid, ha.i, hs.gid, hs.i, Pool.id, nameOf, ha.pid, ones]
theorem commitment_toy (hs : First s) (pid l sd) : commitment toy s.g pid 0 1 l sd = (ones 64, some [pad]) := by
  simp only [commitment, hs.τ, flow_toy _ "commit" _ (by decide), read_flat, Row.pads, Row.pad, Row.padBytes, row.2.1, row.2.2.1,
    row.2.2.2.1, if_true, ones]
  rfl
theorem ties_ones : ties (fun p => decide (p < 5440)) (blk (32 * row₁.V) 1) (blk row₁.V 1) < 4 := by decide +kernel
theorem draw_toy (hs : First s) (G toss j) : ∃ d, draw toy s.g G toss j = some d := by
  obtain ⟨y, hy⟩ := sample_ones (v₁ := (32 * three.row.V, 1)) (v₂ := (three.row.V, 1)) ties_ones
  obtain ⟨e, he⟩ := noise_ones G toss j
  have n : ∃ x, nonce toy three.row s.g.A G toss j = some x := by
    rw [nonce, if_pos row.1, onCells, link_flow _ "nonce"]
    simp only [read_flat]
    rw [show (fun _ : Fin 320 => fix 136 (List.replicate 136 (255 : Fin 256))) = fun _ _ => 255 by
      funext _ i; rw [fix, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos i.2]; rfl, hy]
    exact ⟨_, rfl⟩
  obtain ⟨x, n⟩ := n
  unfold draw
  simp only [hs.τ, n, he, Option.bind_eq_bind, Option.bind_some]
  split <;> exact ⟨_, rfl⟩
theorem commit_toy (hs : First s) (ha : Fresh three 7 0 a) (n) : ∃ a' d r, Used three 7 0 none a' ∧
    Keeper.commit toy ⟨s, [a], [], [], [], n⟩ head = (⟨s, [a'], [⟨ones 16, 0, 1, ones 48, ones 64, [d], none⟩], [], [], n⟩, .ok r) := by
  have r : readHead head = (ones 16, 0, 1) := by decide
  have ad : Keeper.admits ⟨s, [a], [], [], [], n⟩ head = .ok 0 := by
    unfold Keeper.admits
    simp only [r]
    rw [need_pos (by decide), ok_bind, found ha.pid, ok_bind, need_pos (by simp [ha.next, ha.J, Keeper.load]), ok_bind, pure_ok]
  obtain ⟨y, hy⟩ := mapM_all (l := a.links) fun G => draw_toy hs G a.toss 0
  unfold Keeper.commit
  simp only [ad, r, List.getElem!_cons_zero, commitment_toy hs, List.range_one, List.mapM_cons, List.mapM_nil, attempt, Nat.add_zero, hy,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, F_toy _ _ _ (show TAG ≠ 7 by decide) (show 48 ≤ 136 by decide)]
  refine ⟨_, _, _, ?_, rfl⟩
  exact ⟨ha.i, ha.pid, ha.set, ha.places, ha.p, ha.counter, ha.link, ha.links, ha.kits⟩
theorem sums_toy (hs : First s) {x : List ℕ} (hx : x.length = 1536 ∧ ∀ v ∈ x, v < 1024) :
    (sums x).length = 1920 ∧ readSums s.g (sums x) 1 = .ok (veiled x) := by
  have := Call.sums_toy (s := ⟨{ s.g with τ := pairs, gid := ones 64 }, 1, s.key, s.seed, fun _ => 0⟩) ⟨rfl, rfl, rfl, rfl⟩ hx
  refine ⟨this.1, Eq.trans ?_ this.2⟩
  simp only [readSums, hs.τ, Row.dec, row.2.1, row.2.2.1, row.2.2.2.1, Call.row.2.1, Call.row.2.2.1, Call.row.2.2.2.1, if_true]
theorem open_toy (hs : First s) (ha : Used three 7 0 none a) (d n) {x : List ℕ} (hx : x.length = 1536 ∧ ∀ v ∈ x, v < 1024) : ∃ r,
    Keeper.open toy ⟨s, [a], [⟨ones 16, 0, 1, ones 48, ones 64, [d], none⟩], [], [], n⟩ (head ++ ones 192 ++ sums x) =
      (⟨s, [a], [⟨ones 16, 0, 1, ones 48, ones 64, [d], some (ones 192, veiled x, ones 64)⟩], [], [], n⟩, .ok r) := by
  obtain ⟨hl, hv⟩ := sums_toy hs hx
  generalize sums x = u at hl hv
  generalize hb : head ++ ones 192 ++ u = b
  have lh : head.length = 19 := by decide
  have r : readHead b = (ones 16, 0, 1) := by
    rw [← hb, List.append_assoc, readHead, num, num, part_head _ _ (by decide), part_head _ _ (by decide),
      List.take_append_of_le_length (by decide)]; decide
  have c : part b 19 (64 * 3) = ones 192 := by
    rw [← hb, List.append_assoc]
    exact (part_skip head _ 0 _).trans (by rw [part_head _ _ (by simp), part_all _ (by simp)])
  have e : part b (19 + 64 * 3) (2 * 1 * 960) = u := by
    rw [← hb]
    have := part_skip (head ++ ones 192) u 0 (2 * 1 * 960)
    rw [part_all u (by omega)] at this
    simpa [lh] using this
  have l : b.length = 19 + 64 * 3 + 2 * 1 * 960 := by rw [← hb]; simp [lh]; omega
  have pl : a.places.length = 3 := by rw [ha.places]; rfl
  unfold Keeper.open Keeper.onBlock
  rw [if_neg (by omega)]
  simp only [r, takeOut, List.find?_cons, and_self, decide_true, Option.map_some, List.eraseP_cons, cond_true, found ha.pid, ok_bind,
    List.getElem!_cons_zero, hs.τ, row.2.1, pl, c, e, hv, content, H_toy _ "content", ha.p, show three.form = .three from rfl, ne_eq,
    not_true, false_and, if_false, if_true, true_or]
  rw [need_pos trivial, ok_bind, need_pos (by omega), ok_bind, need_pos (part_ones (by omega)), ok_bind, ok_bind, pure_ok]
  exact ⟨_, rfl⟩
theorem take_toy (hs : First s) (ha : Used three 7 0 none a) (d n) {x : List ℕ} (hx : x.length = 1536 ∧ ∀ v ∈ x, v < 1024) : Keeper.take toy
    ⟨s, [a], [⟨ones 16, 0, 1, ones 48, ones 64, [d], some (ones 192, veiled x, ones 64)⟩], [], [], n⟩ (head ++ ones 144) =
      (⟨s, [a], [], [⟨ones 16, 7, 0, ones 64, three.row.opened x, d⟩], [], n⟩, .ok ()) := by
  have r : readHead (head ++ ones 144) = (ones 16, 0, 1) := by decide
  obtain ⟨l, -, back⟩ := veiled_facts hx
  have w (sds) : openedSums toy s.g (ones 64) [1, 2, 3] 0 1 (ones 192) (veiled x) sds = .ok [three.row.opened x] := by
    unfold openedSums
    simp only [commitment_toy hs, must_some, List.length_cons, List.length_nil, List.range_succ, List.range_zero, List.nil_append,
      List.cons_append, List.mapM_cons, List.mapM_nil, part_ones (show 64 * 0 + 64 ≤ 192 by decide), part_ones (show 64 * 1 + 64 ≤ 192 by decide),
      part_ones (show 64 * 2 + 64 ≤ 192 by decide), need, if_true, ok_bind, pure_ok, hs.τ,
      row.2.2.2.2, upTo, List.map_cons, List.map_nil, addHalves, Nat.mul_zero, part_all _ l.symm]
    rw [if_pos (by decide)]
    exact congrArg (fun y => Except.ok [three.row.opened y]) back
  unfold Keeper.take Keeper.onBlock
  rw [if_neg (by decide)]
  simp only [r, takeOut, List.find?_cons, and_self, decide_true, Option.map_some, List.eraseP_cons, cond_true, found ha.pid, ok_bind,
    List.getElem!_cons_zero, must_some, ha.pid, show a.places = [1, 2, 3] from ha.places, w, ha.set]
  rw [need_pos trivial, ok_bind, need_pos (by decide), ok_bind, pure_ok]
  rfl
def request (ctx msg : Bytes) : Bytes := listRequest (ones 16) 7 3 0 [⟨ones 16, 0, [], 0⟩] ctx msg
theorem list_toy (hs : First s) (ha : Used three 7 0 none a) (ct w d n) {ctx : Bytes} (hc : ctx.length < 256) (msg) : ∃ r,
    Keeper.list toy ⟨s, [a], [], [⟨ones 16, 7, 0, ct, w, d⟩], [], n⟩ (request ctx msg) s.g.did (ones 64) s.i 7 ctx msg =
      (⟨s, [a], [], [], [listing (muOf s.g.tr ctx msg) ⟨ones 16, 7, 0, ct, w, d⟩], n⟩, .ok r) := by
  have m : Names 7 (ones 16, 0) ⟨ones 16, 7, 0, ct, w, d⟩ := ⟨rfl, rfl, rfl⟩
  unfold Keeper.list
  rw [request, Sess.readList_request _ _ _ _ _ _ _ (by simp) (by decide) (by decide) (by decide) (by simp) (by simp) (by omega), ok_bind,
    need_pos ⟨rfl, hs.gid.symm, rfl, rfl, rfl, rfl⟩, ok_bind]
  unfold Keeper.listed
  simp only [found ha.pid, ok_bind, List.getElem!_cons_zero, hs.τ, listDigest, H_toy _ "list", List.map_cons,
    List.map_nil, List.mapM_cons, List.mapM_nil, List.find?_cons, m, decide_true, must_some, pure_ok, lessNamed, List.foldl_cons,
    List.foldl_nil, List.eraseP_cons, cond_true]
  rw [need_pos ⟨ha.set.symm, fun i hi => ⟨hi.1, hi.2.1, by
      have := hi.2.2
      rw [show 3 = 3 &&& 7 by decide, Nat.testBit_and, Bool.and_eq_true] at this
      exact this.2⟩, by simp only [size, members_eq]; decide, by simp [three], .inl rfl⟩, ok_bind, need_pos (by simp), ok_bind,
    need_pos (by simp), ok_bind]
  exact ⟨_, rfl⟩
theorem shift_toy (hs : First s) (coin d1 k) : lateShift toy s.g coin d1 k = some 0 := by
  have bit (e : ℕ) (he : e < 8 * 1536) : bitAt (List.replicate 1536 68) e = (68 : ℕ).testBit (e % 8) := by
    rw [bitAt, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos (by omega)]; rfl
  have four (m : ℕ) (hm : m < 3072) : field (List.replicate 1536 68) (4 * m) 4 = 4 := by
    simp only [field, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, bit _ (show 4 * m + 0 < _ by omega),
      bit _ (show 4 * m + 1 < _ by omega), bit _ (show 4 * m + 2 < _ by omega), bit _ (show 4 * m + 3 < _ by omega)]
    rcases Nat.mod_two_eq_zero_or_one m with e | e
    · rw [show (4 * m + 0) % 8 = 0 by omega, show (4 * m + 1) % 8 = 1 by omega, show (4 * m + 2) % 8 = 2 by omega,
        show (4 * m + 3) % 8 = 3 by omega]; decide
    · rw [show (4 * m + 0) % 8 = 4 by omega, show (4 * m + 1) % 8 = 5 by omega, show (4 * m + 2) % 8 = 6 by omega,
        show (4 * m + 3) % 8 = 7 by omega]; decide
  have all : (upTo 3072 fun m => field (List.replicate 1536 68) (4 * m) 4) = List.replicate 3072 4 :=
    List.eq_replicate_iff.2 ⟨upTo_length _ _, fun b hb => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb
      exact four m (List.mem_range.1 hm)⟩
  simp only [lateShift, hs.τ, Fns.H, Fns.flow, show three.form.head ++ "shift" = "ogive/three/shift" from rfl,
    h_at "ogive/three/shift" _ (b := 68) (by decide), read_flat, all]
  rw [List.filter_replicate_of_pos (by decide), if_pos (by rw [List.length_replicate]; decide)]
  refine congrArg some (funext fun p => ?_)
  rw [getElem!_pos _ _ (by rw [List.length_replicate]; have := p.2; omega), List.getElem_replicate]; rfl
theorem pick_toy (hs : First s) {mu w pk} (h : s.g.steer mu w = some pk) (coin d1 k) : pick toy s.g mu w coin d1 k = some (pk, 0) := by
  have z : s.g.A.app (modq (0 : Vec 5 ℤ)) = 0 := by
    rw [show modq (0 : Vec 5 ℤ) = 0 by funext i; simp [modq]]; exact Common.app_zero _
  simp only [pick, shift_toy hs, z, add_zero, h, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
theorem score_toy (hs : First s) (ha : Used three 7 0 none a) (ct w d n) {mu pk} (h : s.g.steer mu w = some pk) : ∃ a' l r,
    a'.pid = ones 64 ∧ a'.p = 0 ∧ l.id = ones 16 ∧ l.pool = ones 16 ∧ l.last = .tested ∧ l.stage.places = [0] ∧
    Keeper.score toy ⟨s, [a], [], [], [listing mu ⟨ones 16, 7, 0, ct, w, d⟩], n⟩ (ones 16 ++ [1, 0, 0] ++ zeros 96) =
      (⟨s, [a'], [], [], [l], n⟩, .ok r) := by
  unfold Keeper.score Keeper.onList
  rw [if_neg (show ¬ List.length (ones 16 ++ [1, 0, 0] ++ zeros 96 : Bytes) < 16 by decide)]
  simp only [listing, show (ones 16 ++ [1, 0, 0] ++ zeros 96).take 16 = ones 16 by decide, takeOut, List.find?_cons, decide_true,
    Option.map_some, List.eraseP_cons, cond_true, found ha.pid, ok_bind, List.getElem!_cons_zero, hs.τ, Listing.reopen,
    show (ones 16 ++ [1, 0, 0] ++ zeros 96).drop 19 = zeros 96 by decide,
    show num (ones 16 ++ [1, 0, 0] ++ zeros 96) 16 1 = 1 by decide, show num (ones 16 ++ [1, 0, 0] ++ zeros 96) 17 2 = 0 by decide]
  rw [need_pos (by decide), ok_bind, need_pos ⟨rfl, by decide⟩, ok_bind, if_neg (by decide), need_pos (by decide), ok_bind,
    need_pos (show a.TrueCoin toy (ones 64) (zeros 96) from fun m _ => ?_), ok_bind, pure_ok, ok_bind,
    need_pos (by simp [ha.counter, ha.kits rfl]), ok_bind, pure_ok]
  · refine ⟨_, _, _, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    exacts [ha.pid, ha.p, rfl, rfl, rfl, by simp [enter, Listing.pick, pick_toy hs h]]
  · have : (a.p + 2 * m) % 3 < 3 := Nat.mod_lt _ (by decide)
    simp only [half, link_H _ "half", xor_ones, Fips204.part, zeros, List.drop_replicate, List.take_replicate]
    congr 1; omega
theorem release_toy (hs : First s) {l : Listing} (ha : a.pid = ones 64 ∧ a.p = 0)
    (hl : l.id = ones 16 ∧ l.pool = ones 16 ∧ l.last = .tested ∧ l.stage.places = [0]) (n) : ∃ l' r,
    l'.id = ones 16 ∧ l'.last = .released ∧ l'.stage.sealed = zeros 32 ∧ r.length = 1664 ∧
    Keeper.release toy ⟨s, [a], [], [], [l], n⟩ (ones 16 ++ [1, 0]) = (⟨s, [a], [], [], [l'], n⟩, .ok r) := by
  unfold Keeper.release Keeper.onList
  rw [if_neg (show ¬ List.length (ones 16 ++ [1, 0] : Bytes) < 16 by decide)]
  simp only [show (ones 16 ++ [1, 0]).take 16 = ones 16 by decide, takeOut, List.find?_cons, hl.1, decide_true, Option.map_some,
    List.eraseP_cons, cond_true, hl.2.1, found ha.1, ok_bind, List.getElem!_cons_zero, hs.τ, show num (ones 16 ++ [1, 0]) 16 1 = 1 by decide,
    Stage.claim, hl.2.2.2, Signer.sealKey,
    F_toy _ _ _ (show SEAL ≠ 7 by decide) (show 32 ≤ 136 by decide), link_H _ "cover", xor_ones, ha.2]
  rw [need_pos (by decide), ok_bind, need_pos ⟨rfl, hl.2.2.1, by decide, by decide⟩, ok_bind,
    need_pos ⟨by decide, fun e _ => by
      rw [show List.drop 17 (ones 16 ++ [1, 0]) = ([0] : Bytes) by decide, bitAt]
      cases e / 8 <;> simp⟩,
    ok_bind, pure_ok, ok_bind, pure_ok]
  refine ⟨_, _, ?_, ?_, ?_, ?_, rfl⟩
  exacts [rfl, rfl, rfl, by
    rw [List.length_append, pack20_length (by simp [plus, coded, sealing, mask])]; simp [partners]]
theorem reclaim_toy {l : Listing} (hl : l.id = ones 16 ∧ l.last = .released ∧ l.stage.sealed = zeros 32) (n) : ∃ K,
    Keeper.reclaim ⟨s, [a], [], [], [l], n⟩ (ones 16 ++ zeros 32) = (K, .ok ()) := by
  unfold Keeper.reclaim Keeper.onList
  rw [if_neg (show ¬ List.length (ones 16 ++ zeros 32 : Bytes) < 16 by decide)]
  simp only [show (ones 16 ++ zeros 32).take 16 = ones 16 by decide, takeOut, List.find?_cons, hl.1, decide_true, Option.map_some]
  rw [need_pos (by decide), ok_bind, need_pos hl.2.1, ok_bind, need_pos (by rw [hl.2.2]; decide), ok_bind, pure_ok]
  exact ⟨_, rfl⟩
end Refine.Ogive.Witness.Release
