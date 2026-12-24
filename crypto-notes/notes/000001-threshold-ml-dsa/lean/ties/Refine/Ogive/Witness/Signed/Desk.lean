import Refine.Ogive.Witness.Call.Flags
import Refine.Ogive.Witness.Desk
/-! # The coordinator, on the replies of party 1 and on replies made to fit them -/
noncomputable section
namespace Refine.Ogive.Witness.Call
open Classical Rust
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (polys)
set_option maxRecDepth 100000
variable {s : Signer} {G : Link}

/-! ## The replies of party 1 -/
theorem commit_reply (hs : First s) (hG : G.form = .pairs) (n) : ∃ v : List ℕ, v.length = 768 ∧ (∀ y ∈ v, y < 1024) ∧
    (Keeper.commit toy ⟨s, [pool G 0 none], [], [], [], n⟩ head).2 = .ok (ones 64 ++ pack 10 v ++ zeros 32) := by
  have r : readHead head = (ones 16, 0, 1) := by decide
  have ad : Keeper.admits ⟨s, [pool G 0 none], [], [], [], n⟩ head = .ok 0 := by
    unfold Keeper.admits
    simp only [r]
    rw [need_pos (by decide), ok_bind, found, ok_bind, need_pos (by simp [pool, Keeper.load]), ok_bind, pure_ok]
  obtain ⟨y, w, hy⟩ := draw_toy hs hG
  unfold Keeper.commit
  rw [ad]
  simp only [r, List.getElem!_cons_zero, commitment_toy hs, List.range_one, List.mapM_cons, List.mapM_nil, attempt, Nat.add_zero, pool, hy,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, hs.τ, linkPad, F_toy _ _ _ (show LINK ≠ 7 by decide) (show 32 ≤ 136 by decide),
    List.head!_cons, link_H hG "link", xor_ones, Row.enc, row.2.2.1, row.2.2.2.1, row.2.2.2.2.1, if_true, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rw [if_neg (by decide)]
  refine ⟨_, by simp [plus, Row.partAt, pad], fun v hv => ?_, rfl⟩
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hv
  simp only [plus, List.getElem_zipWith]; omega
theorem open_reply (hs : First s) (d n) {b K r} (h : Keeper.open toy ⟨s, [pool G 1 none],
    [⟨ones 16, 0, 1, ones 48, ones 64, [d], none⟩], [], [], n⟩ b = (K, .ok r)) (hb : readHead b = (ones 16, 0, 1) ∧ 19 ≤ b.length) :
    r = zeros 48 ++ ones 48 := by
  unfold Keeper.open Keeper.onBlock at h
  rw [if_neg (by omega)] at h
  simp only [hb.1, takeOut, List.find?_cons, and_self, decide_true, Option.map_some, List.eraseP_cons, cond_true, found, ok_bind,
    List.getElem!_cons_zero, hs.τ, Keeper.gate, F_toy _ _ _ (show GATE ≠ 7 by decide) (show 48 ≤ 136 by decide), partners,
    show ¬ pairs.form = .three by decide, if_false, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, xor_ones] at h
  split at h
  · rename_i e
    simp only [bind, Except.bind, pure, Except.pure] at e
    repeat' split at e
    all_goals cases e
    all_goals cases h; rfl
  · cases h
theorem list_reply (hs : First s) (hG : G.form = .pairs) (f n) {b did gid i S ctx msg K r} (h : Keeper.list toy
    ⟨s, [pool G 1 (some (ones 32))], [], f, [], n⟩ b did gid i S ctx msg = (K, .ok r)) (hb : ∀ x, readList b = .ok x → x.pool = ones 16) :
    r = ones 64 := by
  unfold Keeper.list Keeper.listed Keeper.unlessRefused at h
  split at h
  · rename_i y e
    cases h
    cases hx : readList b with
    | error w => rw [hx] at e; cases e
    | ok x =>
      simp only [hx, ok_bind, hb x hx, found, List.getElem!_cons_zero] at e
      simp only [pool, List.flatMap_cons, List.flatMap_nil, half, link_H hG "half",
        across, hs.τ, show pairs.form = .pairs from rfl, H_toy "across", Option.elim_some] at e
      simp only [bind, Except.bind, pure, Except.pure] at e
      repeat' split at e
      all_goals cases e
      rfl
  · cases h
theorem flags_reply (hs : First s) (hG : G.form = .pairs) (ct w y e n) {mu pk} (h : s.g.steer mu w = some pk) :
    (Keeper.flags toy ⟨s, [pool G 1 (some (ones 32))], [], [], [listing mu ⟨ones 16, 15, 0, ct, w, [⟨y, e, fun _ _ => 0⟩]⟩], n⟩
      (ones 16 ++ [0, 1] ++ zeros 64)).2 = .ok (ones 64 ++ zeros 33) := by
  unfold Keeper.flags Keeper.onList
  rw [if_neg (show ¬ List.length (ones 16 ++ [0, 1] ++ zeros 64 : Bytes) < 16 by decide)]
  simp only [listing, show (ones 16 ++ [0, 1] ++ zeros 64).take 16 = ones 16 by decide, takeOut, List.find?_cons, decide_true,
    Option.map_some, List.eraseP_cons, cond_true, found, ok_bind, List.getElem!_cons_zero]
  simp only [pool, if_true, must_some, ok_bind, openChain, show (ones 16 ++ [0, 1] ++ zeros 64).drop 18 = zeros 64 by decide, half,
    List.getElem!_cons_zero, link_H hG "half", across, hs.τ, show pairs.form = .pairs from rfl, H_toy "across", xor_ones, Witness.xor_zeros,
    show num (ones 16 ++ [0, 1] ++ zeros 64) 16 1 = 0 by decide, show num (ones 16 ++ [0, 1] ++ zeros 64) 17 1 = 1 by decide]
  rw [need_pos (by decide), ok_bind, need_pos (by simp), ok_bind, need_pos (by decide), ok_bind, pure_ok, ok_bind, pure_ok]
  simp only [bodies, List.range'_one, List.filterMap_cons, List.filterMap_nil, Listing.pick, List.getElem!_cons_zero, pick_toy hs h,
    Option.map_some, List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, walk, flagAt, hs.τ, accept_toy, bodyPad, chainKey,
    show pairs.form = .pairs from rfl, H_toy "body", H_toy "key", true_or, decide_true, link_H hG "mate", chainStart, H_toy "start", lt_irrefl, false_and, if_false, if_true, List.length_cons, List.length_nil]
  exact congrArg _ (by decide)
theorem call_reply {K : Keeper} {b K' r} (h : K.call b = (K', .ok r)) (l : r.length = 1600) : ∃ v : List ℕ, v.length = 640 ∧
    (∀ y ∈ v, y < P) ∧ r = pack 20 v := by
  unfold Keeper.call Keeper.onList at h
  repeat' split at h
  all_goals cases h
  rename_i e
  simp only [bind, Except.bind, pure, Except.pure] at e
  repeat' split at e
  all_goals cases e
  · refine ⟨_, ?_, fun y hy => (respond_shape _ _ _).2 y (List.mem_of_mem_drop (List.mem_of_mem_take hy)), rfl⟩
    rw [responsePart, pack_length, Fips204.part] at l; omega
  · cases l

/-! ## Strings that decode to given values -/
theorem dec_pack {v : List ℕ} (hv : v.length = 768) (hb : ∀ y ∈ v, y < 1024) : pairs.row.dec (pack 10 v) = some v := by
  have e : (pack 10 v).length = 960 := by rw [pack_length, hv]
  simp only [Row.dec, row.2.1, row.2.2.1, row.2.2.2.1, e, if_true, ne_eq, not_true, if_false]
  refine congrArg some (List.ext_getElem (by simp [hv]) fun i _ hi => ?_)
  simp only [upTo, List.getElem_map, List.getElem_range]
  exact field_pack 10 v hi (hb _ (List.getElem_mem hi))
theorem unpack_pack {v : List ℕ} (hv : v.length = 640) (hb : ∀ y ∈ v, y < P) : unpack20 (pack 20 v) = some v := by
  have e : (upTo 640 fun p => field (pack 20 v) (20 * p) 20) = v := List.ext_getElem (by simp [hv]) fun i _ hi => by
    simp only [upTo, List.getElem_map, List.getElem_range]
    exact field_pack 20 v hi ((hb _ (List.getElem_mem hi)).trans (by decide))
  rw [unpack20]; simp only [e]; exact if_pos hb
/-- The values that fill a up to t, modulo m. -/
theorem fill {m n : ℕ} {a t : List ℕ} (la : a.length = n) (lt : t.length = n) (ha : ∀ y ∈ a, y < m) (ht : ∀ y ∈ t, y < m) :
    (minus m t a).length = n ∧ (∀ y ∈ minus m t a, y < m) ∧ plus m a (minus m t a) = t := by
  refine ⟨by simp [minus, la, lt], fun y hy => ?_, List.ext_getElem (by simp [minus, plus, la, lt]) fun i i1 i2 => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hy
    have := ht _ (List.getElem_mem (show p < t.length by simp [minus] at hp; omega))
    simp only [minus, List.getElem_zipWith, subMod]; exact Nat.mod_lt _ (by omega)
  · have u := ht _ (List.getElem_mem i2)
    have v := ha _ (List.getElem_mem (show i < a.length by omega))
    simp only [minus, plus, List.getElem_zipWith, subMod, Nat.mod_eq_of_lt v, Nat.add_mod_mod]
    rw [show a[i] + (t[i] + m - a[i]) = t[i] + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt u]

/-! ## The coordinator -/
def desk (g : Group) (next : ℕ) (taken : Bytes) (free : List Opened) : Coordinator :=
  ⟨g, 15, [⟨record pairs 15, next, 0, taken⟩], free, [ones 16]⟩
theorem desk_pool (g n t f) : (desk g n t f).pool (ones 16) = .ok 0 := by simp [desk, Coordinator.pool, record, nameOf, ones]
theorem relay_pairs (hs : First s) : ∃ y₀ y₁, PoolRelay.begin s.g 15 16 0 = .ok (y₀, (order pairs 15).bytes) ∧
    y₀.step toy (List.replicate 4 (fresh.take 48)) = .ok (y₁, List.replicate 4 (List.replicate 192 1)) ∧ y₁.τ = pairs ∧
    y₁.seen = .ok (record pairs 15) := by
  refine ⟨⟨pairs, order pairs 15, [1, 2, 3, 4], [(0, 0, 48)], 0, [], zeros 64⟩,
    ⟨pairs, order pairs 15, [1, 2, 3, 4], [(0, 0, 48)], 1, [], ones 64⟩, ?_, ?_, rfl, ?_⟩
  · unfold PoolRelay.begin
    simp only [hs.τ, hs.gid, serves.2.1]
    rw [need_pos ⟨⟨serves.1, by decide, by decide, fun e => absurd e (by decide)⟩, fun _ => trivial⟩, ok_bind, pure_ok, if_neg (by decide)]; rfl
  · unfold PoolRelay.step
    simp only [show [(0, 0, 48)][0]! = (0, 0, 48) from rfl]
    rw [need_pos ⟨by simp [PoolRelay.Finished], rfl⟩, ok_bind, need_pos (by decide), ok_bind, PoolRelay.note,
      if_pos (by decide), ok_bind, pure_ok, Order.pid, show (order pairs 15).form = .pairs from rfl, H_toy "pool"]
    exact congrArg (fun q => Except.ok (_, q)) (by decide +kernel)
  · rw [PoolRelay.seen, need_pos (by rfl), ok_bind, pure_ok]; rfl
theorem desk_keep (hs : First s) : Coordinator.keep ⟨s.g, 15, [], [], []⟩ (record pairs 15) = .ok (desk s.g 0 [] [], ones 16) := by
  unfold Coordinator.keep
  rw [need_pos ⟨hs.gid.symm, rfl, by simp, by simp⟩, ok_bind, pure_ok]; rfl
theorem desk_commit (hs : First s) : (desk s.g 0 [] []).commit (ones 16) 1 =
    .ok (desk s.g 1 [] [], ⟨.pairs, ones 64, 0, 1, true, [], [], []⟩, head) := by
  unfold Coordinator.commit
  rw [desk_pool, ok_bind]
  dsimp only
  rw [need_pos (by simp [desk, record]), ok_bind, pure_ok, show (desk s.g 0 [] []).g.τ = pairs from hs.τ]; rfl
theorem lengths_desk (hs : First s) {n t f m} {a b c d : Bytes} (h : a.length = m ∧ b.length = m ∧ c.length = m ∧ d.length = m) :
    (desk s.g n t f).lengths [a, b, c, d] m = .ok () := by
  have e : (desk s.g n t f).places = [1, 2, 3, 4] := by rw [Coordinator.places, show (desk s.g n t f).g.τ = pairs from hs.τ]; exact serves.2.1
  rw [Coordinator.lengths, e, need_pos (by rfl), ok_bind, need_pos fun p hp => by
    have : p < 4 := hp
    interval_cases p <;> simp [h]]
theorem known_desk {g n t f} {x : Stocking} (hx : x.pid = ones 64) : x.known (desk g n t f) = .ok () := by
  rw [Stocking.known, hx, name_ones, desk_pool, ok_bind]; exact need_pos rfl
theorem committed_desk (hs : First s) {x : List ℕ} {a b c d : List ℕ} (l : a.length = 768 ∧ b.length = 768 ∧ c.length = 768 ∧ d.length = 768)
    (h : (∀ y ∈ a, y < 1024) ∧ (∀ y ∈ b, y < 1024) ∧ (∀ y ∈ c, y < 1024) ∧ ∀ y ∈ d, y < 1024)
    (e : plus 1024 a c = (veiled x).take 768 ∧ plus 1024 b d = (veiled x).drop 768) :
    Stocking.committed ⟨.pairs, ones 64, 0, 1, true, [], [], []⟩ (desk s.g 1 [] [])
      [ones 64 ++ pack 10 a ++ zeros 32, ones 64 ++ pack 10 b ++ zeros 32, ones 64 ++ pack 10 c ++ zeros 32, ones 64 ++ pack 10 d ++ zeros 32] =
      .ok (⟨.pairs, ones 64, 0, 1, true, ones 256, sums x, zeros 128⟩, List.replicate 4 (head ++ ones 256 ++ sums x ++ zeros 32)) := by
  have lp {v : List ℕ} (hv : v.length = 768) : (pack 10 v).length = 960 := by rw [pack_length, hv]
  have cut {v : List ℕ} (hv : v.length = 768) : part (ones 64 ++ pack 10 v ++ zeros 32) (64 + 960 * 0) 960 = pack 10 v ∧
      (ones 64 ++ pack 10 v ++ zeros 32).take 64 = ones 64 ∧ (ones 64 ++ pack 10 v ++ zeros 32).drop (64 + 1 * 960) = zeros 32 := by
    refine ⟨?_, by rw [List.append_assoc, List.take_left' (by simp)], List.drop_left' (by simp [lp hv])⟩
    rw [List.append_assoc]; exact (part_skip (ones 64) _ 0 _).trans (by rw [part_head _ _ (by rw [lp hv]), part_all _ (lp hv).symm])
  unfold Stocking.committed
  simp only [show (desk s.g 1 [] []).g.τ = pairs from hs.τ, row.2.1, known_desk, ok_bind, List.range_one, List.mapM_cons, List.mapM_nil,
    name_ones, if_true]
  rw [need_pos trivial, ok_bind, lengths_desk hs (by simp [lp, l]), ok_bind, need_pos fun p hp => by
    have : p = 0 ∨ p = 2 ∨ p = 1 ∨ p = 3 := by have : p < 4 := hp; omega
    rcases this with rfl | rfl | rfl | rfl <;> simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, cut, l, dec_pack l.1 h.1,
      dec_pack l.2.1 h.2.1, dec_pack l.2.2.1 h.2.2.1, dec_pack l.2.2.2 h.2.2.2, Option.isSome_some], ok_bind]
  simp only [pure_ok, ok_bind, addHalves, show ¬ pairs.form = .three by decide, if_false, List.getElem!_cons_zero, List.getElem!_cons_succ,
    (cut l.1).1, (cut l.2.1).1, (cut l.2.2.1).1, (cut l.2.2.2).1, dec_pack l.1 h.1, dec_pack l.2.1 h.2.1, dec_pack l.2.2.1 h.2.2.1,
    dec_pack l.2.2.2 h.2.2.2, Option.getD_some, row.2.2.2.2.1, e.1, e.2, Row.enc, row.2.2.1, row.2.2.2.1, if_true, List.flatMap_cons,
    List.flatMap_nil, (cut l.1).2.1, (cut l.2.1).2.1, (cut l.2.2.1).2.1, (cut l.2.2.2).2.1, upTo, List.length_cons, List.length_nil,
    List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, Nat.reduceXor, (cut l.1).2.2,
    (cut l.2.1).2.2, (cut l.2.2.1).2.2, (cut l.2.2.2).2.2, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl
theorem opened_pairs (hs : First s) {x : List ℕ} (hx : x.length = 1536 ∧ ∀ v ∈ x, v < 1024) :
    Stocking.opened toy ⟨.pairs, ones 64, 0, 1, true, ones 256, sums x, zeros 128⟩ (desk s.g 1 [] [])
      (List.replicate 4 (zeros 48 ++ ones 48)) = .ok (desk s.g 1 (zeros 128) [⟨ones 16, 0, ones 64, pairs.row.opened x⟩], head ++ ones 192) := by
  obtain ⟨l, -, back⟩ := veiled_facts hx
  have w (sds) : openedSums toy s.g (ones 64) [1, 2, 3, 4] 0 1 (ones 256) (veiled x) sds = .ok [pairs.row.opened x] := by
    unfold openedSums
    simp only [commitment_toy hs, must_some, List.length_cons, List.length_nil, List.range_succ, List.range_zero, List.nil_append,
      List.cons_append, List.mapM_cons, List.mapM_nil, part_ones (show 64 * 0 + 64 ≤ 256 by decide), part_ones (show 64 * 1 + 64 ≤ 256 by decide),
      part_ones (show 64 * 2 + 64 ≤ 256 by decide), part_ones (show 64 * 3 + 64 ≤ 256 by decide), need, if_true, ok_bind, pure_ok, hs.τ,
      row.2.2.2.2.1, upTo, List.map_cons, List.map_nil, addHalves, Nat.mul_zero, part_all _ l.symm]
    rw [if_neg (by decide)]
    exact congrArg (fun y => Except.ok [pairs.row.opened y]) back
  unfold Stocking.opened
  simp only [show (desk s.g 1 [] []).g = s.g from rfl, hs.τ, known_desk, ok_bind, (sums_toy hs hx).2, name_ones, desk_pool,
    Coordinator.places, show (desk s.g 1 [] []).set = 15 from rfl, serves.2.1, w, Except.toOption, must_some, content,
    show pairs.form = .pairs from rfl, H_toy "content",
    show (upTo (List.replicate 4 (zeros 48 ++ ones 48)).length (Stocking.ungated (List.replicate 4 (zeros 48 ++ ones 48)) .pairs)).flatten =
      ones 192 by decide +kernel]
  rw [show List.replicate 4 (zeros 48 ++ ones 48) = [_, _, _, _] from rfl, lengths_desk hs (by decide), ok_bind, need_pos (by decide), ok_bind,
    pure_ok]
  rfl
def session (ctx msg mu : Bytes) (w : Vec 6 Fq) (awaits : Awaits) (coin : Bytes) (done : ℕ) (stage : List Place) (digests : List Bytes) :
    Session := ⟨ones 64, ones 16, ⟨1, 1, 1, 0⟩, ctx, msg, mu, ones 64, [⟨ones 16, 0, ones 64, w⟩], awaits, coin, done, stage, 0, digests,
      zeros 128⟩
theorem list_pairs (hs : First s) (w) {ctx : Bytes} (hc : ctx.length < 256) (msg) :
    (desk s.g 1 (zeros 128) [⟨ones 16, 0, ones 64, w⟩]).list toy (ones 16) 7 ⟨1, 1, 1, 0⟩ ctx msg =
      .ok (desk s.g 1 (zeros 128) [], session ctx msg (muOf s.g.tr ctx msg) w .list [] 0 [] [ones 64, ones 64, ones 64], request ctx msg) := by
  unfold Coordinator.list
  rw [desk_pool, ok_bind]
  simp only [desk, List.getElem!_cons_zero, hs.τ, show ¬ pairs.form = .three by decide, if_false, listDigest,
    show pairs.form = .pairs from rfl, H_toy "list", hs.gid]
  rw [need_pos ⟨by simp, by omega, .inr (by decide), by decide, by simp only [size, members_eq]; decide, by simp, by decide, by decide⟩,
    ok_bind, pure_ok]
  exact congrArg _ (Prod.ext rfl (Prod.ext rfl (by simp [request, listRequest, poolNames])))
variable {ctx msg mu : Bytes} {w : Vec 6 Fq} {pk : Pick}
theorem listed_pairs (hs : First s) (h : s.g.steer mu w = some pk) :
    (session ctx msg mu w .list [] 0 [] [ones 64, ones 64, ones 64]).step toy (desk s.g 1 (zeros 128) []) (List.replicate 4 (ones 64)) =
      .ok (desk s.g 1 (zeros 128) [], .test (session ctx msg mu w .test (zeros 64) 1 [⟨0, pk, 0⟩] [ones 64, ones 64, ones 64])
        (List.replicate 4 (ones 16 ++ [0, 1] ++ zeros 64))) := by
  have f (n) (c : Bytes) : Session.found toy (desk s.g 1 (zeros 128) []) (session ctx msg mu w .list c 0 [] [ones 64, ones 64, ones 64]) 1 =
      [⟨0, pk, 0⟩] ∧ (n < 1 → Session.found toy (desk s.g 1 (zeros 128) [])
        (session ctx msg mu w .list c 0 [] [ones 64, ones 64, ones 64]) n = []) := by
    refine ⟨?_, fun e => by rw [show n = 0 by omega]; rfl⟩
    simp only [Session.found, session, List.range'_one, List.filterMap_cons, List.filterMap_nil, List.getElem!_cons_zero,
      show (desk s.g 1 (zeros 128) []).g = s.g from rfl, pick_toy hs h, Option.map_some]
  unfold Session.step
  rw [need_pos (by exact hs.gid.symm), ok_bind, show (session ctx msg mu w .list [] 0 [] [ones 64, ones 64, ones 64]).pool = ones 16 from rfl,
    desk_pool, ok_bind]
  simp only [show (session ctx msg mu w .list [] 0 [] [ones 64, ones 64, ones 64]).awaits = .list from rfl,
    show (desk s.g 1 (zeros 128) []).g.τ = pairs from hs.τ,
    show Session.coinOf (List.replicate 4 (ones 64)) pairs.form = zeros 64 by decide +kernel]
  rw [show List.replicate 4 (ones 64) = [_, _, _, _] from rfl, lengths_desk hs (by simp), ok_bind]
  show Session.test toy _ (session ctx msg mu w .list (zeros 64) 0 [] [ones 64, ones 64, ones 64]) _ = _
  unfold Session.test
  rw [show (session ctx msg mu w .list (zeros 64) 0 [] [ones 64, ones 64, ones 64]).pool = ones 16 from rfl, desk_pool, ok_bind]
  extract_lets x wanted stop n t y
  have en : n = 1 := by
    have e₁ : wanted = 1 := rfl
    have e₂ : stop = 1 := if_neg (by rw [show (desk s.g 1 (zeros 128) []).g.τ = pairs from hs.τ]; decide)
    refine le_antisymm (Nat.sInf_le (.inl (by rw [e₂]; exact le_rfl))) (le_csInf ⟨1, .inl (by rw [e₂]; exact le_rfl)⟩ fun m hm => ?_)
    by_contra c
    rw [Set.mem_setOf_eq, e₁, e₂, (f m _).2 (by omega)] at hm
    rcases hm with hm | hm
    · have : 1 ≤ 0 + m := hm
      omega
    · cases hm
  have et : t = session ctx msg mu w .test (zeros 64) 1 [⟨0, pk, 0⟩] [ones 64, ones 64, ones 64] := by
    simp only [t, en, (f 0 _).1]; rfl
  clear_value t n
  subst et en
  rw [if_neg (by simp [session]), if_neg (by rw [show (desk s.g 1 (zeros 128) []).g.τ = pairs from hs.τ]; decide), pure_ok]
  exact congrArg (fun q => Except.ok (_, Next.test _ q)) (show (List.replicate 4 (zeros 64)).map
    (nameOf (ones 64) ++ le 1 0 ++ le 1 1 ++ ·) = _ by decide)
theorem flagged_pairs (hs : First s) :
    (session ctx msg mu w .test (zeros 64) 1 [⟨0, pk, 0⟩] [ones 64, ones 64, ones 64]).step toy (desk s.g 1 (zeros 128) [])
      (List.replicate 4 (ones 64 ++ zeros 33)) = .ok (desk s.g 1 (zeros 128) [],
        .call (session ctx msg mu w .call (zeros 64) 1 [⟨0, pk, 0⟩] [ones 64, ones 64, ones 64]) (List.replicate 4 (ones 16 ++ [0] ++ ones 32))) := by
  unfold Session.step
  rw [need_pos (by exact hs.gid.symm), ok_bind]
  simp only [session, desk_pool, ok_bind, show (desk s.g 1 (zeros 128) []).g.τ = pairs from hs.τ, show ¬ pairs.form = .three by decide,
    if_false, Session.flagged, List.getElem!_cons_zero, if_true, List.length_cons, List.length_nil]
  rw [show List.replicate 4 (ones 64 ++ zeros 33) = [_, _, _, _] from rfl, lengths_desk hs (by simp), ok_bind, need_pos fun p hp => by
    have : ∀ p < 4, part [ones 64 ++ zeros 33, ones 64 ++ zeros 33, ones 64 ++ zeros 33, ones 64 ++ zeros 33][p]! 64 ((0 + 1 + 7) / 8) = [0] := by
      decide
    rw [this p hp]
    refine ⟨rfl, fun e _ => ?_⟩
    rw [bitAt, show List.getD [0] (e / 8) 0 = (0 : Fin 256) by cases e / 8 <;> rfl]; simp, ok_bind]
  simp only [Nat.zero_add, List.range_one, Session.walk, Session.began, Session.passed, show (desk s.g 1 (zeros 128) []).g.τ = pairs from hs.τ,
    show pairs.form = .pairs from rfl, chainBegin, H_toy "begin", bodyPad, H_toy "body", showing, H_toy "show", Nat.reduceEqDiff, if_false]
  rw [if_neg (by decide), if_pos (by decide), if_pos trivial, pure_ok]
  exact congrArg (fun q => Except.ok (_, Next.call _ q)) (show (upTo 4 fun _ => nameOf (ones 64) ++ le 1 0 ++ ones 32) =
    List.replicate 4 (ones 16 ++ [0] ++ ones 32) by decide)
theorem answered_pairs (hs : First s) {z : Vec 5 Fq} (hz : Common.size (centred z) < 524092) {σ}
    (made : Fips204.assemble Fips204.ml65 Fips204.real Mldsa.used s.g.pk pk.ctilde (polys z) (polys fun p => ((pk.w1 p).val : ℤ)) = some σ)
    (good : Fips204.verify Fips204.ml65 Fips204.real Mldsa.used s.g.pk msg σ ctx = some (some true)) {a : List ℕ} (la : a.length = 640)
    (ha : ∀ y ∈ a, y < P) : ∃ b c d : Bytes, b.length = 1600 ∧ c.length = 1600 ∧ d.length = 1600 ∧ ∃ k,
    (session ctx msg mu w .call (zeros 64) 1 [⟨0, pk, 0⟩] [ones 64, ones 64, ones 64]).step toy (desk s.g 1 (zeros 128) [])
      [pack 20 a, b, c, d] = .ok (k, .released (some σ) []) := by
  let T : List ℕ := List.ofFn fun p : Fin (5 * 256) => ((centred z p - centred (Rime.shiftOf pk.offset) p) % P).toNat
  have lT : T.length = 1280 := List.length_ofFn
  have hT : ∀ y ∈ T, y < P := fun y hy => by
    obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
    simp only [P]; omega
  obtain ⟨l₂, h₂, e₂⟩ := fill (t := T.take 640) la (by simp [lT]) ha fun y hy => hT y (List.mem_of_mem_take hy)
  have h₁ : ∀ y ∈ List.replicate 640 0, y < P := fun y hy => by rw [List.eq_of_mem_replicate hy]; decide
  obtain ⟨l₃, h₃, e₃⟩ := fill (a := List.replicate 640 0) (t := T.drop 640) (List.length_replicate ..) (by simp [lT]) h₁
    fun y hy => hT y (List.mem_of_mem_drop hy)
  have l₁ : (List.replicate 640 0).length = 640 := List.length_replicate ..
  generalize List.replicate 640 0 = o at *
  refine ⟨_, _, _, pack20_length l₁, pack20_length l₂, pack20_length l₃, ?_⟩
  have back : (modq fun p : Fin (5 * 256) => modpm (((T[p.val]! : ℕ) + (0 : Vec 5 ℤ) p + centred (Rime.shiftOf pk.offset) p) % (P : ℕ)) (P : ℕ)) = z := by
    funext p
    have b : (centred z p).natAbs < 524092 := lt_of_le_of_lt (Finset.le_sup (f := fun i => (centred z i).natAbs) (Finset.mem_univ p)) hz
    have e : T[p.val]! = ((centred z p - centred (Rime.shiftOf pk.offset) p) % P).toNat := by
      rw [getElem!_pos T p.val (lT ▸ p.2), List.getElem_ofFn]
    have k : modpm (((T[p.val]! : ℕ) + (0 : Vec 5 ℤ) p + centred (Rime.shiftOf pk.offset) p) % (P : ℕ)) (P : ℕ) = centred z p := by
      simp only [e, modpm, P, Pi.zero_apply]; split_ifs <;> omega
    exact (congrArg Int.cast k).trans (ZMod.coe_valMinAbs _)
  unfold Session.step
  rw [need_pos (by exact hs.gid.symm), ok_bind]
  simp only [session, desk_pool, ok_bind, show (desk s.g 1 (zeros 128) []).g.τ = pairs from hs.τ, show ¬ pairs.form = .three by decide,
    if_false, Session.answered]
  rw [lengths_desk hs ⟨pack20_length la, pack20_length l₁, pack20_length l₂, pack20_length l₃⟩, ok_bind]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.mapM_cons, List.mapM_nil, List.getElem!_cons_zero,
    List.getElem!_cons_succ, unpack_pack la ha, unpack_pack l₁ h₁, unpack_pack l₂ h₂, unpack_pack l₃ h₃, must_some, ok_bind, pure_ok,
    Session.finish, addHalves, show (desk s.g 1 (zeros 128) []).g.τ = pairs from hs.τ, show ¬ pairs.form = .three by decide, if_false,
    e₂, e₃, List.take_append_drop, ne_eq, not_true, and_false, back, show (desk s.g 1 (zeros 128) []).g = s.g from rfl, made, hs.τ, Option.filter, good,
    decide_true, if_true]
  exact ⟨_, rfl⟩
end Refine.Ogive.Witness.Call
