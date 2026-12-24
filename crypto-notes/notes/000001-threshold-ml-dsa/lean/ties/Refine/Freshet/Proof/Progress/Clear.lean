import Refine.Freshet.Proof.Progress.Lists
/-! # Named rows are false, and a finalize vote carries its share -/
noncomputable section
namespace Refine.Freshet.Progress
open Common Rust Spec Classical
open Refine.RangeKeys.Spec (Vals cut pack unpack subVals packedLen)
variable [Lock]

theorem namesFalse' (O : Oracles) (s : Setting) : NamesFalse O s := by
  rintro x c corrupt - hc nd casts j hj ⟨r, hr, e⟩
  obtain ⟨party, many⟩ := List.mem_filter.1 hj
  refine absurd (of_decide_eq_true many) (not_lt.2 (le_trans (List.subperm_of_subset (nd.filter _) fun i hi => ?_).length_le hc))
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hi
  obtain ⟨-, b, hb, r', hr', ne⟩ := of_decide_eq_true h2
  by_contra n
  obtain ⟨-, b', hb', -, tags⟩ := casts i h1 n
  obtain rfl := Option.mem_unique hb hb'
  obtain rfl := Option.mem_unique hr hr'
  exact ne (by rw [tags j party, e, valueAt_row])

omit [Lock] in
/-- A pad that was added comes off. -/
theorem pad_off {n : ℕ} (r : Vals) (hr : r.length = n) (z : Fin n → Fq) :
    subVals (List.ofFn fun i => r[i.val]! + z i) r = List.ofFn z := by
  refine List.ext_getElem (by simp [subVals, hr]) fun i h1 h2 => ?_
  have : i < r.length := by simpa [hr] using h2
  simp [subVals, this]
theorem parts_row {h : Holding} {T : Table} {p a n : ℕ} {row column : List F} (e : h.parts T p a n = .ok (row, column)) :
    row.length = (T.s.f + 1) * n := by
  unfold Holding.parts at e
  cases e1 : readElems h.bytes (T.recordAt p + T.s.rowLen * a) ((T.s.f + 1) * n) with
  | error _ => rw [e1] at e; cases e
  | ok u =>
    cases e2 : readElems h.bytes (T.recordAt p + T.s.rowLen * 4 + 26 * T.s.t * a) (T.s.t * n) with
    | error _ => rw [e1, e2] at e; cases e
    | ok v => rw [e1, e2] at e; cases e; exact (readElems_ok.1 e1).1
/-- The finalize vote is the ballot of the second lock and the share under its pad. -/
theorem finalize_vote {O : Oracles} {h h' : Holding} {T : Table} {M vote : Bytes} {o : Opened} {ch : Challenge} {row column : List F}
    (e : h.finalize O T M o = .ok (vote, h')) (hc : o.challenge O T = .ok ch) (hp : h.parts T ch.place 3 1 = .ok (row, column)) :
    vote = h.ballot O T 1 o.dig row column ++ pack (List.ofFn fun i => (pad O o.dig h.me (T.across column 0) T.s.width)[i.val]! +
      (h.nonceShare T ch.place + scale ch.c (h.keyShare T ch.place)) i) := by
  simp only [Holding.finalize, Holding.on, hc, hp, bind, Except.bind, pure, Except.pure] at e
  split_ifs at e
  cases m : mark h.second ch.place ch.mu <;> rw [m] at e <;> cases e
  rfl

theorem sharesClear' (O : Oracles) : SharesClear O := by
  intro h h' T c x M o ch vote row hs hT hm fin hc hp hd hn hv hl new
  obtain ⟨m1, m2⟩ := mem_parties.1 hm
  have rl : row.length = T.s.f + 1 := (parts_row hp).trans (Nat.mul_one _)
  rw [finalize_vote fin hc hp]
  simp only [Holding.ballot, across_column hs hT]
  generalize hr : pad O o.dig h.me (lockAt T.s c 0 h.me) T.s.width = r
  have wide : r.length = T.s.groups * 256 := by rw [← hr, pad, valsG, List.length_map, List.length_range, Setting.width, Nat.mul_comm]
  generalize h.nonceShare T ch.place + scale ch.c (h.keyShare T ch.place) = w
  generalize hu : (List.ofFn fun i => r[i.val]! + w i) = u
  have ul : u.length = T.s.width := by rw [← hu, List.length_ofFn, Setting.width, Nat.mul_comm]
  have pk : (pack u).length = T.s.shareLen := by
    rw [Refine.RangeKeys.pack_length, ul, packedLen, Setting.width, Setting.shareLen]; omega
  generalize hk : check O o.dig 1 h.me (lockAt T.s c 0 h.me) = chk
  have kl : chk.length = 24 := hk ▸ List.length_ofFn
  generalize hq : spice O (cut h.bytes 65 32) 1 o.dig = sp
  have pl : sp.length = 16 := hq ▸ List.length_ofFn
  have short : ∀ j ∈ T.s.parties, (tag O o.dig 1 sp h.me j (lockAt T.s c j h.me)).length = 10 := fun _ _ => List.length_ofFn
  generalize hg : (T.s.parties.flatMap fun j => tag O o.dig 1 sp h.me j (lockAt T.s c j h.me)) = tags
  have gl : tags.length = 10 * T.s.n := by rw [← hg, blocks_length short, Setting.parties, List.length_range']
  have all : (chk ++ sp ++ encs row ++ tags ++ pack u).length = T.s.secondLen := by
    simp only [List.length_append, kl, pl, gl, pk, encs_length, rl, Setting.secondLen, Setting.rowLen]
  have tail : (chk ++ sp ++ encs row ++ tags ++ pack u).drop ((chk ++ sp ++ encs row ++ tags ++ pack u).length - T.s.shareLen) = pack u :=
    List.drop_left' (by rw [List.length_append (bs := pack u), pk, Nat.add_sub_cancel])
  rw [Shares.add, if_neg (not_not.2 all), tail, ← ul, Refine.RangeKeys.unpack_pack, Tally.add, if_neg (by omega), if_neg new,
    readBallot_parts (by rw [hl]; exact kl) pl rl gl]
  refine ⟨_, rfl, fun z z1 z2 z3 z4 => ?_⟩
  have lt : h.me - 1 < x.values.length := by omega
  have got : z.values[h.me - 1]! = u := by rw [z2, Refine.QuorumLock.get_set lt, if_pos rfl]
  rw [Shares.uncover, if_neg (by rw [z3]; nofun), got, z1, hd, z4, hr, ← hu, pad_off r wide,
    Refine.QuorumLock.get_set (by rw [z2, List.length_set]; exact lt), if_pos rfl]

end Refine.Freshet.Progress
