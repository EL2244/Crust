import Refine.ChainRelay.Spec.Taken
import Refine.ChainRelay.Proof.Sourced
/-! The answer of an honest holder passes each test of rule 8. -/
namespace Refine.ChainRelay.Spec
variable {C : Conf} {s : State}

theorem gather_fill (subject : Bytes) (len : ℕ) : ∀ (js : List ℕ) (ps : List Bytes) (bits : List Bool),
    js.length = ps.length → bits.length = ps.length → (∀ q ∈ ps, q.length = len) →
    (∀ y ∈ (js.zip ps).zip bits, y.2 = false → part s subject y.1.1 = some (y.1.2, C.partDigest y.1.2)) →
    gather C s subject len (js.zip bits) (((ps.zip bits).filter (·.2)).flatMap (·.1)) =
        some (ps.map fun q => (q, C.partDigest q)) ∧
      (((ps.zip bits).filter (·.2)).flatMap (·.1)).length = bits.count true * len
  | [], [], [], _, _, _, _ => by simp [gather]
  | j :: js, q :: ps, b :: bits, h₁, h₂, hl, hp => by
    obtain ⟨a, c⟩ := gather_fill subject len js ps bits (by simpa using h₁) (by simpa using h₂)
      (fun y hy => hl y (by simp [hy])) fun y hy => hp y (by simp [hy])
    have e := hl q (by simp)
    cases b with
    | true =>
      simp only [List.zip_cons_cons, List.filter_cons_of_pos, List.flatMap_cons, gather, List.drop_left' e, List.take_left' e, a,
        List.length_append, c, e, List.count_cons_self, Nat.succ_mul, Option.map_some, List.map_cons, true_and]
      omega
    | false =>
      have := hp ((j, q), false) (by simp) rfl
      simp only [List.zip_cons_cons, gather, this, Option.bind_some, List.map_cons]
      rw [List.filter_cons_of_neg (by simp), a, c]
      simp
  | [], _ :: _, _, h, _, _, _ | _ :: _, [], _, h, _, _, _ | _, [], _ :: _, _, h, _, _ | _, _ :: _, [], _, h, _, _ => by
    simp at h

theorem deliver_actions (now p : ℕ) (m : Bytes) : (deliver C s now p m).actions = s.actions ++ [.deliver p m] := by
  unfold deliver
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem cut_sizes {t : ℕ} {x : Subject} {m frame digest : Bytes} {heard : List ℕ} {k : Kept} {sh : Shape}
    (h : cut C t x m heard = some k) (hd : digest.length = k.digest.length) (hs : C.layout.shape frame = some sh)
    (ha : k.announce = (Message.announce (m.take x.len) frame digest).encode) :
    k.part = sh.part ∧ k.digests.length = sh.signers.length ∧ k.parts.length = sh.signers.length * sh.part := by
  simp only [cut, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨body, copied⟩, -, frame', -, sh', h3, _, h4, h5⟩ := h
  obtain rfl := Option.some.inj h5
  simp only [guard, Option.pure_def, Option.failure_eq_none] at h4
  have : frame' = frame := by
    simp only [Message.encode, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at ha
    exact List.append_cancel_left (List.append_inj ha hd.symm).2
  subst this
  obtain rfl := Option.some.inj (h3.symm.trans hs)
  split at h4
  · have := (‹_ ∧ _›).1
    refine ⟨rfl, by simp [pieces], ?_⟩
    simp only [List.length_take, List.length_drop]
    omega
  · cases h4

theorem taken (f : C.Fits) : Taken C := by
  rintro D t m x heard k ⟨a1, a2, a3, a4⟩ hx hc s now p bits ⟨free, other, hb, ⟨w, i⟩, ask, read, shape, held⟩
  dsimp only at read shape held
  obtain ⟨frame, sh, h1, h2, h3, h4⟩ := Src.cut_rebuilds hc
  obtain ⟨g1, g2, g3⟩ := cut_sizes hc rfl h1 h2
  have hl : k.digest.length = C.size := by rw [h3, ← a2]; exact f.hash _
  have pd : D.partDigest = C.partDigest := by funext q; simp [Conf.partDigest, a2]
  rw [h2, decode_announce (a4 ▸ hx) hl] at read
  obtain ⟨e1, e2, e3⟩ : m.take x.len = _ ∧ frame = _ ∧ k.digest = _ := by simpa using read
  have e4 : sh = (((s.admit p).want w).offer i).shape := by rw [← e2, a1, h1] at shape; exact Option.some.inj shape
  have whole : ∀ q ∈ pieces k.parts k.digests.length k.part, q.length = k.part := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
    have : (j + 1) * k.part ≤ k.digests.length * k.part := Nat.mul_le_mul_right _ (List.mem_range.1 hj)
    rw [List.length_take, List.length_drop, g3, ← g2, ← g1]
    rw [Nat.succ_mul] at this
    omega
  obtain ⟨c1, c2⟩ := gather_fill (C := C) (s := s.admit p) (((s.admit p).want w).offer i).subject k.part _ _ bits
    (by rw [← e4, ← g2]; simp [pieces]) (by rw [hb]; simp [pieces]) whole held
  have dec : Message.decode (Message.fill k.digest (k.fill bits)).encode C.size C.payload = some (.fill k.digest (k.fill bits)) :=
    codes.2.2.2.1 _ _ _ hl
  have rel : isRelay (Message.fill k.digest (k.fill bits)).encode = true := by
    simp [isRelay, Message.encode, at?, byte_val]
  have n : (((s.admit p).want w).offer i).shape.signers.length = bits.length := by rw [← e4, ← g2, hb]
  have pt : (((s.admit p).want w).offer i).shape.part = k.part := by rw [← e4, g1]
  have built : rebuild C (((s.admit p).want w).offer i)
      ((pieces k.parts k.digests.length k.part).map fun q => (q, C.partDigest q)) = some m := by
    unfold rebuild
    rw [List.map_map, List.map_map, ← e1, ← e2, ← e3, ← e4, if_pos (by rw [h3, a2, pd]; rfl)]
    rw [← h4]
    simp [assemble, a1, Function.comp_def]
  have fill : filled C (s.admit p) now p k.digest (k.fill bits) = (true, deliver C (((s.admit p).onWant w
      (·.onOffer i fun y => { y with opened := none, running := false, answer := some (C.hash m) })).count
        fun c => { c with pulled := plus c.pulled 1 }) now p m) := by
    unfold filled
    rw [Option.mem_def.1 ask]
    dsimp only
    rw [n, pt, Kept.fill, readBits_write, hb, ← hb, Option.filter_some, if_pos (by simp [hb, c2]),
      List.drop_left' (writeBits_length bits)]
    dsimp only
    rw [hb, c1]
    dsimp only
    rw [built]
  unfold receive
  rw [if_neg (by simp [rel])]
  dsimp only
  rw [if_neg (by simp [free, other])]
  simp only [dec, fill, if_true]
  exact deliver_actions now p m

end Refine.ChainRelay.Spec
