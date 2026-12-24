import Refine.ChainRelay.Proof.CodesBits
/-! Facts on messages and on the crate's layouts. -/
namespace Refine.ChainRelay.Spec

theorem at?_cons (b : Aeneas.Std.U8) (l : Bytes) : at? (b :: l) 0 = b.val := by simp [at?]

/-- An announcement is read as it was written. -/
theorem decode_announce {m frame digest : Bytes} {size payload : ℕ} {x : Subject} (h : readSubject m payload = some x)
    (hd : digest.length = size) : Message.decode (Message.announce (m.take x.len) frame digest).encode size payload =
      some (.announce (m.take x.len) frame digest) := by
  have hl : (m.take x.len).length = x.len := by simpa using readSubject_le h
  subst hd
  have e1 : ((byte 0x80 :: digest ++ m.take x.len ++ frame).drop 1).take digest.length = digest := by simp
  have e2 : (byte 0x80 :: digest ++ m.take x.len ++ frame).drop (1 + digest.length) = m.take x.len ++ frame := by
    rw [Nat.add_comm]; simp
  unfold Message.decode Message.encode
  simp only [e1, e2]
  rw [if_neg (by simp), if_pos (by simp [at?, byte_val]), readSubject_take h, Option.map_some,
    List.take_left' hl, List.drop_left' hl]

/-- The cases in which a message is read. -/
theorem decode_cases {l : Bytes} {size payload : ℕ} {x : Message} (h : Message.decode l size payload = some x) :
    size < l.length ∧
    ((at? l 0 = 0x80 ∧ ∃ y, readSubject (l.drop (1 + size)) payload = some y ∧
        x = .announce ((l.drop (1 + size)).take y.len) ((l.drop (1 + size)).drop y.len) ((l.drop 1).take size)) ∨
      (at? l 0 = 0x81 ∧ x = .ask ((l.drop 1).take size) ((l.drop (1 + size)).take 16) ((l.drop (1 + size)).drop 16)) ∨
      (at? l 0 = 0x82 ∧ x = .fill ((l.drop 1).take size) (l.drop (1 + size))) ∨
      (at? l 0 = 0x83 ∧ l.drop (1 + size) = [] ∧ x = .refuse ((l.drop 1).take size))) := by
  unfold Message.decode at h
  dsimp only at h
  split at h
  · cases h
  refine ⟨by omega, ?_⟩
  split at h
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inl ⟨‹_›, y, hy, rfl⟩
  split at h
  · cases h; exact .inr (.inl ⟨‹_ ∧ _›.1, rfl⟩)
  split at h
  · cases h; exact .inr (.inr (.inl ⟨‹_›, rfl⟩))
  split at h
  · cases h; exact .inr (.inr (.inr ⟨‹_ ∧ _›.1, ‹_ ∧ _›.2, rfl⟩))
  · cases h

theorem tag_split {l : Bytes} {size tag : ℕ} (h : size < l.length) (ht : at? l 0 = tag) :
    byte tag :: (l.drop 1).take size ++ l.drop (1 + size) = l := by
  cases l with
  | nil => simp at h
  | cons b l => rw [← ht, at?_cons, byte_of_val, Nat.add_comm]; simp

/-- The fields of a message that was read: the digest has its size, and the subject of an announcement is whole. -/
theorem decode_fields {l : Bytes} {size payload : ℕ} {x : Message} (h : Message.decode l size payload = some x) :
    match x with
    | .announce subject frame digest => digest.length = size ∧ subject.length + frame.length < l.length ∧
        Tagged 0x80 [] l ∧ ∃ y, readSubject subject payload = some y ∧ y.len = subject.length
    | .ask digest _ _ | .fill digest _ | .refuse digest => digest.length = size := by
  obtain ⟨hl, h⟩ := decode_cases h
  have hd : ((l.drop 1).take size).length = size := by simp; omega
  rcases h with ⟨ht, y, hy, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, rfl⟩
  · have := readSubject_le hy
    refine ⟨hd, by simp at this ⊢; omega, ?_, y, by simpa using readSubject_take hy [], by simp at this ⊢; omega⟩
    rw [← tag_split hl ht]; simp [Tagged]
  all_goals exact hd

theorem encode_decode {l : Bytes} {size payload : ℕ} {x : Message} (h : Message.decode l size payload = some x) :
    x.encode = l := by
  obtain ⟨hl, h⟩ := decode_cases h
  rcases h with ⟨ht, y, -, rfl⟩ | ⟨ht, rfl⟩ | ⟨ht, rfl⟩ | ⟨ht, he, rfl⟩
  · rw [Message.encode, List.append_assoc, List.take_append_drop]; exact tag_split hl ht
  · rw [Message.encode, List.append_assoc, List.take_append_drop]; exact tag_split hl ht
  · exact tag_split hl ht
  · have := tag_split hl ht
    rwa [he, List.append_nil] at this

theorem decode_tagged (tag : ℕ) (ht : tag < 256) (digest rest : Bytes) :
    at? (byte tag :: digest ++ rest) 0 = tag ∧ ¬(byte tag :: digest ++ rest).length ≤ digest.length ∧
    ((byte tag :: digest ++ rest).drop 1).take digest.length = digest ∧
    (byte tag :: digest ++ rest).drop (1 + digest.length) = rest :=
  ⟨by simp [at?, byte_val, ht], by simp, by simp, by rw [Nat.add_comm]; simp⟩
theorem decode_encode (size payload : ℕ) (x : Message) (h : x.Formed size payload) :
    Message.decode x.encode size payload = some x := by
  cases x with
  | announce subject frame digest =>
    obtain ⟨hd, hs⟩ := h
    obtain ⟨y, hy, e⟩ := (Option.any_eq_true _ _).1 hs
    have := decode_announce (frame := frame) hy hd
    rwa [of_decide_eq_true e, List.take_length] at this
  | ask digest salt held =>
    obtain ⟨rfl, hs⟩ := h
    obtain ⟨a, b, c, d⟩ := decode_tagged 0x81 (by norm_num) digest (salt ++ held)
    simp only [Message.decode, Message.encode, List.append_assoc, a, b, c, d]
    simp [hs]
  | fill digest parts =>
    obtain rfl := h
    obtain ⟨a, b, c, d⟩ := decode_tagged 0x82 (by norm_num) digest parts
    simp only [Message.decode, Message.encode, a, b, c, d]
    simp
  | refuse digest =>
    obtain rfl := h
    obtain ⟨a, b, c, d⟩ := decode_tagged 0x83 (by norm_num) digest []
    rw [List.append_nil] at a b c d
    simp only [Message.decode, Message.encode, a, b, c, d]
    simp

theorem codes : Codes :=
  ⟨fun _ hx a b => readVarint_write hx a b, readBits_write,
    fun _ _ _ h => ⟨(readBits_length h).1, writeBits_read h⟩, decode_encode, fun _ _ _ _ h => encode_decode h⟩

theorem signers_bounds {x : Lists} {n : ℕ} {l : Bytes} {r : List ℕ × ℕ} (hn : 1 ≤ n) (h : x.signers n l = some r) :
    1 ≤ r.1.length ∧ r.1.length ≤ n := by
  unfold Lists.signers at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨-, -, bits, -, h⟩ := h
  split at h
  · cases h
    exact ⟨by dsimp only; omega, (List.length_filter_le ..).trans (by simp)⟩
  · cases h

theorem lists_sane (x : Lists) (n : ℕ) (h : 1 ≤ n) (h' : n ≤ 2 ^ 16) (hp : x.part < 2 ^ 32) : (x.layout n).Sane := by
  refine ⟨fun b a e => (by cases e), fun a b e => (by cases e), fun b f e hb => ?_, fun f sh e => ?_, fun s p e => ?_⟩
  · simp only [Lists.layout, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨r, -, u, hu, e⟩ := e
    cases e
    simp; omega
  · simp only [Lists.layout, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨r, hr, u, hu, e⟩ := e
    cases e
    have := signers_bounds h hr
    have hg : r.2 + x.after ≤ f.length := by
      by_contra hc
      simp [guard, hc] at hu
    exact ⟨this.1, by dsimp only; omega, hp, by dsimp only; omega, by dsimp only; omega⟩
  · simp only [Lists.layout] at e
    split at e
    · cases e; simp
    · cases e

theorem number_lt (l : Bytes) : number l < 256 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [number]
  | append_singleton l b ih =>
    have := val_lt b
    simp only [number, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton,
      pow_succ] at ih ⊢
    omega

theorem whole_sane (most : ℕ) : (whole most).Sane := by
  refine ⟨fun b a e => (by cases e), fun a b e => (by cases e), fun b f e _ => ?_, fun f sh e => ?_,
    fun s p e => (by cases e)⟩
  · simp only [whole] at e
    split at e
    · cases e; simp
    · cases e
  · simp only [whole] at e
    split at e
    · rename_i hc
      cases e
      have := number_lt f
      rw [hc.1] at this
      exact ⟨by simp, by simp, by dsimp only; omega, by simp, by simp⟩
    · cases e

end Refine.ChainRelay.Spec
