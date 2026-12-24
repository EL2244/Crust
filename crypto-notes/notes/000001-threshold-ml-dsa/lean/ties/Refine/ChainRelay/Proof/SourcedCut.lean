import Refine.ChainRelay.Proof.SourcedRounds
/-! Certificates that are cut and rebuilt, and the collisions that two different ones would show. -/
namespace Refine.ChainRelay.Spec.Src
variable {C : Conf} {s : State} {now : ℕ}

theorem pieces_flatten (l : Bytes) (count len : ℕ) : (pieces l count len).flatten = l.take (count * len) := by
  induction count with
  | zero => simp [pieces]
  | succ n ih =>
    simp only [pieces, List.range_succ, List.map_append, List.flatten_append, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil] at ih ⊢
    rw [ih, Nat.succ_mul, List.take_add]

/-- A certificate that was cut is rebuilt from its pieces. -/
theorem cut_rebuilds {x : Subject} {m : Bytes} {heard : List ℕ} {k : Kept} (h : cut C now x m heard = some k) :
    ∃ frame sh, C.layout.shape frame = some sh ∧ k.announce = (Message.announce (m.take x.len) frame k.digest).encode ∧
      k.digest = C.hash (listInput (m.take x.len) frame ((pieces k.parts k.digests.length k.part).map C.partDigest)) ∧
      assemble C (m.take x.len) frame sh (pieces k.parts k.digests.length k.part) = some m := by
  simp only [cut, arranged, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨body, copied⟩, ⟨a, -, back, hb, h0⟩, frame, -, sh, hs, u, hu, h⟩ := h
  split at h0
  swap
  · cases h0
  rename_i hback
  cases h0
  cases h
  have hg : (a.getD (m.drop x.len)).length = sh.head + sh.signers.length * sh.part + sh.tail ∧
      (a.getD (m.drop x.len)).take sh.head = frame.take sh.head ∧
      (a.getD (m.drop x.len)).drop (sh.head + sh.signers.length * sh.part) = frame.drop (frame.length - sh.tail) := by
    by_contra hc
    simp only [guard, hc, if_false] at hu
    cases hu
  have hl : ∀ l : Bytes, ((pieces l sh.signers.length sh.part).map C.partDigest).length = sh.signers.length := by
    simp [pieces]
  refine ⟨frame, sh, hs, rfl, by simp only [hl], ?_⟩
  unfold assemble
  simp only [hl]
  rw [pieces_flatten, List.take_take, min_self, ← hg.2.1, ← hg.2.2, ← List.take_add, List.take_append_drop, hb,
    Option.map_some, hback, List.take_append_drop]

/-- Who was heard plays no part in a cut. -/
theorem cut_heard {x : Subject} {m : Bytes} {heard : List ℕ} {k : Kept} (h : cut C now x m heard = some k) :
    cut C now x m [] = some { k with heard := [] } := by
  simp only [cut, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨a, h1, frame, h2, sh, h3, u, h4, h⟩ := h
  cases h
  exact ⟨a, h1, frame, h2, sh, h3, u, h4, rfl⟩

theorem cut_message {x : Subject} {m : Bytes} {heard : List ℕ} {k : Kept} (h : cut C now x m heard = some k) :
    m = k.message := by
  simp only [cut, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, -, frame, -, sh, -, u, -, h⟩ := h
  cases h
  rfl

/-- Parts that stand with their own digests. -/
def Sound (C : Conf) (parts : List (Bytes × Bytes)) : Prop := ∀ x ∈ parts, x.2 = C.partDigest x.1

theorem rebuild_some {o : Offer} {parts : List (Bytes × Bytes)} {m : Bytes} (hp : Sound C parts)
    (h : rebuild C o parts = some m) :
    C.hash (listInput o.subject o.frame ((parts.map (·.1)).map C.partDigest)) = o.digest ∧
      assemble C o.subject o.frame o.shape (parts.map (·.1)) = some m := by
  unfold rebuild at h
  split at h
  swap
  · cases h
  rename_i hd
  refine ⟨?_, h⟩
  rw [hd, List.map_map, List.map_congr_left hp]
  rfl

theorem part_sound (h : ∀ p, ∀ c ∈ cores (s.peer p), c.2.2.2 = C.partDigest c.2.2.1) {subject : Bytes} {j : ℕ}
    {x : Bytes × Bytes} (e : part s subject j = some x) : x.2 = C.partDigest x.1 := by
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 e
  exact h j (core v) (List.mem_map_of_mem (List.mem_of_find?_eq_some hv))
theorem gather_sound (h : ∀ p, ∀ c ∈ cores (s.peer p), c.2.2.2 = C.partDigest c.2.2.1) {subject : Bytes} {len : ℕ} :
    ∀ {l : List (ℕ × Bool)} {sent : Bytes} {parts}, gather C s subject len l sent = some parts → Sound C parts
  | [], _, _, e => by cases e; intro x hx; cases hx
  | (_, true) :: rest, sent, _, e => by
    obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.1 e
    exact List.forall_mem_cons.2 ⟨rfl, gather_sound h hps⟩
  | (j, false) :: rest, sent, _, e => by
    obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.1 e
    exact List.forall_mem_cons.2 ⟨part_sound h hx, gather_sound h hps⟩
theorem gather_admit (p : ℕ) (subject : Bytes) (len : ℕ) : ∀ (l : List (ℕ × Bool)) (sent : Bytes),
    gather C (s.admit p) subject len l sent = gather C s subject len l sent
  | [], _ => rfl
  | (_, true) :: rest, sent => by simp only [gather, gather_admit p subject len rest]
  | (j, false) :: rest, sent => by
    simp only [gather, gather_admit p subject len rest, part_congr (congrArg cores (peer_admit p j))]

/-- Lists of strings of one length that join to the same string are equal. -/
theorem flatten_inj {n : ℕ} (hn : 0 < n) : ∀ {a b : List Bytes}, (∀ x ∈ a, x.length = n) → (∀ x ∈ b, x.length = n) →
    a.flatten = b.flatten → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, hb, e => by
    have := congrArg List.length e
    simp [hb y List.mem_cons_self] at this; omega
  | x :: _, [], ha, _, e => by
    have := congrArg List.length e
    simp [ha x List.mem_cons_self] at this; omega
  | x :: a, y :: b, ha, hb, e => by
    obtain ⟨e1, e2⟩ := List.append_inj e ((ha x List.mem_cons_self).trans (hb y List.mem_cons_self).symm)
    rw [e1, flatten_inj hn (fun z hz => ha z (List.mem_cons_of_mem _ hz)) (fun z hz => hb z (List.mem_cons_of_mem _ hz)) e2]

theorem parts_collide : ∀ {a b : List Bytes}, a.map C.partDigest = b.map C.partDigest → a ≠ b →
    ∃ x ∈ a, ∃ y ∈ b, x ≠ y ∧ C.partDigest x = C.partDigest y
  | [], [], _, h => absurd rfl h
  | [], _ :: _, e, _ => by cases e
  | _ :: _, [], e, _ => by cases e
  | x :: a, y :: b, e, h => by
    simp only [List.map_cons, List.cons.injEq] at e
    by_cases hxy : x = y
    · obtain ⟨u, hu, v, hv, r⟩ := parts_collide e.2 fun hab => h (by rw [hxy, hab])
      exact ⟨u, List.mem_cons_of_mem _ hu, v, List.mem_cons_of_mem _ hv, r⟩
    · exact ⟨x, List.mem_cons_self, y, List.mem_cons_self, hxy, e.1⟩

/-- Different parts under one digest show two hashed strings that collide. -/
theorem collide (f : C.Fits) {subject frame : Bytes} {a b : List Bytes} (h : a ≠ b)
    (e : C.hash (listInput subject frame (a.map C.partDigest)) = C.hash (listInput subject frame (b.map C.partDigest))) :
    ∃ x ∈ hashed C subject frame a, ∃ y ∈ hashed C subject frame b, x ≠ y ∧ C.hash x = C.hash y := by
  by_cases hl : listInput subject frame (a.map C.partDigest) = listInput subject frame (b.map C.partDigest)
  · have len : ∀ l : List Bytes, ∀ x ∈ l.map C.partDigest, x.length = C.size := fun l x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact f.hash _
    obtain ⟨x, hx, y, hy, hne, hd⟩ := parts_collide
      (flatten_inj (by have := f.size; omega) (len a) (len b) (List.append_cancel_left hl)) h
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem hx), _, List.mem_cons_of_mem _ (List.mem_map_of_mem hy),
      fun c => hne (List.append_cancel_left c), hd⟩
  · exact ⟨_, List.mem_cons_self, _, List.mem_cons_self, hl, e⟩

end Refine.ChainRelay.Spec.Src
