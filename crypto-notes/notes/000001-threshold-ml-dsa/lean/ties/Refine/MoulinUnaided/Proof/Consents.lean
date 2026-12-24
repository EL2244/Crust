import Refine.MoulinUnaided.Statement.Marks
import Refine.MoulinUnaided.Proof.Bytes
import Fips204.Proof.Forms
/-! # What the steps of the specification keep, and when a party ends -/
noncomputable section
namespace Refine.MoulinUnaided.Wire.Kept
open Common _root_.Moulin _root_.MoulinUnaided Classical
variable {ε ω : Type} {O : Calls} {K : Kem} {E : Engine ε ω} {run : BatchRun ω} {ch : Chan} {s s' : Batching ε ω} {l : Landed}
theorem bind_ok {α β} {x : Except Abort α} {f : α → Except Abort β} {b} (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x
  · cases h
  · exact ⟨_, rfl, h⟩
theorem load_k {file x R} (h : s.load O ch x = .ok (R, s')) (k : s.Keeps file) : s'.Keeps file := by
  unfold Batching.load at h
  dsimp only at h
  split_ifs at h
  · obtain ⟨_, -, h⟩ := bind_ok h
    cases h; exact ⟨k.1, k.2.1, trivial⟩
  · cases h; exact ⟨k.1, k.2.1, trivial⟩
theorem final_k {file r x w R} (h : s.final O E ch l r x w = .ok (R, s')) (k : s.Keeps file) : s'.Keeps file := by
  unfold Batching.final at h
  split_ifs at h
  · exact load_k h k
  · obtain ⟨⟨p, c, round⟩, -, h⟩ := bind_ok h
    cases h; exact ⟨k.1, k.2.1, trivial⟩
theorem proceed_k {file st R} (h : s.proceed O E ch l st = .ok (R, s')) (k : s.Keeps file) : s'.Keeps file := by
  cases st with
  | round x next => cases h; exact ⟨k.1, k.2.1, trivial⟩
  | done y => obtain ⟨⟨x, w⟩, -, h'⟩ := bind_ok h; exact final_k h' k
theorem next_k {file R} (h : s.next O E run ch l = .ok (R, s')) (k : s.Keeps file) : s'.Keeps file := by
  unfold Batching.next at h
  split at h <;> rename_i e
  · dsimp only at h
    split_ifs at h with p
    · obtain ⟨c, e1, h⟩ := bind_ok h
      obtain ⟨_, e2, h⟩ := bind_ok h
      cases h; exact ⟨k.1, k.2.1, trivial⟩
    · cases h; exact ⟨k.1, k.2.1, trivial⟩
  · dsimp only at h
    split_ifs at h with p <;> obtain ⟨_, e1, h⟩ := bind_ok h <;> cases h <;> exact ⟨k.1, k.2.1, trivial⟩
  · split_ifs at h with p <;> obtain ⟨_, e1, h⟩ := bind_ok h <;> cases h <;> exact ⟨k.1, k.2.1, trivial⟩
  · obtain ⟨q, e1, h⟩ := bind_ok h
    exact proceed_k h ⟨k.1, k.2.1, by simp only [e]⟩
  · exact proceed_k h k
  · exact final_k h k
  · unfold Batching.checkKey at h
    obtain ⟨⟨c, round⟩, -, h⟩ := bind_ok h
    cases h; exact ⟨k.1, k.2.1, k.1⟩
  · cases h; exact ⟨k.1, k.2.1, by have := k.2.2; rw [e] at this; exact this⟩
  · cases h
/-- Each step of a batch keeps the key file and the channel's place and parties, and the ready batch has them. -/
theorem step_keeps {file nx ch'} (h : (batching O E run).step ch s l = .ok (nx, ch', s')) (k : s.Keeps file) :
    s'.Keeps file ∧ ch' = ch ∧ (nx = .done → ∃ b ∈ s'.ready, b.keyFile = file ∧ b.ch.place = ch.place ∧ b.ch.parties = ch.parties) := by
  simp only [batching] at h
  split at h
  · rename_i e
    obtain ⟨_, c, h⟩ := bind_ok h
    cases h
    have := k.2.2; rw [e] at this
    exact ⟨⟨k.1, fun b hb => by cases hb; exact this, by rw [e]; exact this⟩, rfl, fun _ => ⟨_, rfl, this, rfl, rfl⟩⟩
  · obtain ⟨⟨R, t⟩, c, h⟩ := bind_ok h
    cases h
    exact ⟨next_k c k, rfl, nofun⟩
theorem receive_keeps {r y l ch'} (h : ch.receive O r y = .ok (l, ch')) : ch'.place = ch.place ∧ ch'.parties = ch.parties := by
  unfold Chan.receive at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    cases h
    unfold Chan.absorb
    split <;> exact ⟨rfl, rfl⟩
  · cases h
set_option maxRecDepth 20000 in
theorem join_step {ch s l ch' s'} (h : (joining O K E).step ch s l = .ok (.done, ch', s')) : ∃ z, s.phase = .stored z ∧ s' = s := by
  simp only [joining] at h
  split at h
  all_goals first
    | (cases h; exact ⟨_, ‹_›, rfl⟩)
    | (split at h <;> cases h)
    | (cases h; done)
    | (obtain ⟨_, -, h⟩ := bind_ok h; first | (cases h; done) | (obtain ⟨_, -, h⟩ := bind_ok h; first | (cases h; done) | (obtain ⟨_, -, h⟩ := bind_ok h; first | (cases h; done) | (obtain ⟨_, -, h⟩ := bind_ok h; cases h))))
/-- A new party ends with a share, and so with a mark, only in the phase after the store, on a reply that passed its checks. -/
theorem join_done {p : Party Joining} {y S} (h : (Party.round O (joining O K E) (some p) y).1 = .ok (.done S)) :
    p.state.phase = .stored S ∧ ∃ x, p.ch.receive O p.waiting y = .ok x := by
  simp only [Party.round] at h
  split at h
  · cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · cases h
  · rename_i e
    obtain ⟨⟨l, ch⟩, r, e⟩ := bind_ok e
    obtain ⟨z, hz, rfl⟩ := join_step e
    simp only [joining, hz] at h
    cases h
    exact ⟨hz, _, r⟩
theorem making_step {expand R ch l ch'} {s s' : Making ε ω} (h : s.step O expand K E R ch l = .ok (.done, ch', s')) :
    (∃ G z, s.phase = .stored G z) ∧ s' = s := by
  unfold Making.step at h
  split at h
  · unfold Making.keys at h
    dsimp only at h
    split_ifs at h <;> first | (cases h; done) | (iterate 4 obtain ⟨_, -, h⟩ := bind_ok h
                                                  cases h)
  · iterate 5 obtain ⟨_, -, h⟩ := bind_ok h
    dsimp only at h
    split_ifs at h <;> obtain ⟨_, -, h⟩ := bind_ok h <;> cases h
  · obtain ⟨_, -, h⟩ := bind_ok h; cases h
  · unfold Making.close at h
    obtain ⟨_, -, h⟩ := bind_ok h
    dsimp only at h
    split_ifs at h <;> obtain ⟨_, -, h⟩ := bind_ok h <;> first | (cases h; done) | (obtain ⟨_, -, h⟩ := bind_ok h; cases h)
  · obtain ⟨_, -, h⟩ := bind_ok h; cases h
  · cases h; exact ⟨⟨_, _, ‹_›⟩, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok h; cases h
theorem making_done {expand R} {p : Party (Making ε ω)} {y S}
    (h : (Party.round O (making O expand K E R) (some p) y).1 = .ok (.done S)) :
    (∃ G, p.state.phase = .stored G (some S)) ∧ ∃ x, p.ch.receive O p.waiting y = .ok x := by
  simp only [Party.round] at h
  split at h
  · cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · cases h
  · rename_i e
    obtain ⟨⟨l, ch⟩, r, e⟩ := bind_ok e
    obtain ⟨⟨G, z, hz⟩, rfl⟩ := making_step e
    simp only [making, hz] at h
    cases z <;> cases h
    exact ⟨⟨G, hz⟩, _, r⟩
def _root_.Refine.MoulinUnaided.Wire.Group.parts (g : Group) (o : Bytes) : List Bytes := [g.committee, o, g.title, List.ofFn g.rho, g.tBytes]
theorem file_names (O : Calls) (G G' : Group) (o o' : Bytes) (h : G.keyFile O o = G'.keyFile O o') :
    (G.committee = G'.committee ∧ o = o' ∧ G.title = G'.title ∧ G.rho = G'.rho ∧ G.t = G'.t) ∨
    (G.parts o ≠ G'.parts o' ∧ O.hash (purpose "holds") (G.parts o) = O.hash (purpose "holds") (G'.parts o')) := by
  by_cases e : G.parts o = G'.parts o'
  · left
    simp only [Group.parts, List.cons.injEq, and_true] at e
    obtain ⟨a, b, c, d, t⟩ := e
    refine ⟨a, b, c, List.ofFn_injective d, ?_⟩
    have inv := inverts.2.1
    have := congrArg (readMod q) t
    simp only [Group.tBytes, (inv _).1] at this
    exact List.ofFn_injective this
  · exact .inr ⟨e, List.ofFn_injective (List.cons.inj h).2⟩
theorem one_byte (n : ℕ) : Fips204.integerToBytes n 1 = [Fin.ofNat 256 n] := by
  simp [Fips204.integerToBytes]
theorem framed_fips (m : Bytes) : Framed m ↔ ∃ ctx : Bytes, ctx.length ≤ 255 ∧
    ((∃ M, m = Fips204.integerToBytes 0 1 ++ Fips204.integerToBytes ctx.length 1 ++ ctx ++ M) ∨
     ∃ n d, m = Fips204.integerToBytes 1 1 ++ Fips204.integerToBytes ctx.length 1 ++ ctx ++ Fips204.hashOid n ++ d ∧
       (n.val, d.length) ∈ [(2, 48), (3, 64), (9, 48), (10, 64), (12, 64)]) := by
  simp only [one_byte]
  constructor
  · rintro ⟨t, c, r, l, rfl, rfl | ⟨rfl, i, d, rfl, h⟩⟩
    · exact ⟨c, l, .inl ⟨r, rfl⟩⟩
    · exact ⟨c, l, .inr ⟨i, d, by simp [Fips204.hashOid]; rfl, h⟩⟩
  · rintro ⟨c, l, ⟨M, rfl⟩ | ⟨n, d, rfl, h⟩⟩
    · exact ⟨0, c, M, l, rfl, .inl rfl⟩
    · exact ⟨1, c, Fips204.hashOid n ++ d, l, by simp; rfl, .inr ⟨rfl, n, d, rfl, h⟩⟩
theorem order_zero {ε ω : Type} (O : Calls) (id : Identity) (com : Com) (fresh : Bytes) (h : com.order = le 8 0)
    (m : id.pub ∈ com.indices.map com.key) :
    (∃ x, keygenCoordinator (ε := ε) (ω := ω) O com = .ok x) ∧
    ∃ x, keygenParty (ε := ε) (ω := ω) O (fun _ => True) id com (encode (com.job O).parts) fresh = .ok x := by
  refine ⟨⟨_, by rw [keygenCoordinator, check, if_pos h]; rfl⟩, ?_⟩
  have lt : (com.indices.map com.key).idxOf id.pub < com.indices.length := by
    simpa using List.idxOf_lt_length_of_mem m
  simp only [keygenParty, check, if_pos h, if_true, Com.place, if_pos m, bind, Except.bind, Coins.nonce, due, pure, Except.pure, begin]
  rw [if_pos]
  · exact ⟨_, rfl⟩
  · simpa [Job.channel, Com.job, nonces, senders, plain, Parties.places] using lt
end Refine.MoulinUnaided.Wire.Kept
