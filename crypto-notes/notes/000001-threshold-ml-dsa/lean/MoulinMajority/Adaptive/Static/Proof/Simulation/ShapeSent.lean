-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.ShapeSent`.
import MoulinMajority.Adaptive.Static.Proof.Simulation.Shape
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof
variable {G : Setup} (g : Oracles) (C : Crowd G) (i : Party G) (d : Transcript G)

def Crowd.sent : Outgoing G OutputShares := match C.t with
  | .keygen _ => match C.at d with
    | 0 => keySent C.t i
    | 1 => upList i C.t.parties C.t.parties (· .seedCoin) .other
    | 2 => spreadSent C.t (1536, 0) (publicVectorShares (C.A g)) .other
    | 3 => restSent C.t i (1536, 0) (codeword C.t.f (C.Tz g) (G.point i)) (keyMore (C.W g))
    | _ => { echo := C.t.parties }
  | .batch _ key _ => match C.at d with
    | 0 => spreadSent C.t (2816, 0) (fun o => o .key - o .keyMask) .other
    | 1 => restSent C.t i (2816, 0) (codeword C.t.f C.diff (G.point i)) 0
    | 4 => spreadSent C.t (0, 1536 * (C.ts d).length) (signW (g (.a key.rho)) (C.ts d))
        (.w (g (.a key.rho)) ((C.pool g key).on (C.ts d)))
    | 5 => restSent C.t i (0, 1536 * (C.ts d).length) (codeword C.t.f (C.w g d key) (G.point i)) 0
    | 6 => upList i C.t.parties C.t.parties (gvPoints C.t (C.pool g key).maskedKey (C.c g d key) (C.live g d key)) (.testValue (C.c g d key))
    | 7 => upList i C.t.parties C.t.parties (accPoints C.t (C.live g d key) (gvOf (C.live g d key) (C.gv g d key)))
        (.accept (gvOf (C.live g d key) (C.gv g d key)))
    | 8 => C.zSent g d key
    | _ => { echo := C.t.parties }
  | .reshare .. => match C.at d with
    | 0 => handSent C.t i
    | 1 => upList i C.t.parties C.t.parties (· .checkCoin) .other
    | 2 => upList i (C.t.parties ∪ C.t.receivers) (C.t.parties ∪ C.t.receivers) (fun o => ResharingField.fitSum (2944, 1280) C.r (handHeld C.t i o)) .other
    | _ => { echo := C.t.receivers }
variable {g C i d} {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} {l : List Ask}
  {p : PostCommit G (Option ReadyBatch)}
theorem Crowd.does_fly (h : (C.flow g i d).head g = .send f k) : C.Does g i d (.send f k) ((C.flow g i d).asks g) := h ▸ C.does g i d
theorem Crowd.Does.sent (h : C.Does g i d (.send f k) l) : f = C.sent g i d ∧ f.echo = C.echo (C.at d) := by
  cases h <;> (have h := ‹C.t = _›; unfold Crowd.sent Crowd.echo; rw [‹C.at d = _›]; generalize C.t = t at h; subst h
               exact ⟨rfl, rfl⟩)
theorem Crowd.sent_of_head (h : (C.flow g i d).head g = .send f k) : f = C.sent g i d := (Crowd.does_fly h).sent.1
theorem Crowd.echo_of_head (h : (C.flow g i d).head g = .send f k) : f.echo = C.echo (C.at d) := (Crowd.does_fly h).sent.2
theorem Crowd.entry_wide (o : OutputShares) (u : Vals) :
    ((C.sent g i d).body (o + Pi.single .wideMask u)).entry = ((C.sent g i d).body o).entry := by
  have e (x : Output) (h : x ≠ .wideMask) : (o + Pi.single .wideMask u : OutputShares) x = o x := by simp [h]
  have m : movedValues (o + Pi.single .wideMask u) = movedValues o := by unfold movedValues; rw [e .key nofun, e .tieMask nofun]
  unfold Crowd.sent
  split <;> split <;>
    simp only [keySent, upList, spreadSent, restSent, handSent, Crowd.zSent, publicVectorShares, keyMore, signW, gvPoints, testShare,
      accPoints, handHeld, m, e .seedCoin nofun, e .key nofun, e .quotient nofun,
      e .testBits nofun, e .keyMask nofun, e .checkCoin nofun, e .blind nofun,
      fun τ => e (.nonce τ) nofun, fun τ => e (.cross τ) nofun, fun τ => e (.noise τ) nofun,
      Pi.zero_apply]

theorem Crowd.store_mem {key : KeyInfo} {share : OutputShares → Vals} (h : .store key share ∈ (C.flow g i d).asks g) :
    (∃ ρ, C.t = .keygen ρ ∧ C.at d = 4 ∧ C.T27 g ∧ C.T26 g (C.rep d 1).sum ∧ key = C.made g ∧ share = keyStored (C.rep d 1).sum) ∨
    ∃ S key' ρ, C.t = .reshare S key' ρ ∧ C.at d = 3 ∧ key = C.moved key' ρ ∧ share = handShare (C.rep d 1).sum := by
  have := C.does g i d
  generalize (C.flow g i d).head g = p, (C.flow g i d).asks g = l at this h
  cases this
  case fail h' => exact absurd (h' _ h) nofun
  all_goals simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false, Ask.store.injEq] at h
  · exact .inl ⟨_, ‹_›, ‹_›, ‹_›, ‹_›, h.1, h.2⟩
  · exact .inr ⟨_, _, _, ‹_›, ‹_›, h.1, h.2⟩
theorem Crowd.store_no {key : KeyInfo} {share : OutputShares → Vals} (h : .store key share ∈ (C.flow g i d).asks g) : key.runNo = C.no := by
  rcases Crowd.store_mem h with ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, rfl, _⟩ <;> rfl
theorem Crowd.store_wide {key : KeyInfo} {share : OutputShares → Vals} (h : .store key share ∈ (C.flow g i d).asks g) (o : OutputShares) (u : Vals) :
    share (o + Pi.single .wideMask u) = share o := by
  rcases Crowd.store_mem h with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> simp [keyStored, handShare]
theorem Crowd.store_head {key : KeyInfo} {share : OutputShares → Vals} (h : .store key share ∈ (C.flow g i d).asks g) :
    (C.flow g i d).asks g = [.store key share] ∧ ∃ f k, (C.flow g i d).head g = .send f k := by
  have := C.does g i d
  generalize (C.flow g i d).head g = p, (C.flow g i d).asks g = l at this h
  cases this
  case fail h' => exact absurd (h' _ h) nofun
  all_goals simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false] at h
  · exact ⟨by rw [h], _, _, rfl⟩
  · exact ⟨by rw [h], _, _, rfl⟩
theorem Crowd.spend_of {S key K} (h : C.t = .batch S key K) (h3 : C.at d = 3) :
    (C.flow g i d).asks g = [.spend key (g (.a key.rho)) (C.msg d)] ∧ ∃ k, (C.flow g i d).head g = .send { echo := C.t.parties } k := by
  unfold Crowd.flow; rw [h3]; generalize C.t = t at h; subst h; exact ⟨rfl, _, rfl⟩
theorem Crowd.done_pool {b : Option ReadyBatch} (h : (C.flow g i d).head g = .done b) :
    ∀ p, b = some p → ∃ S key K, C.t = .batch S key K ∧ C.at d = 2 ∧ p = C.pool g key := by
  have := C.does g i d
  rw [h] at this
  generalize (C.flow g i d).asks g = l at this
  cases this <;> intro p e <;> cases e
  exact ⟨_, _, _, ‹_›, ‹_›, rfl⟩
theorem Crowd.not_two (h : (C.flow g i d).head g = .send f k) (hb : C.t matches .batch ..) : C.at d ≠ 2 := by
  have := Crowd.does_fly h
  generalize (C.flow g i d).asks g = l at this
  cases this <;> simp_all
end MoulinMajority.Adaptive
