import MoulinUnaided.Refused.Level.Statement
/-! # A missing key refuses a message and voids no win

In `Active` a run counts as lost once a party reads under a key that it has not made, and one message can cause this. In the specification
a party makes its keys on the reply to round 1, before their first use. Here a *screen* stands between the network and the parties and
refuses such messages. It reads the moves, the replies and the corrupt set. Behind it the win has no clause on lost runs.

*The screen refuses* a reply or a last echo to a run of the engine whose party lacks a key toward an honest peer of the session, a last echo to
a run that has answered no reply, a last echo under a number for whose later rounds two honest parties of the task lack keys, and an empty echo
for a session that no last echo named or with other senders than those of its place. The third test reads the keys of all honest parties at once, and the
fourth reads what another party was handed, which no party can. In the protocol each of them has sent a tag by then. A ciphertext is still handed over by a move of its own, at any time before the reply. Once the slots to a host are
spent, the sessions that need one more are refused, which no party does, so the cap on encapsulations stays as a device of the game. All else is as `Refused/Level` lists it. -/
noncomputable section
namespace MoulinUnaided.Crossed
open Common Common.Channels
open KeyChain (Plan Context)
variable {O K₀ K X Y Z : Type} {RO : O → Type} {π : Plan} {κ : Capsule K₀} {σ : Slots} (party : Fin σ.U → π.Id) [Inhabited Y] [AddCommGroup K]
  (F₀ : K₀ → Half κ σ (Context π κ σ Z) → K) (F : K → X ⊕ π.Lab → Y × K) (hashed : π.H → X) (D : Reader π κ σ O RO Z K Y)
/-- `Crossed.real`, where the win does not ask whether the run is lost. -/
def unvoided : Prog O RO Prop := do
  let (keys, cap) ← sample (drawAll (κ := κ) (σ := σ))
  (Prod.fst <$> D.serve (gate party) (fun _ => none, False)).via fun
    | .inl (.inl y) => call y
    | .inl (.inr .keys) => pure fun j => (keys j).1
    | .inl (.inr (.send a)) => pure (cap a).1
    | .inl (.inr (.half j c z)) => pure (F₀ (κ.decaps (keys j).2 c) (.inr (.inl (z, j, c))))
    | .inr ((s, b), p, stored, x) => pure (stream F hashed (F₀ (cap p.slot).2 (.inr (.inr (π.origin s, b, p.both))) +
        F₀ (κ.decaps (keys p.host).2 (p.from !b)) (.inr (.inr (π.origin s, !b, p.both)))) s stored x)
end MoulinUnaided.Crossed

namespace MoulinUnaided.Active.Keyed
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools closed AtCaps)
open EngineWire (Limits)
open IdealSigner (Oracle)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) {L : Limits} {n : ℕ} {α K₀ X : Type}
  {κ : Capsule K₀} (σ : Slots)

/-- What the screen notes: the slot of each side that has its key, the party, task and nonces of each run of the engine, the runs that have answered a reply,
and the sessions of the later rounds. -/
structure Known where
  (keyed : Crossed.Side (plan T) → Option (Fin σ.n)) (runs : List (Fin Z.n × Job Z C R)) (nonces : ℕ → Option (Fin Z.n → ℕ ⊕ ℕ))
  (moved : Set ℕ) (named : Set (ℕ × Task))
variable {T σ} (party : Fin σ.U → Fin Z.n) (w : Known T σ)
/-- The party of run `c` holds a key toward each honest peer. -/
def Known.Ready (c : ℕ) : Prop := ∀ y ∈ w.runs[c]?, ∀ ns ∈ w.nonces c, ∀ j ∈ (y.2.old ∪ y.2.new).erase y.1, Z.card j ∉ C →
  ∃ s, (w.keyed s).isSome ∧ early s y.1 (EngineWire.keyOf (y.2, ns) y.1 j, min y.1 j, max y.1 j)
def members (t : Task) : Finset ℕ := t.S ∪ t.receivers.elim ∅ (·.parties)
/-- The honest parties of the task hold their keys for the later rounds. -/
def Known.Serves (x : ℕ × Task) : Prop := ∀ i ∈ members x.2, ∀ j ∈ members x.2, i ∉ C → j ∉ C → i ≠ j →
  ∃ s, (w.keyed s).isSome ∧ later s i (x, min i j, max i j)
/-- `Crossed.Free` on the slots. -/
def Known.Free (s : Crossed.Side (plan T)) (a : Fin σ.n) (u : Fin σ.U) : Prop := w.keyed s = none ∧ party u = s.owner ∧
  party (σ.host a) = s.peer.owner ∧ σ.host a ≠ u ∧ ∀ s', w.keyed s' ≠ some a
abbrev Asked (Q : Caps) (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) (κ : Capsule K₀) (σ : Slots) (X : Type) :=
  Move (Real (closed Q T L n) T.suite) ⊕ Crossed.Asks (plan T) κ σ X
abbrev Asked.Ans : Asked Q T L n κ σ X → Type := Two Move.Reply (Crossed.Asks.Ans (plan T) κ σ X (Octets 32))
/-- **The screen.** -/
def screen : (y : Asked Q T L n κ σ X) → Known T σ → Prog (Asked Q T L n κ σ X) Asked.Ans (y.Ans × Known T σ)
  | .inl (.step i k (.inr (x, .passed a tags past))), w => if (a.1.sid, a.1.task) ∈ w.named ∧ a = a.1.at then
      .ask (.inl (.step i k (.inr (x, .passed a tags past)))) fun r => .ret (r, w) else pure (none, w)
  | .inl (.ideal c (.inl (.engine (.inl (.start j t))))), w => .ask (.inl (.ideal c (.inl (.engine (.inl (.start j t)))))) fun r =>
      .ret (r, if r = some (some true) then { w with runs := w.runs ++ [(j, t)] } else w)
  | .inl (.ideal c (.inl (.engine (.inl (.begin k ns))))), w => .ask (.inl (.ideal c (.inl (.engine (.inl (.begin k ns)))))) fun r =>
      .ret (r, if r.join.join.isSome then { w with nonces := update w.nonces k ns } else w)
  | .inl (.ideal c (.inl (.engine (.inl (.reply k r held sum tags))))), w => if w.Ready k then
      .ask (.inl (.ideal c (.inl (.engine (.inl (.reply k r held sum tags)))))) fun m =>
        .ret (m, if m.join.join.isSome then { w with moved := insert k w.moved } else w)
      else pure (some (some none), w)
  | .inl (.ideal c (.inl (.engine (.inl (.pass k v tags))))), w =>
      if w.Ready k ∧ k ∈ w.moved ∧ ∀ y ∈ w.runs[k]?, w.Serves (v.sid, taskOf v.key y.2) then
        .ask (.inl (.ideal c (.inl (.engine (.inl (.pass k v tags)))))) fun m =>
          .ret (m, { w with named := w.named ∪ {x | ∃ y ∈ w.runs[k]?, x = (v.sid, taskOf v.key y.2)} })
      else pure (some (some none), w)
  | .inr (.inr (s, a, u, c)), w => .ask (.inr (.inr (s, a, u, c))) fun r =>
      .ret (r, if w.Free party s a u then { w with keyed := update w.keyed s a } else w)
  | y, w => .ask y fun r => .ret (r, w)
/-- The adversary behind the screen. -/
def screened (A : Player Q T L n κ σ X α) : Player Q T L n κ σ X α := fun x =>
  Prod.fst <$> (A x).serve (screen party) ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩
variable [AddCommGroup (Octets 32)] (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : MadeKeys.Storing T)
/-- The chance to reach a goal behind the screen, where no run is lost. -/
def chance (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) : ℝ :=
  (Env.random Oracle.law).Pr (Crossed.unvoided party F₀ Ψ.prf (flat T) (game win (screened party A)))
/-- **The chance of a forgery that neither commands nor missing keys void.** -/
def forgery (A : Player Q T L n κ σ X (Forgery τ)) : ℝ := chance party F₀ Ψ ((board Q T L n).bearing.unanswered 4) A

/-! ## Claims -/
/-- **Behind the screen no run is lost**, so this chance is the chance of `Active` for the screened adversary, for each goal that calls the oracles alone. -/
def Kept : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (α K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)]
  (party : Fin σ.U → Fin Z.n) F₀ Ψ win (A : Player Q T L n κ σ X α), (∀ a g, (win a g).Calls Sum.isRight 0) →
  chance party F₀ Ψ win A = Active.chance party F₀ Ψ win (screened party A)
/-- **The screen keeps the counts** of `Active.Bounded` and `Level.Wide`. -/
def Counts : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (α K₀ X : Type) (κ : Capsule K₀) (σ : Slots)
  (party : Fin σ.U → Fin Z.n) (A : Player Q T L n κ σ X α) k s m w p,
  (∀ d, Bounded A k s m w p d → Bounded (screened party A) k s m w p d) ∧ (Level.Wide A k s m w p → Level.Wide (screened party A) k s m w p)
/-- **It keeps the counts of `InUse` too**: ciphertexts that are read, and ciphertexts that are handed over or decapsulated. -/
def Exchanges : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (α K₀ X : Type) (κ : Capsule K₀) (σ : Slots)
  (party : Fin σ.U → Fin Z.n) win (A : Player Q T L n κ σ X α) t, (∀ x, (A x).Calls (Sum.elim (fun _ => false) InUse.shows) t) →
  (∀ x, (A x).Calls (Sum.elim (fun _ => false) InUse.opens) t) → InUse.Uses (game win (screened party A)) t
/-- **The figure at `2^190` calls for this chance.** The solvers run the screen around the adversary. -/
def Figure : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀]
  [Inhabited K₀] (party : Fin σ.U → Fin Z.n) F₀ Ψ (A : Player Q T L n κ σ X (Forgery τ)) k s m w p ε ε', let B := screened party A
  Level.Wide A k s m w p → Z.Ok C → Injective party → AtCaps Q Z L n 0 m w 0 → k ≤ 2 ^ 190 → p ≤ 2 ^ 200 →
  σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 → Crossed.Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' →
  Crossed.Hard party F₀ Ψ.prf (flat T) (game ((board Q T L n).bearing.unanswered 4) B) (.random Oracle.law) ε ε' →
  let D := reduction Q C (reduce party F₀ B)
  let rest := 2 ^ 38 * (ε + 3 * ε') + Refused.lattices party F₀ B + Refused.collisions party F₀ B + 1 / 2 ^ 68
  forgery party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
  forgery party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
end MoulinUnaided.Active.Keyed
