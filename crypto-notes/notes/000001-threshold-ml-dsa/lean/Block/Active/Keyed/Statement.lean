import Block.Active.Plain.Statement
import MoulinUnaided.Refused.Keyed.Statement
/-! # Blocks on real messages: a missing key refuses a message and voids no win

In `Block/Active` a run counts as lost once a party reads under a key that it has not made, and one message can cause this. Here the *screen* of
`MoulinUnaided/Refused/Keyed` stands between the network and the parties and refuses such messages, with the four tests and the limits that the header
of that file lists. It reads moves, replies and the corrupt set. A last echo names a block under each coin, since the keys of the later rounds do not depend on it. In front of the screen stand the
refusals `ruled`, which keep the rules for blocks. So the figure takes counts alone as premises on the adversary, and the win has no clause on lost runs. -/
noncomputable section
namespace MoulinBlock.Active.Keyed
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinUnaided (Octets)
open MoulinBlock.EngineWire (Limits)
open MoulinTracked.Signer (toLattices toForgery)
open IdealSigner (Oracle)
variable [p : Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) {L : Limits} {n : ℕ} {α K₀ X : Type}
  {κ : Capsule K₀} (σ : Slots)

/-- What the screen notes: the slot of each side that has its key, the party, task and nonces of each run of the engine, the runs that have answered a reply,
and the sessions of the later rounds. -/
structure Known where
  (keyed : MoulinUnaided.Crossed.Side (plan T) → Option (Fin σ.n)) (runs : List (Fin Z.n × Job Z C R)) (nonces : ℕ → Option (Fin Z.n → ℕ ⊕ ℕ))
  (moved : Set ℕ) (named : Set (ℕ × Task))
variable {T σ} (party : Fin σ.U → Fin Z.n) (w : Known T σ)
/-- The party of run `c` holds a key toward each honest peer. -/
def Known.Ready (c : ℕ) : Prop := ∀ y ∈ w.runs[c]?, ∀ ns ∈ w.nonces c, ∀ j ∈ (y.2.old ∪ y.2.new).erase y.1, Z.card j ∉ C →
  ∃ s, (w.keyed s).isSome ∧ early s y.1 (EngineWire.keyOf (y.2, ns) y.1 j, min y.1 j, max y.1 j)
def members (t : Task) : Finset ℕ := t.S ∪ t.receivers.elim ∅ (·.parties)
/-- The honest parties of the task hold their keys for the later rounds. -/
def Known.Serves (x : ℕ × Task) : Prop := ∀ i ∈ members x.2, ∀ j ∈ members x.2, i ∉ C → j ∉ C → i ≠ j →
  ∃ s, (w.keyed s).isSome ∧ later s i (x, min i j, max i j)
/-- The sessions that a last echo to run `k` may name. -/
def Known.echoed (k : ℕ) (v : ℕ × Entry) : Set (ℕ × Task) := {x | ∃ y ∈ w.runs[k]?, ∃ coin, x = ((Active.named v y.2).sid, taskOf v.2.key coin y.2)}
/-- `Crossed.Free` on the slots. -/
def Known.Free (s : MoulinUnaided.Crossed.Side (plan T)) (a : Fin σ.n) (u : Fin σ.U) : Prop := w.keyed s = none ∧ party u = s.owner ∧
  party (σ.host a) = s.peer.owner ∧ σ.host a ≠ u ∧ ∀ s', w.keyed s' ≠ some a
abbrev Moved (Q : Caps) (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) (κ : Capsule K₀) (σ : Slots) (X : Type) :=
  Move (Real (closed Q T L n) T.suite) ⊕ MoulinUnaided.Crossed.Asks (plan T) κ σ X
abbrev Moved.Ans : Moved Q T L n κ σ X → Type := Two Move.Reply (MoulinUnaided.Crossed.Asks.Ans (plan T) κ σ X (Octets 32))
/-- **The screen.** -/
def screen : (y : Moved Q T L n κ σ X) → Known T σ → Prog (Moved Q T L n κ σ X) Moved.Ans (y.Ans × Known T σ)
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
      if w.Ready k ∧ k ∈ w.moved ∧ ∀ x ∈ w.echoed k v, w.Serves x then
        .ask (.inl (.ideal c (.inl (.engine (.inl (.pass k v tags)))))) fun m => .ret (m, { w with named := w.named ∪ w.echoed k v })
      else pure (some (some none), w)
  | .inr (.inr (s, a, u, c)), w => .ask (.inr (.inr (s, a, u, c))) fun r =>
      .ret (r, if w.Free party s a u then { w with keyed := update w.keyed s a } else w)
  | y, w => .ask y fun r => .ret (r, w)
/-- The adversary behind the screen. -/
def screened (A : Player Q T L n κ σ X α) : Player Q T L n κ σ X α := fun x =>
  Prod.fst <$> (A x).serve (screen party) ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩
variable [AddCommGroup (Octets 32)] (F₀ : K₀ → Half κ σ (MoulinUnaided.KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : Storing T)
/-- The chance to reach a goal behind the screen, where no run is lost. -/
def chance (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) : ℝ :=
  (Env.random Oracle.law).Pr (MoulinUnaided.Crossed.unvoided party F₀ Ψ.prf (flat T) (game win (screened party A)))

/-! ## Claims -/
/-- The counts of `Bounded`, with no order of moves and no cap on commands to take up a block. -/
structure Few (A : Player Q T L n κ σ X α) (k s h m w p d : ℕ) : Prop where
  oracles : ∀ x, (A x).Calls (Sum.elim Move.isOracle fun _ => false) k
  steps : ∀ x, (A x).Calls (· matches .inl (.step ..)) s
  hashes : ∀ x, (A x).Calls (· matches .inl (.ideal _ (.inr (.G ..)))) h
  messages : ∀ x, (A x).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) false Want.isMessage) fun _ => false) m
  whole : ∀ x, (A x).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) false isWhole) fun _ => false) w
  parts : ∀ x, (A x).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) false isSmall) fun _ => false) p
  opens : ∀ j x, (A x).Calls (Sum.elim (fun _ => false) (MoulinUnaided.Crossed.Asks.opens j)) d
  cap : m ≤ R
omit p in
/-- **Behind the screen no run is lost**, so this chance is the chance of `Block/Active` for the screened adversary, for each goal that calls the oracles alone. -/
def Kept : Prop := ∀ [Params] Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (α K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)]
  (party : Fin σ.U → Fin Z.n) F₀ Ψ win (A : Player Q T L n κ σ X α), (∀ a g, (win a g).Calls Sum.isRight 0) →
  chance party F₀ Ψ win A = Active.chance party F₀ Ψ win (screened party A)
omit p in
/-- **The screen keeps the counts, the order and the cap**, and behind the refusals the counts alone give them. -/
def Counts : Prop := ∀ [Params] Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (α K₀ X : Type) (κ : Capsule K₀) (σ : Slots)
  (party : Fin σ.U → Fin Z.n) (A : Player Q T L n κ σ X α) k s h m w p d,
  (Bounded A k s h m w p d → Bounded (screened party A) k s h m w p d) ∧ (Few A k s h m w p d → Bounded (ruled A) k s h m w p d)
omit p in
/-- **The refusals change nothing for an adversary that keeps the order and the cap.** -/
def Unchanged : Prop := ∀ [Params] Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (α K₀ X : Type) (κ : Capsule K₀) (σ : Slots)
  (A : Player Q T L n κ σ X α), (∀ x, Orderly onWire (A x) ∅) → (∀ x, (A x).Calls (fun y => (onWire y).isJoin) Q.blocks) → ruled A = A
/-- The figure of `Active.InNumbers` for both wins. The solvers run the screen and the refusals around the adversary. -/
def InNumbers (c e : ℝ) : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)]
  [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n) F₀ Ψ (A : Player Q T L n κ σ X (Forgery τ)) k s h m w q d ε ε' r μ,
  let B := screened party (ruled A)
  Few A k s h m w q d → Z.Ok C → Injective party → AtCaps Q L n k s h m (w + q) → σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 →
  MoulinUnaided.Crossed.Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' →
  MoulinUnaided.Crossed.Hard party F₀ Ψ.prf (flat T) (game ((board Q T L n).bearing.unanswered 4) B) (.random Oracle.law) ε ε' → Hard party F₀ B r μ →
  let D := reduction Q C (reduced party F₀ B)
  ∀ Y ∈ [toLattices Q.signer D + 1 / 2 ^ 4000, toForgery Q.signer D + 1 / 2 ^ 300],
  ∀ win ∈ [(board Q T L n).bearing.unanswered 4, Plain.early _], chance party F₀ Ψ win (ruled A) ≤
    c * Y ^ e + 2 ^ 38 * (ε + 3 * ε') + 6.01 * 2 ^ 64 * r + 1.002 * 2 ^ 94 * μ + collisions party F₀ B + 0.7 / 2 ^ 66
omit p in
/-- **In numbers**, at both parameter sets, for a win that neither commands nor missing keys void. -/
def Figure : Prop := @InNumbers .small 1.062 0.9991 ∧ @InNumbers .large 1.092 0.999
end MoulinBlock.Active.Keyed
