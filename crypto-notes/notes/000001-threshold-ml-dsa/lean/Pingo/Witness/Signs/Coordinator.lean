import Pingo.Game.Engine.Run
import Pingo.Game.Honest.Witness.Lax

/-! # Pingo: a coordinator for the game with the engine

The network of `Statement/Completes`, with the rounds of the engine in place of the functionality. It sums the messages of each round, follows
the chain to learn the digest and the masked coins, and from Toss on makes the moves of the printed network. It runs no corrupt party. -/
noncomputable section
namespace Pingo.Witness.Signs
open Classical Finset Function Common Common.Threshold Pingo.Honest
open Pingo.Engine.Setting
variable {Γ : Family} (κ : Arith Γ) (J : Job Γ)

/-- Programs that make the moves of the game with the engine. -/
abbrev Wire := Prog (Move (whole κ)) Move.Reply
def query (z : κ.Ora) : Wire κ (κ.Ans z) := call (R := Move.Reply) (Move.oracle (S := whole κ) z)
/-- One message to each signer in run 0, with the replies. -/
def round (x : Place Γ → Command (types Γ) ⊕ Inbound κ) : Wire κ (Place Γ → Option (Said Γ) × κ.Sent) :=
  every fun j => (·.elim (none, none) (·.1)) <$> call (R := Move.Reply) (Move.step (S := whole κ) (J.L.S j) 0 (x j))
/-- Rounds of the engine on the view `v`: the reply is the sum of all messages, and the chain gives the next view. -/
def rounds : ℕ → κ.own.View → (Place Γ → κ.Sent) → Wire κ (κ.own.View × (Place Γ → κ.Sent))
  | 0, v, o => pure (v, o)
  | n + 1, v, o => do
    let e := ∑ j, ((o j).bind Sum.getLeft?).getD 0
    let r ← round κ J fun _ => .inr (.reply e)
    let y : Dig × κ.bare.Coins ← query κ (.inr (v.len + 1, v.now, e))
    rounds n (v.snoc e y.2 y.1) fun j => (r j).2
/-- Steps 1 to 3: the last view of the engine and the messages of Roots. -/
def engine : Wire κ (κ.own.View × (Place Γ → Option (Roots Γ))) := do
  let a ← round κ J fun _ => .inl (.other (some J.L))
  let list j := bytesIn (a j).1
  let o ← round κ J fun _ => .inr (.old (.coins list))
  let pid : Dig ← query κ (κ.name J.L list)
  let v ← rounds κ J (last (G := κ.own) (κ.lay J.L)) ⟨pid, []⟩ fun j => (o j).2
  let r ← round κ J fun w => .inr (.verdict (∑ j ∈ univ.erase w, ((v.2 j).bind Sum.getRight?).getD 0 w))
  pure (v.1, fun j => (r j).1.bind fun | .roots m => some m | _ => none)
/-- Step 4 as in `Job.pool`, on the name, the digest, the masked coins and the messages of Roots. -/
def readying (pid dg : Dig) (d : Coins) (r : Place Γ → Option (Roots Γ)) : Net Γ (Made Γ) :=
  needs r (.unfit pid r) fun m => do
  needs (← J.round 0 id (.inr (.toss m)) fun | .point y => some y | _ => none) .fault fun y => do
  needs (← J.round 0 id (.inr (.ready (coefficients y))) fun | .done => some () | _ => none) .fault fun _ => do
  let lst ← Honest.oracle (.digest (.list pid m))
  pure (.ready ⟨pid, ← Honest.oracle (.digest (.turn lst dg d (coefficients y))), d, m⟩)
/-- The approvals and the blocks, as in `Job.coordinate`. -/
def signing (p : Public Γ.X) : Made Γ → Net Γ (Report Γ)
  | .ready x => do
    let _ ← J.round 1 id (.inl (.sign ⟨holding p, univ.map J.L.S.toEmbedding, J.msg, none⟩)) some
    (⟨.ready x, ·⟩) <$> J.blocks p x J.numbers
  | y => pure ⟨y, []⟩
/-- A move of the printed network as a move of this game. -/
def lift : (x : Move (scheme Γ)) → Wire κ x.Reply
  | .oracle z => query κ (.inl z)
  | .step i n x => Option.map (fun o => (o.1.1, o.2)) <$> call (R := Move.Reply) (Move.step (S := whole κ) i n (x.map id .old))
  | .corrupt _ | .ideal .. => pure none
/-- The coordinator. It does not read `J.dig`. -/
def coordinate (p : Public Γ.X) : Wire κ (Report Γ) := do
  let r ← engine κ J
  (readying J r.1.pid r.1.now (curry (shownCoins r.1.seen)) r.2 >>= signing J p).via (lift κ)
def network : Adversary (whole κ) (Report Γ) := fun v => coordinate κ J v.1
/-- The same program, with its first signature as output. -/
def signer : Adversary (whole κ) (Forgery (types Γ)) := fun v => (fun r => ⟨holding v.1, J.msg, J.output v.1 r⟩) <$> network κ J v

/-- The verifier accepts the first signature. -/
def first : Goal (whole κ) (Report Γ) := fun r c => (whole κ).verify c.log.pub c.log.pub.key.pk J.msg (J.output c.log.pub r)

theorem coordinate_eq (p : Public Γ.X) : J.coordinate p = J.pool >>= signing J p := rfl

/-! ## The moves after Roots -/
/-- A call of an oracle, a command, or a message of a step after Roots. -/
def Plain : Move (scheme Γ) → Prop
  | .oracle _ | .step _ _ (.inl _) => True
  | .step _ _ (.inr y) => (∀ l, y ≠ .coins l) ∧ y ≠ .roots
  | _ => False
open Game.Engine
variable {J} {P : Move (scheme Γ) → Prop} {α β ι : Type}
theorem only_needs {v : ι → Option β} {z : α} {k : (ι → β) → Net Γ α} (h : ∀ u, Only P (k u)) : Only P (needs v z k) := by
  unfold needs; split_ifs; exacts [h _, only_pure _]
theorem only_round [Fintype ι] {n who x} {read : Said Γ → Option β} (h : ∀ a, P (.step (J.L.S (who a)) n x)) :
    Only P (J.round (ι := ι) n who x read) := only_every fun a => only_map (Within.call (h a))
attribute [local irreducible] Within every below
variable (o : ∀ z, P (.oracle z))
include o
theorem only_oracle (z : Other Γ) : Only P (Honest.oracle z) := Within.call (o (.other z))
theorem only_standard (p : Common.P α) : Only P (standard p) := (Within.any p).via fun y _ => only_oracle o (.fips y)
theorem only_readying (h : ∀ j y, y.block = none → (∀ l, y ≠ .coins l) → y ≠ .roots → P (.step (J.L.S j) 0 (.inr y))) (pid dg d r) :
    Only P (readying J pid dg d r) :=
  only_needs fun _ => only_bind (only_round fun _ => h _ _ rfl nofun nofun) fun _ => only_needs fun _ =>
    only_bind (only_round fun _ => h _ _ rfl nofun nofun) fun _ => only_needs fun _ => only_bind (only_oracle o _) fun _ =>
      only_bind (only_oracle o _) fun _ => only_pure _
variable (h : ∀ j y b, y.block = some b → P (.step (J.L.S j) 0 (.inr y)))
include h
theorem only_closing (b u k c) : Only P (J.closing b u k c) :=
  only_bind (only_round fun _ => h _ _ _ rfl) fun _ => only_needs fun _ => only_bind (only_round fun _ => h _ _ _ rfl) fun _ =>
    only_needs fun _ => only_bind (Within.call (o (.view _))) fun _ =>
      only_bind (only_every fun _ => only_ite (only_oracle o _) (only_pure _)) fun _ => only_pure _
theorem only_block (p x b) : Only P (J.block p x b) := by
  unfold Job.block Job.opening
  exact only_bind (only_bind (only_round fun _ => h _ _ _ rfl) fun _ => only_needs fun _ => only_bind (only_oracle o _) fun _ =>
    only_bind (only_standard o _) fun _ => only_bind (only_oracle o _) fun _ => only_bind (only_round fun _ => h _ _ _ rfl) fun _ =>
    only_needs fun _ => only_bind (only_round fun _ => h _ _ _ rfl) fun _ => only_needs fun _ =>
    only_bind (only_every fun _ => only_every fun _ => only_ite (only_oracle o _) (only_pure _)) fun _ =>
    only_bind (only_round fun _ => h _ _ _ rfl) fun _ => only_needs fun _ => only_bind (only_below fun _ =>
      only_bind (only_every fun _ => only_oracle o _) fun _ => only_map (only_standard o _)) fun _ => only_pure _) fun _ =>
    only_elim (only_pure _) fun _ => only_elim (only_pure _) fun _ => only_closing o h ..
theorem only_blocks (p x l) : Only P (J.blocks p x l) := by
  induction l with
  | nil => exact only_pure _
  | cons b l ih => exact only_bind (only_block o h ..) fun _ => only_ite (only_pure _) (only_map ih)
omit o h
theorem plain_rest (p pid dg d r) : Only Plain (readying J pid dg d r >>= signing J p) :=
  only_bind (only_readying (fun _ => trivial) (fun _ _ _ a b => ⟨a, b⟩) ..) fun m => by
    cases m
    case ready => exact only_bind (only_round fun _ => trivial) fun _ => only_map (only_blocks (fun _ => trivial)
      (fun _ y _ e => by cases y <;> cases e <;> exact ⟨nofun, nofun⟩) ..)
    all_goals exact only_pure _
end Pingo.Witness.Signs
