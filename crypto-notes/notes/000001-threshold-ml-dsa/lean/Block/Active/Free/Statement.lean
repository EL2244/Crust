import Block.Active.Keyed.Statement
/-! # Blocks on real messages, with no command to take up a block

In `Block/Active` a block enters only if an honest holder took it up by a command, before the first reply to its run, and the cap on blocks counts these
commands. The protocol has no such command. Here a block that passes its final check needs no command to enter. In place of the command, the first honest signer `i₀` of a
block reads its own store: it starts its run only if it holds a share under the number that the task cites, which is a part of the test C1. The other
signers make no such test, so the game admits more starts than the specification. The screen of `Block/Active/Keyed` stands in front of the parties, and
the win has no clause on lost runs, commands to reshare, lines or thresholds.

*What stays a device of the game.* A block is named by the number of the run of `i₀`, and it is dropped if a key session took this number.
The cap counts the calls to start a block at its `i₀`, refused ones
included, where the specification counts blocks that open toss 1. No party keeps this cap. Labels of runs from `2^80` on are kept free, and a reply to a run
that has not started is refused, as the engine refuses it. All else is as `Block/Active/Statement/Game` and `Block/Active/Keyed` list it. -/
noncomputable section
namespace MoulinBlock.Active.Free
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinUnaided (Octets)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.Active.Keyed (Known Moved Moved.Ans screen screened Few)
open MoulinTracked.Signer (toLattices toForgery)
open IdealSigner (Oracle)
variable [p : Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α K₀ X : Type}
  {κ : Capsule K₀} {σ : Slots} (party : Fin σ.U → Fin Z.n)

/-- The number of the share that the task cites, if it is a block and `j` is its first honest signer. -/
def cited (j : Fin Z.n) (t : Job Z C R) : Option ℕ := match t.kind with
  | .batch S _ old _ => if (Engine.honest (G := Z.setup C R) S).head? = some j then some old else none
  | _ => none
/-- Steps under a free label and the command to take up a block are refused. -/
def Barred (k : ℕ) : Command τ ⊕ (closed Q T L n).In × T.suite.Proof → Prop
  | .inl (.other (.coin ..)) => True
  | _ => 2 ^ 80 ≤ k

/-! ## The game -/
abbrev State (Q : Caps) (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) := Config (Unkeyed (heard Q T L n) T.suite)
abbrev Heard (T : Tools (Z.setup C R)) (κ : Capsule K₀) (σ : Slots) (X : Type) :=
  Reading (τ := τ) (Ora.Ans (Z.setup C R)) (MoulinUnaided.Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) T.suite
/-- A move goes through the screen to the parties, and the count becomes `u`. -/
def onward (y : Moved Q T L n κ σ X) (u : ℕ) (w : Known T σ) (g : State Q T L n) : Heard T κ σ X (y.Ans × ℕ × Known T σ × State Q T L n) :=
  (fun r => (r.1.1, u, r.1.2, r.2)) <$> ((screen party y w).via fun
    | .inl x => (up x).via fun y => .ask (.inl y) .ret
    | .inr y => .ask (.inr y) .ret).serve (reading (board Q T L n)) g
/-- **The tests.** The state holds the count of calls to start a block at its `i₀`, what the screen notes, and the parties. -/
def testing : (y : Moved Q T L n κ σ X) → ℕ × Known T σ × State Q T L n → Heard T κ σ X (y.Ans × ℕ × Known T σ × State Q T L n)
  | .inl (.step i k x), z => if Barred k x then pure (none, z) else onward party (.inl (.step i k x)) z.1 z.2.1 z.2.2
  | .inl (.ideal e (.inl (.engine (.inl (.start j t))))), z => match cited j t with
    | none => onward party (.inl (.ideal e (.inl (.engine (.inl (.start j t)))))) z.1 z.2.1 z.2.2
    | some old => if z.1 < Q.blocks then
        if ((z.2.2.state (Z.card j)).1.1.stored old).isSome then onward party (.inl (.ideal e (.inl (.engine (.inl (.start j t)))))) (z.1 + 1) z.2.1 z.2.2
        else pure (some (some false), z.1 + 1, z.2)
      else pure (some (some false), z)
  | .inl (.ideal e (.inl (.engine (.inl (.reply c r h x t))))), z => if c < z.2.1.runs.length then
      onward party (.inl (.ideal e (.inl (.engine (.inl (.reply c r h x t)))))) z.1 z.2.1 z.2.2 else pure (some (some none), z)
  | .inl (.ideal e (.inl (.engine (.inl (.pass c v t))))), z => onward party (.inl (.ideal e (.inl (.engine (.inl (.pass c (c, v.2) t)))))) z.1 z.2.1 z.2.2
  | y, z => onward party y z.1 z.2.1 z.2.2
/-- The resources where each number counts as taken up. -/
def opened (z : (heard Q T L n).Shared) : (heard Q T L n).Shared := (z.1, ({ z.2.1.1 with joined := Set.univ }, z.2.1.2), z.2.2)
/-- `readGame` from these resources, with the tests between the adversary and the parties. -/
def readers (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) : Heard T κ σ X Prop := do
  let (pub, state, shared) ← (heard Q T L n).setup.via fun y => .ask (.inl (.inl y)) .ret
  let (a, z) ← (A (pub, fun i => if i ∈ C then some (state i, .init _) else none)).serve (testing party)
    (0, ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩, ⟨⟨pub, C.toList.map .corrupt⟩, fun i => (state i, .init _), opened shared, .init _, ()⟩)
  (logged win a (plain z.2.2.log)).via fun y => .ask (.inl (.inl y)) .ret
/-- `Active.game` on it. -/
def game (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) :
    MoulinUnaided.Crossed.Reader (plan T) κ σ Oracle Oracle.Answer X (Octets 32) Stream :=
  (readers party win A).via fun
    | .inl (.inl (.inl z)) => .ask (.inl (.inl z)) .ret
    | .inl (.inl (.inr (.inl (.inl _)))) => pure ()
    | .inl (.inl (.inr (.inl (.inr _)))) => pure False
    | .inl (.inl (.inr (.inr (i, x)))) => .ask (.inr (i = some x.handle.2.2, .inl x)) fun r => .ret r.1
    | .inl (.inr y) => .ask (.inl (.inr y)) .ret
    | .inr (i, h, x) => .ask (.inr (second T i h, .inr x)) fun r => .ret r.2
variable [AddCommGroup (Octets 32)] (F₀ : K₀ → Half κ σ (MoulinUnaided.KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : Storing T)
def chance (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) : ℝ :=
  (Env.random Oracle.law).Pr (MoulinUnaided.Crossed.unvoided party F₀ Ψ.prf (flat T) (game party win A))

/-! ## The reduction -/
/-- It makes the same refusals, and it gives `i₀` the command under a free label before the start, with the number that the run will have. The state
holds the count and the number of runs. -/
def taking : (y : Moved Q T L n κ σ X) → ℕ × ℕ → Prog (Moved Q T L n κ σ X) Moved.Ans (y.Ans × ℕ × ℕ)
  | .inl (.step i k x), z => if Barred k x then pure (none, z) else .ask (.inl (.step i k x)) fun r => .ret (r, z)
  | .inl (.ideal e (.inl (.engine (.inl (.start j t))))), z =>
    let go (u : ℕ) : Prog (Moved Q T L n κ σ X) Moved.Ans (Option (Option Bool) × ℕ × ℕ) :=
      .ask (.inl (.ideal e (.inl (.engine (.inl (.start j t)))))) fun r => .ret (r, u, if r = some (some true) then z.2 + 1 else z.2)
    match cited j t with
    | none => go z.1
    | some old => if z.1 < Q.blocks then .ask (.inl (.step (Z.card j) (2 ^ 80 + z.1) (.inl (.other (.coin z.2 old))))) fun r =>
        if ∃ y ∈ r, y.2 ≠ [] then go (z.1 + 1) else pure (some (some false), z.1 + 1, z.2)
      else pure (some (some false), z)
  | .inl (.ideal e (.inl (.engine (.inl (.reply c r h x t))))), z => if c < z.2 then
      .ask (.inl (.ideal e (.inl (.engine (.inl (.reply c r h x t)))))) fun y => .ret (y, z) else pure (some (some none), z)
  | .inl (.ideal e (.inl (.engine (.inl (.pass c v t))))), z => .ask (.inl (.ideal e (.inl (.engine (.inl (.pass c (c, v.2) t)))))) fun y => .ret (y, z)
  | y, z => .ask y fun r => .ret (r, z)
def taken (A : Player Q T L n κ σ X α) : Player Q T L n κ σ X α := fun x => Prod.fst <$> (A x).serve taking (0, 0)

/-! ## Claims -/
omit p in
/-- **The command costs a forger nothing.** Its chance in this game is the chance of the reduction in the game with the command. -/
def Same : Prop := ∀ [Params] Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)]
  (party : Fin σ.U → Fin Z.n) F₀ Ψ (A : Player Q T L n κ σ X (Forgery τ)),
  chance party F₀ Ψ (Plain.early _) A = Keyed.chance party F₀ Ψ (Plain.early _) (taken A)
omit p in
/-- **The reduction keeps the order and the cap**, at one more step for each block. -/
def Counts : Prop := ∀ [Params] Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (α K₀ X : Type) (κ : Capsule K₀) (σ : Slots)
  (A : Player Q T L n κ σ X α) k s h m w p d, Few A k s h m w p d → Bounded (taken A) k (s + Q.blocks) h m w p d
/-- The figure of `Active.InNumbers` for the plain win in this game. The solvers run the screen and the reduction around the adversary. -/
def InNumbers (c e : ℝ) : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)]
  [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n) F₀ Ψ (A : Player Q T L n κ σ X (Forgery τ)) k s h m w q d ε ε' r μ,
  let B := screened party (taken A)
  Few A k s h m w q d → Z.Ok C → Injective party → AtCaps Q L n k (s + Q.blocks) h m (w + q) → σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 →
  MoulinUnaided.Crossed.Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' →
  MoulinUnaided.Crossed.Hard party F₀ Ψ.prf (flat T) (Active.game ((board Q T L n).bearing.unanswered 4) B) (.random Oracle.law) ε ε' → Hard party F₀ B r μ →
  let D := reduction Q C (reduced party F₀ B)
  ∀ Y ∈ [toLattices Q.signer D + 1 / 2 ^ 4000, toForgery Q.signer D + 1 / 2 ^ 300], chance party F₀ Ψ (Plain.early _) A ≤
    c * Y ^ e + 2 ^ 38 * (ε + 3 * ε') + 6.01 * 2 ^ 64 * r + 1.002 * 2 ^ 94 * μ + collisions party F₀ B + 0.7 / 2 ^ 66
omit p in
/-- **In numbers**, at both parameter sets. -/
def Figure : Prop := @InNumbers .small 1.062 0.9991 ∧ @InNumbers .large 1.092 0.999
end MoulinBlock.Active.Free
