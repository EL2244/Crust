import Refine.MoulinBlock.Statement.Game
import Refine.MoulinBlock.Statement.Sessions
import Refine.MoulinBlock.Statement.Programs
import Block.Joined.Witness.Path
/-! # The joined game, with the code's layout, program and later messages

This is the game of Block.Joined.Statement.Joined with two changes. A block takes its ciphertexts, pairs and opened
slots from the code's tables, each round opens the forms that the translated program's shares define, and the program
refuses where the code refuses. After the final check the parties are the machines of Game, on translated calls. The adversary
is the same.

The model keeps the rest: the engine's party with its draws, which computes the shares of these forms, the layouts of key
generation and resharing, a block's outputs (the forms of the rows that it keeps, the attempts that are live and the map to a
party's shares), the weights of the final check, the rules around the engine, and all that Game leaves to it. So keep, weigh
and the transposes of the maps are not run here, and Programs has the claims on them. Channels, tosses, the reference string, the board and the pads are ideal. -/
noncomputable section
namespace Refine.MoulinBlock.Joint
open Aeneas Aeneas.Std Result Common Common.Threshold _root_.Moulin moulin_mpc moulin_block Classical Function
open Refine.MoulinUnaided (Setup Words)
open Refine.MoulinUnaided.Wire (Wide calls coinOf)
open _root_.Block (τ Caps scheme capped reduction hashed)
open _root_.Block.Joined
open _root_.Block.Joined.Layout (opened)
open _root_.MoulinBlock.Engine (Form Cell Results After Rest Layout)
open MoulinTracked.Signer (Loss bound toLattices toForgery)

/-! ## The layout that the code defines -/
/-- For all public signs, calls under which one toss gives them, and a reference string for the tables. -/
structure Tossing : Type 1 where
  (ext : _root_.MoulinBlock.Engine.Signs → moulin_unaided.Ext) (toss : toss.Coin) (crs : crs.Crs)
  gives : ∀ y, signsIn (@calls (ext y)) (coinOf toss) = y
/-- A value read from the result of a call, or d if the call fails. -/
def reading {α β : Type} (r : Result α) (d : β) (f : α → β) : β := if h : ∃ a, r = ok a then f h.choose else d
/-- The form of which each holder has the share f. -/
def formOf (f : Holder → Fp) : Form := (fun v => f (.party (Pi.single v 1) false), f (.party 0 true))
variable [g : Grade] (σ : Setup) (T : Tossing) {G : Engine.Setup}
/-- An end that the model's programs never reach. -/
def stray : _root_.MoulinBlock.Engine.Rounds G (Option Results) := .done (some ⟨[], []⟩)
/-- The call returns, and the first part of its result is a. -/
def Says {α β : Type} (r : Result (α × β)) (a : α) : Prop := ∃ x, r = ok (a, x)
/-- The rounds of the code, from a state of the program at each holder. They refuse if all holders refuse, end if all end, and
go on if all go on and send their shares of the forms that are read. All else is stray. A reply is cut or filled up with zeros
to the round's length. The rounds F give the outputs, and bound the number of rounds. -/
def followed [moulin_unaided.Ext] : _root_.MoulinBlock.Engine.Rounds G (Option Results) →
    (Holder → Result (program.BlockProgram × program.Program)) → _root_.MoulinBlock.Engine.Rounds G (Option Results)
  | .done o, st => let all a := ∀ h, Says (st h >>= fun x => x.1.stage x.2) a
    if all (.Err .OpenedValue) then .done none else if all (.Ok false) then o.elim stray (.done <| some ·) else stray
  | .step _ _ _ next, st =>
    let staged h := st h >>= fun x => x.1.stage x.2
    let sent h := staged h >>= fun r => program.Program.pending r.2.2
    let n := reading (sent .coordinator) 0 (·.val.length)
    let v := (List.range n).map fun i => formOf fun h => reading (sent h) 0 fun x => (x.val[i]!.val : Fp)
    if ∀ h, Says (staged h) (.Err .OpenedValue) then .done none
    else if ∀ h, Says (staged h) (.Ok true) ∧ ∃ x, sent h = ok x ∧ Words x.val (v.map h.share) then
      .step false false v fun heard => followed (next heard) fun h => do
        let r ← staged h
        let p ← program.Program.receive r.2.2 (σ.hand fun s => Words s.val ((List.range n).map (heard.v.getD · 0)))
        ok (r.2.1, p)
    else stray
/-- The program of a block at a holder, on the opened slots and under the toss. -/
def started [moulin_unaided.Ext] (cells : Fin 728 → Cell → Fp) (h : Holder) := do
  let t ← tables.Tables.new eighteen T.crs
  let p ← begin h t.placement.layout (σ.hand (Starts .block h))
  let x := σ.hand fun x : Slice U64 × Slice U64 => Products .block h x.1 x.2 cells
  let p ← program.Program.take_products p x.1 x.2
  program.BlockProgram.new p t.placement t.mixer T.toss (Code.params σ)
/-- The ciphertexts, the pairs and the opened slots lie within the model's counts. -/
def Ranged (x : layout.Layout) : Prop := x.ciphertexts.val ≤ 656 ∧ x.pairs.val.length ≤ 728 ∧
  (∀ a ∈ x.pairs.val, a.val[0]!.val < 656 ∧ a.val[1]!.val < 656) ∧
  ∀ r ∈ x.shown.val, 16384 * x.ciphertexts.val ≤ r.start.val ∧ r.end.val ≤ 16384 * (x.ciphertexts.val + x.pairs.val.length)
/-- The layout of a block, where L gives the outputs. It counts as a block only within these counts. A block deals nothing. -/
def blockLayout (L : Layout G) : Layout G :=
  let l {β : Type} (d : β) (f : layout.Layout → β) :=
    reading (tables.Tables.new eighteen T.crs) d fun t => f t.placement.layout
  { block := l false (decide <| Ranged ·), base := L.base, cts := l 0 (·.ciphertexts.val)
    pairs := l [] fun x => x.pairs.val.map fun a => (.ofNat _ a.val[0]!.val, .ofNat _ a.val[1]!.val)
    shown p c := l False fun x => ∃ r ∈ x.shown.val,
      r.start.val ≤ 16384 * (x.ciphertexts.val + p) + c ∧ 16384 * (x.ciphertexts.val + p) + c < r.end.val
    run cells u y := letI := T.ext y
      if ∀ h, Says (started σ T cells h) (.Err .OpenedValue) then .done none
      else followed σ (L.run cells u y) fun h => started σ T cells h >>= fun | (.Ok s, p) => ok (s, p) | _ => fail .panic }
variable {Z : Members} {C : Finset ℕ} {R : ℕ}
def layoutOf (t : Job Z C R) : Layout (Z.setup C R) := if t.kind matches .batch .. then blockLayout σ T (layout t) else layout t

/-! ## The game -/
variable (Q : Caps)
/-- The machines on code answer the moves of the scheme's game. No party is corrupted during the game. -/
def answer : (x : Move (scheme Q)) → Config (onCode σ Q).scheme →
    Prog IdealSigner.Oracle IdealSigner.Oracle.Answer (x.Reply × Config (onCode σ Q).scheme)
  | .oracle z, w => (capped (onCode σ Q).scheme Q).answer (.oracle z) w
  | .step i n x, w => (capped (onCode σ Q).scheme Q).answer (.step i n x) w
  | .ideal c x, w => (capped (onCode σ Q).scheme Q).answer (.ideal c x) w
  | .corrupt _, w => pure (none, w)
/-- The protocol that follows the engine, as rest words it, on these machines and with any goal. -/
@[reducible] def later {α : Type} (win : Goal (onCode σ Q).scheme α) (Z : Members) (C : Finset ℕ) (R : ℕ) : Rest (Z.setup C R) α :=
  let K := rest Q Z C R
  { σ := Config (onCode σ Q).scheme × Lives, Z := K.Z, Q := K.Q, I := K.I, W := K.W, T := K.T, V := K.V, R := K.R, ν := K.ν
    init := pure (((), fun i => if i ∈ C then some .init else none),
      ⟨⟨(), C.toList.map .corrupt⟩, fun _ => (.init, fun _ => none), (.empty, 0), .init _⟩, fun _ _ => False)
    answer x w := (fun r => (r.1, r.2, w.2)) <$> gate Q w.2 (answer σ Q) x w.1
    takes _ _ := True
    enter v e w := let t := taskOf v.key (Layout.coinOf e.told) e.t; let b := w.1.shared.1.1
      if Takes Q false C b v.sid t then (fun f : ℕ → Block.Fetched => ((), { w.1 with shared :=
        (({ enrol Q false C b v.sid t with drawn := update b.drawn v.sid f }, 0), w.1.shared.2) },
        update w.2 v.sid (Live e.t (opened e.told)))) <$> sample (handed v e)
      else pure ((), w)
    last a w := (decide ·) <$> win a w.1 }
/-- The same with both ways in, for the adversaries of the joined game. -/
def around {α : Type} (win : Goal (onCode σ Q).scheme α) (Z : Members) (C : Finset ℕ) (R : ℕ) : After (face Q Z C R) α :=
  let K := (later σ Q win Z C R).after (layoutOf σ T)
  ⟨K.σ, K.Z, K.V, K.ν, K.init, fun | .inl x => K.answer (.inl x) | .inr x => K.answer (.inr x), K.enter, K.last⟩
/-- The chance to meet the goal under the rules around the engine, with at most n runs. -/
def chance {α : Type} (win : Goal (onCode σ Q).scheme α) (n : ℕ) (A : (face Q Z C R).I × _root_.MoulinBlock.Engine.Crs (Z.setup C R) →
    Prog (Play Q Z C R) _root_.MoulinBlock.Engine.Move.Reply α) : ℝ :=
  ((around σ T Q win Z C R).real ⟨n, layoutOf σ T⟩).chance fun i => Prod.fst <$> (A i).serve (Block.Joined.admit Q) 0
/-- The chance of a forgery. -/
def forged (n : ℕ) (A : Attacker Q Z C R) : ℝ := chance σ T Q ((capped _ Q).unanswered 4) n A

/-! ## The claims -/
omit g in
/-- **The code's layout is the model's**, and the model's program has no stray end. -/
def SameLayout : Prop := (Wide → ∀ [Grade] σ T Z C R (t : Job Z C R), layoutOf σ T t = layout t) ∧
  ∀ G r x y, ¬ Leads (rounds G r x y) ⟨[], []⟩
omit g in
/-- **The game on the code has the value of the joined game**, if the set-up is lenient. -/
def SameGame : Prop := Wide → ∀ [Grade] σ T Q Z C R n (A : Attacker Q Z C R), σ.lenient → forged σ T Q n A = forgery Q n A
/-- The caps and counts of Block.Joined.Secure, in a lenient set-up. -/
def Counted (A : Attacker Q Z C R) (N k M : ℕ) : Prop := σ.lenient ∧ Z.Ok C ∧ 238 * Q.blocks ≤ N ∧ Q.attempts ≤ 2 ^ 60 ∧ Q.names = 1 ∧
  (∀ i, Law.Calls (isOracle Q) (A i) k) ∧ Sends (isOracle Q) A M
def Bounded (N : ℕ) (l : Loss) : Prop := ∀ σ T Q Z C R n (A : Attacker Q Z C R) α k M, Counted σ Q A N k M → 1 < α → α ≤ 2 ^ 16 →
  k + 510 * M ≤ 2 ^ 256 → let B := reduction Q C (reduce Q n A)
  forged σ T Q n A ≤ total Q n A (bound l Q.resharings α (toLattices Q.signer B) + Q.extra k M) ∧
  forged σ T Q n A ≤ total Q n A (bound l Q.resharings α (toForgery Q.signer B + hashed k M / 2 ^ 512) + Q.extra k M)
def Figured (N : ℕ) (κ e : ℝ) (r : ℕ) (f : ℝ) (d : ℕ) : Prop := ∀ σ T Q Z C R n (A : Attacker Q Z C R) k M, Counted σ Q A N k M →
  n ≤ 2 ^ r → Q.resharings ≤ 2 ^ 22 → k + M ≤ 2 ^ 180 → let K := drawn Q false Z C R; let B := reduction Q C (reduce Q n A)
  let sum (x : ℝ) := K.trapdoorTerms (rules n) (admitted A) + f * (K.hidingTerms (rules n) (admitted A) + κ * x ^ e) + 1 / 2 ^ d
  forged σ T Q n A ≤ sum (toLattices Q.signer B + 1 / 2 ^ 4000) ∧ forged σ T Q n A ≤ sum (toForgery Q.signer B + 1 / 2 ^ 300)
omit g in
/-- **The bounds of the joined game carry over**, at each set as the only set under the key, and in numbers. -/
def Carried : Prop := Wide →
  ((@Bounded ⟨.small⟩ (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @Bounded ⟨.small⟩ (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
    @Bounded ⟨.large⟩ (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @Bounded ⟨.large⟩ (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩) ∧
  (@Figured ⟨.small⟩ (2 ^ 60) 1.06 0.9991 60 1.0001 69 ∧ @Figured ⟨.small⟩ (2 ^ 64) 1.24 0.9982 64 1.0012 66) ∧
    @Figured ⟨.large⟩ (2 ^ 60) 1.09 0.999 60 1.0001 69 ∧ @Figured ⟨.large⟩ (2 ^ 64) 1.37 0.9976 64 1.0012 66
omit g in
/-- **The game can be played and won.** Calls that give all signs exist. In a lenient set-up with two honest parties, the relay
of Block.Joined.Witness.Path reaches a valid signature that is built from the four rounds, through key generation and a
block on the engine, and its forger, which bets on t₁ = 0, wins. Both chances are shown to be positive along the model's paths,
on which the key, the matrix and the nonce are 0 and the hash is constant. The claim does not show that the code, and not the
model's step in its place, formed the messages after the final check. Delivers shows that for the game of Game. -/
def Playable : Prop := Nonempty Tossing ∧ (Wide → ∀ [Grade] σ T msg, σ.lenient → let Q := Block.Witness.caps
  let win : Goal (onCode σ Q).scheme (Session τ × Request τ) := fun x c => do
    pure ((← (capped _ Q).delivered x c) ∧ Block.Witness.Built c.log id (fun i => (c.state i).1)
      (Block.Witness.shown c.shared.2 c.log.Corrupt x.2.msg) 0 x.1 x.2)
  0 < chance σ T Q (Z := Path.pair) (C := ∅) (R := 2) win 4 (fun _ => Path.relay msg) ∧
    0 < forged σ T Q (Z := Path.pair) (C := ∅) (R := 2) 4 fun _ => Path.forger msg)
end Refine.MoulinBlock.Joint
