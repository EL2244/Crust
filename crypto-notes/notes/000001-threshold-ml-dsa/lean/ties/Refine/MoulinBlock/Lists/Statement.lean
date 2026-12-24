import Refine.MoulinBlock.Statement.Joint
import Block.Requests.Plain.Statement
/-! # The joined game on the code, with requests that list attempts

This is the game of Block/Requests/Joined with the two changes of Statement/Joint: a block takes its layout, opened forms and refusals from
the code, and after the final check each step of a party is that of Statement/Game. In a request each listed attempt takes its step on
translated calls, and the model joins the messages of one round, as it keeps the list, the spent attempts and all that Statement/Joint leaves
to it. So the code that reads a list and writes the joint message (src/sign.rs) is not run here. The win is that of Block/Requests/Plain. -/
noncomputable section
namespace Refine.MoulinBlock.Lists
open Common Common.Threshold Common.Channels _root_.Moulin Classical Function
open Refine.MoulinUnaided (Setup)
open Refine.MoulinUnaided.Wire (Wide)
open _root_.Block (τ Caps In Ask Val reduction)
open _root_.Block.Requests hiding State step aside round caught
open _root_.Block.Joined (Members Lives rules taskOf Takes enrol Live handed)
open _root_.Block.Joined.Layout (opened)
open _root_.Block.Listed (Play Attacker face rest gate isOracle drawn admitted reduce)
open _root_.MoulinBlock.Engine (After Rest)
open MoulinTracked.Signer (Slot toLattices toForgery)
open IdealSigner (Oracle)
variable [g : Grade] (σ : Setup) (T : Joint.Tossing) (Q : Caps)

/-- A party on code, with its requests. -/
abbrev Held := State × (ℕ → Option Order)
abbrev Moved := Party' ((Option (ℕ × LateSeed × (Fin 21 → Fq)) × List (Note τ')) × Held)
/-- The step of one attempt on code, whose acts are caught before they reach the board. -/
def caught (p : Stepped) : Prog Oracle Oracle.Answer (List (Act Block.rounds Val F) × State) :=
  (fun r => (r.2, r.1.2)) <$> p.serve (fun
    | .inl (.inl z), l => (·, l) <$> call z
    | .inl (.inr (.name ..)), l => pure ((), l)
    | .inl (.inr (.fetch ..)), l => pure (none, l)
    | .inl (.inr (.join _)), l => pure ((), l)
    | .inl (.inr (.coin _)), l => pure (none, l)
    | .inr y, l => pure (Act.idle (τ := τ) y, l ++ [y])) []
def round (i n : ℕ) (s : Held) (o : Order) (x : Slot → Command τ ⊕ In) (notes : List (Note τ')) : Moved := do
  let (l, m) ← (turns (fun a m => caught (Played.step σ i (run n a) m.1 m.2 (x a))) o.list s.1).via fun z => .ask (.inl (.inl z)) .ret
  match placeOf o (sends l) with
  | none => pure ((none, []), m, s.2)
  | some p =>
    if let some k := follows l then call (R := Two _ (Act.Ans rounds')) (.inr (.follow k))
    call (R := Two _ (Act.Ans rounds')) (.inr (.send p (0, fun a => (((sends l).lookup a).map (·.2)).getD 0)))
    pure ((none, notes), m, update s.2 n o)
def aside (i n : ℕ) (s : Held) (x : Command τ ⊕ In) : Moved :=
  (fun r => ((r.1.1, r.1.2.filterMap Block.Requests.note), r.2, s.2)) <$> (Played.step σ i (run n none) s.1.1 s.1.2 x).via wide
def step (i n : ℕ) (s : Held) : Command τ' ⊕ In ⊕ Reply → Moved
  | .inl (.sign ⟨h, S, msg, .inr (sid, l)⟩) => if ok : l.Nodup ∧ ∀ a ∈ l, (sid, a) ∉ s.1.1.spent then
      round σ i n s ⟨sid, l, ok.1, msg, []⟩ (fun a => .inl (.sign ⟨hold h, S, msg, .attempt sid a⟩)) [.release []]
    else pure ((none, []), s)
  | .inl c => (plain c).elim (pure ((none, []), s)) fun c => aside σ i n s (.inl c)
  | .inr (.inl x) => aside σ i n s (.inr x)
  | .inr (.inr y) => (s.2 n).elim (pure ((none, []), s)) fun o => round σ i n s { o with view := y :: o.view } (fun a => .inr (y.at a)) []
/-- The machines on code, and the rules of the game with lists. -/
def onLists : Feed.Code (lists Q) := .onBoard (protocol' Q) Held (fun _ s => ((s.1, fun _ => none), s.2)) fun i n x _ s => step σ i n s x
def counted : Model (onLists σ Q).scheme :=
  { Model.static fun c => c.T - 1 with
    allows w _ _ x := {y : ℕ × Slot | ∃ h S msg l, y.2 ∈ l ∧ let c : Command τ' := .sign ⟨h, S, msg, .inr (y.1, l)⟩
      x = .inl c ∨ ∃ i n, w.Started i n c}.encard ≤ Q.attempts }
def answer : (x : Move (lists Q)) → Config (onLists σ Q).scheme → Prog Oracle Oracle.Answer (x.Reply × Config (onLists σ Q).scheme)
  | .oracle z, w => (counted σ Q).answer (.oracle z) w
  | .step i n x, w => (counted σ Q).answer (.step i n x) w
  | .ideal c x, w => (counted σ Q).answer (.ideal c x) w
  | .corrupt _, w => pure (none, w)
/-- The protocol that follows the engine, as rest words it, on these machines. -/
@[reducible] def later (Z : Members) (C : Finset ℕ) (R : ℕ) : Rest (Z.setup C R) (Forgery τ') :=
  let K := rest Q Z C R
  { σ := Config (onLists σ Q).scheme × Lives, Z := K.Z, Q := K.Q, I := K.I, W := K.W, T := K.T, V := K.V, R := K.R, ν := K.ν
    init := pure (((), fun i => if i ∈ C then some (.init, fun _ => none) else none),
      ⟨⟨(), C.toList.map .corrupt⟩, fun _ => ((.init, fun _ => none), fun _ => none), (.empty, 0), .init _⟩, fun _ _ => False)
    answer x w := (fun r => (r.1, r.2, w.2)) <$> gate Q w.2 (answer σ Q) x w.1
    takes _ _ := True
    enter v e w := let t := taskOf v.key (Block.Joined.Layout.coinOf e.told) e.t; let b := w.1.shared.1.1
      if Takes Q false C b v.sid t then (fun f : ℕ → Block.Fetched => ((), { w.1 with shared :=
        (({ enrol Q false C b v.sid t with drawn := update b.drawn v.sid f }, 0), w.1.shared.2) },
        update w.2 v.sid (Live e.t (opened e.told)))) <$> sample (handed v e)
      else pure ((), w)
    last a w := (decide ·) <$> Block.Listed.Plain.won _ a w.1 }
variable {Z : Members} {C : Finset ℕ} {R : ℕ}
/-- The chance of a forgery under the rules around the engine, with at most n runs. -/
def forged (n : ℕ) (A : Attacker Q Z C R) : ℝ := let K := (later σ Q Z C R).after (Joint.layoutOf σ T)
  (After.real (F := face Q Z C R) ⟨K.σ, K.Z, K.V, K.ν, K.init, fun | .inl x => K.answer (.inl x) | .inr x => K.answer (.inr x), K.enter, K.last⟩
    ⟨n, Joint.layoutOf σ T⟩).chance (admitted A)
omit g in
/-- **The game on the code has the value of the model's game**, if the set-up is lenient. -/
def SameGame : Prop := Wide → ∀ [Grade] σ T Q Z C R n (A : Attacker Q Z C R), σ.lenient → forged σ T Q n A = Block.Listed.Plain.joined Q n A
def Whole (κ e : ℝ) : Prop := ∀ σ T Q Z C R n (A : Attacker Q Z C R) k M (r m : ℝ), σ.lenient → Z.Ok C →
  Z.n ≤ 2 ^ 29 → n ≤ 2 ^ 64 → Q.resharings ≤ 2 ^ 22 → Q.blocks ≤ 2 ^ 52 → Q.attempts ≤ 2 ^ 60 → Q.names = 1 →
  (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M → k + M ≤ 2 ^ 190 → 0 ≤ r → 0 ≤ m →
  Block.Sizes.Hard (drawn Q false Z C R) (rules n) (admitted A) r m → let B := reduction Q C (unlist C (reduce Q n A))
  ∀ Y ∈ [toLattices Q.signer B + 1 / 2 ^ 4000, toForgery Q.signer B + 1 / 2 ^ 300],
    forged σ T Q n A ≤ κ * Y ^ e + 6.01 * 2 ^ 64 * r + 1.002 * 2 ^ 94 * m + 1.04 / 2 ^ 66
omit g in
/-- **The whole bound carries over**, at both parameter sets. -/
def Priced : Prop := Wide → @Whole ⟨.small⟩ 1.062 0.9991 ∧ @Whole ⟨.large⟩ 1.092 0.999
end Refine.MoulinBlock.Lists
