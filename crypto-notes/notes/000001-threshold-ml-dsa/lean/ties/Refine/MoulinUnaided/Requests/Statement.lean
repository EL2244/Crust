import Refine.MoulinUnaided.Statement.Game
import Refine.Feed.Reading
import MoulinUnaided.Requests.Plain.Statement
/-! # The game with lists and many tries, with the code's messages after the final check

This is the game of MoulinUnaided/Requests/Tries with the change of Active/Statement: after the engine's final check each step of a party is that of Statement/Game, on translated
calls. In a request each listed attempt takes its step on code, and the model joins the messages of one round, as it keeps the list, the spent attempts and all that
Active/Statement leaves to it. So the code that reads a list and writes the joint message (src/sign.rs) is not run here. The claims are for a lenient set-up, which runs the model's step
wherever the code does not take the values. Strict removes this for one try and single attempts, if each message fits a slice, and is not restated here. -/
noncomputable section
namespace Refine.MoulinUnaided.Requests
open Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided _root_.MoulinUnaided.Joined Classical Function
open _root_.MoulinUnaided.Lists (τ' rounds' Party' Order Reply turns placeOf sends follows wide hold plain run)
open _root_.MoulinUnaided.Requests (Tools Player Stream Want Storing plan asked pass second)
open _root_.MoulinUnaided.Requests.Tries (heard board logged upward screened Always reduce lattices collisions)
open _root_.MoulinUnaided.Active (Ora)
open OneKey (AtCaps)
open IdealSigner (Oracle)
variable (S : Setup) (G : ℕ) (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) (L : EngineWire.Limits) (n : ℕ) {α K₀ X : Type}

/-- A party on code, with its requests. -/
abbrev Held := State × (ℕ → Option Order)
abbrev Moved := Party' ((Option (ℕ × LateSeed × (Fin 21 → Fq)) × List (Note τ')) × Held)
/-- The step of one attempt on code, whose acts are caught before they reach the board. -/
def caught (p : Stepped) : Prog Oracle Oracle.Answer (List (Act rounds Val F) × State) :=
  (fun r => (r.2, r.1.2)) <$> p.serve (fun
    | .inl (.inl z), l => (·, l) <$> call z
    | .inl (.inr (.name ..)), l => pure ((), l)
    | .inl (.inr (.fetch ..)), l => pure (none, l)
    | .inr y, l => pure (Act.idle (τ := τ) y, l ++ [y])) []
def round (i k : ℕ) (s : Held) (o : Order) (x : Slot → Command τ ⊕ In) (notes : List (Note τ')) : Moved := do
  let (l, m) ← (turns (fun a m => caught (Played.step S i (run k a) m.1 m.2 (x a))) o.list s.1).via fun z => .ask (.inl (.inl z)) .ret
  match placeOf o (sends l) with
  | none => pure ((none, []), m, s.2)
  | some p =>
    if let some j := follows l then call (R := Two _ (Act.Ans rounds')) (.inr (.follow j))
    call (R := Two _ (Act.Ans rounds')) (.inr (.send p (0, fun a => (((sends l).lookup a).map (·.2)).getD 0)))
    pure ((none, notes), m, update s.2 k o)
def aside (i k : ℕ) (s : Held) (x : Command τ ⊕ In) : Moved :=
  (fun r => ((r.1.1, r.1.2.filterMap Lists.note), r.2, s.2)) <$> (Played.step S i (run k none) s.1.1 s.1.2 x).via wide
/-- `Lists.step` on code. -/
def listed (i k : ℕ) (s : Held) : Command τ' ⊕ In ⊕ Reply → Moved
  | .inl (.sign ⟨h, U, msg, .inr (sid, l)⟩) => if ok : l.Nodup ∧ ∀ a ∈ l, (sid, a) ∉ s.1.1.spent then
      round S i k s ⟨sid, l, ok.1, msg, []⟩ (fun a => .inl (.sign ⟨hold h, U, msg, .attempt sid a⟩)) [.release []]
    else pure ((none, []), s)
  | .inl c => (plain c).elim (pure ((none, []), s)) fun c => aside S i k s (.inl c)
  | .inr (.inl x) => aside S i k s (.inr x)
  | .inr (.inr y) => (s.2 k).elim (pure ((none, []), s)) fun o => round S i k s { o with view := y :: o.view } (fun a => .inr (y.at a)) []
/-- The step of `heard`, with the step on code in place of the model's. -/
def step (i k : ℕ) (x : Command τ' ⊕ In ⊕ Reply) (m : Held × Set ℕ) :=
  Prog.via (Q' := (Ora (Z.setup C R) ⊕ Want Q T.engine) ⊕ Act rounds' rounds'.V F)
    (R' := Two (Two (_root_.MoulinUnaided.Active.Ora.Ans _) (Want.Ans Q T.engine)) (Act.Ans rounds'))
    (fun | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret | .inl (.inr y) => .ask (.inl (.inr y)) .ret | .inr y => .ask (.inr y) .ret)
    (if x.isRight ∧ k ∉ m.2 then pure ((none, []), m) else do
      if ← (asked x).elim (pure True) fun y => .ask (.inl (.inr (.live y.1 y.2))) .ret then
        (fun r => (r.1, r.2, insert k m.2)) <$> (listed S i k m.1 x).via (pass Q T.engine)
      else pure ((none, []), m))
/-- The machines on code, under the compiler to real messages, and the rules of `board` on their log. -/
def machines : Feed.Code (Unkeyed (heard G Q T L n) T.suite) :=
  .unkeyed (heard G Q T L n) T.suite (Held × Set ℕ) (fun _ m => (((m.1.1, fun _ => none), m.1.2), m.2)) fun i k x _ m => step S Q T i k x m
def counted : Model (machines S G Q T L n).scheme :=
  { Model.static fun c => c.T - 1 with
    allows w _ _ x := {y : ℕ × Slot | ∃ h U msg l, y.2 ∈ l ∧ let c : Command τ' := .sign ⟨h, U, msg, .inr (y.1, l)⟩
      x = .inl c ∨ ∃ i k, w.Started i k c}.encard ≤ Q.attempts }
variable {G Q T L n} {κ : Capsule K₀} {σ : Slots}
/-- `Requests.Tries.game` on these machines. -/
def game (win : Goal (heard G Q T L n).onBoard α) (A : Player Q T L n κ σ X α) :
    Crossed.Reader (plan T) κ σ Oracle Oracle.Answer X (Octets 32) Stream :=
  ((machines S G Q T L n).readGame (counted S G Q T L n) C (logged win) (upward G A)).via fun
    | .inl (.inl (.inl z)) => .ask (.inl (.inl z)) .ret
    | .inl (.inl (.inr (.inl (.inl _)))) => pure ()
    | .inl (.inl (.inr (.inl (.inr _)))) => pure False
    | .inl (.inl (.inr (.inr (i, x)))) => .ask (.inr (i = some x.handle.2.2, .inl x)) fun r => .ret r.1
    | .inl (.inr y) => .ask (.inl (.inr y)) .ret
    | .inr (i, h, x) => .ask (.inr (second T i h, .inr x)) fun r => .ret r.2
variable [AddCommGroup (Octets 32)] (party : Fin σ.U → Fin Z.n) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : Storing T)
/-- The chance to reach a goal behind the screen. -/
def chance (win : Goal (heard G Q T L n).onBoard α) (A : Player Q T L n κ σ X α) : ℝ :=
  (Env.random Oracle.law).Pr (Crossed.unvoided party F₀ Ψ.prf (_root_.MoulinUnaided.Requests.flat T) (game S win (screened party A)))

/-- **The game on the code has the value of the model's game**, for each goal on the log, if the set-up is lenient. So each bound on a chance, with solvers that run
the model's game, and each positive chance of Requests/Tries and Requests/Plain holds for it. No claim shows that the code, and not the model's step in its place, formed the messages. -/
def SameGame : Prop := ∀ (S : Setup) G Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (α K₀ X : Type) (κ : Capsule K₀) (σ : Slots)
  [AddCommGroup (Octets 32)] party F₀ Ψ win (A : Player Q T L n κ σ X α), S.lenient →
  chance (G := G) S party F₀ Ψ win A = _root_.MoulinUnaided.Requests.Tries.chance party F₀ Ψ win A
open _root_.MoulinUnaided.Requests.Tries.Plain (won) in
/-- **In numbers**, for the win, caps, premises and solvers of Requests.Tries.Plain.Figure, which also counts the advantages. -/
def Figured : Prop := Always fun G Q Z C _ T L n _ _ κ σ _ _ _ party F₀ Ψ A k _ m w p _ => ∀ (S : Setup) ε ε', let B := screened party A
  S.lenient → Z.Ok C → Injective party → AtCaps Q Z L n 0 m w 0 → k ≤ 2 ^ 190 → p ≤ 2 ^ 200 → σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 →
  Crossed.Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' →
  Crossed.Hard party F₀ Ψ.prf (_root_.MoulinUnaided.Requests.flat T) (_root_.MoulinUnaided.Requests.Tries.game ((board G Q T L n).bearing.unanswered 4) B) (.random Oracle.law) ε ε' →
  let D g := reduction Q C (atKey g C (Lists.Keys.unlist C (reduce G party F₀ B)))
  let rest := 2 ^ 38 * (ε + 3 * ε') + lattices G party F₀ B + collisions G party F₀ B + 1 / 2 ^ 68 + G / 2 ^ 71
  chance (G := G) S party F₀ Ψ won A ≤ rest + 1.03 * ∑ g ∈ Finset.range G, (IdealSigner.toLattices Q.signer (D g) + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
  chance (G := G) S party F₀ Ψ won A ≤ rest + 1.03 * ∑ g ∈ Finset.range G, (IdealSigner.toForgery Q.signer (D g) + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
end Refine.MoulinUnaided.Requests
