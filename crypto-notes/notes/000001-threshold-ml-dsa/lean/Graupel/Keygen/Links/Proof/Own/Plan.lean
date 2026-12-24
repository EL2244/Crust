import Graupel.Keygen.Links.Statement.Own
import Graupel.Keygen.Links.Proof.JoinMoved
import Graupel.Keygen.Links.Proof.Own.Net
/-! # The plan of the proof for the game with no hand-over

Tests of tags become calls of their own. Once a test passes only on a tag that was made, the game follows that of Joined. -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Own
open Classical Finset Function Common Common.Threshold Common.Channels Whole
open Moulin.Engine (Crs scene)
open MoulinUnaided MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Probed
open Program (rest rules Sized)
open Cut (session)
open Effects (sight)

/-! ## The two games with ideal tests -/
variable {T N : ℕ} {C : Finset Party} {R : ℕ} (J : Joint (Program.setup T N C R)) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
  (Q : ℕ) (L : Limits) (n : ℕ) {X υ : Type} {RX : X → Type}
/-- The rows of a run that passed its check. -/
def rows (s : Crs (Program.setup T N C R)) (a : Moulin.Engine.Run (Program.setup T N C R)) : Held := (a.kept.bind fun y => y.out.map (y, ·)).elim 0 fun y =>
  Program.held (Program.unlisted (y.2.held.map ((scene (rules T N C R n) s a.dg.1).share a.party y.1.σ)))
abbrev netP (s : Crs (Program.setup T N C R)) := hostP (RX := RX) J.wider (rules T N C R n) L s (Later J loads F Q)
def ownP (s : Crs (Program.setup T N C R)) : (x : (Move (J.face loads F Q) J.engine ⊕ Small J.engine) ⊕ X) → State J loads F Q →
    OpenP (Later J loads F Q) J.engine RX (Two (Asking (J.face loads F Q) J.engine) RX x × State J loads F Q)
  | .inl (.inl (.pass c _ tags)), ((w, k), p) => w.2.2.1.runs[c]?.elim (pure (none, (w, k), p)) fun a =>
    let d := a.dg; let i : Party := .ofNat 128 a.party; let name := nameOf d
    if (a.kept.bind (·.out)).isSome ∧ Bare d.1 ∧ p (name, i) = none then
      (fun t => if ∀ ok ∈ t, ok then (some (), (w, (k.1.1, seat J loads F Q name i (rows n s a) k.1.2), k.2), update p (name, i) d.2)
        else (none, (w, k), p)) <$> (((univ.erase a.party).sort (· ≤ ·)).mapM fun j =>
          test w.2.2.2.1.1 a.party j (.inl (.final, j, a.party, between j a.party d, [])) (tags j)).via fun y => .ask (.inr (.inr y)) .ret
    else pure (none, (w, k), p)
  | .inl (.inl (.base (.inl (.name _)))), u => pure (some (), u)
  | .inl (.inl (.base (.inl (.within name (.inr (.inr (.inr (i, .begin ..)))))))), (u, p) => match p (name, i) with
    | some l => (fun r => (r.1, r.2, p)) <$> netP J loads F Q L n s
        (.inl (.inl (ordered J loads F Q name i (.begin name (closingReply :: l) (fun _ => some i) fun j =>
          if h : i.val < N ∧ j.val < N then u.1.2.2.2.1.1 (keyOf name ⟨i, h.1⟩ ⟨j, h.2⟩) ⟨i, h.1⟩ ⟨j, h.2⟩ else 0)))) u
    | none => pure (some none, u, p)
  | x, (u, p) => (fun r => (r.1, r.2, p)) <$> netP J loads F Q L n s x u
abbrev Cuts (RX : X → Type) (υ : Type) := (y : X) → υ → Prog (Crossed.Side J.plan) (fun _ => Unit) (RX y × υ)
variable {J} (H : Cuts J RX υ)
/-- The oracles pass on, H answers the further calls and cuts sides, and the store answers all streams. -/
def low : (y : (Later J loads F Q).Z ⊕ X ⊕ Probe (Read (Program.setup T N C R)) Key) → υ × Store J →
    Prog (Outer J) Outer.Ans (Two (Later J loads F Q).V (Two RX (Probe.Ans (Wide.Ans J.engine))) y × υ × Store J)
  | .inl (.inl z), u => .ask (.inl z) fun r => .ret (r, u)
  | .inl (.inr (.inl y)), u => (fun r => (r.1.2, u.1, r.2)) <$> look (y.1.1 = some y.1.2.2, .inr y.2) u.2
  | .inl (.inr (.inr y)), u => .ask (.inr y) fun r => .ret (r, u)
  | .inr (.inl x), u => (fun r => (r.1.1, r.1.2, r.2, u.2.2)) <$> (H x u.1).serve (fun s M => pure ((), more M s)) u.2.1
  | .inr (.inr y), u => (fun r => (r.1, u.1, r.2)) <$> probe y u.2
variable {loads F Q}
def stored (U : υ) (p : OpenP (Later J loads F Q) J.engine RX Prop) : Prog (Outer J) Outer.Ans Prop :=
  (fun r => r.1 ∧ ¬ r.2.2.1.late) <$> p.serve (low loads F Q H) (U, ⟨fun _ => False, fun _ => False, False⟩, fun _ => none)
/-- The game of Own before its streams get their sides, with real tests and with tests as calls. -/
def opened (A : Player J loads F Q RX) : Named.Open (Later J loads F Q) J.engine RX Prop := do
  let s ← constants
  let (a, t) ← (A ((), s)).serve (host J loads F Q L n s) ((Program.Fixed.start L s, (J.late.neN.default, []), []), fun _ => none)
  (· = true) <$> ((Later J loads F Q).last a t.1.2).via fun y => .ask (.inl y) .ret
def ownOpened (A : Player J loads F Q RX) : OpenP (Later J loads F Q) J.engine RX Prop := do
  let s ← constants
  let (a, t) ← (A ((), s)).serve (ownP J loads F Q L n s) ((Program.Fixed.start L s, (J.late.neN.default, []), []), fun _ => none)
  (· = true) <$> ((Later J loads F Q).last a t.1.2).via fun y => .ask (.inl y) .ret
/-- The chance of a program on a random function of side and input, where H cuts sides. -/
def apartChance (U : υ) (p : Named.Open (Later J loads F Q) J.engine RX Prop) : ℝ :=
  (Env.random Outer.dist).Pr <| aside (fun _ => unif Broad) <| Crossed.apart (π := J.plan) <|
    (Prod.fst <$> p.serve (Join.beneath (Later J loads F Q) H) U).via fun
      | .inl (.inl z) => .ask (.inl (.inl z)) .ret
      | .inl (.inr (.inl y)) => .ask (.inr (.inr (y.1.1 = some y.1.2.2, .inr y.2))) fun r => .ret r.2
      | .inl (.inr (.inr y)) => .ask (.inl (.inr y)) .ret
      | .inr (.inl s) => .ask (.inr (.inl s)) .ret
      | .inr (.inr y) => .ask (.inr (.inr (y.1 = some (session y.2).2.2, .inl y.2))) fun r => .ret r.1

/-! ## The sessions of the later rounds in both games -/
section
variable {Λ : Tools} (T N C loads F Q) (went : Λ.Name → Prop) (done : Λ.Name × Party → Prop) (owed : Λ.Name → Party → Held → Prop)
/-- A party that has not passed is blank in the first game, and it holds the rows that it is owed in the second. -/
def Seats (s : Λ.Name) (y y' : (wire Λ T N C loads F).S) : Prop := y'.1.2 = y.1.2 ∧ y'.2 = y.2 ∧ ∀ j, if done (s, j) then y'.1.1 j = y.1.1 j
  else y.1.1 j = .blank j ∧ ∃ x, owed s j x ∧ y'.1.1 j = { Seat.blank j with held := x, round := 22 }
structure Sessions (l l' : List (Λ.Name × (wire Λ T N C loads F).S)) : Prop where
  pairs : List.Forall₂ (fun y y' => y'.1 = y.1 ∧ Seats T N C loads F done owed y.1 y.2 y'.2) l l'
  begun : ∀ s, went s → s ∈ l.map (·.1) ∨ Q ≤ l.length
  only : ∀ s ∈ l.map (·.1), went s
end

/-! ## The steps -/
abbrev Each (p : ∀ T N C R (J : Joint (Program.setup T N C R)) (_ : Table → Prop) (E : Evaluator) (_ : Primitives E) (_ : ℕ) (_ : Limits) (_ : ℕ) (X υ : Type)
    (RX : X → Type) (_ : Cuts J RX υ), Prop) : Prop := ∀ T N C R J loads E F Q L n X υ RX H, p T N C R J loads E F Q L n X υ RX H
/-- With tests as calls, both games are the same programs, and a message costs 256 tests at most. -/
def Opens : Prop := Each fun T N C R J loads _ F Q L n _ _ RX _ => ∀ A : Player J loads F Q RX, let K := Later J loads F Q
  opened L n A = (ownOpened L n A).via (forgetO K) ∧
  Cut.opened J.wider (rules T N C R n) L K A = (openedP J.wider (rules T N C R n) L K A).via (forgetO K) ∧
  ∀ m, N ≤ 128 → (∀ y, (A y).Calls (· matches .inl (.inl (.begin ..)) | .inl (.inl (.reply ..)) | .inl (.inl (.pass ..))) m) →
    (ownOpened L n A).Calls (isTestO K) (256 * m) ∧ (openedP J.wider (rules T N C R n) L K A).Calls (isTestO K) (256 * m)
/-- Ideal tests change a chance by one guess for each test. -/
def Stores : Prop := Each fun _ _ _ _ J loads _ F Q _ _ _ _ RX H => ∀ U (p : OpenP (Later J loads F Q) J.engine RX Prop) (t : ℕ),
  p.Calls (isTestO _) t → |apartChance H U (p.via (forgetO _)) - (Env.random Outer.dist).Pr (stored H U p)| ≤ t / 2 ^ 256
/-- A quiet move runs alike on both sides, and it has its effect. -/
def Quiets : Prop := Each fun T N C R J loads _ F Q L n _ _ _ H => ∀ S, Sounds (rules T N C R n) S → 2 ≤ N → ∀ s x w l k k' U v v', Still x →
  (∀ a ∈ w.2.2.1.runs, S a) → Fewer v v' → Link (fun r r' => r.1.1 = r'.1.1 ∧ r.1.2.2 = k ∧ r'.1.2 = (repass l r.1.2.1, k') ∧ r.2.1 = U ∧
      r'.2.1 = U ∧ Fewer r.2.2 r'.2.2 ∧ match x, r.1.1 with
        | .inl x, y => Effect S x (sight w.2) v y (sight r.1.2.1.2) r.2.2 | .inr _, _ => r.2.2 = v ∧ sight r.1.2.1.2 = sight w.2)
    ((netP J loads F Q L n s (.inl x) (w, k)).serve (low loads F Q H) (U, v))
    ((netP J loads F Q L n s (.inl x) (repass l w, k')).serve (low loads F Q H) (U, v'))
/-- The later rounds run alike in related sessions, but for names and for an order to begin to a party that has not passed. A pass keeps
the relation. -/
def Laters : Prop := ∀ T N C R (J : Joint (Program.setup T N C R)) loads (E : Evaluator) (F : Primitives E) Q went done owed l l',
  Sessions (Λ := J.late) T N C loads F Q went done owed l l' → let M := many J.late T N C loads F Q
  (∀ x a a', (∀ s, x ≠ .name s) → (∀ s i b c d e, x = .within s (.inr (.inr (.inr (i, .begin b c d e)))) → done (s, i)) →
    Link (fun r r' => r.1 = r'.1 ∧ Sessions T N C loads F Q went done owed r.2.2 r'.2.2) (M.answer x (a, l)) (M.answer x (a', l'))) ∧
  (∀ f a a', M.last f (a, l) = M.last f (a', l')) ∧
  (∀ owed', (∀ s j x, went s → owed s j x → owed' s j x) → Sessions T N C loads F Q went done owed' l l') ∧
  (∀ s i h, ¬ went s → (∀ j, ¬ done (s, j)) → (∀ j, owed s j (h j)) → ∃ l'', M.enter h (s, l') = pure (s, l'') ∧
    Sessions T N C loads F Q (fun y => went y ∨ y = s) (fun y => done y ∨ y = (s, i)) owed (seat J loads F Q s i (h i) l) l'') ∧
  ∀ s i x, went s → ¬ done (s, i) → (∀ x', owed s i x' → x' = x) →
    Sessions T N C loads F Q (fun y => went y ∨ y = s) (fun y => done y ∨ y = (s, i)) owed (seat J loads F Q s i x l) l'
/-- With ideal tests the game of Own follows that of Joined. -/
def Follows : Prop := Each fun T N C R J loads _ F Q L n _ _ RX H => ∀ U (A : Player J loads F Q RX), Sized T N C →
  (stored H U (ownOpened L n A)).Below (stored H U (openedP J.wider (rules T N C R n) L (Later J loads F Q) (kept (passed A))))
/-- With real tests the chance in the game of Own exceeds that in the game of Joined by at most `512 m / 2²⁵⁶`. -/
def Passes : Prop := Each fun T N C R J loads _ F Q L n _ _ RX H => ∀ U (A : Player J loads F Q RX) qH q₂ M m q₁, Sized T N C →
  Bounded A qH q₂ M m q₁ → apartChance H U (opened L n A) ≤
    apartChance H U (Cut.opened J.wider (rules T N C R n) L (Later J loads F Q) (kept (passed A))) + 512 * m / 2 ^ 256
end Graupel.Keygen.Links.Own
