import MoulinUnaided.Statement.JoinedWire
import MoulinUnaided.Refused.Late.Statement
/-! # Requests that list attempts, after the lattice engine

The game after the engine's final check of `Statement/Joined`, where the scheme is that of `Statement/Lists`. A request lists attempts
of a batch, and it is refused if one of them is void. The win is that of Model.bearing, so no command to reshare voids it. Each
definition is the one of `Joined` or `JoinedWire` with the same name, on the scheme with lists. -/
noncomputable section
namespace MoulinUnaided.Requests
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open MoulinUnaided.Lists (τ' rounds' State lists model')
open Moulin.Engine (Tossed Top)
open MoulinUnaided.Layout (unlisted)
open IdealSigner (Oracle)
variable {Z : Members} {C : Finset ℕ} {R : ℕ} (Q : Caps)

/-- The adversary names no preprocessing, and asks for no void attempt. -/
def Open (live : Lives) : Move (lists Q) → Prop
  | .ideal _ (.inl (.name ..)) => False
  | .step _ _ (.inl (.sign ⟨_, _, _, .inr (sid, l)⟩)) => ∀ a ∈ l, live sid a
  | _ => True
/-- A move, which is answered by `h` if it is open and refused if not. -/
def gate {O σ : Type} {RO : O → Type} (live : Lives) (h : (x : Move (lists Q)) → σ → Prog O RO (x.Reply × σ)) :
    (x : Move (lists Q)) → σ → Prog O RO (x.Reply × σ)
  | .oracle z, w => h (.oracle z) w
  | .corrupt i, w => h (.corrupt i) w
  | .step i n x, w => if Open Q live (.step i n x) then h (.step i n x) w else pure (none, w)
  | .ideal c x, w => if Open Q live (.ideal c x) then h (.ideal c x) w else pure (none, w)
/-- The scheme's game as the protocol that follows the engine. -/
@[reducible] def rest (Z : Members) (C : Finset ℕ) (R : ℕ) : Engine.Rest (Z.setup C R) (Forgery τ') where
  σ := Config (lists Q) × Lives
  Z := Oracle
  Q := Move (lists Q)
  I := Unit × (ℕ → Option State)
  W := Entry
  T := Unit
  V := Oracle.Answer
  R := Move.Reply
  ν := Oracle.law
  init := pure (((), fun i => if i ∈ C then some (.init, fun _ => none) else none),
    ⟨⟨(), C.toList.map .corrupt⟩, fun _ => (.init, fun _ => none), (.empty, 0), .init _⟩, fun _ _ => False)
  answer x w := (fun r => (r.1, r.2, w.2)) <$> gate Q w.2 (model' Q).answer x w.1
  takes _ _ := True
  enter v e w := let t := taskOf v.key e.t; let b := w.1.shared.1.1
    if Takes Q C b v.sid t then do
      let b' := { b.name Q (· ∈ C) v.sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ with drawn := update b.drawn v.sid (← sample (handed v e)) }
      pure ((), { w.1 with shared := ((b', 0), w.1.shared.2) }, update w.2 v.sid (Live e.t (unlisted e.told)))
    else pure ((), w)
  last f w := (decide ·) <$> (model' Q).bearing.unanswered 4 f w.1
/-- The game after the final check. -/
abbrev after (Z : Members) (C : Finset ℕ) (R : ℕ) := (rest Q Z C R).after layout
/-- The final call of the functionality as a written program: it draws by `redrawn` and hands the result over. -/
def draw (Z : Members) (C : Finset ℕ) (R : ℕ) : Engine.Draw (rest Q Z C R) := fun v a u out w =>
  let t := taskOf v.key a.t; let b := w.1.shared.1.1
  if Takes Q C b v.sid t then (fun f => ((), { w.1 with shared := (({ b.name Q (· ∈ C) v.sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ with
    drawn := update b.drawn v.sid (some f) }, 0), w.1.shared.2) }, update w.2 v.sid (Live a.t (unlisted out.told)))) <$>
      sample (redrawn v a u out)
  else pure ((), w)
/-- The game after the final check with this program. The engine's solvers run this form. -/
abbrev drawn (Z : Members) (C : Finset ℕ) (R : ℕ) := (draw Q Z C R).after layout
/-- What the engine's runs ask of the world around them: tosses, draws, and the hand-over of outputs. -/
def around (Z : Members) (C : Finset ℕ) (R : ℕ) : (x : Top (rest Q Z C R).face) → Store Z C R → Prog Oracle Oracle.Answer (x.Reply _ × Store Z C R)
  | .base (.inr (none, .toss ρ v)), w => if w.2.length < R then
      (fun g => (some g, w.1, (ρ, v, g) :: w.2)) <$> sample (unif Engine.Coin) else pure (none, w)
  | .draw exact l, w => (·, w) <$> sample (l.pmf exact)
  | .enter v e, w => let t := taskOf v.key e.t; let b := w.1.1
    if Takes Q C b v.sid t then (fun f => (some (), ({ b.name Q (· ∈ C) v.sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ with drawn := update b.drawn v.sid (some f) },
      update w.1.2 v.sid (Live e.t (unlisted e.told))), w.2)) <$> sample (handed v (Engine.honestPart e))
    else pure (some (), w)
  | .base (.inl (.oracle z)), w => (·, w) <$> call z
  | .base (.inl (.step ..)), w | .base (.inl (.corrupt _)), w | .base (.inl (.ideal ..)), w
  | .base (.inr (some _, .toss ..)), w | .base (.inr (_, .final ..)), w => pure (none, w)

/-! ## From an adversary against the functionality to one against the scheme -/
/-- Clears the fields of void attempts in a sum outside the requests. -/
def cleared (live : Lives) (a : rounds'.Pl) (v : rounds'.V) : rounds'.V := (a.elim (fun x => clear (live x.sid) v.1) fun _ => v.1, v.2)
def patch (live : Lives) : (x : Move (lists Q)) → x.Reply → x.Reply
  | .ideal _ (.inr (.inr (.sum a))), r => r.map (·.map (cleared live a.1))
  | _, r => r
/-- The translator passes moves on, draws the tosses, tests each account and names its shares to the resource. -/
def translator (Z : Members) (C : Finset ℕ) (R : ℕ) : (x : (rest Q Z C R).Call) → Lives × Tossed (Z.setup C R) × Prep →
    Prog (Move (lists Q)) Move.Reply ((rest Q Z C R).Reply x × Lives × Tossed (Z.setup C R) × Prep)
  | .inl x, w => gate Q w.1 (fun x w => (patch Q w.1 x ·, w) <$> call x) x w
  | .inr (none, .toss ρ v), w => if w.2.1.length < R then
      (fun g => (some g, w.1, (ρ, v, g) :: w.2.1, w.2.2)) <$> sample (unif Engine.Coin) else pure (none, w)
  | .inr (some v, .final a u out), w => let t := taskOf v.key a.t
    if Engine.Consistent layout w.2.1 a u out then
      if Takes Q C w.2.2 v.sid t then do
        let _ ← call (Move.ideal (S := lists Q) none (.inl (.name v.sid t (names v a u out))))
        pure (some (), update w.1 v.sid (Live a.t (unlisted out.told)), w.2.1, w.2.2.name Q (· ∈ C) v.sid t ⟨0, 0, 0, 0, 0, 0, 0⟩)
      else pure (some (), w)
    else pure (none, w)
  | .inr (some _, .toss ..), w => pure (none, w)
  | .inr (none, .final ..), w => pure (none, w)
def translate (B : (rest Q Z C R).I → Prog (rest Q Z C R).Call (rest Q Z C R).Reply (Forgery τ')) :
    Adversary (lists Q) (Forgery τ') := fun i => Prod.fst <$> (B i).serve (translator Q Z C R) (fun _ _ => False, [], .empty)
/-- **The written draw has the distribution of the functionality's draw**, so the engine's solvers condition on nothing. -/
def Right : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ), Z.Ok C → (draw Q Z C R).Right layout
/-- **The functionality shows no more than the preprocessing of the scheme with lists.** -/
def Translates : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) B, Z.Ok C →
  (after Q Z C R).ideal.chance B ≤ Lists.Refused.forgery' Q C (translate Q B)
end MoulinUnaided.Requests
