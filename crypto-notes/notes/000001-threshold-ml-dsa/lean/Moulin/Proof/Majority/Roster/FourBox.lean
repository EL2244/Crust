import Moulin.Proof.Majority.Roster.FourFacts
import Moulin.Proof.Majority.Roster.FourTally
import Moulin.Proof.Majority.Roster.Half
open Moulin.Engine MoulinUnaided MoulinUnaided.Layout MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof.Tally
open Classical Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Mid Top inTop)
open Moulin.Engine.Maj (Move World Rules)
open MoulinUnaided.Whole.SeedLayer (lower)
open _root_.Common (Nothing)
variable {G : Box.Setup} {α β ι Y : Type}

def noted (a : Account (eng G)) (pass : Bool) (m : ℕ × List ℕ) : ℕ × List ℕ :=
  if pass then (m.1 + 1, if a.Off then m.1 :: m.2 else m.2) else m
def onAsk {R : Join.Ask G → Type} (pass : ∀ rid a u out, R (.gate rid a u out) → Bool) : (x : Join.Ask G) → R x → ℕ × List ℕ → ℕ × List ℕ
  | .gate rid a u out, r => noted a (pass rid a u out r)
  | _, _ => id
abbrev nJoin := onAsk (G := G) (R := Join.Ask.Reply) fun _ _ _ _ => Option.isSome
abbrev nPad := onAsk (G := G) (R := Whole.PadLayer.Reply) fun _ _ _ _ => Option.isSome
abbrev nBind (x : Join.Ask G × Option ι) := onAsk (G := G) (R := Whole.CheckLayer.Reply) (fun _ _ _ _ r => r.1.isSome) x.1

theorem off_iff {a : Account (eng G)} {ρ} (h : a.t.to = some ρ) (u rid x) :
    a.Off ↔ ¬ OnCurve (Join.named a u ρ rid x).ρ 0 fun j p => (Join.named a u ρ rid x).off j (.inl p) := by
  simp only [Account.Off, h, Option.mem_def, Option.some.injEq, exists_eq_left']
  exact not_congr Taken.Lone.curve_spots
theorem translated (x : Join.Ask G) (m) : Tallies passes (Join.translate x) m fun r m' => m' = nJoin x r m := by
  rcases x with ⟨x, hx⟩ | ⟨ρ, v⟩ | ⟨rid, a, u, out⟩
  · cases x <;> first | exact hx.elim | exact fun _ => rfl
  · exact fun _ => rfl
  · simp only [Join.translate]
    cases hk : a.t.kind with
    | make ρ =>
      rintro (_ | r)
      · rfl
      · simp only [Tallies, passes, onAsk, noted, off_iff (a := a) (ρ := ρ) (by simp [Task.to, hk]) u rid
          (script a u out (placing (kindOf a.t))), ite_not, Option.isSome_some, if_true]
    | batch P home no K =>
      dsimp only; split
      · rintro (_ | r)
        · rfl
        · simp [Tallies, passes, onAsk, noted, Account.Off, Task.to, hk]
      · rfl
    | hand P home no ρ =>
      dsimp only; split
      · rintro (_ | r)
        · rfl
        · simp only [Tallies, passes, onAsk, noted, off_iff (a := a) (ρ := ρ) (by simp [Task.to, hk]) u rid
            (script a u out (placing (kindOf a.t))), ite_not, Option.isSome_some, if_true]
      · rfl
variable {m : ℕ × List ℕ} {P : α → ℕ × List ℕ → Prop}
theorem relayed {A : Unit → Prog (Join.Ask G) Join.Ask.Reply α} (h : ∀ i, Tallies nJoin (A i) m P) (j) :
    Tallies passes ((Whole.Parts.Layouts.relay G).run A j) m P :=
  .run _ h (fun _ => .pure _) (fun x _ m => Tallies.map ((translated x m).via (n' := below passes) (f := fun y => call (Sum.inl y)) fun _ _ _ => rfl)) (fun _ _ => rfl) j

theorem still_pass {x} : Still (below nJoin) (Whole.PadLayer.pass (G := G) (.up x)) := .call fun _ _ => rfl
theorem still_unpads (L) (l : List ℕ) : Still (below nJoin) (unpads (G := G) L l) := by
  induction l with
  | nil => exact .pure _
  | cons c l ih => exact still_pass.bind fun _ => ih.map _
theorem still_mask (y j r L l k) : Still (below nJoin) (mask (G := G) y j r L l k) := by
  refine .map ?_ _
  split
  exacts [Still.map (still_unpads L l) _, .sample _]
theorem still_cover (x o k) : Still (below nJoin) (Whole.PadLayer.cover (G := G) x o k) := still_pass.bind fun _ => by
  repeat' first | exact still_mask _ _ _ _ _ _ | exact .pure _ | split
theorem padded {A : Unit → Prog (Join.Ask G) Whole.PadLayer.Reply α} (h : ∀ i, Tallies nPad (A i) m P) (j) : Tallies nJoin (Whole.PadLayer.plain.run A j) m P := by
  refine .run _ h (fun _ => .pure _) (fun x k m => ?_) (fun _ _ => rfl) j
  rcases x with ⟨x, hx⟩ | ⟨ρ, v⟩ | ⟨rid, a, u, out⟩
  · cases x <;> first | exact hx.elim | exact Still.bind still_pass (fun _ => still_cover _ _ _) m | exact fun _ => rfl | rfl
  · exact fun _ => rfl
  · rintro (_ | f)
    exacts [rfl, fun _ => rfl]

variable (K : ℕ → Whole.LatticeCommit.ComKeys (eng G))
def nLow : (x : Whole.CheckLayer.Low G) → x.Reply → ℕ × List ℕ → ℕ × List ℕ | .pass x => nPad x | _ => fun _ => id
theorem still_id {Q : Type} {R : Q → Type} (p : Prog Q R β) : Still (N := ℕ × List ℕ) (fun _ _ => id) p := fun m => by
  induction p with
  | ret b => rfl
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem opened (x : Whole.CheckLayer.Low G) (n m) : Tallies (below nPad) (Half.opensLate K x n) m fun r m' => m' = nLow x r.1 m := by
  cases x with
  | pass x =>
    exact fun r => Tallies.map ((still_id (n.follow x r) _).via (n' := below nPad) fun _ _ _ => rfl)
  | commit => exact fun _ => rfl
  | opening => exact (Still.map (by split; exacts [.sample _, .pure _]) _) m
  | _ => rfl
theorem still_takes (b k r j y L S log) : Still nLow (takes (G := G) b k r j y L S log) := by
  have go : Still nLow (call (Low.pass (Whole.CheckLayer.net (G := G) r j (Whole.CheckLayer.up b y)))) := .call fun _ _ => rfl
  unfold takes
  dsimp only
  repeat' first | exact .pure _ | exact go.map _ | exact (Still.call fun _ _ => rfl).map _ | refine go.bind fun _ => ?_ |
    refine Still.bind (.call fun _ _ => rfl) fun _ => ?_ | split
theorem layered (b) (x : Join.Ask G) (log m) : Tallies nLow (Whole.CheckKeys.layer b K x log) m fun r m' => m' = nBind (ι := Unit) (x, none) r.1 m := by
  rcases x with ⟨x, hx⟩ | ⟨ρ, v⟩ | ⟨rid, a, u, out⟩
  · cases x
    case net r j y =>
      simp only [Whole.CheckKeys.layer]; split
      · rfl
      · exact fun _ _ => still_takes _ _ _ _ _ _ _ _ m
    all_goals first | exact hx.elim | exact fun _ => rfl
  all_goals exact fun _ => rfl
theorem lately (ring k) {B : Caller G ι Y α} (h : ∀ i, Tallies nBind (B i) m P) (j) :
    Tallies nPad ((Half.late ring k).run B j) m P := by
  refine .run _ h (fun _ => .map (fun m => ?_) _) (fun ⟨x, i⟩ z m => .map ?_) (fun _ _ => rfl) j
  · induction k with
    | ret => rfl
    | coin _ _ ih => exact ih
    | ask x _ ih => cases x; exacts [ih _, ih, ih]
  · have a (l x) : Tallies (below nPad) ((fun r => (r.1.1, r.1.2, r.2)) <$> (Whole.CheckKeys.layer (Rings.values ring l z.1)
        (l.keys (ring z.1 · |>.1)) x z.2.2.1).serve (Half.opensLate (l.keys (ring z.1 · |>.1))) z.2.2.2) m
        fun r m' => m' = nBind (ι := Unit) (x, none) r.1 m := ((layered _ _ x _ m).serve (opened _) _).map
    rcases x with x | ⟨ρ, v⟩ | ⟨rid, a', u, out⟩
    · exact (a _ _).map
    · exact (a _ _).map
    · cases i
      exacts [rfl, (a _ _).map]

end Moulin.Proof.Tally
