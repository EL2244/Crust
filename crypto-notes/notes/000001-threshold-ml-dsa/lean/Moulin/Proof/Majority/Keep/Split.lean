import Moulin.Proof.Majority.Flow.Base
import Moulin.Proof.Majority.Game
noncomputable section
namespace Moulin.Engine.Maj
open Classical Finset
variable {G : Setup} {F : Face G} {m m' : Type → Type} (ρ : Rules G)

abbrev Move.Pick : Move F → Type
  | .base x => Option (F.R x) | .reply .. => Option Coin × Table G × Inputs | .coin _ => Option Coin | .gate .. => Option F.T
  | _ => Unit
def World.noteFour (w : World G) (d : Digest G) (g : Option Coin) : Option Coin × World G := match w.fours.lookup d.near with
  | some g => (some g, w)
  | none => (g, g.elim w fun g => { w with fours := (d.near, g) :: w.fours })
def World.noteTable (w : World G) (d : Digest G) (T : Table G) : World G := match d.rid with
  | some R => if (w.tables.lookup R).isSome then w else { w with tables := (R, T) :: w.tables }
  | none => w
def Run.took (a : Run G) (r : Common G) (p : Private G) : Run G := let n := a.dg.past.length
  { a with dg := ⟨a.dg.t, r :: a.dg.past⟩
           own := ⟨if n = 0 then p.named else a.own.named, if n = 1 then p.handed else a.own.handed,
             if n = 2 then p.off else a.own.off⟩ }
def Run.Draws (a : Run G) : Prop := a.dg.past.length = 1 ∧ a.seat ∈ a.dg.t.old ∧ a.dg.t.to.isSome
def World.coinFor (w : World G) (a : Run G) (e : Option Echo) (g : Option Coin) : Option Coin × World G :=
  if e = some .four then w.noteFour a.dg g else (some 0, w)
def World.drop (w : World G) (c : ℕ) (a : Run G) : World G := { w with runs := w.runs.set c { a with wait := none } }
def World.Starts (w : World G) (j : Party G) (t : Task G) : Prop :=
  t.Ok ∧ j ∈ (t.old ∪ t.new) \ G.C ∧ w.runs.length < ρ.nb ∧ ((honest t.old).head? = some j ∧ t.to.isSome →
    w.runs.countP (fun a => a.Leads ∧ a.dg.t.to.isSome) < G.R)
def World.Shows (w : World G) (d : Digest G) : Prop :=
  (d.t.new \ G.C).Nonempty ∧ w.NearTagged .four d ∧ w.NearTagged .one (d.upto 2)
def World.Gates (w : World G) (c : ℕ) (a : Run G) (l : Party G → Fin 3 → F4) : Prop :=
  a.Leads ∧ a.kept.isSome ∧ c ∉ w.passed ∧ w.Tagged .gate a.dg ∧ w.Closes a.dg l
def newRun (j : Party G) (t : Task G) : Run G := ⟨j, ⟨t, []⟩, ⟨fun _ => none, 0, 0⟩, 0, [], none, none⟩
def post : (x : Move F) → World G → x.Pick → x.Reply × World G
  | .base _, w, z => (z, w)
  | .start j t, w, _ => if w.Starts ρ j t then
      World.settle { w with runs := w.runs ++ [newRun j t] } ρ w.runs.length (newRun j t) (ρ.steps t j) else (none, w)
  | .reply c r p, w, z => match w.runs[c]? with
    | none => (none, w)
    | some a => match a.wait with
      | none => (none, w)
      | some (e, k) => if w.Admits c a e r then
          match w.coinFor a e z.1 with
          | (none, _) => (none, w)
          | (some g, w₁) => (w₁.noteTable (a.took r p).dg z.2.1).settle ρ c
              { a.took r p with lo := if a.Draws then z.2.2 else a.lo } (k ⟨r.body, g⟩)
        else (none, w.drop c a)
  | .coin d, w, z => if w.Shows d then w.noteFour d z else (none, w)
  | .gate c l _, w, z => match w.runs[c]? with
    | none => (none, w)
    | some a => if w.Gates c a l then (z, if z.isSome then { w with passed := c :: w.passed } else w) else (none, w)
  | .audit c, w, _ => (w.runs[c]?.filter (·.kept.isNone)).elim (none, w) fun a => (some (w.own ρ a), w.drop c a)
  | .look, w, _ => (w.runs.map fun a => (a.seat, a.dg, a.wait.bind (·.1)), w)
variable [Monad m] (μ : Mode F m)
def pre : (x : Move F) → World G → m x.Pick
  | .base x, _ => if F.outer x then some <$> μ.outer x else pure none
  | .reply c r p, w => match w.runs[c]? with
    | none => pure (none, 0, 0)
    | some a => match a.wait with
      | none => pure (none, 0, 0)
      | some (e, _) => if w.Admits c a e r then do
          let g ← if e = some .four ∧ w.fours.lookup a.dg.near = none then μ.four w a.dg else pure none
          match w.coinFor a e g with
          | (none, _) => pure (g, 0, 0)
          | (some _, w₁) => do
            let T ← match (a.took r p).dg.rid with
              | some R => if (w₁.tables.lookup R).isSome then pure 0 else μ.table w₁ R
              | none => pure 0
            let lo ← if a.Draws then μ.loose (w₁.noteTable (a.took r p).dg T) c (a.took r p) else pure 0
            pure (g, T, lo)
        else pure (none, 0, 0)
  | .coin d, w => if w.Shows d ∧ w.fours.lookup d.near = none then μ.four w d else pure none
  | .gate c l v, w => match w.runs[c]? with
    | none => pure none
    | some a => if w.Gates c a l then μ.gate w c a v else pure none
  | .start .., _ | .audit _, _ | .look, _ => pure ()
theorem coinFor_eq [LawfulMonad m] (w : World G) (a : Run G) (e : Option Echo) :
    (if e = some .four then w.four μ a.dg else pure (some 0, w)) =
      w.coinFor a e <$> if e = some .four ∧ w.fours.lookup a.dg.near = none then μ.four w a.dg else pure none := by
  show _ = (fun g => w.coinFor a e g) <$> _
  by_cases h : e = some .four
  · cases e' : w.fours.lookup a.dg.near <;> simp [h, e', World.four, World.noteFour, World.coinFor]
  · simp [h, World.coinFor]
theorem ite_bind' {β γ : Type} (p : Prop) [Decidable p] (a b : m β) (f : β → m γ) :
    (if p then a >>= f else b >>= f) = (if p then a else b) >>= f := by split <;> rfl
theorem answer_eq [LawfulMonad m] (x : Move F) (w : World G) : answer ρ μ x w = post ρ x w <$> pre μ x w := by
  show _ = (fun z => post ρ x w z) <$> _
  cases x with
  | base x => simp only [answer, pre, post]; split <;> simp
  | start j t =>
    by_cases h : w.Starts ρ j t <;> have h' := h <;> unfold World.Starts at h'
    · simp only [answer, pre, post, map_pure, h, if_pos h', if_true, newRun]
    · simp only [answer, pre, post, map_pure, h, if_neg h', if_false]
  | audit c => simp only [answer, pre, post, map_pure, World.drop]
  | look => simp only [answer, pre, post, map_pure]
  | coin d =>
    by_cases h : w.Shows d
    · have h' := h
      unfold World.Shows at h'
      cases e : w.fours.lookup d.near <;> simp [answer, pre, post, h, h', e, World.four, World.noteFour]
    · have h' := h
      unfold World.Shows at h'
      simp only [answer, pre, post, h, h', false_and, if_false, map_pure]
  | gate c l v =>
    cases e : w.runs[c]? with
    | none => simp [answer, pre, post, e]
    | some a =>
      by_cases h : w.Gates c a l <;> have h' := h <;> unfold World.Gates at h' <;>
        simp only [answer, pre, post, e, h, h', if_true, if_false, map_pure, and_self, not_false_eq_true]
  | reply c r p =>
    cases e : w.runs[c]? with
    | none => simp [answer, pre, post, e]
    | some a =>
      cases e' : a.wait with
      | none => simp [answer, pre, post, e, e']
      | some y =>
        obtain ⟨ec, k⟩ := y
        by_cases h : w.Admits c a ec r
        · simp only [answer, pre, post, e, e', h, if_true]
          rw [coinFor_eq, ite_bind' (ec = some Echo.four ∧ _), bind_map_left, map_bind]
          refine bind_congr fun g => ?_
          have hd : (a.took r p).dg = ⟨a.dg.t, r :: a.dg.past⟩ := rfl
          rcases hc : w.coinFor a ec g with ⟨_ | g', w₁⟩
          · simp [hc]
          · by_cases hD : a.Draws <;> have hD' := hD <;> unfold Run.Draws at hD' <;>
              simp only [hD, hD', hd, World.draw, if_true, if_false, and_self] <;>
              cases hR : (⟨a.dg.t, r :: a.dg.past⟩ : Digest G).rid with
              | none => simp only [hc, hR, World.noteTable, Run.took, e', pure_bind, map_pure, map_bind, hD', if_true]
              | some R =>
                cases hT : (w₁.tables.lookup R).isSome <;>
                  simp only [hc, hR, hT, World.noteTable, Run.took, e', pure_bind, map_pure, map_bind, bind_map_left, hD',
                    if_true, if_false, Bool.false_eq_true]
        · simp [answer, pre, post, e, e', h, World.drop]
end Moulin.Engine.Maj
