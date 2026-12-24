import Adaptive.GuessRed
import Oracle.GenBaseA
/-! The relation between the game with adaptive corruption, the state of hold and the static game, under a fixed oracle. -/
namespace Threshold.Moulin.Guess
open Skel hiding upd
open Classical Orc
open E2E (Y upd)
noncomputable section
variable {Q σ C τ F : Type} (G : Face Q σ C τ) (m : Machine Q σ) (O : Q → Y) (V : Num → Com)

def Told (l : List (Ev σ)) : Prop := (wrote l).2 = ((replies l).filter (·.2 ≠ [])).map (·.1)
/-- No call faults, keys have their form, and stored shares show. -/
structure Tame (I : (Num → Com) → World σ → Prop) : Prop where
  told : ∀ e s x, LazyTools.Rets Told (m.exec e s x)
  corruption : ∀ W w p, I W w → I (corruption W p) w
  shed : ∀ W w p, I W w → I W (w.shed p)
  step : ∀ W w c, I W w → (∀ p ∈ w.actor c, Honest W p) → ∀ r, (under O (step m W w c)).Supp r → I W r.2
  flag : ∀ W w, I W w → w.flag = false
  ek : ∀ W w p b, I W w → w.ek p = some b → b.length = 1184 ∧ ∀ x ∈ b, x < 256
/-- The world of the static game. -/
def out (w : World σ) : World σ := { w with
  secret := fun p => if Honest V p then w.secret p else [], files := w.files.filter (Honest V ·.1)
  procs := w.procs.filter (Honest V ·.who), begun := w.begun.filter (Honest V ·.1) }
/-- The keys of the own parties are those that were claimed. -/
def thin (e : Id → Option Bytes) (w : World σ) : World σ := { w with ek := fun p => if Honest V p then w.ek p else e p }
def Read (w : World σ) (d : Num) : Prop := ∃ P ∈ w.procs, P.who.1 = d ∨ P.task.other = d
structure Kept (e : Id → Option Bytes) (u : List Id) (w : World σ) : Prop where
  read : ∀ x b, e x = some b → w.ek x = some b ∧ Read w x.1
  own : ∀ x ∈ u, ¬ Honest V x
  wait : ∀ x, ¬ Honest V x → e x = w.ek x ∨ x ∈ u
def mask (P : Proc σ) : Proc σ := if Honest V P.who then stub m P.who P.task.e P.task.other P.task.coins else P
def Named (w : World σ) (x : Octets) : Prop := ∃ p, Has w p x
/-- v is what hold knows of w. -/
structure Knows (w v : World σ) : Prop where
  ek : v.ek = w.ek
  secret : ∀ p, ¬ Honest V p → v.secret p = w.secret p
  procs : v.procs = w.procs.map (mask m V)
  files : v.files.filter (¬ Honest V ·.1) = w.files.filter (¬ Honest V ·.1)
  names : ∀ p x, Has v p x ↔ Has w p x
/-- W is V with fewer corrupt parties. -/
def Inside (W : Num → Com) : Prop := (∀ d, W d = { V d with bad := (W d).bad }) ∧ ∀ p, Honest V p → Honest W p
/-- The owners of processes after the command q. -/
def Grew (w w' : World σ) (q : Cmd Q) : Prop := w'.procs.map (·.who) = w.procs.map (·.who) ∨
  (match q with | .start .. | .copy .. => True | _ => False) ∧ ∃ p ∈ w.actor q, w'.procs.map (·.who) = w.procs.map (·.who) ++ [p]
def Face.fwd (v : World σ) (c : C) : C := ((G.cmd c).map fun q => G.up (shift V v q)).getD c
def Aux : Cmd Q → Prop | .xof _ | .claim .. => True | _ => False
/-- R w t t': t' is kept beside the static world when t is kept beside w. -/
structure Laws (R : World σ → τ → τ → Prop) : Prop where
  aux : ∀ q w t n, Aux q → G.inner w t (G.up q) = some q ∧ G.later w t n (G.up q) = t
  cmd : ∀ q, G.cmd (G.up q) = some q
  who : ∀ w t c q, G.inner w t c = some q → ∃ q', G.cmd c = some q' ∧ ∀ v : World σ, v.actor q' = v.actor q ∧ owner v q' = owner v q ∧
    ∀ W, Vouched W v q' = Vouched W v q
  only : ∀ w w' : World σ, w'.procs = w.procs → R w' = R w ∧ G.inner w' = G.inner w ∧ G.later w' = G.later w
  known : ∀ w v t c, v.procs = w.procs.map (mask m V) → G.inner v t c = G.inner w t c ∧ ∀ n, G.later v t n c = G.later w t n c
  far : ∀ w t t' c, R w t t' → (∀ p ∈ (G.cmd c).bind w.actor, Honest V p) →
    G.inner (out V w) t' (G.fwd V w c) = (G.inner w t c).map (shift V w) ∧ ∀ w', (match G.inner w t c with | some q => Grew w w' q | none => w' = w) →
      R w' (G.later w t w'.procs.length c) (G.later (out V w) t' (out V w').procs.length (G.fwd V w c))
  own : ∀ w t t' c p, R w t t' → (G.cmd c).bind (owner w) = some p → ¬ Honest V p → ∀ w',
    (match G.inner w t c with | some q => Grew w w' q | none => w' = w) → R w' (G.later w t w'.procs.length c) t'
def RT (w : World σ) (t t' : Time) : Prop := t'.now = t.now ∧ t.procs.length = w.procs.length ∧
  t'.procs = ((w.procs.zip t.procs).filter (Honest V ·.1.who)).map (·.2) ∧ t'.acts ⊆ t.acts
/-- The test at the end of the game with adaptive corruption is covered by the static one. -/
def Covered (R : World σ → τ → τ → Prop) (fin : End Q σ τ F) : Prop := ∀ W w t t' o e, Inside V W → (∀ p, Honest W p → Honest V p) → R w t t' →
  (under O (fin W o (lasting W w, t))).E ind ≤ (under O (fin V o (out V (thin V e w), t'))).E ind
/-- The static game for V. -/
def static (t : τ) (fin : End Q σ τ F) (A : Prog C Ans F) : Rat :=
  (((A.via (G.st m V) (start σ, t)).bind fun r => fin V r.1 r.2).run (lazy (MM.univ Y)) []).Pr (·.1)
theorem keep_none {α : Type} (l : List α) : l.filter (fun _ => false) = [] := List.filter_eq_nil_iff.2 fun _ _ => nofun
theorem keep_all {α : Type} (l : List α) : l.filter (fun _ => true) = l := List.filter_eq_self.2 fun _ _ => rfl
end
end Threshold.Moulin.Guess
