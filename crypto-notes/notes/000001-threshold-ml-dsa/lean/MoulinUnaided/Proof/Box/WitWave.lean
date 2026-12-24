import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Proof.Box.Base
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Wit
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type} {O : Table} {s s' : State G} {r c : ℕ} {j : Party G} {u : Run G} {P D : Finset (Party G)}
  {L : Seen G} {key : StoredShare} {i : Tn} {m : Bytes} {a : Request G}

def only (i : Tn) (x : α) : Tn → Option α := fun i' => if i' = i then some x else none
theorem only_self (x : α) : only i x i = some x := if_pos rfl
theorem only_map (x : α) (f : Tn → α → β) : (fun i' => (only i x i').map (f i')) = only i (f i x) := funext fun i' => by
  unfold only; split_ifs with e
  · rw [e]; rfl
  · rfl
theorem only_bind {γ : Type} (x : α) (y : β) (f : Tn → α → β → γ) :
    (fun i' => (only i x i').bind fun x => (only i y i').map (f i' x)) = only i (f i x y) := funext fun i' => by
  unfold only; split_ifs with e
  · rw [e]; rfl
  · rfl

def opening (O : Table) (r : ℕ) (P : Finset (Party G)) (key : StoredShare) (L : Seen G) (d : Auth Fp) (dw : Tn → Fin 768 → Fp) (i : Tn)
    (m : Bytes) (j : Party G) (p : Pool) (t : Ready) : Request G :=
  ⟨j, r, .request {i} m :: L, .request {i} m :: L, m, O.mu (key.pk p.A) m, p.A, p.ks, d, dw, fun _ => none, 0, 0, .two (only i t),
    some (only i fun g => (digitLine (t.rows.digit g) (dw i) g).sent (Least P j)), none, none⟩
def taken (p : Pool) (i : Tn) : Pool := { p with attempts := fun i' => if i' ∈ ({i} : Finset Tn) then none else p.attempts i' }
def began (s : State G) (P : Finset (Party G)) (b : PartyRun G) (a : Request G) : State G :=
  { s.put a.run a.party b with
    requests := s.requests ++ [a], tags := (a.party, a.run, a.start, none) :: s.tags
    met := s.met + if lead P = some a.party then 1 else 0 }
theorem step_wave {d dw p t} (e : s.place r j = ⟨L, .serving d dw p⟩) (ht : p.attempts i = some t)
    (hN : s.met + (if lead P = some j then 1 else 0) ≤ G.N) : fixed O (s.step r j (.batch P key) (.request {i} m)) =
      PMF.pure (some (.quiet, began s P ⟨L, .serving d dw (taken p i)⟩ (opening O r P key L d dw i m j p t))) := by
  have x : (fun i' => if i' ∈ ({i} : Finset Tn) then p.attempts i' else none) = only i t := funext fun i' => by
    simp only [mem_singleton, only]; split_ifs with c
    · rw [c, ht]
    · rfl
  simp only [State.step, e, State.begin, Run.parties, card_singleton]
  rw [if_pos ⟨singleton_nonempty i, fun i' c => by rw [mem_singleton.1 c, ht]; rfl, hN⟩, fixed_bind, fixed_digest, PMF.pure_bind,
    fixed_pure]
  simp only [congrFun x, only_map t fun i' y g => (digitLine (y.rows.digit g) (dw i') g).sent (Least P j)]
  rfl

def sw (s : State G) (c : ℕ) (b : Request G) (T : List (Tag G)) : State G := { s.request c b with tags := T ++ s.tags }
def gatedOf (row : Proof.Row) (a : Request G) (i : Tn) (y : Tn → Fin 256 → F) (t : Ready) (ch : Chal) : Tested :=
  ⟨∑ g, (digitLine (t.rows.digit g) (a.dw i) g).sigma (y i g), testLine t.rows.test row ch a.d.v, t.rows.cell, t.rows.cover, t.y1⟩
def afterTwo (u : Run G) (a : Request G) (i : Tn) (y : Tn → Fin 256 → F) (t : Ready) (ch : Chal) : Request G :=
  let x := gatedOf u.row a i y t ch
  { a with
    seen := .two y :: a.seen, picks := only i ch, W := y, attempts := .three (only i x)
    out3 := some (.two y :: a.seen, only i (x.test.sent (Least u.parties a.party))) }
theorem turn_two {t ch y} (e : a.attempts = .two (only i t)) (hc : ∀ wt, (O.pick u.row a.A a.mu wt).map (·.c) = some ch) :
    fixed O (s.turn u c a (.two y)) = PMF.pure (some (.quiet,
      sw s c (afterTwo u a i y t ch) [(a.party, a.run, .two y :: a.seen, none)])) := by
  simp only [State.turn, e]
  rw [fixed_bind, fixed_each_pure (a := curry (only i ch)) O fun b => fixed_each_pure O fun k => by
    unfold only; rw [curry]; split_ifs
    · rw [Option.elim_some, fixed_map, fixed_steer, PMF.pure_map, hc]
    · rfl, PMF.pure_bind, fixed_pure, uncurry_curry]
  have n := only_bind (i := i) t ch fun i' t ch => gatedOf u.row a i' y t ch
  simp only [gatedOf] at n
  rw [if_neg fun z => by simpa [only_self] using z i]
  simp only [congrFun n, only_map _ fun _ (x : Tested) => x.test.sent (Least u.parties a.party)]
  rfl
def fourth (row : Proof.Row) (t : Tested) (y : F) : F := t.σ + t.test.sigma y + (cellLine t.cell row (coords y 0)).sigma 0 - phi t.cover
def afterThree (u : Run G) (a : Request G) (i : Tn) (y : Tn → F) (t : Tested) : Request G :=
  { a with
    seen := .three y :: a.seen, testVal := y, attempts := .four (only i ⟨fun g => (t.cover g).unmasked, t.y1⟩)
    out4 := some (.three y :: a.seen, only i (fourth u.row t (y i))) }
theorem turn_three {t y} (e : a.attempts = .three (only i t)) : fixed O (s.turn u c a (.three y)) = PMF.pure (some (.quiet,
    sw s c (afterThree u a i y t) [(a.party, a.run, .three y :: a.seen, none)])) := by
  simp only [State.turn, e, only_map t fun _ t => (⟨fun g => (t.cover g).unmasked, t.y1⟩ : Covered)]
  rw [show (fun i' => (only i t i').map fun t => t.σ + t.test.sigma (y i') + (cellLine t.cell u.row (coords (y i') 0)).sigma 0 -
    phi t.cover) = _ from only_map t fun i' t => fourth u.row t (y i')]
  rfl
theorem turn_four {t ch y} (e : a.attempts = .four (only i t)) (e' : a.picks = only i ch) :
    fixed O (s.turn u c a (.four y)) = PMF.pure (some (.cover (only i (answered t.y1 a.ks ch + coverOn t.cover (y i))),
      sw s c { a with seen := .four y :: a.seen, attempts := .done } [])) := by
  simp only [State.turn, e]
  rw [← only_bind t ch fun i' t ch => answered t.y1 a.ks ch + coverOn t.cover (y i'), ← e']
  rfl

end MoulinUnaided.Box.Wit
