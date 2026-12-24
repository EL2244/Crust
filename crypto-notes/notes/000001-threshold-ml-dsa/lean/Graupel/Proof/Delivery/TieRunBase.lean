import Graupel.Proof.BindSlot
import Graupel.Proof.HeadPoly
import Graupel.Proof.RangeWitBase
import Graupel.Proof.RowsField
import Graupel.Proof.Top.OutKeys
import Graupel.Proof.TwoRowsLimbs
import Graupel.Proof.TwoSignCoreEarly
import Graupel.Proof.TwoSignLabelAll
import Graupel.Proof.TwoSignLockNine
import Graupel.Proof.TwoSignLockTen
import Graupel.Proof.TwoSignSetCount
import Graupel.Proof.TwoSignTableAll
import Graupel.Proof.TwoSignTopShape
import Graupel.Proof.TwoUpFit
import Graupel.Witness.RunGame
open Graupel.Control
/-! # Graupel: rounds of the honest coordinator when fixed primitives answer the honest parties

The reduction to the PRF answers the calls of honest parties through the hosting of Graupel.Out. At fixed answers, a
party's calls get the answers of primitives that hold the fixed random functions. These lemmas follow Control's rounds
for that host. -/
noncomputable section
namespace Graupel.Luck.Tie
open Classical Finset Function Common Common.Threshold Graupel.Control
variable {E : Evaluator} {F F' : Primitives E} {T N n run : ℕ} {C S : Finset Party} {α β : Type} {g : (z : Oracle) → z.Ans}
  {pub : Table} {cmd cmd' : Party → ℕ → Command types → Prop} {x : Command types ⊕ Input} {w : Conf F T N}

variable (F F' T N) in
/-- The host in which each party's calls get the answers of F' under the party's keys. -/
abbrev hostOf := hosting F T N call (Out.direct F')
variable (F F' T N) in
/-- Each result of the program meets P when this host serves it and g answers the random oracles. -/
def Serves (g : (z : Oracle) → z.Ans) (p : Player F T N α) (w : Conf F T N) (P : α × Conf F T N → Prop) : Prop :=
  Sure g (p.serve (hostOf F F' T N) (w, ())) fun r => P (r.1, r.2.1)
theorem Serves.bind {p : Player F T N α} {f : α → Player F T N β} {P P'} (h : Serves F F' T N g p w P)
    (h' : ∀ r, P r → Serves F F' T N g (f r.1) r.2 P') : Serves F F' T N g (p >>= f) w P' := by
  refine sure_serve_bind.2 (Sure.mono h fun r u => ?_)
  obtain ⟨a, w', ⟨⟩⟩ := r
  exact h' (a, w') u
theorem Serves.map {p : Player F T N α} {f : α → β} {P : β × Conf F T N → Prop} (h : Serves F F' T N g p w fun r => P (f r.1, r.2)) :
    Serves F F' T N g (f <$> p) w P := h.bind fun _ u => u
theorem serves_asks {p : Prog Oracle Oracle.Ans α} {P} (h : Sure g p P) (w : Conf F T N) :
    Serves F F' T N g (asks F T N p) w fun y => P y.1 ∧ y.2 = w := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact ih _ h
theorem answer_stepH {i r x'} {Q : Output × State E → Prop} (ok : Out.Allowed F T N w i r x)
    (hx : input (w.state i).secrets x = some x') (h : Sure (answers F' g (w.state i).secrets.keys) (step (w.state i) r x') Q) :
    Sure g (hostOf F F' T N (.step i r x) (w, ())) fun y => ∃ o, Q (o, y.2.1.state i) ∧ y.1 = some (o, notes o) ∧
      y.2.1.log = w.log.add (.step i r x o (notes o)) ∧ ∀ j, j ≠ i → y.2.1.state j = w.state j := by
  dsimp only [hostOf]
  rw [show hosting F T N call (Out.direct F') (.step i r x) (w, ()) = _ from Out.hosting_step F T N call (Out.direct F') i r x w (), if_pos ok]
  have moved : Out.moved (w.state i) r x = step (w.state i) r x' := by
    show (input (w.state i).secrets x).elim _ _ = _; rw [hx]; rfl
  rw [moved]
  refine sure_map.2 ((Sure.serve (g := answers F' g (w.state i).secrets.keys) (P := Q) (s := ())
    (by rintro (_ | _ | _) <;> exact rfl) h).mono ?_)
  rintro ⟨y, ⟨⟩⟩ ⟨q, -⟩
  exact ⟨y.1, by dsimp only [Out.after]; erw [update_self]; exact q, rfl, rfl, fun _ ne => update_of_ne ne ..⟩
theorem answer_logH (i r x) : Sure g (hostOf F F' T N (.step i r x) (w, ())) fun y =>
    y.2.1.log = w.log ∨ ∃ o m, y.2.1.log = w.log.add (.step i r x o m) := by
  dsimp only [hostOf]
  rw [show hosting F T N call (Out.direct F') (.step i r x) (w, ()) = _ from Out.hosting_step F T N call (Out.direct F') i r x w ()]
  split_ifs
  exacts [sure_map.2 (sure_all _ fun _ => .inr ⟨_, _, rfl⟩), .inl rfl]
theorem round_shapeH (l : List Party) {w : Conf F T N} (h : Shape pub C n cmd w.log) (u : ∀ j ∈ l, ∀ c, x = .inl c → cmd j run c) :
    Serves F F' T N g (Control.round F T N run x l) w fun r => Shape pub C (n + l.length) cmd r.2.log := by
  induction l generalizing w n with
  | nil => exact h
  | cons j l ih =>
    refine Sure.bind (answer_logH j run x) fun r e => ?_
    obtain ⟨o, w', ⟨⟩⟩ := r
    refine (sure_serve_bind (p := Control.round F T N run x l)).2 (Sure.mono (ih (n := n + 1) ?_ fun i m => u i (.tail _ m)) fun _ s => s.more (by simp only [List.length_cons]; omega) fun _ _ _ => id)
    rcases e with e | ⟨o, m, e⟩ <;> (dsimp only at e; rw [e])
    exacts [h.more (by omega) fun _ _ _ => id, h.add (u j (.head _))]
theorem round_stepsH (l : List Party) (nd : l.Nodup) {w : Conf F T N} (clean : ∀ j ∈ l, ¬ w.log.Corrupt j)
    (fresh : x.isLeft → ∀ j ∈ l, ∀ c, ¬ w.log.Started j run c) (small : w.log.events.length + l.length ≤ 2 ^ 40)
    {Q : Party → Output × State E → Prop} (h : ∀ j ∈ l, ∃ x', input (w.state j).secrets x = some x' ∧
      Sure (answers F' g (w.state j).secrets.keys) (step (w.state j) run x') (Q j)) :
    Serves F F' T N g (Control.round F T N run x l) w fun r =>
      (∀ j ∈ l, ∃ o, r.1 j = some o ∧ Q j (o, r.2.state j) ∧ .step j run x o (notes o) ∈ r.2.log.events) ∧
      (∀ j ∉ l, r.1 j = none ∧ r.2.state j = w.state j) ∧ w.log.events ⊆ r.2.log.events := by
  induction l generalizing w with
  | nil => exact ⟨nofun, fun _ _ => ⟨rfl, rfl⟩, fun _ => id⟩
  | cons j l ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨x', hx, hs⟩ := h j (.head _)
    have other {i} (m : i ∈ l) : i ≠ j := fun e => out (e ▸ m)
    refine Sure.bind (answer_stepH ⟨clean j (.head _), allows_short (by simp at small; omega) .., fun u => fresh u j (.head _)⟩ hx hs) ?_
    rintro ⟨y, w', ⟨⟩⟩ ⟨o, q, rfl, log, same⟩
    dsimp only at q log same
    refine (sure_serve_bind (p := Control.round F T N run x l)).2 (Sure.mono (ih (w := w') nd (fun i m => log ▸ corrupt_add.not.2 (clean i (.tail _ m)))
      (fun u i m c s => (started_add (log ▸ s)).elim (fresh u i (.tail _ m) c) fun e => other m e.1)
      (by simp [log, Log.add] at small ⊢; omega) fun i m => same i (other m) ▸ h i (.tail _ m)) ?_)
    rintro ⟨r, v, ⟨⟩⟩ ⟨a, b, c⟩
    dsimp only at a b c ⊢
    rw [log] at c
    refine ⟨fun i m => ?_, fun i m => ?_, fun e m => c (.tail _ m)⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨o, update_self .., (b i out).2 ▸ q, c (.head _)⟩
      · obtain ⟨o, e, u⟩ := a i m
        exact ⟨o, (update_of_ne (other m) ..).trans e, u⟩
    · have ne : i ≠ j := fun e => m (e ▸ .head _)
      have u := b i fun u => m (.tail _ u)
      exact ⟨(update_of_ne ne ..).trans u.1, u.2.trans (same i ne)⟩
theorem round_allH (h : Shape pub C n cmd w.log) (small : n ≤ 2 ^ 30) (good : ∀ j ∈ S, j ∉ C)
    (fresh : x.isLeft → ∀ j c, ¬ cmd j run c) (more : ∀ i r c, cmd i r c → cmd' i r c) (u : ∀ j ∈ S, ∀ c, x = .inl c → cmd' j run c)
    {Q : Party → Output × State E → Prop} (spec : ∀ j ∈ S, ∃ x', input (w.state j).secrets x = some x' ∧
      Sure (answers F' g (w.state j).secrets.keys) (step (w.state j) run x') (Q j)) :
    Serves F F' T N g (Control.round F T N run x S.toList) w fun r => Shape pub C (n + 128) cmd' r.2.log ∧
      (∀ j ∈ S, ∃ o, r.1 j = some o ∧ Q j (o, r.2.state j) ∧ .step j run x o (notes o) ∈ r.2.log.events) ∧
      (∀ j ∉ S, r.1 j = none) ∧ w.log.events ⊆ r.2.log.events := by
  have len : S.toList.length ≤ 128 := by simpa using card_le_univ S
  refine Sure.mono (Sure.and (round_shapeH S.toList (h.more le_rfl more) fun j m => u j (mem_toList.1 m))
    (round_stepsH S.toList S.nodup_toList (fun j m c => good j (mem_toList.1 m) ((h.corrupt j).1 c))
      (fun l j _ c s => fresh l j c (h.started _ _ _ s)) (by have := h.short; omega) fun j m => spec j (mem_toList.1 m))) ?_
  rintro r ⟨a, b, c, d⟩
  exact ⟨a.more (by omega) fun _ _ _ => id, fun j m => b j (mem_toList.2 m), fun j m => (c j (mt mem_toList.1 m)).1, d⟩
theorem round_messageH {y : Input} (h : Shape pub C n cmd w.log) (small : n ≤ 2 ^ 30) (good : ∀ j ∈ S, j ∉ C)
    {Q : Party → Output × State E → Prop} (spec : ∀ j ∈ S, ∃ x', input (w.state j).secrets (.inr y) = some x' ∧
      Sure (answers F' g (w.state j).secrets.keys) (step (w.state j) run x') (Q j)) :
    Serves F F' T N g (Control.round F T N run (.inr y) S.toList) w fun r => Shape pub C (n + 128) cmd r.2.log ∧
      (∀ j ∈ S, ∃ o, r.1 j = some o ∧ Q j (o, r.2.state j) ∧ .step j run (.inr y) o (notes o) ∈ r.2.log.events) ∧
      (∀ j ∉ S, r.1 j = none) ∧ w.log.events ⊆ r.2.log.events :=
  round_allH (x := .inr y) h small good (fun u => by cases u) (fun _ _ _ => id) (fun _ _ _ u => by cases u) spec
end Graupel.Luck.Tie
