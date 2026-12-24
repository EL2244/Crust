import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreSignA
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreGive
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf lastOf Loaded lookup_at lookup_ne phase_nil phase_form commons_length)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ}

namespace Both
/-- The logs grow, and all processes stay. -/
abbrev staying (w : Both W) (i : Party G) (new : Seen G) (e : Event (layered W)) : Both W :=
  w.ext (hashed w.s new) (w.S.log.add e) (update w.S.desk i (w.S.desk i)) (update w.B.desk i (w.mendedDesk i)) w.B.drawn
theorem Inv.stay (h : w.Inv m) {new x} {y : Said G} (A : Seen.Apart (new ++ w.s.seen)) (tr : True' w.g new []) (no : ∀ c v, (.inr (.inr (.inl c)), v) ∉ new)
    (n : y.stored = none) : w.Wider (hashed w.s new) (w.S.log.add (.step i run x y [])) (update w.S.desk i (w.S.desk i)) ∧
      (w.staying i new (.step i run x y [])).Inv m :=
  have V := h.wider (dS := update w.S.desk i (w.S.desk i)) A tr (later_step (i := i) (run := run) w.S.log x y []) fun j => by rw [update_eq_self]
  ⟨V, h.desks (d' := w.mendedDesk i) (dr := w.B.drawn) V (h.names_hashed V no) (h.stores_ext V (recs_same _ rfl) (recs_same _ rfl) (stored_step n))
    ⟨(h.static.armed i).1, fun r u => ((h.static.armed i).2 r u).ext V⟩ fun q => .inr ⟨q, rfl, rfl⟩⟩
/-- A process that steps at its age descends from each phase that its party opened at this age or below. -/
theorem Inv.line_next (h : w.Inv m) {a N x wd t₀ dS dB dr} (hl : (w.S.desk i).procs p = some a) (lv : a.proc.live) (dp : a.proc.depth ≠ 0)
    (V : w.Wider N (w.S.log.add (.step i run x ⟨wd, [], some (t₀, a.proc.rid, a.proc.age), none, [], none, []⟩ [])) dS) :
    let w' := w.ext N (w.S.log.add (.step i run x ⟨wd, [], some (t₀, a.proc.rid, a.proc.age), none, [], none, []⟩ [])) dS dB dr
    ∀ f v₀ o th H b ts msg, w'.Began i f v₀ o th H b ts msg → w.Opened f v₀ i → w'.Line i o.x.rid → a.proc.rid = o.x.rid →
      w.opened (v₀, i) < a.proc.age + 1 → a.proc.th = th ∧ ready a.proc.memory ∧ ∀ τ ∈ ts, Spent a τ := by
  intro w' f v₀ o th H b ts msg bg s ln e lt
  obtain ⟨-, -, -, -, -, -, ag, p₈⟩ := h.phases.opened i f v₀ o th H b ts msg (h.began_old V s bg) s
  refine (p₈ (ln.ext V)).1 p a hl lv dp e (lt_of_le_of_ne (Nat.lt_succ_iff.1 lt) fun c => ?_)
  have := ln
  rw [Line, ← e, show w'.S.log = w.S.log.add _ from rfl, ages_step] at this
  exact (List.nodup_cons.1 this).1 (e ▸ ag _ (c ▸ Nat.lt_succ_self _))
/-- The same for each context on which its party spoke. -/
theorem Inv.told_step (h : w.Inv m) {a N x wd t₀ dS dB dr} (hl : (w.S.desk i).procs p = some a) (lv : a.proc.live) (dp : a.proc.depth ≠ 0)
    (V : w.Wider N (w.S.log.add (.step i run x ⟨wd, [], some (t₀, a.proc.rid, a.proc.age), none, [], none, []⟩ [])) dS) :
    let w' := w.ext N (w.S.log.add (.step i run x ⟨wd, [], some (t₀, a.proc.rid, a.proc.age), none, [], none, []⟩ [])) dS dB dr
    ∀ v v₀ o th H b ts msg Y, (w.B.spoke.lookup (v, i)).isSome → w'.Began i true v₀ o th H b ts msg → Summed w'.s.seen v₀ v Y → w'.Line i o.x.rid →
      a.proc.rid = o.x.rid → w.told (v, i) < a.proc.age + 1 → Beyond a.proc v₀ Y.length := by
  intro w' v v₀ o th H b ts msg Y s bg sm ln e lt
  obtain ⟨ag, p₈⟩ := h.told_line (V.apart.mono V.seen) s (h.spoke_old V s bg sm) (h.summed_old V bg.seen s sm)
  refine p₈ (ln.ext V) p a hl lv dp e (lt_of_le_of_ne (Nat.lt_succ_iff.1 lt) fun c => ?_)
  have := ln
  rw [Line, ← e, show w'.S.log = w.S.log.add _ from rfl, ages_step] at this
  exact (List.nodup_cons.1 this).1 (e ▸ ag _ (c ▸ Nat.lt_succ_self _))
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
