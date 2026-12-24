import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CorePlain
import MoulinHelped.Sealed.OnBytes.Proof.CoreSpoil
/-! # A phase gets a reply that it cannot read, and the process drops its batch -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (spoil_none spoil_some)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ}

theorem take_spoil (c : Seat G) (armed k) : c.take i W armed (.layer (.spoil k)) =
    pure (if isBatch c.proc.t ∧ c.proc.live ∧ (c.proc.memory.phases (k + 1)).isSome then some (.nothing, { c with proc.live := false }, none) else none) := by
  by_cases b : isBatch c.proc.t
  · rw [take_old b]
    by_cases u : c.proc.live ∧ (c.proc.memory.phases (k + 1)).isSome
    · rw [spoil_some u.1 u.2, if_pos ⟨b, u⟩]; rfl
    · rw [spoil_none u, if_neg fun v => u v.2]; rfl
  · rw [if_neg fun v => b v.1]; exact if_neg fun u => b (isBatch_iff.trans u)
open Both in
theorem step_spoil (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (k) : w.Steps i run (.inr (.give p (.layer (.spoil k)))) m := by
  have same {a c : Seat G} (sh : Shadow a c) : (isBatch c.proc.t ∧ c.proc.live ∧ (c.proc.memory.phases (k + 1)).isSome) ↔
      (isBatch a.proc.t ∧ a.proc.live ∧ (a.proc.memory.phases (k + 1)).isSome) := by
    have e₁ : c.proc.t = a.proc.t := by rw [sh.2.2.1]
    have e₂ : c.proc.live = a.proc.live := by rw [sh.2.2.1]
    have e₃ : (c.proc.memory.phases (k + 1)).isSome = (a.proc.memory.phases (k + 1)).isSome := by
      obtain ⟨u, v⟩ | ⟨_, _, u, v, -⟩ := sh.2.2.2.1.phases (k + 1) <;> rw [u, v] <;> rfl
    rw [e₁, e₂, e₃]
  by_cases go : ∃ a, (w.S.desk i).procs p = some a ∧ isBatch a.proc.t ∧ a.proc.live ∧ (a.proc.memory.phases (k + 1)).isSome
  swap
  · refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl hr ok => ⟨[], ?_, ⟨nofun, nofun⟩, fun _ _ => List.not_mem_nil, fun _ => ?_⟩
    · rw [take_spoil, if_neg fun n => go ⟨a, hl, n⟩]; rfl
    · dsimp only; rw [take_spoil, if_neg fun n => go ⟨a, hl, (same (ok.1.mended (i := i) w.B)).1 n⟩]; exact rights_pure ..
  obtain ⟨a, hl, go⟩ := go
  obtain ⟨u, -⟩ | ⟨_, a', u, hr, ok⟩ := h.procs i hi p
  · cases hl.symm.trans u
  cases hl.symm.trans u
  have sh := ok.1.mended (i := i) w.B
  obtain ⟨e₁, e₂, -⟩ := sh.public
  obtain ⟨μ, q, e⟩ : ∃ μ q, (w.B.mended i a').proc = { a.proc with memory := μ, quick := q } := ⟨_, _, sh.2.2.1⟩
  let b : Seat G := { a with proc.live := false }; let b' : Seat G := { w.B.mended i a' with proc.live := false }
  have dd : b'.proc.depth = b.proc.depth := e₁
  refine steps_some (wd := .nothing) (b := b) (y := none) (s' := w.s) h hl hr ?_ fun A _ _ => ⟨.nothing, b', none,
    w.booked i p (aged (w.B.mended i a') b'), w.d, w.z, w.u, w.used, w.fedX, w.opened, w.fedY, w.told, ?_, ?_, ⟨rfl, rfl⟩, acts_pure .., ?_⟩
  · rw [take_spoil, if_pos go]; rfl
  · rw [take_spoil, if_pos ((same sh).2 go)]; exact rights_pure ..
  · simp only [stamp, dd, b', b]; rw [e]
  · obtain ⟨V, I⟩ := h.less.grow_hashed (i := i) (p := p) (run := run) (new := []) (x := .inr (.give p (.layer (.spoil k)))) (y := spoke' i .nothing a b none)
      A.1 ⟨nofun, nofun⟩ nofun rfl
    have ok' := ok.ext (dB := update w.B.desk i (Both.placed (w.mendedDesk i) p none)) (dr := w.B.drawn) V
    have := I.seat (p := p) A.1 hi (a := aged a b) (a' := aged (w.B.mended i a') b')
      ⟨⟨sh.1, sh.2.1, by simp only [aged, dd, b', b]; rw [e], sh.2.2.2⟩, ok.2.1, ok.2.2.1, ok'.2.2.2.1, ok'.2.2.2.2.1, nofun⟩ (.dead fun u => by cases u.1)
    rwa [seated_grown h.static.log] at this
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
