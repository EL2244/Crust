import MoulinHelped.Sealed.OnBytes.Proof.CorePlain
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i : Party G} {run p : ℕ}

theorem spoil_none {a : Proc G} {k} (n : ¬ (a.live ∧ (a.memory.phases (k + 1)).isSome)) (l armed) : a.take i D l armed (.spoil k) = pure none := by
  show (if ¬ a.live then pure none else a.spoil k) = _
  by_cases lv : a.live
  swap; · exact if_pos lv
  rw [if_neg (not_not.2 lv), Proc.spoil, Option.not_isSome_iff_eq_none.1 fun u => n ⟨lv, u⟩]; rfl
theorem spoil_some {a : Proc G} {k} (lv : a.live) (e : (a.memory.phases (k + 1)).isSome) (l armed) : a.take i D l armed (.spoil k) =
    pure (some (.nothing, { a with live := false })) := by
  show (if ¬ a.live then pure none else a.spoil k) = _
  obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 e
  rw [if_neg (not_not.2 lv), Proc.spoil, e]; rfl
open Both
/-- A phase gets a reply that it cannot read, and the process drops its batch. -/
theorem step_spoil (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (k) : w.Steps i run (.inr (.give p (.spoil k))) m := by
  have same {a c : Proc G} (sh : Shadow a c) : c.live = a.live ∧ (c.memory.phases (k + 1)).isSome = (a.memory.phases (k + 1)).isSome :=
    ⟨by rw [sh.1], by obtain ⟨u, v⟩ | ⟨_, _, u, v, -⟩ := sh.2.1.phases (k + 1) <;> rw [u, v] <;> rfl⟩
  by_cases aw : ∃ a ∈ (w.S.desk i).procs p, a.live ∧ (a.memory.phases (k + 1)).isSome
  swap
  · refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl _ ok => ⟨[], ?_, nofun, fun _ => ?_⟩
    · rw [spoil_none fun u => aw ⟨a, hl, u⟩]; rfl
    · have sh := same (ok.1.mended (i := i) w.B)
      rw [spoil_none fun u => aw ⟨a, hl, sh.1 ▸ u.1, sh.2 ▸ u.2⟩]; rfl
  obtain ⟨a, hl, lv, ph⟩ := aw
  obtain ⟨u, -⟩ | ⟨_, a', u, hr, ok⟩ := h.procs i hi p
  · cases hl.symm.trans u
  cases hl.symm.trans u
  have sh := ok.1.mended (i := i) w.B
  obtain ⟨e₁, -⟩ := sh.public
  obtain ⟨μ, q, e⟩ : ∃ μ q, w.B.mended i a' = { a with memory := μ, quick := q } := ⟨_, _, sh.1⟩
  have dd : ({ w.B.mended i a' with live := false } : Proc G).depth = ({ a with live := false } : Proc G).depth := e₁
  refine steps_some (wd := .nothing) (b := { a with live := false }) (s' := w.s) h hl hr ?_ fun A _ => ⟨.nothing, { w.B.mended i a' with live := false },
    w.booked i p (aged (w.B.mended i a') { w.B.mended i a' with live := false }), w.z, w.u, w.fedX, w.opened, w.fedY, w.told, ?_, ?_, acts_pure .., ?_⟩
  · rw [spoil_some lv ph]; rfl
  · rw [spoil_some ((same sh).1 ▸ lv) ((same sh).2 ▸ ph)]; exact rights_pure ..
  · simp only [stamp, dd]; rw [e]
  · have := ((h.mono (Nat.le_succ m)).grow (i := i) (p := p) (run := run) (new := []) (x := .inr (.give p (.spoil k)))
      (y := (.nothing, stamp a { a with live := false })) nofun A).seat (p := p) hi (a := aged a { a with live := false })
      (a' := aged (w.B.mended i a') { w.B.mended i a' with live := false })
      ⟨⟨by simp only [aged, dd]; rw [e], sh.2⟩, ok.2.1, ok.2.2.1, nofun⟩ (fun _ _ _ _ _ _ _ _ _ _ _ _ u => by cases u)
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ u => by cases u
    rwa [seated_grown] at this
end MoulinHelped.Sealed.OnBytes.Core
