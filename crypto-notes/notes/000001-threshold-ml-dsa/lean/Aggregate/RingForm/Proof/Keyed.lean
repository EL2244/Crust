import Aggregate.Circuit.Proof.Fidelity.PinnedKind
import Aggregate.Circuit.Proof.Fidelity.PinnedSystem
import Aggregate.Circuit.Proof.Fidelity.VerifierEnd
open Aggregate.Iop.Fields

/-!
# The ring form's classes of inner proof under their own keys

The classes of the version byte 0x77 are the three size classes of the inner proof with other keys vk. The keys enter the class only
through the words before com in message 0, and these keep their length. So what is proved of a class holds
under any key of seven words: the class meets Kind.Ok,
and its rows force its run.
-/

open Classical Finset

namespace Aggregate.Iop.Fidelity.Pinned
open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.PinsTie Aggregate.Iop.InnerGame Aggregate.Iop.Inner
open Aggregate.Iop.Fields (K E4)

/-- The class with the key `v`. -/
abbrev rekey (x : Row) (v : List ℕ) : Row := { x with c := { x.c with vk := v } }

variable {x : Row} {v : List ℕ}

theorem ok_before {d : Doms} {y : Shown.Kind} (h : y.Ok d) {b : List ℕ} (e : b.length = y.cls.before.length) :
    Kind.Ok d { y with cls := { y.cls with before := b } } := by
  have l : Kind.len { y with cls := { y.cls with before := b } } = y.len := by
    simp only [Kind.len, Kind.atCap, Kind.atClear, Kind.atS, e]; rfl
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, l ▸ a10, a11, fun bm s cl ρ hs =>
    ⟨(a12 bm s cl ρ hs).1, l ▸ (a12 bm s cl ρ hs).2.1, (a12 bm s cl ρ hs).2.2⟩⟩

theorem vk_length (hx : x ∈ classes) : x.c.vk.length = 7 := (class_all x hx true ⟨0, 0, 4⟩).1.2.2.2.2.2.1

theorem kind_ok_key (hT : PinnedTablesStmt) (hx : x ∈ classes) (hv : v.length = 7) : (kind (rekey x v)).Ok doms :=
  ok_before (b := (kind (rekey x v)).cls.before) (kind_ok hT hx) (by
    simp only [kind, Row.cls, List.length_append, hv, vk_length hx, List.length_singleton])

/-- The constants before com: the key, the length word and the mode and par. -/
theorem before_key (hx : x ∈ classes) (S : Stack) : ((rekey x v).cls true).before = ((rekey x v).c.top true S).vk ++
    [((rekey x v).c.top true S).pre.length + (1 + 7 * 2 ^ ((rekey x v).c.top true S).capLog) +
      2 ^ ((rekey x v).c.top true S).n / 64 + 8 + ((rekey x v).c.top true S).pad + 2928] ++
    ((rekey x v).c.top true S).pre := by
  have c6 := (class_all x hx true S).2.1 rfl
  simp only [Row.cls, List.append_assoc] at c6 ⊢
  exact congrArg (v ++ ·) (List.append_cancel_left c6)

/-- The rows of the pinned verifier force its run, under any key of seven words. -/
theorem forced_key {nm : sorts.Dig} {y : All.Circuit} {p} {L : Tie.Terms}
    (hx : x ∈ classes) (hc : (rekey x v).c = y.c) (hv : v.length = 7) (hw : ∀ a ∈ v, a < 2 ^ 64) (hs : Sizes y x)
    (hk : ∀ (Z : Statement) bm s, Z.M = x.tabs.rm β bm s →
      Top.Stacked Z y.S.mu y.S.m y.cz (Stack.keyOf L)) : (made nm y (rekey x v) p L).Forced := by
  obtain ⟨c, h, k, pl, S⟩ := y
  obtain rfl : (rekey x v).c = c := hc
  intro u σ dg com bm
  have T := tied_unit u
  have h4 : S.lty = 4 := hs.2.2.2.2.2.1
  obtain ⟨⟨c1, c2, c3, c4, c5, -⟩, -, -⟩ := class_all x hx true S
  have mem : ((x.cls true).pins, (x.cls true).tabs) ∈ pinnedClasses := by
    rw [← has_all.1]; exact List.mem_map.2 ⟨x, hx, rfl⟩
  have F := Top.inner_forces Q (unit u) embAlg Q.limb σ _ _ ((rekey x v).c.top true S)
    (All.parts ops Q.limb (rekey x v).c true) ((rekey x v).cls true) (salt ops) (opened σ)
    (Rows.machineSteps (unit u) embAlg (x.tabs.rm β ∅ 0)) [drawE (unit u) embAlg 1 first]
    (BoolHalf.steps (unit u) embAlg x.c.n) (Opening.steps (unit u) embAlg x.c.sched)
    (All.Circuit.cz ⟨(rekey x v).c, h, k, pl, S⟩) (Stack.keyOf L) dg com bm T mem c1 c2 c3 c4 c5 (before_key hx S)
    fun b s cl ρ =>
      have hH := (has_all.2 x hx).2 true Top.clearAt b s cl ρ 0
      have a := (agree_all x hx true S _ h4 hH).1
      ⟨⟨a.1, a.2, ⟨a.3.1, a.3.2.1, a.3.2.2.1, a.3.2.2.2.1, fun z hz => (List.mem_append.1 hz).elim (hw z) fun hz =>
          a.3.2.2.2.2.1 z (List.mem_append_right _ hz), by
          have := a.3.2.2.2.2.2; simp only [Pins.Cls.top] at this ⊢; rw [vk_length hx] at this; rw [hv]; exact this⟩,
          a.4, a.5, a.6⟩,
        hk _ _ _ rfl, fun hZ => have q := (opened_eq σ).symm ▸ parts_ok T hx true S h4 σ hH rfl hZ
          ⟨q.1, q.2, q.3, q.4, q.5, q.6, q.7⟩⟩
  refine F.mono fun o h1 ⟨_, a, b, c, d, e⟩ _ _ => ⟨_, a, map_vals b.1 b.2, map_vals c.1 c.2, d, ?_⟩
  have sg : (fun l => vk σ (salt ops l)) = fun i => σ (stmt (16 + i)) :=
    funext fun l => vk_eq (ev_var (X := unit u) _)
  have su := steps_unit (rekey x v) S u
  rw [sg] at e
  erw [su] at e
  dsimp only [made, kind]
  rw [show ((rekey x v).c.top true S).stack = S from rfl] at e
  generalize Top.runOf (unit u) embAlg σ ((rekey x v).c.top true S) (opened σ) o.rest = t at e ⊢
  cases t
  exact e

end Aggregate.Iop.Fidelity.Pinned
