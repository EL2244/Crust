import Aggregate.Circuit.Proof.Fidelity.OneMessageForces
import Aggregate.Circuit.Proof.Fidelity.OneMessagePinnedOk
import Aggregate.Circuit.Proof.Fidelity.OneMessagePinnedSystem
import Aggregate.Circuit.Proof.Fidelity.PinnedAux
import Aggregate.Circuit.Proof.Fidelity.VerifierEnd
open Aggregate.Iop.Fidelity.OneMessage Aggregate.Iop.Fields

/-! # Inner proofs on one message, under any key of seven words -/

open Classical Finset

namespace Aggregate.Iop.Fidelity.OneMessagePinned
open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.PinsTie Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fidelity.Pinned (opened steps tied_unit parts_ok opened_eq first_call)
open Aggregate.Iop.Fields (K E4)

/-- The class with the key `v`. -/
abbrev rekey (x : Row) (v : List ℕ) : Row := { x with c := { x.c with vk := v } }

variable {x : Row} {v : List ℕ}

theorem fair_before {d} {y : Shown.Kind} (h : Fair d y) {b : List ℕ} (e : b.length = y.cls.before.length) :
    Fair d { y with cls := { y.cls with before := b } } := by
  have l : Shown.Kind.len { y with cls := { y.cls with before := b } } = y.len := by
    simp only [Kind.len, Kind.atCap, Kind.atClear, Kind.atS, e]; rfl
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩, h7, h20, hf⟩ := h
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, l ▸ a10, a11, fun bm s cl ρ hs =>
    ⟨(a12 bm s cl ρ hs).1, l ▸ (a12 bm s cl ρ hs).2.1, (a12 bm s cl ρ hs).2.2⟩⟩, e ▸ h7, h20, hf⟩

theorem fair_key (hx : x ∈ classes) (hv : v.length = 7) : Fair doms (kind (rekey x v)) :=
  fair_before (b := (kind (rekey x v)).cls.before) (fair pinned_tables hx) (by
    have := (class_all x hx false ⟨0, 0, 4⟩).1.2.2.2.2.2.1
    simp only [kind, List.length_append, hv]
    rw [show x.c.vk.length = 7 from this]; rfl)

theorem forced_key {nm : sorts.Dig} {h k pl S} {L : Tie.Terms} (hx : x ∈ classes) (hv : v.length = 7)
    (hw : ∀ a ∈ v, a < 2 ^ 64) (h4 : S.lty = 4)
    (hk : ∀ (Z : Statement) bm s, Z.M = x.tabs.rm β bm s →
      Top.Stacked Z S.mu S.m (All.Circuit.cz ⟨x.c, h, k, pl, S⟩) (Stack.keyOf L)) :
    (made nm ⟨(rekey x v).c, h, k, pl, S⟩ (rekey x v) L).Forced := by
  intro u σ lanes com bm
  have T := tied_unit u
  obtain ⟨⟨c1, c2, c3, c4, c5, c6, -⟩, -⟩ := class_all x hx false S
  have mem : ((kind x).cls.pins, (kind x).cls.tabs) ∈ pinnedClasses := by
    rw [← has_all.1]; exact List.mem_map.2 ⟨x, hx, rfl⟩
  have bk := before_kind x hx
  simp only [kind, List.append_assoc, List.append_cancel_left_eq] at bk
  have F := Top.forces_wide pinned_tables Top.inner_sound Q (unit u) embAlg Q.limb σ _ _ ((rekey x v).c.top false S)
    (All.parts ops Q.limb x.c false) (kind (rekey x v)).cls (salt ops) (opened σ) _ _ _ _
    (All.Circuit.cz ⟨x.c, h, k, pl, S⟩) (Stack.keyOf L) lanes com bm T mem c1 c2
    (congrArg (· + 20) c3) c4 c5 hv (((List.append_assoc _ _ _).trans (congrArg (v ++ ·) bk)).trans (List.append_assoc _ _ _).symm)
    fun b s cl m =>
      have hH := has_wide x b s cl m 0
      have a := (agree_all x hx false S _ h4 hH).1
      ⟨⟨a.1, a.2, ⟨a.3.1, a.3.2.1, a.3.2.2.1, a.3.2.2.2.1, fun z hz => (List.mem_append.1 hz).elim (hw z) fun hz =>
          a.3.2.2.2.2.1 z (List.mem_append_right _ hz), by
          have := a.3.2.2.2.2.2; rw [c6] at this; exact (hv.symm ▸ this :)⟩, a.4, a.5, a.6⟩, hk _ _ _ rfl,
        fun hZ => have p := parts_ok T hx false S h4 σ hH rfl hZ
          ⟨p.1, p.2, p.3, p.4, p.5, p.6, p.7⟩⟩
  refine F.mono fun o h1 ⟨_, a, e⟩ m hm => ⟨_, a, ?_⟩
  have e := e m hm
  have sg : (fun l => vk σ (salt ops l)) = fun i => σ (stmt (16 + i)) :=
    funext fun l => vk_eq (ev_var (X := unit u) _)
  have su := steps_unit (rekey x v) S u
  rw [sg] at e
  erw [su] at e
  dsimp only [made]
  rw [show ((rekey x v).c.top false S).stack = S from rfl] at e
  generalize Top.runOf (unit u) embAlg σ ((rekey x v).c.top false S) (opened σ) o.rest = t at e ⊢
  cases t
  exact e

/-- The first word of the key, which parts the classes. -/
theorem first_key (hv : v.length = 7) {st : Oracle.Start sorts} (h : Admits (kind (rekey x v)) st) :
    (st.msg.1.reverse.headD []).head? = some (Fields.word (v.headD 0)) := by
  have cap : 17 ≤ (kind (rekey x v)).atCap := by
    show 17 ≤ _ + 2928 + 4
    omega
  obtain ⟨t, ht⟩ := h.2.1
  obtain _ | ⟨a, r⟩ := v
  · cases hv
  · rw [← first_call _ cap, ← ht]; rfl

end Aggregate.Iop.Fidelity.OneMessagePinned
