import LedgerRules.LiveAny
import LedgerRules.VirtualSlotDuties
import LedgerRules.VirtualSlotNatural
/-! Lemmas for the liveness games under any slot of virtual actions: honest code builds none, hostile blocks may hold them. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open Safe List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {N : Slot o P Hs} {D : List (Safe.Call W)}
  {mde : Mode} {E : Env W} {w : World (core o P Hs low)} {Q : W → Prop}

/-- a closed set of words is a gate algebra, -/
def subAlg (c : Closed o Q) : Alg {x // Q x} U Bool := { val o with
  H t xs := ⟨o.H t (xs.map (·.1)), c.H _ _ (forall_mem_map.2 fun x _ => x.2)⟩
  Hb b s t xs := ⟨o.H (if b then s else t) (xs.map (·.1)), c.H _ _ (forall_mem_map.2 fun x _ => x.2)⟩
  nd t b a s := ⟨(val o).nd t b a.1 s.1, by cases b; exact c.h2 a.2 s.2; exact c.h2 s.2 a.2⟩
  pk a b d e := ⟨_, c.pk a b d e⟩
  sel b x y := if b then x else y
  ltW x y := o.lt x.1 y.1 }
theorem subHom (c : Closed o Q) : Hom ⟨(·.1), id, id⟩ (subAlg c) (val o) := by
  constructor <;> intros <;> first | rfl | (rename_i b _ _; cases b <;> rfl) | simp [subAlg]
/-- so whatever is written in gates stays inside it -/
theorem virtPub_nat (h : P.vt.Nat) : VirtPub o P := fun {Q} c a r e qa qr => by
  obtain ⟨q1, q2⟩ := dq_row.1 qr
  obtain ⟨r', rfl⟩ : ∃ r' : Row {x // Q x} U Bool, r'.map ⟨(·.1), id, id⟩ = r :=
    ⟨⟨r.ws.pmap Subtype.mk q1, r.ns, r.bs, r.path.pmap (fun s h => (s.1, ⟨s.2, h⟩)) q2⟩, by simp [Row.map, mapP, map_pmap]⟩
  have g := h.g (subHom c) ⟨a, qa⟩ e r'; have k := h.key (subHom c) ⟨a, qa⟩ e r'
  exact ⟨h.a (subHom c) ⟨a, qa⟩ r' ▸ Subtype.prop _, (congrArg (·.1) g).symm ▸ Subtype.prop _, (congrArg (·.2) g).symm ▸ Subtype.prop _,
    (congrArg (·.2.1) k).symm ▸ Subtype.prop _⟩
structure Par.LiveV (P : Par) : Prop where
  vt : P.vt.Nat
  n : 0 < P.maxN
  win : P.win.toNat < 2 ^ 63
  dI : P.dI ≤ 3 * P.dH + 10
end LedgerRules.ChainCircuits
