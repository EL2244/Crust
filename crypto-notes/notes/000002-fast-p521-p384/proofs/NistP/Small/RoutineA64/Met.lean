import NistP.Small.RoutineA64.OnMachine
import NistP.Small.Routine.Met
/-! # The runs that call routines run, and what they leave keeps the promise -/
namespace NistP.Small.A64.Routed
open Isa Isa.Core Isa.X86 Isa.Sym Isa.A64
variable {C : Curve} {X : Format C.p} {p : Program} {g : Call} {dit : W} {env : Env}

/-- At some addresses, with any words x in tables, inputs and memory, a state begins the call, which returns, and what it leaves in x0 and at out meets spec. -/
def Wrote (env : Env) (p : Program) (g : Call) (dit : W) (spec : List W → List W → Prop) : Prop := ∃ β, ∀ x u, ∃ s n t e z, Begins env p g dit β x s ∧
  Isa.Core.run env n u s = some (t, e) ∧ t.rip = x.getD g.nArg 0 ∧ t.reg (xLoc 0) = z.getD 0 0 ∧
    (∀ o < g.out, t.mem (addr β (p.data.length + 6) o) = byteOf [z.getD (o / 8 + 1) 0] (o % 8)) ∧ spec x z

theorem wrote (h : Met p dit g) : ∃ env, Loaded env p ∧ ∀ spec, Keeps env p dit g spec → Wrote env p g dit spec := by
  let c₀ : Contract := ⟨g.entry, g.regions (aapcs dit) p.data.length, g.aligns (aapcs dit) p.data.length, g.pre (aapcs dit) p.data.length, [], .any, g.pubs⟩
  have o₀ : g.opens (aapcs dit) p.data.length c₀ := by simp [Call.opens, c₀]
  obtain ⟨env, β, l, L, -, k⟩ := h c₀ o₀
  refine ⟨env, l, fun spec ⟨c, f, v, o, r, _, a⟩ => ⟨β, fun x u => ?_⟩⟩
  obtain ⟨s, k⟩ := k x
  have b : Begins env p g dit β x s := ⟨c₀, o₀, L, k⟩
  obtain ⟨T, v⟩ : Isa.Valid env p c f fun _ => True := by split at v; exacts [apart_valid v.1, v]
  obtain ⟨n, t, e, P, -⟩ := v β x s u (b.of o).1 (b.of o).2 trivial
  simp only [Call.returns, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at r
  have d (y) (m : y ∈ (g.outs (aapcs dit) p.data.length).zipIdx) := P.places _ (lookup_mem (r.2 y m))
  refine ⟨s, n, t, _, f x, b, e, by have := P.rip; rwa [r.1.1.1.1.2] at this, d (.reg (xLoc 0), 0) (.head _), fun j hj => ?_, a x⟩
  have lt : j / 8 < cellsOf g.out := by unfold cellsOf; omega
  obtain ⟨w, e, q⟩ := d (.cell (p.data.length + 6) (j / 8), j / 8 + 1) (List.mem_zipIdx_iff_getElem?.2 (by
    simp only [Call.outs, List.cons_append, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by rw [List.length_map, List.length_range]; exact lt), List.getElem?_map, List.getElem?_range lt]; rfl))
  simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o
  have m : (⟨p.data.length + 6, 0, g.out, true⟩ : Region) ∈ c.all p := List.mem_append_right _ (by rw [o.1.1.1.2]; exact List.mem_filter.2 ⟨by simp, decide_eq_true (by dsimp only; omega)⟩)
  have := q _ m (j % 8) (Nat.mod_lt _ (by decide)) ⟨rfl, Nat.zero_le _, by rw [Nat.div_add_mod]; exact hj⟩
  rw [Nat.div_add_mod] at this
  exact this.trans (congrArg (byteOf [·] (j % 8)) e)

end NistP.Small.A64.Routed
