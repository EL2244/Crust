import MoulinHelped.Adaptive.Proof.CheckOn
import MoulinHelped.Adaptive.Proof.Sane
/-! # The invariant of the game -/
open MoulinMajority.Check
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Chk
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {S : Spot G} {z : Stand G} {x : Act G} {I : SessionId G} {D T : Table G} {V V' : World G} {v N c : ℕ}
  {r : Broadcast G} {p : Private G} {a : PrepRun G} {k : PreCommit G (PrepResult G)}

theorem host_sane (fit : G.Fit) (h : z.Sane) : ∀ y ∈ (Host g x z).support, y.2.Sane := fun y hy =>
  realHost_sane g x fit (z := (z, ())) h (y.1, y.2, ()) ((PMF.mem_support_map_iff _ _ _).2 ⟨y, hy, rfl⟩)
theorem bump_zero : bump z I 0 = z := by let _ := Bad.of z.fallen; simp only [bump, World.bump_zero]
theorem plus_zero : T + 0 = T := by funext i j u n; simp
theorem inner_zero : S.Inner 0 := fun _ _ _ => rfl
theorem takes_add (h : Takes z I c r p a k) : Takes (add z I T) I c r p a k := h
theorem add_lookup : ((add z I T).w.tables.lookup I).isSome := by simp [add]
theorem follow_at (hS : S.Ok) (ht : Tame z) (hl : Live S z) (hv : S.Sane (view S z)) (hT : (z.w.tables.lookup S.I).isSome)
    (ha : a.party ∈ S.crew) (h : Takes z S.I c r p a k) : ∀ y ∈ (Host g (.move (.reply c r p)) z).support, Live S y.2 →
      S.Sane (view S y.2) ∧ ∀ v, S.Safe v (view S z) → S.Safe v (view S y.2) := by
  intro y hy ly
  by_cases nd : ∃ κ, k = .done κ
  · obtain ⟨κ, rfl⟩ := nd
    exact absurd ly (host_done h y hy)
  push Not at nd
  rw [host_on h hT nd, PMF.mem_support_map_iff] at hy
  obtain ⟨u, hu, rfl⟩ := hy
  obtain ⟨a', p', T, e, -, H⟩ := view_on hS ht hl hv hT ha h
  obtain ⟨F, H⟩ := H 0 inner_zero
  let _ := Bad.of S.C
  rw [bump_zero, plus_zero] at H
  rw [World.bump_zero, plus_zero] at F
  rw [(H u).2]
  exact feeds_keeps hS F nd hv u (e ▸ hu)
theorem follow (hS : S.Ok) (ht : Tame z) (hl : Live S z) (hv : S.Sane (view S z)) : ∀ y ∈ (Host g x z).support, Live S y.2 →
    S.Sane (view S y.2) ∧ ∀ v, S.Safe v (view S z) → S.Safe v (view S y.2) := by
  intro y hy ly
  by_cases hon : On S z x
  swap
  · have := near_keeps hS (view_near hS ht hon y hy ly) hv
    exact ⟨this.1, fun v => (this.2 v).1⟩
  obtain ⟨c, r, p, a, k, rfl, ha, h⟩ := hon
  by_cases hT : (z.w.tables.lookup S.I).isSome
  · exact follow_at hS ht hl hv hT ha h y hy ly
  have hT := Option.not_isSome_iff_eq_none.1 hT
  rw [host_draw h hT, PMF.mem_support_bind_iff] at hy
  obtain ⟨T, -, hy⟩ := hy
  have := follow_at (z := add z S.I T) hS (tame_add ht) hl (by rw [view_add ht hT]; exact hv) add_lookup ha (takes_add h) y hy ly
  rwa [view_add ht hT] at this
theorem good_init (_fit : G.Fit) : Good (Stand.init : Stand G) := ⟨Stand.sane_init, fun _ hS _ => view_init hS⟩
theorem host_good (fit : G.Fit) (h : Good z) : ∀ y ∈ (Host g x z).support, Good y.2 ∧
    ∀ (S : Spot G) v, S.Ok → Live S y.2 → S.Safe v (view S z) → S.Safe v (view S y.2) := fun y hy =>
  have f (S : Spot G) (hS : S.Ok) (ly : Live S y.2) := let l := host_live y hy ly; follow hS (tame_of h.1) l (h.2 S hS l) y hy ly
  ⟨⟨host_sane fit h.1 y hy, fun S hS ly => (f S hS ly).1⟩, fun S v hS ly => (f S hS ly).2 v⟩
end MoulinHelped.Adaptive.Chk
