import Gyre.Async.Witness.Digests.Once
import Gyre.Async.Witness.Keygen.Plain
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Sign
open Gyre.Async Gyre.Async.Ctx Gyre.Async.Basic Gyre.Async.JoinRun Gyre.Async.JoinRun.Kg Gyre.Async.Dealing
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] {c : Ctx K A ℕ} {σ τ : State ℕ A}
  {x : Proc ℕ A}

theorem frame_got {s h nm pay} (e : x.frame s h nm = some pay) : .got s h pay ∈ x.mem := by
  obtain ⟨z, hz, e⟩ := List.mem_filterMap.1 (List.mem_of_find?_eq_some e)
  split at e
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ite_some e; exact hz
  · cases e
variable (hG : c.Good) (hc : ∀ q, c.cor q = false) (h0 : Kg.Steps c .none .init σ) (hm : x ∈ σ.procs)
  (J : Dealing.Inv c τ) (later : ∀ s i H, Dealing.Dealt σ s i H → Dealing.Dealt τ s i H)
include hG hc h0 in
theorem first_dealt {x s i H} (hm : x ∈ σ.procs) (f : .first s i H ∈ x.mem) : Dealing.Dealt σ s i H := by
  have I := inv_reach hG h0.reach
  have q : (s.party i).isSome := by
    rcases (Digests.Once.inv_reach σ h0.reach x hm).first _ _ _ f with e | ⟨sh, e⟩
    · exact e
    · simp [(I.facts x hm _ e).1]
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 q
  exact (I.facts x hm _ f).2 (by simp [Ctx.honest, hq, hc])
include hG hc h0 hm later in
theorem here {s b i H} (e : countedHere .none x s b i = some H) (hi : 1 ≤ i) : Dealing.Dealt τ s i H := by
  have I := inv_reach hG h0.reach
  obtain ⟨D, hd, hro, hz⟩ := countedHere_spec I hm e
  obtain ⟨js, -, hlt, hjs⟩ := counted_goods I hd hro hi hz
  obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (by omega : 0 < js.length)
  obtain ⟨x, hx, -, h1, -⟩ := hjs j hj
  exact later _ _ _ (first_dealt hG hc h0 hx h1)
include hG hc h0 hm later J in
theorem here_pass {s b i H l key item} (e : countedHere .none x s b i = some H) (p : c.pass s i H l key item = true) :
    Dealing.Dealt τ s i H := by
  rcases i with _ | i
  swap; · exact here hG hc h0 hm later e (by omega)
  obtain ⟨⟨ks, sh, hw⟩, -⟩ := dealt_honest J (here hG hc h0 hm later (i := 1) e le_rfl)
  obtain ⟨-, hl, -, -, k⟩ := pass_spec p
  by_cases e1 : l = 1
  · have hb := members_bounds hl
    rw [hw.hd, rootOf, roots_mkHeader, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [positionRoots_length]; omega),
      positionRoots, positions_map_get _ (members_positions hl), Option.getD_some, if_neg fun g => g.2 e1] at k
    simp [mkRoot] at k
  · have := congrArg (·[s.m]?) (k.symm.trans (hw.rootOf hl e1))
    simp [mkRoot_key, keyLeaf] at this
end Gyre.Async.Hashed.Sign
