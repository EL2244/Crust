import Model.AR.Twin
import Model.PM.End
/-! Requests that have left in the ideal game were launched by the parties. -/
namespace E2E.AR.En
open MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K}

theorem launched_of (H : RInv c s x σ z) {k : Key} {m : Bytes} {y : Nat × List Nat} (h : Launched z.w.1 k m y) :
    ∃ v, RLaunched c.U s k m v ∧ y = (σ.num v.1, v.2) := by
  obtain ⟨n, I⟩ := y
  obtain ⟨r, k', j, v, h1, -, h3, h4, h5⟩ := h
  have I0 := H.inv.toInv0
  unfold World.Said at h5; rw [I0.said.same] at h5
  obtain ⟨⟨rid, e⟩, he, q⟩ := List.mem_map.1 h5
  injection q with q1 q2; dsimp only at q1 q2 h1; subst q1 q2
  obtain ⟨κ, ⟨P, th, th', u, L, ps, w, all⟩, rfl, rfl, rfl⟩ := I0.said.psi _ _ _ _ _ he
  obtain ⟨hd, nm, nl, _, _, _, hs, ra, -⟩ := I0.ridok _ (I0.said.rids _ he)
  have er : r = σ.rid c.cap hd nm κ.1 := Option.some.inj (h1.symm.trans ra.2.1)
  have same : ∀ {A t t' a}, PSent c s x σ A κ t t' a → A.hd = hd := fun g => by
    obtain ⟨_, _, _, _, a, -, b, -⟩ := g.rdy
    obtain ⟨_, c0⟩ := a.core'
    obtain ⟨_, _, g, -⟩ := c0.pr.hrid
    exact (PCall.rid.inj (g.inj I0.sound (b ▸ hs))).1
  obtain ⟨_, _, _, _, a, -, -, ⟨kb, rd, -⟩, -⟩ := ps.rdy
  obtain ⟨_, c0⟩ := a.core'
  have me : P.i ∈ (c.U.par P.hd).S := c0.holder kb fun q => by have := c0.pre_ba kb q; omega
  refine ⟨(κ.1, κ.2.2.1), ⟨P.hd, k', κ.2.1, κ.2.2.2.take 32, (c.U.par P.hd).S.filter fun j => j = P.i ∨ j ∈ L, kb,
    by rw [same ps, ← h3, er]; rfl, h4, ps.ok.2.1.1, (nodup_of_ltL c0.static.ok.S_sorted).filter _, List.filter_sublist.subset, w.1, w.2,
    List.ne_nil_of_mem (tw_mem_hon.2 ⟨List.mem_filter.2 ⟨me, by simp⟩, c0.static.hon⟩), fun i hi => ?_⟩, rfl⟩
  obtain ⟨a1, a2⟩ := tw_mem_hon.1 hi
  obtain ⟨a1, a3⟩ := List.mem_filter.1 a1
  rw [List.take_append_drop]
  rcases of_decide_eq_true a3 with rfl | a3
  · exact ps.log.1
  · obtain ⟨A, _, _, _, g, rfl⟩ := all i (tw_mem_hon.2 ⟨a1, a2⟩) a3
    rw [same ps, ← same g]; exact g.log.1
theorem count_of (H : RInv c s x σ z) {k : Key} {m : Bytes} {n : Nat} (h : Count n (Launched z.w.1 k m)) : Count n (RLaunched c.U s k m) :=
  h.of (fun y v => y = (σ.num v.1, v.2)) (fun _ => launched_of H) fun _ _ _ _ _ a b => a.trans b.symm

end E2E.AR.En
