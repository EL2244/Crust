import RecursiveGate.RegistryJoin
import RecursiveGate.ClosedLift
/-! A child's log is a given set of real calls, bundled the child's way. -/
open Classical
namespace RecursiveGate
open TowerProofs Rows CompiledCircuits
open TowerProofs.BlakeCipher (outp)
variable {ι : Type} (o : In → In × ι) (Cs : Cu → Prop)
def oc (u : Cu) : Out := let y := realC u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2; ⟨cD y.1, cD y.2⟩
/-- o = the child's bundles. G holds the bundles of the calls Cs and no other, each once, with real outputs -/
def SameO (G : Finset (In × (ι → Out))) : Prop := (∀ z, (∃ s, (z, s) ∈ G) ↔ ∃ u, Cs u ∧ z = (o (CipherLift.zi u)).1) ∧ (∀ z s s', (z, s) ∈ G → (z, s') ∈ G → s = s') ∧ ∀ u s, ((o (CipherLift.zi u)).1, s) ∈ G → outp (CipherLift.zi u).cv (s (o (CipherLift.zi u)).2) = oc u
/-- the history child -/
def Same : Cfg.Lg → Prop := SameO ChildLayoutSteps.own Cs
variable {o Cs}
theorem SameO.prim {G} (h : SameO o Cs G) {u} (a : Cs u) : ∃ s, ((o (CipherLift.zi u)).1, s) ∈ G ∧ outp (CipherLift.zi u).cv (s (o (CipherLift.zi u)).2) = oc u := ((h.1 _).2 ⟨u, a, rfl⟩).imp fun s m => ⟨m, h.2.2 u s m⟩
theorem zi_inj : Function.Injective CipherLift.zi := Function.LeftInverse.injective (g := fun z => (z.ct.c, z.ct.d, uD z.cv, uD z.m0, uD z.m1)) fun _ => rfl
theorem sameO [Finite ι] (i : o.Injective) (Cs) : ∃ G, SameO o Cs G := by
  let cl := fun z j => if h : ∃ u, o (CipherLift.zi u) = (z, j) then (outp (CipherLift.zi h.choose).cv).symm (oc h.choose) else default
  refine ⟨(Set.toFinite {e | (∃ u, Cs u ∧ e.1 = (o (CipherLift.zi u)).1) ∧ e.2 = cl e.1}).toFinset, ?_⟩; simp only [SameO, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  refine ⟨fun z => ⟨fun ⟨_, m⟩ => m.1, fun m => ⟨_, m, rfl⟩⟩, fun _ _ _ a b => a.2.trans b.2.symm, fun u s m => ?_⟩
  have h : ∃ v, o (CipherLift.zi v) = ((o (CipherLift.zi u)).1, (o (CipherLift.zi u)).2) := ⟨u, rfl⟩
  rw [m.2, show cl _ _ = _ from dif_pos h, zi_inj (i h.choose_spec), Equiv.apply_symm_apply]
/-- for any set of calls Cs, some log G satisfies Same Cs G -/
theorem same (Cs) : ∃ G, Same Cs G := sameO ChildLayoutSteps.own_inj Cs
variable {G : Cfg.Lg} (h : Same Cs G)
include h
theorem Same.hy {t l k p q x y} (r : Leaf.RealLg t l k p q x y) (a : Cs (t, l, k, p, q)) : MaskedVerifierText.Hy (ChildLayoutSteps.prim (· ∈ G)) t l k p q x y := by
  unfold MaskedVerifierText.Hy; split; swap; exact r
  obtain ⟨rfl, rfl⟩ := r; obtain ⟨rfl, -⟩ := ‹MaskedVerifierText.Slice _ _›; exact SameO.prim h a
theorem Same.logs {n w} (b : ∀ u, GenericNodeText.On (Blk n w) u → Cs u) : ∀ j < n, Leaf.Gate Leaf.RealLg (RowChecker.blk w j) → Leaf.Gate (MaskedVerifierText.Hy (ChildLayoutSteps.prim (· ∈ G))) (RowChecker.blk w j) := fun j l g n => (g n).imp fun y r => ⟨h.hy r.1 (b _ ⟨_, y, r.1, j, l, n, rfl⟩), r.2⟩
#print axioms same
#print axioms Same.logs
end RecursiveGate
