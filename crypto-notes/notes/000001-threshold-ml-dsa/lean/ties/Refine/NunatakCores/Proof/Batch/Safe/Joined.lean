import Refine.NunatakCores.Proof.Batch.Safe.Joined.Start
import Refine.NunatakCores.Proof.Batch.Safe.Joined.Work
/-! # Join, and the work after it -/
noncomputable section
namespace Refine.NunatakCores.Prep.Sound
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan Wire Public Family)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Layout Slot Fresh Piece Origin)
open Common (Bytes)
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof.Safe
variable {sh : key.Share} {y : State}

/-- A state with the same order, layout, rank and lengths, after gifts. -/
theorem then_of {y' : State} (h : Mid sh y) (n : Next y.x y'.x) (e : y'.order = y.order ∧ y'.layout = y.layout ∧ y'.rank = y.rank)
    (l : y'.nonce.length = y.nonce.length ∧ y'.core.length = y.core.length ∧ y'.g.length = y.g.length ∧ y'.own.length = y.own.length) :
    Then sh y y' := by
  obtain ⟨e1, e2, e3⟩ := e
  obtain ⟨l1, l2, l3, l4⟩ := l
  refine ⟨⟨⟨h.1.share, ?_, ?_, n.2.1.2.1.trans h.1.me, ?_, ?_⟩, n.1⟩, ⟨e1, e2, n.2.1⟩, e3, n.2.2⟩
  · rw [e1, e2, n.2.1.1]; exact h.1.lays
  · rw [e2, n.2.1.1]; exact h.1.flow
  · rw [e2, e3]; exact h.1.rank
  · rw [e1, l1, l2, l3, l4]; exact h.1.lengths
theorem joined_sure (h : Mid sh y) (d : y.x.done = 0) (c : Carries sh.group.profile y)
    (e : sh.group.profile.form = .Exact → y.mask = [] ∧ y.low = []) (e' : sh.group.profile.form = .Coarse → Masked y ∧ Lowered y) :
    Fine (joined sh sh.group.profile y) fun y' => Then sh y y' ∧ Masked y' ∧ Lowered y' ∧ y'.joint = y.joint ∧ y'.shared = y.shared ∧
      y'.difference = y.difference := by
  have last {z : State} (t : Then sh y z) (m : Masked z ∧ Lowered z) (k : z.joint = y.joint ∧ z.shared = y.shared ∧ z.difference = y.difference) :
      Fine (residueTags sh sh.group.profile z) fun y' => Then sh y y' ∧ Masked y' ∧ Lowered y' ∧ y'.joint = y.joint ∧ y'.shared = y.shared ∧
        y'.difference = y.difference :=
    (residues_sure t.1 (t.2.1.2.2.2.2.2.1.trans d)).mono (by rintro _ ⟨x, rfl, n⟩; exact ⟨t.trans (t.1.next n), m.1, m.2, k⟩)
  unfold joined
  refine (items_sure h d (by omega) fun s hs => c s hs 0 (by omega)).bind ?_
  rintro ⟨_, v⟩ ⟨x1, c1, rfl, n1, k1⟩
  have t1 : Then sh y { y with x := x1, carried := c1, nonce := placed (sideOf y.order 0) 1280 v y.nonce } :=
    then_of h n1 ⟨rfl, rfl, rfl⟩ ⟨by simp [placed], rfl, rfl, rfl⟩
  refine (items_sure t1.1 (n1.2.1.2.2.2.1.trans d) (by omega) fun s hs => ?_).bind ?_
  · dsimp only
    rw [k1 s 1 (by omega)]
    exact c s hs 1 (by omega)
  rintro ⟨_, v'⟩ ⟨x2, c2, rfl, n2, -⟩
  dsimp only
  generalize hz : ({ y with x := x2, carried := c2, nonce := placed (sideOf y.order 0) 1280 v y.nonce
                            core := placed (sideOf y.order 1) (block sh.group.profile) v' y.core } : State) = z
  have t2 : Then sh y z := hz ▸ then_of h (n1.trans n2) ⟨rfl, rfl, rfl⟩ ⟨by simp [placed], by simp [placed], rfl, rfl⟩
  have k2 : z.mask = y.mask ∧ z.low = y.low ∧ z.joint = y.joint ∧ z.shared = y.shared ∧ z.difference = y.difference :=
    hz ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [← t2.2.2.1]
  refine Fine.bind (Q := fun w : State => Then sh y w ∧ w.mask = y.mask ∧ w.low = y.low ∧ w.joint = y.joint ∧ w.shared = y.shared ∧
    w.difference = y.difference) ?_ fun w ⟨t3, k3⟩ => ?_
  · cases r : z.rank with
    | none => exact .pure ⟨t2, k2⟩
    | some j =>
      refine (dithers_sure t2.1 (t2.2.1.2.2.2.2.2.1.trans d) r).mono ?_
      rintro _ ⟨x, u, rfl, n, l⟩
      exact ⟨t2.trans (then_of t2.1 n ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, l⟩), k2⟩
  have d3 := t3.2.1.2.2.2.2.2.1.trans d
  split
  · rename_i j r ex
    refine .need ⟨k3.1.trans (e ex).1, k3.2.1.trans (e ex).2⟩ ((piece_sure t3.1 d3 r (by omega) (.refl t3.1.2)).bind fun m hm =>
      (piece_sure t3.1 d3 r (by omega) hm.1).bind fun m' hm' => ?_)
    exact last (t3.trans (then_of t3.1 hm'.1 ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩)) ⟨fun _ => hm.2, fun _ => hm'.2⟩ k3.2.2
  · rename_i ne
    refine last t3 ?_ k3.2.2
    cases f : sh.group.profile.form with
    | Exact =>
      have : w.rank = none := Option.eq_none_iff_forall_ne_some.2 fun j r => ne j r f
      exact ⟨fun r => by simp [this] at r, fun r => by simp [this] at r⟩
    | Coarse =>
      unfold Masked Lowered at *
      rw [t3.2.2.1, t3.2.1.1, k3.1, k3.2.1]
      exact e' f

end Refine.NunatakCores.Prep.Sound
