import Aggregate.Circuit.Proof.Fidelity.PinnedAux
import Aggregate.Circuit.Proof.Fidelity.PinnedSystem

open Classical Finset

namespace Aggregate.Iop.Fidelity.Pinned

open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.PinsTie Aggregate.Iop.Fidelity.Tie Aggregate.Iop.KeyLists Aggregate.Iop.Compile Aggregate.Iop.CompileOuter
open Aggregate.Iop.Fields (K E4)

theorem whole_gives {β : Type} (y : System β) {Φ : Left Q β → Prop}
    (h : ∀ a b c, Gives (y.verify a b c) Φ) : ∀ l ∈ y.whole.1.1, Φ l.left := by
  unfold System.whole
  exact gives_root7 ops y.dims y.stack (fun _ => y.verify) (Fold.fold ops y.stack y.pinned.Cz)
    (fun _ => h) {}

theorem made_gives (nm y x p L) (a b c : List (Lc Q)) : Gives ((made nm y x p L).verify a b c)
    fun o => Vars ops (16 * (2928 / 16)) o.rest.1.clear := by
  unfold made
  dsimp only
  unfold All.verify77
  exact gives_verify ops (salt ops) (y.c.top true y.S) (All.parts ops Q.limb y.c true) [] a b c

theorem vk_var (σ : ℕ → K) (u : ℕ) : vk σ (var ops u : Lc Q) = σ u := by
  have one : ops.ck 1 = 1 := by
    show limbs.O.ck 1 = 1
    rw [limbs.ck, limbs.one, map_one]
  exact vk_eq (by simp only [var, ev_cons, ev_nil, one, one_mul, add_zero])

theorem asg_eq {Nw : ℕ} (F F' : Fixed Nw) (b : Cls) (P : Cert) (s : Sh Q) (W : ℕ → K) (u : ℕ) :
    Placement.asg (sysOf F b []) (placement P s) W u =
      W ((pinOf b).ly.phys (addrOf (layOf (sysOf F' b [])) P u)) := rfl

theorem place_eq {o : Option (System Rest)} {y : System Rest} (ho : o = some y) {c : ℕ} {l}
    (hl : y.whole.1.1[c]? = some l) {oa : Option ℕ} {a u : ℕ} (ha : oa = some a) (f : ℕ → ℕ)
    (hu : l.left.rest.1.clear.getD a [] = var ops u) :
    (o.bind fun y => y.whole.1.1[c]?.bind fun l => oa.map fun a =>
      f (((l.left.rest.1.clear.getD a []).head?.map Prod.fst).getD 0)).getD 0 = f u := by
  rw [ho, Option.bind_some, hl, Option.bind_some, ha, Option.map_some, Option.getD_some, hu]
  rfl

theorem ran_clear (nm y x p L) (σ : ℕ → K) (o : Left Q Rest) :
    ((made nm y x p L).ran limbs σ o).clear = o.rest.1.clear.map (vk σ) := rfl

end Aggregate.Iop.Fidelity.Pinned
