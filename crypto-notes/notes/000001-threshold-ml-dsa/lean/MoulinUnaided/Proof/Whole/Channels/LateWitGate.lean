import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.EngineWitness.CopyRound
import MoulinUnaided.Proof.Whole.Channels.LateWitBoard
open MoulinUnaided.Box MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace Moulin.Proof.Late.Wit
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf replied crew echoAt Deaf Keeps together_round)
open MoulinUnaided.Whole.DigestLayer (Book)
open MoulinUnaided.Whole.Pairwise.Path (high walk_keyed walk_inside)
variable {G : MoulinUnaided.Box.Setup} {k : Kit G} {ρ₀ : ℕ} {K : ComKeys (E G)}
  {X : Board k}
  {j h : MoulinUnaided.Box.Party G} {cs : List (Common (E G))}

theorem fly_blind {E : Engine.Setup} {j} {β : Type} (D : Scene E) (n m) (f : Got E × Scene E → Steps E β)
    (hf : ∀ x v V, f ({ x with body.vals := v }, V) = f (x, V))
    {m' k'} (h : Enter.Hops (D.exchange j n m >>= f).run (.inr (m', k'))) (x : Got E) (v) : k' { x with body.vals := v } = k' x := by
  simp only [Scene.exchange, bind_assoc, pure_bind, liftM_eq, run_lift_bind] at h
  cases h
  exact congrArg (fun g : Steps E β => ((guard _ : Steps E Unit) >>= fun _ => g).run) (hf ..)
theorem blind {E : Engine.Setup} {j} {D : Scene E} (hj : j ∈ D.t.old) {m k'} (h : Enter.Hops (crew D j) (.inr (m, k'))) :
    ∀ (x : Got E) v, k' { x with body.vals := v } = k' x := by
  rw [crew, if_pos hj, liftM_eq, run_lift_bind] at h
  obtain ⟨x, -, h⟩ := h.quiet_bind (Quiet.drawn j)
  rw [Scene.party, Scene.front, bind_assoc] at h
  exact fly_blind D 1 _ _ (fun _ _ _ => rfl) h
def zero (K : ComKeys (E G)) : (W G).K.σ := (K, MoulinUnaided.Whole.CheckLayer.start ⟨(.init, []), fun _ => none, 0⟩)
def empty (k : Kit G) : Board k := ⟨.init, .empty, ⟨[], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], false⟩⟩
variable (hh : ((task (G := G) ρ₀).old.sort (· ≤ ·)).head? = some h)
include hh
omit hh in
variable (ρ₀) in
def Board.opened (X : Board k) (cs : List (Common (E G))) (v : MoulinUnaided.Whole.Pairwise.Vault (E G) (T G)) : Board k :=
  ⟨X.u.keep (.inr 0) fun i => if i ∈ (task (G := G) ρ₀).new then X.u.rings (.inl (rid k ρ₀), i) else none,
    { X.b with gates := [hold k ρ₀ cs] }, X.c, { X.w with passed := 0 :: X.w.passed }, v⟩
omit hh
def place : Echo → ℕ | .one => 1 | .four => 2 | .two => 17 | _ => 19
theorem index (hj : j ∈ (task (G := G) ρ₀).old) {i e} (h : e ∈ echoAt (task ρ₀) 14 j i) :
    i = place e := by
  unfold echoAt at h
  split_ifs at h <;> cases h <;> simp_all [place]
end Moulin.Proof.Late.Wit
