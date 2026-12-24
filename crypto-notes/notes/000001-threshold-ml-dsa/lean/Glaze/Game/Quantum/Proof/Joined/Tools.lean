import Glaze.Game.Quantum.Proof.Joined.Plan
import JointTest.Quantum.Proof.Pass
import Quantum.Lift.Proof.Serve
import Quantum.Lift.Proof.Mixture
import Common.Hops.Proof.ExpandA.Exact
/-! # The join with the engine: a layer around a quantum adversary, with counts on all branches -/
noncomputable section
namespace Glaze.Game.Quantum.Joining
open Common hiding Vec
open Common.Hop Classical _root_.Quantum Sessions.Paid
open Sess (Costs Pays)
variable {I Q α J G β Z : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type} {L : Layer I R α J RG β} {o : Q → Bool} {a : G → Bool}
  {A : Attacker I Q R α} {q d h : ℕ}

/-- The code of the layer around a program, with its private calls left open. -/
def unfolded (L : Layer I R α J RG β) (B : I → Prog Q R α) (j : J) : Prog (G ⊕ L.Z) (Two RG L.V) β :=
  L.first j >>= fun y => (B y.1).serve L.host y.2 >>= fun r => L.last r.1 r.2
theorem costs_unfolded {c : G → ℕ} {p k n : ℕ} {w : Q → ℕ} {T : L.σ → ℕ → Prop} (u : Fund L c p w T k) {B : I → Prog Q R α}
    (hB : ∀ i, Costs w (B i) n) (j : J) : Costs (Sessions.Paid.price c p) (unfolded L B j) (k + n) := by
  refine costs_bind_of_pays ((pays_add (u.first j) n).imp ?_)
  rintro y _ ⟨m, t, rfl⟩
  rw [Nat.add_comm]
  exact costs_bind_of_pays ((u.host.serve (hB y.1) t).imp fun r m t => u.last r.1 r.2 m t)
theorem through_skel (A : Attacker I Q R α) (L : Layer I R α J RG β) (j : J) :
    ((A.through L).tree j).skel = unfolded L (fun i => (A.tree i).skel) j :=
  (skel_after _ _).trans (congrArg (Prog.bind (L.first j)) (funext fun y => skel_served L.host L.last (A.tree y.1) y.2))
theorem pointwise_of {c : ℕ → ℕ} (pr : L.Profile o a c) (one : c 1 ≤ 1) : Law.Pointwise o (Sum.elim a fun _ => true) 1 L.host := fun x s hx =>
  let ⟨f, e, w⟩ := pr x s hx; ⟨f, (Pass.weigh_plain (w 1)).mono one, e⟩
variable {mark : G ⊕ L.Z → Bool} (pw : Law.Pointwise o mark 1 L.host) (u : A.Caps o 1 q d h)
include pw u
theorem through_meets : (A.through L).Meets (fun _ => false) (Law.Plain mark · 1) q d 0 :=
  ⟨u.1, fun _ => caps_after_none fun y => caps_serve _ (u.2 y.1) (fun _ s v => plain_served pw v s) _⟩
theorem through_same (j : J) : Same (L.run A.shadow j) (aside L.ν ((A.through L).shadow j)) := by
  refine same_of_alike (Alike.aside L.ν ?_)
  refine (congrArg (Alike _) (shadow_after (L.first j) (fun y => (A.tree y.1).serve L.host L.last y.2) A.start)).mpr ?_
  exact Alike.bind_right _ fun y => shadow_serve L.last (u.2 y.1) (fun _ v => stays_plain pw v) _ _
theorem through_caps {n : ℕ} (c : ∀ j, Law.Calls mark (unfolded L (fun i => (A.tree i).skel) j) n) : (A.through L).Caps mark 1 q d n :=
  ⟨u.1, fun j => caps_of_skel ((through_meets pw u).2 j) (through_skel A L j ▸ c j)⟩
omit pw u

theorem pr_born (μ : (y : G) → PMF (RG y)) {L : Layer I R α J RG Prop} {A : Attacker I Q R α} {p : Prog G RG Prop} {j : J}
    (same : Same p (aside L.ν ((A.through L).shadow j)))
    (m : (A.through L).Meets (fun _ => false) (Law.Plain (Sum.elim (fun _ => true) fun _ => true) · 1) q d 0)
    (T : Mixture (.random (both μ L.ν)) fun _ => true) : (Env.random μ).Pr p = (∫⁻ ω, ∑' s, (T.part ω).start s *
      ((A.through L).tree j).form (T.part ω).answer (_root_.Quantum.value (T.part ω).answer) (fun y => if y.1 then 1 else 0) A.start s ∂T.μ).toReal := by
  have all : (Sum.elim (fun _ => true) fun _ => true : G ⊕ L.Z → Bool) = fun _ => true := funext fun y => by cases y <;> rfl
  have b := Lifting.born _ _ _ _ _ _ T _ _ _ _ _ _ j (fun p : Prop => if p then 1 else 0) (all ▸ m)
  have law : both μ L.ν = laws μ L.ν := funext fun y => by cases y <;> rfl
  have e : (Env.random μ).law p = (Env.random (both μ L.ν)).law ((A.through L).shadow j) := by
    rw [law, Lifting.law_random, Lifting.law_random, ← ExpandA.Swap.lazy_aside]
    exact ExpandA.Swap.lazy_same _ same _
  rw [Env.Pr, e]
  refine congrArg ENNReal.toReal (.trans ?_ b)
  rw [tsum_eq_single True fun p hp => by rw [if_neg fun t => hp (eq_true t), mul_zero], if_pos trivial, mul_one]

/-! ## The layer that holds the adversary's own oracles -/
variable (ν : (z : Z) → PMF (V z))
theorem holding_run (B : I → Prog (Q ⊕ Z) (Two R V) α) : (holding' ν).run B = fun i => aside ν (B i) := funext fun i => by
  refine congrArg (aside ν) ?_
  show (B i).serve (fun x s => (·, s) <$> call x) () >>= _ = _
  rw [Lifting.serve_pass]; exact (bind_map_left ..).trans (bind_pure _)
theorem profile_holding : (holding' (I := I) (α := α) (R := R) ν).Profile (Sum.elim o fun _ => true) o (max · 1) := by
  rintro (x | z) s hx
  · exact ⟨call _, rfl, fun k => ⟨hx, le_max_left .., fun _ => trivial⟩⟩
  · exact ⟨call _, rfl, fun k => ⟨le_max_right .., fun _ => trivial⟩⟩
theorem flat_holding (c : Q → ℕ) (p : ℕ) : Sessions.Paid.Flat (holding' (I := I) (α := α) (R := R) ν) c p (Sessions.Paid.price c p) 0 :=
  ⟨fun _ => trivial, fun _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ => trivial⟩
/-- Two counts on one program, as one weighted count. -/
theorem costs_of_counts {o' : Q → Bool} {w : Q → ℕ} {p : Prog Q R α} {b l : ℕ} (h₁ : Law.Calls o p h) (h₂ : Law.Calls o' p l)
    (le : ∀ x, w x ≤ (o x).toNat + b * (o' x).toNat) : Costs w p (h + b * l) := by
  have := (Costs.of_marked h₁ 1).add (Costs.of_marked h₂ b)
  rw [one_mul] at this
  exact this.of_le fun x => by simpa using le x
theorem flat_plain {c : G → ℕ} {w : Q → ℕ} {p k : ℕ} {code : _root_.Quantum.Code I R α J RG β} (first : ∀ j, Costs c (code.first j) k)
    (host : ∀ x s, Costs c (code.host x s) (w x)) (last : ∀ r s, Costs c (code.last r s) 0) : Sessions.Paid.Flat (plain code) c p w k :=
  ⟨fun j => costs_via (first j), fun x s => costs_via (host x s), fun r s => costs_via (last r s)⟩
theorem costs_of_calls' {p : Prog Q R α} {n : ℕ} (h : Law.Calls o p n) : Costs (fun x => (o x).toNat) p n := by
  simpa using Costs.of_marked h 1
end Glaze.Game.Quantum.Joining
