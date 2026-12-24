import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Proof.Whole.Channels.VaultLazyBase
import MoulinUnaided.Proof.Whole.Committees.KeyRows
import MoulinUnaided.Whole.Kit
open Common.Hop MoulinUnaided.Layout MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Pairwise.KemCode MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.Setting
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open MoulinUnaided.Whole.Pairwise.OnHosts (Up)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (closed Fits Cells keyed)
open Quantum (Yields yields_map yields_bind yields_all)
open _root_.Common (Layer Nothing)
open Moulin.Proof.Box (X)
namespace Answers
variable {G : Box.Setup} {α β : Type} (s : Committees.Split G) (k : Kit G) (last : α → State G → X Bool)
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

omit s k last in
theorem keyed_ora {E T I Q₀ α} {R₀ : Q₀ → Type} {B : Net E T I R₀} {N : OnHosts.Hosts E} (K)
    (Λ : Layer I R₀ α (Public N) Ans Bool) (nb f) (S : Sight B Λ.σ) (x t) :
    (KemCode.keyed K Λ nb f S).host (.inl (.ora x)) t =
      if B.free x then (fun r => (some r.1, t.1, t.2.1, t.2.2.1, r.2, t.2.2.2.2)) <$>
        (OnHosts.inside (closed Λ) (lower (Λ.host x t.2.2.2.1)) : KemCode.Cells Λ T Nothing _) else .ret (none, t) := by
  refine (if_pos trivial).trans ?_
  show _ <$> (ofCoins (OnHosts.layer _ _ _ _ _ _ _)).serve _ _ = _
  simp only [OnHosts.layer]
  split_ifs
  exacts [(Law.bind_assoc ..).trans (Law.bind_assoc ..), rfl]

omit s k last in
theorem keyed_keeps {E T I Q₀ α} {R₀ : Q₀ → Type} {B : Net E T I R₀} {N : OnHosts.Hosts E} {K}
    {Λ : Layer I R₀ α (Public N) Ans Bool} {nb f} {S : Sight B Λ.σ} {Inv : Λ.σ → Prop}
    (hh : ∀ x z, Inv z → Yields ((closed Λ).host x z) (Inv ·.2)) (hr : ∀ x t j π r z, Inv z → Inv (S.refit x t j π (r, z)).2)
    (x) (t : (KemCode.keyed K Λ nb f S).σ) (hx : ¬ marks Up.isOra x) (h : Inv t.2.2.2.1) :
    Yields ((KemCode.keyed K Λ nb f S).host x t) (Inv ·.2.2.2.2.1) := by
  rcases x with x | z
  swap
  · exact absurd rfl hx
  by_cases fit : Fits x
  swap
  · exact (congrArg (Quantum.Yields · _) (if_neg fit)).mpr h
  refine (congrArg (Quantum.Yields · _) (if_pos fit)).mpr (yields_bind.2 (yields_all _ fun K => ?_))
  exact (spends_mono ((atop_spends (Λ := closed Λ) (c := fun _ => false) (c₀ := fun _ => false)
    (fun _ => rfl) (Inv := Inv) (φ := fun _ => 0) (w := fun _ => 0) (v := fun _ => 0)
    (n := 0) (e := 0) (s := 0) (fun x z h => (hh x z h).imp fun _ h => ⟨h, le_rfl⟩)
    (fun _ _ _ => ⟨wt_zero _, wt_zero _⟩) (fun _ _ _ => ⟨wt_zero _, wt_zero _⟩)
    (fun x t j π r z h => ⟨hr x t j π r z h, le_rfl⟩)
    (fun _ y => Law.calls_iff.2 (yields_all _ fun _ => trivial)) x hx t h).imp fun _ _ h => h.1) (n' := 0) (by omega) :)
omit s k last in
theorem yields_right {Q Z Z₀ γ : Type} {R : Q → Type} {V : Z → Type} {V₀ : Z₀ → Type} {q : Prog (Q ⊕ Z) (Two R V) γ} {P}
    (h : Yields q P) : Yields (Common.right (V₀ := V₀) q) P := by
  induction q with
  | ret b => exact h
  | draw q g ih => exact fun b hb => ih b (h b hb)
  | ask y g ih => rcases y with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
end Answers
end MoulinUnaided.Whole.Setting
