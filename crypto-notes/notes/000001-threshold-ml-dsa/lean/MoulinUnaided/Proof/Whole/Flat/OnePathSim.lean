import MoulinUnaided.Proof.Whole.Channels.VaultLazyBase
import MoulinUnaided.Proof.Whole.Committees.OnePathSim
import MoulinUnaided.Proof.Whole.Committees.OnePathSpec
import MoulinUnaided.Proof.Whole.Flat.OnePathSame
import MoulinUnaided.Proof.Whole.Flat.Share
import MoulinUnaided.Proof.Whole.Flat.WitSpec
import MoulinUnaided.Whole.Game
open Shared.Gauss Moulin.Proof.Box MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Pairwise.KemCode MoulinUnaided.Whole.Pairwise.OnHosts MoulinUnaided.Whole.Pairwise.OnHosts.KemCode
noncomputable section
namespace MoulinUnaided.Whole.Real.Path
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.Pairwise.KemCode (Table Hash Ans)
open MoulinUnaided.Whole.Pairwise.OnHosts (atopHost atop_host)
open MoulinUnaided.Whole.Pairwise.OnHosts.Carry (Level Both go_both store_runs both_svc)
open MoulinUnaided.Whole.DigestLayer.Seeded.Follow (up)
open MoulinUnaided.Whole.DigestLayer.Seeded.Follow.Even (Equal Quiet carries_same reads_same free_same)
open MoulinUnaided.Whole.Committees.Wit (idle)
open MoulinUnaided.Whole.Parts.Sizes.Path (settled turn cut under walk_right eval_walk comp_call comp_pure Fixed matrix)
open _root_.Common (Two ofCoins right NoDraw)
open _root_.Common (Nothing)
open Common.Hop (eval)

variable {G : Box.Setup} {α : Type} (s : Places) (k : Kit G) (last : α → State G → Moulin.Proof.Box.X Bool) (t : Pairwise.KemCode.Table)
abbrev old := Wit.whole s (settled k t) last
variable {s k last t} (Ω : Fixed (old s k last t))
def raised : Fixed (game s k last)
  | .inl e => e.elim | .inr (.inl e) => e.elim
  | .inr (.inr (.inl (.inl (.inl y)))) => Ω (.inr (Wit.oracle (.h y)))
  | .inr (.inr (.inl (.inl (.inr p)))) => t.2 p
  | .inr (.inr (.inl (.inr z))) => Ω (.inr (.inr (.inl z)))
  | .inr (.inr (.inr y)) => Ω (.inr (.inr (.inr y)))
structure Tabled : Prop where
  h : ∀ x : B 33 ⊕ B 1600, Ω (.inr (Wit.oracle (.h (x.elim List.ofFn List.ofFn)))) = t.1 x
  a : ∀ rho, Ω (.inr (Wit.oracle (.a rho))) = matrix t rho
abbrev Plan.Φ (s : Places) (k : Kit G) (last : α → State G → Moulin.Proof.Box.X Bool) (t : Pairwise.KemCode.Table) := world s (settled k t) last
abbrev lowest := Carry.down (Λ := Committees.OneWorld.digests (settled k t) (Plan.Φ s k last t)) (Parts.Sizes.Path.under Ω)
abbrev high := Parts.Sizes.Path.under (raised Ω)
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing
variable (s k last) in
abbrev Unwritten := Clear s k.base last
omit Ω in
theorem kept : DigestLayer.Seeded.Follow.Even.Kept (Λ := (family s k last).Λ) (family s k last).S (Unwritten s k last) :=
  ⟨clear_keeps s k.base last, fun _ _ _ _ h => h, fun _ _ _ _ _ _ h => h⟩
variable {Ω} (hΩ : Tabled Ω)
include hΩ
theorem walk_run {β : Type} {p : KemCode.Code β} (n : NoDraw p) : Walk (high Ω)
    (run (KemCode.cell (T := DigestLayer.chained (eng G) _ _ _ _) (R' := Nothing) (code s k last)) p) (eval t.at p) :=
  Walk.via (fun | .inl x => walk_call.2 (hΩ.h x).symm | .inr _ => walk_call.2 rfl) (eval_walk n)
theorem walk_code {c z r} (hc : Plain s k last c) (w : Walk (lowest Ω) ((digests s k last).host c z) r) :
    Walk (Carry.down (Λ := closed (code s k last)) (high Ω))
      ((closed (code s k last)).host c z) r := by
  refine ProtocolView.Path.of_raise ((congrArg (Walk _ · r) ((Common.Hop.raise_lower _).trans (if_pos hc))).mpr (Walk.via ?_ (to_raise w)))
  rintro ((y | rho | ⟨a, b⟩) | z)
  · exact walk_call.2 rfl
  · exact (congrArg (Walk _ _) (hΩ.a rho)).mpr (Walk.each fun _ => Walk.each fun _ => Walk.map _ (.ask (.ret _)))
  · exact walk_call.2 rfl
  · exact walk_call.2 rfl
end MoulinUnaided.Whole.Real.Path
