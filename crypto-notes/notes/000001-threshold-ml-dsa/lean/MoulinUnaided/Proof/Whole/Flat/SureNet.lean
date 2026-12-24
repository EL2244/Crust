import MoulinUnaided.Proof.Box.Gadget
import MoulinUnaided.Proof.Join.Boxed
import MoulinUnaided.Proof.Shared.OneNet
import MoulinUnaided.Proof.Whole.Committees.KemNet
import MoulinUnaided.Proof.Whole.Committees.KemNetBase
import MoulinUnaided.Proof.Whole.Committees.ToldNet
import MoulinUnaided.Proof.Whole.Flat.SurePlan
import MoulinUnaided.Proof.Whole.Kem.Lift
open Common.Hop Moulin.Proof MoulinUnaided.Layout MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.DigestLayer.Handed MoulinUnaided.Whole.DigestLayer.OnKeys MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Real.Listed
open Classical Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool
open Moulin.Engine
open MoulinUnaided.Whole.Pairwise.KemCode (Ans)
open MoulinUnaided.Whole.Pairwise.OnHosts (started)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (closed pinned)
open Moulin.Proof.Called (via_via)
open Moulin.Proof.Called.Net (reread lawful_idle fix typing)
open MoulinUnaided.Whole.Setting (pinned_eq flagged)
variable {G : Box.Setup} {α : Type} (l : Places) (k : Kit G) (last : α → State G → FirmUp.Book → Box.X Bool)
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

theorem typed_typing : typed l k last = typing := funext fun | .inl (.h _) | .inl (.a _) | .inl (.tie ..) | .inr _ => rfl
theorem netted (ok : G.Ok) (hk : k.base.Ok) (law : Lawful l k last) : Netted l k last := fun τ hτ p => by
  have sp : ∀ p, DigestLayer.Splits (k.A p) (family l k last).B := hk.2
  choose Good view Has hB using law
  let D := starting (family l k last).B k.A (telling G) k.nb (family l k last).route (family l k last).Λ false p
  let ν' := laws KemCode.law D.ν
  let rd : (z : D.Z) → Prog _ (Two Ans D.V) (D.V z) := Called.Net.through τ
  let g := marks k.A (telling G) k.nb (family l k last).route (family l k last).S Good view Has
  have l₀ : Pairwise.Lawful (Pairwise.below D) 0 (g.blind (fun _ => none) (Tab D.V)) :=
    lawful_ends (nb := k.nb) (route := (family l k last).route) (keep := false) (p := p) ((serves G).2.2.2 ok) sp hB
  have l₁ := lawful_blind (Λ := D) (ν' := ν') (rd := rd) (Called.Net.exact hτ _) trivial l₀
  have e {γ : Type} (q : Prog _ D.V γ) : (q.via (typed l k last)).via (fix τ) = q.via rd :=
    (Called.via_via ..).trans (congrArg (fun h => q.via fun z => Prog.via (fix τ) (h z)) (typed_typing l k last))
  obtain ⟨e2, e3⟩ := pinned_eq τ (code l k last) p
  have same (x) (c : Plain l k last x) : (Pairwise.below (started (closed (pinned (code l k last) τ)) p)).answer x =
      (Pairwise.below (reread D ν' rd)).answer x :=
    funext fun z => congrArg (fun q => ofLaw ((lazyT _ q z.2).map _)) ((e2 x z.1).trans
      ((congrArg (Prog.via _) (if_pos c)).trans ((e (raise (D.host x z.1))).trans (raise_lower _).symm)))
  refine ⟨g.blind (fun _ => none) _, Parts.Sizes.net_idle l₁ ?_ fun x => ?_, fun a z hz => ?_⟩
  · rfl
  · by_cases c : Plain l k last x
    · exact .inl (same x c)
    obtain ⟨rho, e'⟩ := not_forall.1 c
    refine .inr ⟨⟨_, not_not.1 e'⟩, fun z r hr => ?_⟩
    obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (of_below hr)
    rw [e2, show (code l k last).host x z.1 = pure (idle _ _ x, z.1) from if_neg c] at hr'
    cases (PMF.mem_support_pure_iff ((idle _ _ x, z.1), z.2) r').1 hr'
    rfl
  · exact (congrArg (fun q => lazy ν' q z.2 true) ((e3 a z.1).trans (e (raise (D.last a z.1))))).trans (flagged ν' rd _ hz _)
end MoulinUnaided.Whole.Real.Listed
