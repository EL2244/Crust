import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Shared.KemCarryBase
import MoulinUnaided.Proof.Whole.Committees.KemKeyUpon
import MoulinUnaided.Proof.Whole.Committees.KeyCount
open Common.Hop MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Pairwise.KemCode MoulinUnaided.Whole.Pairwise.KemCode.Shut MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.Parts.Sizes.Side.Carry
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open MoulinUnaided.Whole.BaseView (Can)
open MoulinUnaided.Whole.Pairwise (Net Sight Kinds Prf)
open MoulinUnaided.Whole.Pairwise.OnHosts (Up Hosts Notes Public Drawn Above inside atopHost atop_host quiet_layer)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (closed Fits refused inside_serve)
open MoulinUnaided.Whole.Pairwise.KemCode (via_eval via_via)
open MoulinUnaided.Whole.Pairwise.KemCode.Shut (shut shut_via serve_congr makes_less fixed_can can_fixed)
open MoulinUnaided.Whole.Parts.Called.Carry (same_law)
open _root_.Common (Layer Nothing)
open Common.Hop (raise)
open Common.Hop (eval via_map via_serve)
open Moulin.Proof.Box (X)

section
variable {E : Moulin.Engine.Setup} {T : Kinds} {I Q₀ Z α : Type} {R₀ : Q₀ → Type} {V : Z → Type} {N : OnHosts.Hosts E} {B : Net E T I R₀}
theorem makes_layer {ok : Q₀ → Prop} {K nb text pk tab} {x : OnHosts.Up B N} (hx : ∀ y, x = .ora y → ok y) (u : OnHosts.Notes N T) :
    Pads.Makes (fun y : OnHosts.Low B N => ∀ c, y = .ora c → ok c) (OnHosts.layer K nb text pk tab x u) := by
  by_cases o : x.isOra
  · cases x <;> try cases o
    simp only [OnHosts.layer]
    split_ifs
    exacts [⟨fun _ e => by cases e; exact hx _ rfl, fun _ => trivial⟩, trivial]
  · exact makes_less (fun y h c e => by subst e; cases h) (quiet_layer (v := fun _ => 1) x o u)
variable {Λ : Layer I R₀ α (Public N) Nothing Bool} {f : Public N → Prf E T} {S : Sight B Λ.σ} {ν' : (z : Z) → PMF (V z)} {f' h'}
  {l' : α → Λ.σ → Prog (Empty ⊕ Z) (Two Nothing V) Bool}
theorem atop_shut {K nb level r r'} {ok : Q₀ → Prop}
    (hh : ∀ c z, ok c → Shut.shut r (OnHosts.inside (T := T) (R' := Nothing) Λ (Λ.host c z)) =
      Shut.shut r' (OnHosts.inside (T := T) (R' := Nothing) ⟨Λ.σ, Z, V, ν', f', h', l'⟩ (h' c z)))
    (hB : ∀ x m, Pads.Makes ok (B.aim x m) ∧ ∀ v, Pads.Makes ok (B.go x v m)) {ora ora'}
    (ho : ∀ k y, Shut.shut r (ora k y) = Shut.shut r' (ora' k y)) {x : OnHosts.Up B N} (hx : ∀ y, x = .ora y → ok y) (s) :
    Shut.shut r (OnHosts.atopHost K nb f Λ S level ora x s) = Shut.shut r' (OnHosts.atopHost K nb f ⟨Λ.σ, Z, V, ν', f', h', l'⟩ S level ora' x s) := by
  have low {γ : Type} {p : Coin.Prog Q₀ R₀ γ} (hp : Pads.Makes ok p) (z) :
      Shut.shut r (OnHosts.inside (T := T) (R' := Nothing) Λ ((ofCoins p).serve Λ.host z)) =
        Shut.shut r' (OnHosts.inside (T := T) (R' := Nothing) ⟨Λ.σ, Z, V, ν', f', h', l'⟩ ((ofCoins p).serve h' z)) :=
    (congrArg _ (inside_serve Λ _ z)).trans ((Hop.via_serve ..).trans ((serve_congr hh hp z).trans
      ((congrArg _ (inside_serve ⟨Λ.σ, Z, V, ν', f', h', l'⟩ _ z)).trans (Hop.via_serve ..)).symm))
  refine (Hop.via_map ..).trans (Eq.trans (congrArg _ ?_) (Hop.via_map ..).symm)
  refine (Hop.via_serve ..).trans (Eq.trans (serve_congr (fun y ⟨m, z, v⟩ hy => ?_) (makes_layer hx _) _) (Hop.via_serve ..).symm)
  cases y with
  | aim y => exact (Hop.via_map ..).trans ((congrArg _ (low (hB y m).1 z)).trans (Hop.via_map ..).symm)
  | go y w => exact (Hop.via_map ..).trans ((congrArg _ (low ((hB y m).2 w) z)).trans (Hop.via_map ..).symm)
  | ora y => exact (Hop.via_map ..).trans ((congrArg _ (hh y z (hy y rfl))).trans (Hop.via_map ..).symm)
  | svc y => exact (Hop.via_map ..).trans ((congrArg _ ((KemCode.via_via ..).trans ((congrArg (Prog.via · _) (funext (ho _))).trans
      (KemCode.via_via ..).symm))).trans (Hop.via_map ..).symm)
  | _ => rfl
end

end MoulinUnaided.Whole.Parts.Sizes.Side.Carry
