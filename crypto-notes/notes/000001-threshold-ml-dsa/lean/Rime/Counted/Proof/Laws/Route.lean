import Rime.Counted.Proof.Laws.Maps
import Rime.Counted.Proof.Laws.Plan
open Cost
noncomputable section
set_option synthInstance.maxSize 2000
set_option maxRecDepth 20000
namespace Rime.Counted.Laws
open Classical Function Common Rime.Keygen
open Rime.Counted.Library.Programs (split)
open Rime
open Common (Bytes Mat Vec Fq Out Prog unif call)
variable {I Q α β I' Q' α' Z Z' Z₁ Z₂ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

theorem Maps.change {L L' : Layer I R α I' R' α'} {m m' g g'} (h : Maps L L' m g) (e : m = m') (e' : ∀ z, g z = g' z) : Maps L L' m' g' :=
  e ▸ funext e' ▸ h
theorem via_id {p : Prog Z V β} {g : (z : Z) → Prog Z V (V z)} (e : ∀ z, g z = call z) : p.via g = p := (congrArg (p.via ·) (funext e)).trans (via_self p)
variable (x : Caps) (r : ℕ)
theorem maps_kem (j m) : Maps (kem₁ x r j m) (merged x (kemChain x r j m)) id (kemWay x) := by
  refine ((((Maps.refl _).comp ((Maps.split _ _ _).limited ..)).comp ((Maps.split _ _ _).limited ..)).trans (Maps.split _ _ _)).change rfl ?_
  rintro (((e | e) | z) | z)
  exacts [e.elim, e.elim, (_root_.Cost.via_via ..).trans ((_root_.Cost.via_via ..).trans (via_id fun _ => rfl)), (_root_.Cost.via_via ..).trans (via_id fun _ => rfl)]
theorem maps_prf (j) : Maps (prf₁ x r j) (merged x (prfChain x r j)) id (prfWay x) := by
  refine ((((Maps.refl _).comp ((Maps.split _ _ _).limited ..)).comp (Maps.split _ _ _)).trans (Maps.split _ _ _)).change rfl ?_
  rintro (((e | e) | z) | z)
  exacts [e.elim, e.elim, (_root_.Cost.via_via ..).trans ((_root_.Cost.via_via ..).trans (via_id fun _ => rfl)), (_root_.Cost.via_via ..).trans (via_id fun _ => rfl)]
theorem maps_key (rho i) : Maps ((lat₁ x r).comp (endP x (keyAt x rho i))) (merged x (keyOn x r rho i)) id
    (join (latWay x) (V' := fun _ => Out) (fWay x)) := by
  refine ((((((Maps.refl _).comp ((Maps.split _ _ _).limited ..)).comp ((Maps.split _ _ _).limited ..)).comp (Maps.refl _)).comp
    ((Maps.split _ _ _).limited ..)).trans (Maps.split _ _ _)).change rfl ?_
  rintro (((((e | e) | z) | z) | e) | z)
  exacts [e.elim, e.elim, (_root_.Cost.via_via ..).trans ((_root_.Cost.via_via ..).trans ((_root_.Cost.via_via ..).trans ((_root_.Cost.via_via ..).trans (via_id fun _ => rfl)))),
    (_root_.Cost.via_via ..).trans ((_root_.Cost.via_via ..).trans ((_root_.Cost.via_via ..).trans (via_id fun _ => rfl))), e.elim, (_root_.Cost.via_via ..).trans (via_id fun _ => rfl)]
theorem maps_sis (rho i) : Maps ((lat₁ x r).comp (endP x (sisAt x rho i))) (merged x (sisOn x r rho i)) id
    (join (latWay x) (V' := Nothing) void) := by
  refine ((((((Maps.refl _).comp ((Maps.split _ _ _).limited ..)).comp ((Maps.split _ _ _).limited ..)).comp (Maps.refl _)).comp
    (Maps.refl _)).trans (Maps.split _ _ _)).change rfl ?_
  rintro (((((e | e) | z) | z) | e) | e)
  exacts [e.elim, e.elim, (_root_.Cost.via_via ..).trans ((_root_.Cost.via_via ..).trans ((_root_.Cost.via_via ..).trans ((_root_.Cost.via_via ..).trans (via_id fun _ => rfl)))),
    (_root_.Cost.via_via ..).trans ((_root_.Cost.via_via ..).trans ((_root_.Cost.via_via ..).trans (via_id fun _ => rfl))), e.elim, e.elim]
end Rime.Counted.Laws
