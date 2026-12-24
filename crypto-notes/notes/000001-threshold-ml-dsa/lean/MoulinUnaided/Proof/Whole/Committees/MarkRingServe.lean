import MoulinUnaided.Proof.Whole.Channels.LateRingServe
import MoulinUnaided.Proof.Whole.Committees.KeyBridgeBase
import MoulinUnaided.Proof.Whole.Committees.MarkRingKeys
open Common Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Ring
open Classical
open Common (Nothing)
open MoulinUnaided.Whole.BaseView (Can)
variable {G : Moulin.Engine.Setup} {T : Kinds} {N : Hosts G} {I Q₀ α β : Type} {R₀ : Q₀ → Type} {B : Net G T I R₀}

theorem vault_did (f : Prf G T) (level tab) (y : Svc N T) (v : Vault N T) : Ring.Ends (fun _ _ _ _ => True)
    (vault f level tab y v) () fun r _ => Grew (bound (B := B) (.svc y) v) r.2 ∧ Did y r.1 v r.2 := by
  have any {γ : Type} (p : Asking N T γ) (s : Unit) : Ring.Ends (fun _ _ _ _ => True) p s fun _ _ => True :=
    Ring.Ends.keeps (I := fun _ => True) (fun _ _ _ _ _ => id) p trivial
  have same (v : Vault N T) : Grew v v := ⟨.refl v, id⟩
  have add (b k) : Grew v (v.add b k).2 := ⟨⟨List.prefix_append _ _, rfl⟩, id⟩
  have clean (k) : Clean (v.add false k).2 (v.add false k).1 := ⟨k, by simp [Vault.add]⟩
  cases y with
  | pair s label ct =>
    simp only [vault]
    split
    · exact .ite (fun e => ⟨add _ _, fun h => (e h.2).elim⟩) fun _ => .ite (fun _ => ⟨add _ _, fun _ => clean _⟩) fun _ =>
        .bind (any _ _) fun _ _ _ => .bind (any _ _) fun _ _ _ => ⟨add _ _, fun _ => clean _⟩
    · next e => exact ⟨add _ _, fun h => by have := h.1; rw [e] at this; cases this⟩
  | pairC =>
    simp only [vault]
    split
    exacts [.bind (any _ _) fun _ _ _ => ⟨add _ _, trivial⟩, ⟨add _ _, trivial⟩]
  | outside => exact .map ((any _ _).mono fun _ _ _ => ⟨same v, trivial⟩)
  | bind => exact ⟨same _, trivial⟩
  | eval => exact .map ((any _ _).mono fun _ _ _ => ⟨by dsimp only; split <;> exact same v, trivial⟩)
  | test => exact .ite (fun _ => ⟨same v, trivial⟩) fun _ => .map ((any _ _).mono fun _ _ _ => ⟨same v, trivial⟩)
  | agree h h' => exact ⟨⟨⟨List.prefix_rfl, rfl⟩, fun e => by simp [Vault.flag, show v.lost = true from e]⟩, by
      by_cases e : v.key h = v.key h' <;> simp [Did, Vault.flag, e]⟩
  | lose => exact ⟨⟨⟨List.prefix_rfl, rfl⟩, fun e => by simp [Vault.flag]⟩, by simp [Did, Vault.flag]⟩
  | read => exact ⟨same v, trivial⟩
variable {Λ : Layer I R₀ α (Public N) Nothing Bool}
theorem can_inside {p : Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) β} {a}
    (h : Can (sides (N := N) (T := T) Λ) (raise (inside Λ p)) a) : Can Λ.ν (raise p) a :=
  Can.left (Ring.raise_left (raise p) ▸ h)
end MoulinUnaided.Whole.Pairwise.OnHosts.Ring

namespace MoulinUnaided.Whole.DigestLayer.Lines.Ends.Ring
open Classical
open MoulinUnaided.Whole.Pairwise (Prf)
open MoulinUnaided.Whole.Pairwise.OnHosts (Hosts Public Drawn Ora Above Vault sides inner atopHost)
open MoulinUnaided.Whole.Pairwise.OnHosts.Ring (Eye Grew can_inside vault_did layer_keeps)
open MoulinUnaided.Whole.Pairwise.Ring (can_run can_law leaves_via)
open Common (Nothing)
open MoulinUnaided.Whole.BaseView (Can)
abbrev read {μ σ V : Type} (t : μ × σ × V) : (μ × σ) × V := ((t.1, t.2.1), t.2.2)
end MoulinUnaided.Whole.DigestLayer.Lines.Ends.Ring
