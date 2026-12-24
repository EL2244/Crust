import Graupel.Keygen.Quantum.Proof.Claim.Lowers
/-! # The solvers for the engine's lattice problems pass calls -/
namespace Graupel.Keygen.Quantum
open Common Common.Hop
theorem leans_of_weigh {Z β : Type} {V : Z → Type} {o : Empty → Bool} {f : Prog (Empty ⊕ Z) (Two Nothing V) β} {k n : ℕ} (u : Weigh o k f n) :
    Leans o f n := by
  induction f generalizing n with
  | ret b => trivial
  | draw => exact u.elim
  | ask x g ih => rcases x with x | z; exacts [x.elim, ⟨u.1, fun v => ih v (u.2 v)⟩]
/-- With nothing below, the profile at one gives the count of private calls. -/
theorem Is.closed {I Q α ι β : Type} {R : Q → Type} {L : Layer I R α ι Nothing β} {F o o' k w m c} (u : Is L F o o' k w m) (p : L.Profile o o' c) :
    Is L F o o' (c 1) w m :=
  ⟨u.1, fun x s hx => let ⟨f, e, a⟩ := p x s hx; ⟨f, leans_of_weigh (a 1), e⟩, u.2.calls, u.2.sends⟩
theorem Is.engine {I Q α I' Q' α' ι : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {S : Layer I' R' α' ι Nothing Bool} {F o o'} {c : ℕ}
    (u : Is L F o o' 2 29980 136) (p : L.Profile o o' (max · 2)) (s : Passes S o' (fun _ => false) 1 (8960 + 4 * c) 0) :
    Is (L.comp S) (fun A => S.run (F A)) o (fun _ => false) 2 (2 ^ 21 + 2 ^ 10 * c) 0 :=
  ((u.comp s.is).mono le_rfl (by omega) le_rfl).closed (Pass.profile_comp p s.profile)
theorem Claim.engineSolvers (h : Early.Named) : Claim.EngineSolvers := fun T N C R J loads E F Q L n K₀ κ σ _ _ _ party G _ =>
  have u := Claim.is_compiled (J := J) (loads := loads) (F := F) (Q := Q) (κ := κ) (σ := σ) L party G h
  have p := Claim.profile_compiled L party G h
  ⟨fun r => u.engine p (Layers.many_forTrapdoor _ r), fun i back => ⟨u.engine p (Layers.many_solving _ i back _),
    fun _ => u.engine p (Layers.many_solving _ i back _), u.engine p (Layers.many_solving _ i back _), u.engine p (Layers.many_solving _ i back _)⟩⟩
end Graupel.Keygen.Quantum
