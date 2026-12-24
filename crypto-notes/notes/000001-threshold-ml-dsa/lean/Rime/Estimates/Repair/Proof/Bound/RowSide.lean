import Rime.Estimates.Proof.Bound.RowSide
import Rime.Estimates.Repair.Proof.Bound.Fit
import Rime.Estimates.Repair.Proof.Bound.Route
import Rime.Estimates.Repair.Proof.Bound.RowKey
import Rime.Estimates.Repair.Proof.Statement
noncomputable section
namespace Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound
variable [Caps]
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
section
export Rime.Estimates.Bound (sends_on Made.reads)
end
export Rime.Estimates.Bound (signer_steps pair_steps key_steps)
variable (tl : Tools)
theorem spends_support {Z α : Type} {V : Z → Type} {p : Prog Z V α} {c : Z → Bool} {n : ℕ} {P : α → Prop} (g : (z : Z) → V z)
    (h : Law.Spends c p n fun a _ => P a) : ∀ a ∈ (fixed g p).support, P a := by
  induction p generalizing n with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw q k ih => intro a ha; obtain ⟨b, hb', hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b hb') a hb
  | ask x k ih => exact ih _ (h.2 _)
include tl in
theorem asksKey (euf : Shell.EufShape) (last : Moves.LastShape) (kem : KemShape) (prf : PrfShape) {G : Setting} {T : Signer G} {C' ld w} (h : Keygen.Fit T C' ld w) (r : ℕ) :
    AsksKey T w C' ld r := by
  refine ⟨fun i A N s y => ?_, fun c i j => ?_, fun c j i A N s y => ?_, fun c i A N s y => ?_⟩
  · obtain ⟨a, -, d⟩ := euf G T C' ld w h
    obtain ⟨_, b⟩ := (made_signer (ok := tested.codes) G.W.identity i 1).reads
    exact Law.calls_mono (sends_on tl b (signer_steps _ i) (sends_on tl a d s) y) (by beta_reduce; omega)
  · exact ⟨fun A N _ y => Last.toLast_calls i j _ (calls_mark (fun x hx => by cases x <;> first | rfl | simp at hx)
        ((last G T c C' ld w (fun _ => false) h).2.2 A)) y,
      fun A x l hl => by
        have := spends_support _ (Last.toSlip_list i j _ (calls_mark (fun x hx => by cases x <;> first | rfl | simp at hx)
          ((last G T c C' ld w (fun _ => false) h).2.2 A)) x) l hl
        omega⟩
  · obtain ⟨_, b⟩ := (made_pair (ok := tested.codes) G.W.kem (G.n ^ 2) j i 1).reads
    have := sends_on tl (kem G T c C' ld w r (fun _ => false) h).1 (steps_mark _ (kem G T c C' ld w r (fun _ => true) h).2) s
    repeat rw [tl.composes] at this
    beta_reduce; rw [Keygen.upper, tl.composes]
    exact Law.calls_mono (sends_on tl b (pair_steps _ _ j i) this y) (by beta_reduce; omega)
  · obtain ⟨_, b⟩ := (made_prf (ok := tested.codes) G.W.prf i 1).reads
    obtain ⟨Inv, -, d⟩ := (prf G T c C' ld w r (fun _ => true) h).2
    have := sends_on tl (prf G T c C' ld w r (fun _ => false) h).1 (steps_mark _ d) s
    repeat rw [tl.composes] at this
    beta_reduce; rw [Keygen.upper, tl.composes]
    exact Law.calls_mono (sends_on tl b (key_steps _ i) this y) (by beta_reduce; omega)
theorem flatKey {p : Route} (hp : p.Holds) {G : Setting} {T : Signer G} (h : Flat T.law) (C' : PieceSet G) (ld : Party G) (r : ℕ) :
    FlatKey p T C' ld r :=
  have o := flat_low h
  ⟨hp.flat G T C' ld r h, flat_laws flat_spot o, fun _ => ⟨o, o⟩,
    fun | .s x => h x | .f _ => (even fun _ => rfl) | .own _ u => flat_use u | .pair _ _ u => flat_use u,
    fun _ c => flat_use c.2, fun _ => flat_none _, fun _ _ => flat_none _,
    fun _ _ _ => flat_laws (flat_laws flat_spot (flat_low h)) fun | .inl _ => even fun _ => rfl | .inr _ => even fun _ => rfl,
    fun _ _ => ⟨fun _ => even fun _ => rfl, flat_none _⟩⟩
theorem flat_masked (ρ : Row) (W : World ρ.n) : Flat (Masked.signer ρ W).law := fun u => by cases u <;> exact even fun _ => rfl
export Rime.Estimates.Bound (flat_rest)
include tl in
theorem sides_of {p : Route} (hp : p.Holds) (euf : Shell.EufShape) (last : Moves.LastShape) (kem : KemShape) (prf : PrfShape) :
    Sides p :=
  fun ρ h W C' ld _ f _ r => ⟨asksKey tl euf last kem prf (fitFlags h f) r, flatKey hp (flat_masked ρ W) C' ld r, fun _ => even fun _ => rfl,
    fun | .s x => flat_rest ρ W x | .f _ | .tok _ | .pad .. | .mk .. => even fun _ => rfl, flat_none _⟩
end Rime.Estimates.Repair.Bound
