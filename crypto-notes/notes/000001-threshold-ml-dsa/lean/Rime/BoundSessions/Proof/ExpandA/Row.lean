import Rime.BoundSessions.Proof.ExpandA.Shape
import Rime.BoundSessions.Proof.HashBytes.Lift
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit calls work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (Fit made_msis made_pair made_prf made_signer mark steps_mark two_le_width)
export Common.Hop (ShapedAbove Shaped Shaped.comp')
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Wide
export Rime.Wide (narrow_reads narrow_steps of)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Wide
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions.Bound
variable (tl : Tools) (ls : Hop.Lasts)
theorem leads_mat {G : Setting} (T : Signer G) (j : ℕ) :
    ShapedAbove (toMat T) mark Call.isOra (fun _ => ()) (fun _ => True) (· + 1) 1 1 j False :=
  ⟨_, _, narrow_reads fun _ => rfl, narrow_steps _ _ fun _ _ => Bool.toNat_le _, narrow_steps _ _ fun _ _ => Bool.toNat_le _,
    fun _ _ => trivial, False.elim⟩
include tl ls
theorem msis {G : Setting} {T : Signer G} {C' ld w} (h : Keygen.Fit T C' ld w) (r : ℕ) : Msis T w C' ld r := by
  have k := two_le_width G
  refine ((Shaped.comp' tl ls (by omega) (leads_planted tl h r True) (made_msis ls T C' k (fun g a x y l => (h.work g a x y l).1) True)).mono
    (le_of_eq rfl) fun _ d => d.1).solver' tl ls (fun A => by simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]) ?_ (fun _ => k) fun _ _ => rfl
  simp only [max_self]; omega
theorem rowsKey (kem : KemShape) (prf : PrfShape) {G : Setting} {T : Signer G} {C' ld w}
    (h : Keygen.Fit T C' ld w) (r : ℕ) : RowsKey T w C' ld r := by
  refine ⟨fun i => ?_, fun c j i => ?_, fun c i => ?_⟩
  · obtain ⟨a, b, d⟩ := Shell.eufShape G T C' ld w h
    refine ((Shaped.comp' tl ls (j := 2) one_le_two (leads_mat T 2) (Shaped.comp' tl ls one_le_two (fits := fun _ => True)
      ⟨_, _, a, b, d, fun _ _ => trivial, False.elim⟩ (made_signer G.W.identity i 2))).mono (by simp; omega) fun _ _ => trivial).solver' tl ls
      (fun A => ?_) rfl False.elim False.elim
    rw [tl.composes, tl.composes]
  · have b := (kem G T c C' ld w r (fun _ => true) h).2
    refine ((Shaped.comp' tl ls (j := 2) one_le_two (leads_mat T 2) (Shaped.comp' tl ls one_le_two (fits := fun _ => True)
      ⟨_, _, (kem G T c C' ld w r _ h).1, steps_mark _ b, steps_mark _ b, fun _ _ => trivial, False.elim⟩
      (made_pair G.W.kem _ j i 2))).mono (by simp; omega) fun _ _ => trivial).solver' tl ls (fun A => ?_) rfl False.elim False.elim
    rw [tl.composes, tl.composes, tl.composes]
  · obtain ⟨Inv, f, b⟩ := (prf G T c C' ld w r (fun _ => true) h).2
    refine ((Shaped.comp' tl ls (j := 2) one_le_two (leads_mat T 2) (Shaped.comp' tl ls one_le_two (fits := (·.Fits ld))
      ⟨_, _, (prf G T c C' ld w r _ h).1, steps_mark _ b, steps_mark _ b, f, False.elim⟩
      (made_prf G.W.prf i 2))).mono (w' := 4 * (work G w * (work G w + 2)) + 3) (by simp only [max_self]; omega)
      fun _ d => d.2.1).solver' tl ls (fun A => ?_) rfl False.elim False.elim
    rw [tl.composes, tl.composes, tl.composes]
theorem forger {G : Setting} {T : Signer G} {C' ld w} (h : Keygen.Fit T C' ld w) : Forger T w := fun i => by
  obtain ⟨a, b, d⟩ := Shell.eufShape G T C' ld w h
  obtain ⟨ans, r⟩ := (Whole.shape G T).2
  have s (c : Call T ⊕ Empty → Bool) (n) (e : ∀ x, ¬ x.isOra → (c (.inl x)).toNat ≤ n) : (Whole.toRec T).Steps Call.isOra c (fun _ => True) n :=
    ⟨fun _ => trivial, fun x s o _ => by cases x <;> exact ⟨e _ o, fun _ => trivial⟩, fun _ _ _ => trivial⟩
  refine ((Shaped.comp' tl ls (j := 2) one_le_two (leads_mat T 2) ((Shaped.comp' tl ls one_le_two (fits := fun _ => True) ⟨ans, _, r,
    s _ 0 fun x o => by change x.isOra.toNat ≤ 0; simp [o], s _ 1 fun _ _ => Bool.toNat_le _, fun _ _ => trivial, False.elim⟩
    ((Shaped.comp' tl ls one_le_two (fits := fun _ => True) ⟨_, _, a, b, d, fun _ _ => trivial, False.elim⟩ (made_signer G.W.identity i 2)).mono
      (w' := work G w) (fits' := fun _ => True) (by simp) fun _ _ => trivial)).mono (w' := 2 * work G w) (fits' := fun _ => True) (by simp)
      fun _ _ => trivial)).mono (by simp; omega) fun _ _ => trivial).solver' tl ls (fun A => ?_) rfl False.elim False.elim
  rw [tl.composes, tl.composes, tl.composes]
end Rime.BoundSessions.Wide
