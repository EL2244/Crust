import Rime.Proof.Bound.RowKey
import Rime.Proof.ExpandA.Shape
import Rime.Proof.HashBytes.Lift
open Common.Hop Rime.Bound Rime.Constants
noncomputable section
namespace Rime.Wide
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Bound
variable (tl : Tools) (ls : Lasts)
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
theorem rowsOpen {ℓ : Line} {W : World ℓ.n} {C' : PieceSet (Open.setting ℓ W)} {ld} (hK : 1 ≤ ℓ.K)
    (h : Keygen.Fit (Open.signer ℓ W) C' ld (Sess.work ℓ)) (x : Choice) (r : ℕ) : RowsOpen C' ld x r := by
  have k := two_le_width (Open.setting ℓ W); have k' : 1 ≤ width (Open.setting ℓ W) := by omega
  have e : max 1 ℓ.K = ℓ.K := max_eq_right hK
  refine ⟨fun weak => ?_, ?_, msis tl ls h r, fun weak => ?_, fun j => ?_⟩
  · refine ((Shaped.comp' tl ls k' (leads_planted tl h r True) (.comp' tl ls k' (leads_tries C' k True) (.comp' tl ls k'
      (leads_single ℓ W Bound.mark k True) (made_key ls (Core.Single.frame ℓ W (leastM ℓ) x.tries) (.claim weak) k True)))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.1, d.2.2.2⟩).solver' tl ls (fun A => ?_) ?_ (fun _ => k) fun _ y => y.elim
    · simp [atop, e, Core.Single.frame]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
  · refine ((Shaped.comp' tl ls k' (leads_planted tl h r True) (.comp' tl ls k' (leads_tries C' k True) (.comp' tl ls k'
      (leads_single ℓ W Bound.mark k True) (made_sis ls (Core.Single.frame ℓ W (leastM ℓ) x.tries) k True)))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.1, d.2.2.2⟩).solver' tl ls (fun A => ?_) ?_ (fun _ => k) fun _ _ => rfl
    · simp [atop, e, Core.Single.frame]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
  · refine ((Shaped.comp' tl ls k' (leads_planted tl h r False) (.comp' tl ls k' (leads_tries C' k False) (made_streams ℓ W weak _))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.1⟩).solver' tl ls (fun A => ?_) ?_ False.elim False.elim
    · simp [atop]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
    · omega
  · refine ((Shaped.comp' tl ls k' (leads_planted tl h r False) (.comp' tl ls k' (leads_forge C' _) (made_signer W.identity j _))).mono
      (le_of_eq ?_) fun _ d => d.1).solver' tl ls (fun A => ?_) ?_ False.elim False.elim
    · simp [atop]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
    · omega
theorem rowsMasked {ρ : Row} {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld} (hK : 1 ≤ ρ.K)
    (h : Keygen.Fit (Masked.signer ρ W) C' ld (Share.work ρ)) (x : Choice) (r : ℕ) : RowsMasked C' ld x r := by
  have k := two_le_width (Masked.setting ρ W); have k' : 1 ≤ width (Masked.setting ρ W) := by omega
  have e : max 1 ρ.K = ρ.K := max_eq_right hK
  refine ⟨fun weak => ?_, ?_, msis tl ls h r⟩
  · refine ((Shaped.comp' tl ls k' (leads_planted tl h r True) (.comp' tl ls k' (leads_sums C' k True) (.comp' tl ls k'
      (leads_many C' k True) (made_key ls (Core.Many.frame ρ W x.tries) (.claim weak) k True)))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.1, d.2.2.2⟩).solver' tl ls (fun A => ?_) ?_ (fun _ => k) fun _ y => y.elim
    · simp [atop, e, Core.Many.frame]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
  · refine ((Shaped.comp' tl ls k' (leads_planted tl h r True) (.comp' tl ls k' (leads_sums C' k True) (.comp' tl ls k'
      (leads_many C' k True) (made_sis ls (Core.Many.frame ρ W x.tries) k True)))).mono
      (le_of_eq ?_) fun _ d => ⟨d.1, d.2.1, d.2.2.2⟩).solver' tl ls (fun A => ?_) ?_ (fun _ => k) fun _ _ => rfl
    · simp [atop, e, Core.Many.frame]
    · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
      exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    · simp only [id]; omega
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
theorem rows_of (kem : KemShape) (prf : PrfShape) : Rows :=
  ⟨fun ℓ h _ _ _ x f _ => ⟨forger tl ls (fitOpen h f), fun r =>
      ⟨rowsKey tl ls kem prf (fitOpen h f) r, rowsOpen tl ls (line_sizes ℓ h).2.2.2 (fitOpen h f) x r⟩⟩,
    fun ρ h _ _ _ x f _ => ⟨forger tl ls (fitMasked h f), fun r =>
      ⟨rowsKey tl ls kem prf (fitMasked h f) r, rowsMasked tl ls (row_sizes ρ h).2.2 (fitMasked h f) x r⟩⟩⟩
end Rime.Wide
