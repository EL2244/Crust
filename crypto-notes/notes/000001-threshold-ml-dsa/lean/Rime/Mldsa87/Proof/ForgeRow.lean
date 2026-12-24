import Rime.Mldsa87.Masked.Proof.Bound.Fit
import Rime.Mldsa87.Masked.Proof.Bound.RowLead
import Rime.Mldsa87.Proof.ForgeMu
import Rime.Mldsa87.Proof.ForgeRowSpec
import Rime.Mldsa87.Proof.ForgeShape
import Rime.Proof.Tools.All
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Bound
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.End
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}
theorem spends_none {c c' : Q → Bool} (e : ∀ x, c' x = false) {p : Prog Q R α} {n : ℕ} {P : α → Prop}
    (h : Law.Spends c p n fun a _ => P a) : Law.Spends c' p 0 fun a _ => P a := by
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨by simp [e], fun r => by rw [Nat.zero_sub]; exact ih r (h.2 r)⟩
theorem steps_none {L : Layer I R α I' R' α'} {o c c' Inv w} (e : ∀ x, c' x = false) (h : L.Steps o c Inv w) : L.Steps o c' Inv 0 :=
  ⟨fun i => spends_none e (h.first i), fun x s a b => spends_none e (h.host x s a b), fun a s b =>
    Law.calls_iff.2 (spends_none e (Law.calls_iff.1 (h.last a s b)))⟩
theorem quiet {Z : Type} (x : Bytes ⊕ Z) : onBelow (fun y => !(fun _ => true) y) x = false := by cases x <;> rfl
theorem leads_mu (F : Core.Frame) (j : ℕ) : Leads (Core.toMu F) Core.Call.isOra (fun _ => true) (fun s => (s.g, s.set))
    (Written F.na) id (16 * (F.tries + 1)) 0 j False :=
  ⟨_, _, Core.reads_mu F, (show (Sum.elim (fun _ => true) fun _ => true) = fun _ : Bytes ⊕ Empty => true from
    funext fun | .inl _ | .inr _ => rfl) ▸ Core.steps_mu F, steps_none quiet (Core.steps_mu F),
    fun _ h => one_mul F.na ▸ written h, False.elim⟩
theorem leads_renamer (j : ℕ) : Leads renamer (fun _ => true) (fun _ => true) id (fun _ => True) (2 * ·) 1 0 j False :=
  ⟨_, _, reads_renamer, steps_renamer _ fun _ => le_rfl, steps_renamer _ fun _ => le_rfl, fun _ _ => trivial, False.elim⟩
theorem leads_filling (j : ℕ) : Leads filling (fun _ => true) (fun _ => true) (fun _ => ()) (fun _ => True) id 0 0 j False :=
  ⟨_, _, reads_filling, steps_filling _, steps_filling _, fun _ _ => trivial, False.elim⟩
theorem made_judging (f) (j : ℕ) : Made (judging f) (fun _ => true) (fun _ => false) (fun _ => ()) (fun _ => True) (fun _ => 1) 4 j False :=
  ⟨_, _, reads_judging f, steps_judging f _, fun _ _ => trivial, False.elim⟩
theorem Leads.made {L : Layer I R α I' R' α'} {o o' T} {data : L.σ → T} {fits c w m j} (h : Leads L o o' data fits c w m j False) :
    Made L o o' data fits c w j False :=
  let ⟨a, b, r, s, _, f, _⟩ := h; ⟨a, b, r, s, f, False.elim⟩
theorem solved_of (tl : Tools) (ls : Lasts) {ρ : Row} {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld} (hK : 1 ≤ ρ.K)
    (h : Keygen.Fit (Masked.signer ρ W) C' ld (Share.work ρ)) (x : Choice) (r : ℕ) {L : Layer In Hash (Bytes × Sig) I' R' α'}
    {o T} {data : L.σ → T} {fits c w} (m : Made L (fun _ => true) o data fits c w (width (Masked.setting ρ W)) False) (c1 : c 1 = 2) (hw : w ≤ 5)
    {G : KeyOnly → I' → Prog Q' R' α'} (e : ∀ D, L.run D = G D) :
    Solved Call.isOra o (fun A => G ((Core.toMu (Core.Many.frame ρ W x.tries)).run ((Core.Many.toIdeal C').run
      ((Share.toSums C').run ((toDealt (Masked.signer ρ W) C' ld r).run A))))) (width (Masked.setting ρ W))
      (atop (Masked.setting ρ W) (Share.work ρ) 2 (2 * Share.work ρ + 3 * ((ρ.K + 1) * (32 * (x.tries + 1) + 5)))) := by
  have k := two_le_width (Masked.setting ρ W); have k' : 1 ≤ width (Masked.setting ρ W) := by omega
  refine ⟨_, _, _, _, ((Made.comp tl ls k' (leads_dealt tl h r False) (.comp tl ls k' (leads_sums C' k False)
    (.comp tl ls k' (leads_many C' k False) (.comp tl ls k' (leads_mu (Core.Many.frame ρ W x.tries) _) m)))).mono
      ?_ fun _ d => d).solver tl ls (fun A => ?_) ?_ False.elim False.elim⟩
  · simp only [atop, id, c1, max_eq_right hK, Core.Many.frame, max_self, show max 1 2 = 2 from rfl, zero_mul, zero_add, one_mul]
    have : (ρ.K + 1) * (16 * (x.tries + 1) * 2 + w) ≤ (ρ.K + 1) * (32 * (x.tries + 1) + 5) := Nat.mul_le_mul_left _ (by omega)
    omega
  · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _, ← e]
    exact (tl.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  · simp only [id, c1]; omega
theorem forgeRows : ForgeRows := fun ρ hρ W C' ld x f r =>
  have h := fitMasked hρ f; have K := (row_sizes ρ hρ).2.2
  have k : 1 ≤ width (Masked.setting ρ W) := one_le_two.trans (two_le_width _)
  have c {A B C D E F G H J : Type} {R : B → Type} {R' : E → Type} {R'' : H → Type} := tools.composes A B C D E F G H J R R' R''
  ⟨solved_of tools lasts K h x r (leads_renamer _).made rfl (by omega) run_renamer,
    solved_of tools lasts K h x r (G := fun D => fillLow (rename D)) (.comp tools lasts k (leads_renamer _) (leads_filling _).made) rfl
      (by simp) fun D => by rw [c, run_filling, run_renamer],
    solved_of tools lasts K h x r (G := fun D => judge id (rename D)) (.comp tools lasts k (leads_renamer _) (made_judging id _)) rfl
      (by simp) fun D => by rw [c, run_judging, run_renamer],
    solved_of tools lasts K h x r (G := fun D => judge shownHigh (fillLow (rename D))) (.comp tools lasts k (leads_renamer _)
      (.comp tools lasts k (leads_filling _) (made_judging shownHigh _))) rfl (by simp) fun D => by
      rw [c, c, run_judging, run_filling, run_renamer]⟩
end Rime.Mldsa87.MaskedForm.Bound
