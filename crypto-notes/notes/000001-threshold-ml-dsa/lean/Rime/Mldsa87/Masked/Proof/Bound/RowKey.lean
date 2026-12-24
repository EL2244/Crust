import Rime.Mldsa87.Masked.Proof.Bound.RowLead
import Rime.Mldsa87.Proof.KeyGeneration.ShellEufCount
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Bound
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen
section
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}
theorem spends_mark {c c' : Q → Bool} (l : ∀ x, c' x → c x) {p : Prog Q R α} {n : ℕ} {P : α → Prop}
    (h : Law.Spends c p n fun a _ => P a) : Law.Spends c' p n fun a _ => P a := by
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    have u : (c' x).toNat ≤ (c x).toNat := by
      cases e : c' x
      · exact Nat.zero_le _
      · rw [l x e]
    exact ⟨u.trans h.1, fun r => spends_mono (ih r (h.2 r)) (by omega)⟩
theorem calls_mark {c c' : Q → Bool} (l : ∀ x, c' x → c x) {p : Prog Q R α} {n : ℕ} (h : Law.Calls c p n) : Law.Calls c' p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    have u : (c' x).toNat ≤ (c x).toNat := by
      cases e : c' x
      · exact Nat.zero_le _
      · rw [l x e]
    exact ⟨u.trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (by omega)⟩
theorem steps_mark {L : Layer I R α I' R' α'} {o Inv w} (c : Q' ⊕ L.Z → Bool)
    (h : L.Steps o (Sum.elim (fun _ => true) fun _ => true) Inv w) : L.Steps o c Inv w :=
  have l : ∀ y, c y → Sum.elim (fun _ => true) (fun _ => true) y = true := fun | .inl _, _ | .inr _, _ => rfl
  ⟨fun i => spends_mark l (h.first i), fun x s hx hs => spends_mark l (h.host x s hx hs), fun a s hs => calls_mark l (h.last a s hs)⟩
end
theorem made_pair (K : Kem) {ι : Type} [Fintype ι] (c n : ℕ) (i : ι) (j : ℕ) : Made (toPair K c n i) (fun _ => false) (fun _ => false)
    (fun _ => ()) (fun _ => True) (fun _ => 1) 0 j False := by
  refine ⟨fun _ => fun | .key _ => .ret (K.gen 0).1 | .enc _ => .ret none | .dec .. => .ret none, fun _ => True, ⟨nofun, nofun⟩,
    ⟨fun _ _ _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩, fun _ _ => trivial, False.elim⟩
  obtain ⟨y, z, l, u, b⟩ := s
  cases x <;> simp only [toPair]
  · trivial
  · split_ifs <;> first | trivial | exact fun _ _ => trivial
  · split_ifs <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
theorem made_prf (F : Prf) {ι : Type} [Fintype ι] (i : ι) (j : ℕ) : Made (toKey F i) (fun _ => false) (fun _ => false)
    (fun _ => ()) (fun _ => True) (fun _ => 1) 1 j False := by
  refine ⟨fun _ x => .ask (.inr x) .ret, fun _ => True, ⟨nofun, nofun⟩,
    ⟨fun _ _ _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩, fun _ _ => trivial, False.elim⟩
  simp only [toKey]
  split_ifs
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
theorem rowsKey (tl : Tools) (ls : Hop.Lasts) (kem : KemShape) (prf : PrfShape) {G : Setting} {T : Signer G} {C' ld w}
    (h : Keygen.Fit T C' ld w) (r : ℕ) : RowsKey T w C' ld r := by
  refine ⟨fun i => ?_, fun c j i => ?_, fun c i => ?_⟩
  · obtain ⟨a, b, d⟩ := Shell.eufShape G T C' ld w h
    exact ((Made.comp tl ls le_rfl (fits := fun _ => True) ⟨_, _, a, b, d, fun _ _ => trivial, False.elim⟩
      (made_signer G.W.identity i 1)).mono (by simp) fun _ _ => trivial).solver tl ls (fun A => by rw [tl.composes])
      rfl False.elim False.elim
  · have b := (kem G T c C' ld w r (fun _ => true) h).2
    refine ((Made.comp tl ls le_rfl (fits := fun _ => True) ⟨_, _, (kem G T c C' ld w r _ h).1, steps_mark _ b, steps_mark _ b,
      fun _ _ => trivial, False.elim⟩ (made_pair G.W.kem _ j i 1)).mono (by simp) fun _ _ => trivial).solver tl ls (fun A => ?_)
      rfl False.elim False.elim
    rw [tl.composes, tl.composes]
  · obtain ⟨Inv, f, b⟩ := (prf G T c C' ld w r (fun _ => true) h).2
    refine ((Made.comp tl ls le_rfl (fits := (·.Fits ld)) ⟨_, _, (prf G T c C' ld w r _ h).1, steps_mark _ b, steps_mark _ b,
      f, False.elim⟩ (made_prf G.W.prf i 1)).mono (w' := 2 * (work G w * (work G w + 2)) + 1) (by simp only [max_self]; omega)
      fun _ d => d.1).solver tl ls (fun A => ?_)
      rfl False.elim False.elim
    rw [tl.composes, tl.composes]
end Rime.Mldsa87.MaskedForm.Bound
