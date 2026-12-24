import Rime.Estimates.Proof.Bound.RowBase
noncomputable section
namespace Rime.Estimates.Bound
open Classical Function Shared.Games Common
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
variable {ok : Clause}
theorem made_signer (L : Scheme) {ι : Type} [Fintype ι] (i : ι) (j : ℕ) : Made (toSigner L i) (fun _ => false) (fun _ => false)
    (fun _ => ()) (fun _ => True) (fun _ => 1) 0 j False ok := by
  refine ⟨fun _ _ => .ret none, fun _ => True, ⟨nofun, nofun⟩, ⟨fun _ _ _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩,
    fun _ _ => trivial, False.elim⟩
  simp only [toSigner]
  split
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
theorem made_pair (K : Kem) {ι : Type} [Fintype ι] (c n : ℕ) (i : ι) (j : ℕ) : Made (toPair K c n i) (fun _ => false) (fun _ => false)
    (fun _ => ()) (fun _ => True) (fun _ => 1) 0 j False ok := by
  refine ⟨fun _ => fun | .key _ => .ret (K.gen 0).1 | .enc _ => .ret none | .dec .. => .ret none, fun _ => True, ⟨nofun, nofun⟩,
    ⟨fun _ _ _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩, fun _ _ => trivial, False.elim⟩
  obtain ⟨y, z, l, u, b⟩ := s
  cases x <;> simp only [toPair]
  · trivial
  · split_ifs <;> first | trivial | exact fun _ _ => trivial
  · split_ifs <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
theorem made_prf (F : Prf) {ι : Type} [Fintype ι] (i : ι) (j : ℕ) : Made (toKey F i) (fun _ => false) (fun _ => false)
    (fun _ => ()) (fun _ => True) (fun _ => 1) 1 j False ok := by
  refine ⟨fun _ x => .ask (.inr x) .ret, fun _ => True, ⟨nofun, nofun⟩,
    ⟨fun _ _ _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩, fun _ _ => trivial, False.elim⟩
  simp only [toKey]
  split_ifs
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
end Rime.Estimates.Bound
