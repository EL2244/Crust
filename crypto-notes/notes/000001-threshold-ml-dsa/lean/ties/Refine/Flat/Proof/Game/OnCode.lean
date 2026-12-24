import Refine.Flat.Statement.Readers
import Refine.Flat.Proof.Game.Missed
import Aggregate.Readers.Main
import Quantum.Proof.HideRulesBase
/-! # The bounds for readers, on the code -/
noncomputable section
namespace Refine.Flat
open Aeneas Aeneas.Std Classical Common _root_.Aggregate _root_.Aggregate.Form Refine.Aggregate Aggregate.Quantum.Tables

variable {Γ : Scheme} [Inhabited Γ.Sig] {Play : Type} {code : Sha → Play → Result (Option (List (Γ.PK × Bytes)))}
  {ε : ℕ → ℕ → ℕ → ℝ} {c : ℕ}
theorem plainOnCode_of {F : Form Γ (noDigest Γ.Sig)} [Fintype F.proof.In] [AddCommGroup F.proof.Out] {ext read sha}
    (carried : ∀ U (A : OnCells F U Play), onCells code (fun G _ => sha G) A ≤ advantage (A.model read).machine)
    (h : PlainAt ε c F ext) : PlainOnCode code ε c ext read sha :=
  ⟨h.1, fun U W K _ _ _ B b ks kc k kh m h1 h2 h3 h4 A e =>
    (carried U A).trans (e ▸ h.2 U W K B b ks kc k kh m h1 h2 h3 h4)⟩
theorem digestOnCode_of {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} [Fintype F.proof.In]
    [AddCommGroup F.proof.Out] {P : Lazy.Pointwise D} {names Λ ext addr wide read sha}
    (carried : ∀ U (A : OnCells F U Play), onCells code sha A ≤ advantage (A.model read).machine)
    (h : DigestAt P (.short F names) Λ ext ε c addr wide) : DigestOnCode code ε c P names Λ ext addr wide read sha :=
  ⟨h.1, fun U W K _ _ _ B b ks kc k kh m h1 h2 h3 h4 w₀ A e =>
    have g := h.2 U W K B b ks kc k kh m h1 h2 h3 h4 w₀
    ⟨(carried U A).trans (e ▸ g.1), (carried U A).trans (e ▸ g.2)⟩⟩

theorem given_mapOut {C V W : Type} [Fintype C] [Fintype V] [Inhabited V] [AddCommGroup V] [Fintype W] {K : ℕ} {Q Z α β : Type}
    {A : Q → Type} {E : Z → Type} (X : (z : Z) → E z) (f : α → β) (p : Quantum.Program C V W K (Q ⊕ Z) (Two A E) α) :
    Quantum.Tables.given X (p.mapOut f) = (Quantum.Tables.given X p).mapOut f := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    rcases x with (x | z) | c
    · exact congrArg _ (funext ih)
    · exact ih _
    · exact congrArg _ (funext ih)
  | act m op k ih => exact congrArg _ (funext ih)
  | layer l g k ih =>
    show Quantum.Tables.given X (.layer l g (k.mapOut f)) = _
    unfold Quantum.Tables.given
    split
    · exact congrArg _ ih
    · exact congrArg _ (funext fun _ => ih)
theorem shadow_met {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} [Subsingleton F.Salt]
    {U : ℕ} {Y : Layout F} [Fintype F.proof.In] [LinearOrder F.proof.In] [Inhabited F.proof.Out] [AddCommGroup F.proof.Out]
    {W P : Type} [Fintype W] {K : ℕ} (read : P → F.Sub × F.proof.Pf) (start) (s₀ : F.Salt)
    (tree : (Fin U → Γ.PK) → Quantum.Program F.proof.In F.proof.Out W K (F.Call U ⊕ (Place ⊕ Y.J)) (Two Call.Answer Y.Value) P) :
    OnCells.model read (fun pk T => (Quantum.Tables.given (Y.both T s₀) (tree pk)).shadow start) =
      (Reader.whole (⟨start, fun pk => (tree pk).mapOut read⟩ : Reader U Y W K)).shadow := by
  funext pk T s
  obtain rfl : s₀ = s := Subsingleton.elim _ _
  show _ = (Quantum.Tables.given (Y.both T s₀) ((tree pk).mapOut read)).shadow start
  rw [given_mapOut]
  exact (_root_.Quantum.Hiding.shadow_mapOut _ _ _).symm
theorem exists_wise {Z : Type} (V : Z → Type) [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] :
    ∃ k : Keyed V, ∀ N, k.Wise N := ⟨⟨_, unif _, id⟩, wise_whole⟩
theorem not_onCode {Γ : Scheme} [Inhabited Γ.Sig] {F : Form Γ (noDigest Γ.Sig)} [Fintype F.proof.In] [AddCommGroup F.proof.Out]
    {Play : Type} {ε : ℕ → ℕ → ℕ → ℝ} (small : ε 0 0 0 < 1) (c ext) (read : Play → F.Sub × F.proof.Pf) (sha) (y : Play) :
    ¬ PlainOnCode (fun _ _ => .fail .panic) ε c ext read sha := by
  intro h
  let _ : LinearOrder F.proof.In := .lift' (Fintype.equivFin _) (Equiv.injective _)
  let _ : Inhabited F.proof.Out := ⟨0⟩
  let Y := Layout.short F fun _ => [()]
  obtain ⟨ks, h1⟩ := exists_wise fun _ : Y.J => Y.Piece
  obtain ⟨kc, h2⟩ := exists_wise (Two (fun _ : Unit => (nothing (Γ := Γ)).Coins) fun _ : Y.J => Y.Piece)
  obtain ⟨kh, h3⟩ := exists_wise fun _ : F.proof.In => F.proof.Out
  have := h.2 0 Unit 0 ⟨fun _ => 1, fun _ => .ret (read y)⟩ ⟨0, 0, 0, 0, 0, 0, 2, c⟩ ks kc PUnit.unit kh
    ⟨by simp [_root_.Quantum.mass], h.1, fun _ => ⟨trivial, trivial, le_rfl⟩⟩ (h1 _) (h2 _) trivial (h3 _) (fun _ _ => pure y) rfl
  rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at this
  refine absurd (le_of_eq_of_le (Eq.symm (sure _ fun G T r hr => ?_)) this) (not_le.2 small)
  simp at hr
theorem not_digest {Γ : Scheme} [Inhabited Γ.Sig] {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D}
    [Fintype F.proof.In] [AddCommGroup F.proof.Out] {Play : Type} (ε c) (P : Lazy.Pointwise D) (names) (Λ : Solvers Place D.Entry)
    (serve : ∃ k, ∀ N, Λ.Serve k N) (w₀ : F.proof.Wit) (ext addr wide) (read : Play → F.Sub × F.proof.Pf) (sha) (y : Play) :
    ¬ DigestOnCode (fun _ _ => .fail .panic) ε c P names Λ ext addr wide read sha := by
  intro h
  let _ : LinearOrder F.proof.In := .lift' (Fintype.equivFin _) (Equiv.injective _)
  let _ : Inhabited F.proof.Out := ⟨0⟩
  let Y := Layout.short F names
  obtain ⟨ks, h1⟩ := exists_wise fun _ : Y.J => Y.Piece
  obtain ⟨kc, h2⟩ := exists_wise (Two (fun _ : Place => P.Coins) fun _ : Y.J => Y.Piece)
  obtain ⟨kh, h3⟩ := exists_wise fun _ : F.proof.In => F.proof.Out
  obtain ⟨k, h4⟩ := serve
  have := (h.2 0 Unit 0 ⟨fun _ => 1, fun _ => .ret (read y)⟩ ⟨0, 0, 0, 0, 0, 0, (Y.names (read y).1).length, c⟩ ks kc k kh
    ⟨by simp [_root_.Quantum.mass], h.1, fun _ => ⟨trivial, trivial, le_rfl⟩⟩ (h1 _) (h2 _) (h4 _) (h3 _) w₀ (fun _ _ => pure y) rfl).2
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.cast_zero, zero_mul] at this
  refine absurd (le_of_eq_of_le (Eq.symm (sure _ fun G T r hr => ?_)) this) (by norm_num)
  simp at hr

theorem streams_serve {Place : Type} [Fintype Place] (p) {X : Type} [Fintype X] [Nonempty X] (write : X → Digest.Family.KeyMatrix p → X) :
    ∃ k, ∀ N, (Solvers.streams (Place := Place) p write).Serve k N := by
  obtain ⟨k1, h1⟩ := exists_wise fun _ : Place => Own p
  obtain ⟨k2, h2⟩ := exists_wise fun _ : Place => X
  exact ⟨(k1, k2), fun N => ⟨h1 N, h2 N⟩⟩

section
open Aggregate.Quantum
open _root_.Quantum (Tree)
variable {C V W : Type} [Fintype C] [LinearOrder C] [Fintype V] [Inhabited V] [AddCommGroup V] [Fintype W] {K : ℕ} {Q α β : Type} {A : Q → Type}
theorem sp_mapOut (ok) (f : α → β) (p : Program C V W K Q A α) : ∀ q d n t e, Aggregate.Quantum.Spends ok p q d n t e → Aggregate.Quantum.Spends ok (p.mapOut f) q d n t e := by
  induction p with
  | ret a => intros; trivial
  | draw l k ih => exact fun q d n t e h b hb => ih b _ _ _ _ _ (h b hb)
  | ask x k ih => exact fun q d n t e h => ⟨h.1, fun r => ih r _ _ _ _ _ (h.2 r)⟩
  | act m op k ih => exact fun q d n t e h => ⟨h.1, fun r => ih r _ _ _ _ _ (h.2 r)⟩
  | layer l g k ih =>
    intro q d n t e h
    show Aggregate.Quantum.Spends ok (.layer l g (k.mapOut f)) q d n t e
    unfold Aggregate.Quantum.Spends at h ⊢
    split_ifs at h ⊢
    · exact ⟨h.1, h.2.1, ih _ _ _ _ _ h.2.2⟩
    · exact ⟨h.1, h.2.1, h.2.2.1, ih _ _ _ _ _ h.2.2.2⟩
theorem calls_mapOut (o) (f : α → β) (p : Program C V W K Q A α) : ∀ m, Law.Calls o p.skel m → Law.Calls o (p.mapOut f).skel m := by
  induction p with
  | ret a => intros; trivial
  | draw l k ih => exact fun m h b hb => ih b _ (h b hb)
  | ask x k ih => exact fun m h => ⟨h.1, fun r => ih r _ (h.2 r)⟩
  | act m op k ih => exact fun m h b hb => ih b _ (h b hb)
  | layer l g k ih => exact fun m h => ih m h
theorem ends_mapOut (P : β → Prop) (f : α → β) (hf : ∀ a, P (f a)) (p : Program C V W K Q A α) : _root_.Quantum.Extract.Ends P (p.mapOut f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact fun b => ih b
  | act m op k ih => exact fun b => ih b
  | layer l g k ih => exact ih
end


end Refine.Flat
