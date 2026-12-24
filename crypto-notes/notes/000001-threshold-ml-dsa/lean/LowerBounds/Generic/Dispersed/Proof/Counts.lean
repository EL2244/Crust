import LowerBounds.Generic.Dispersed.Proof.CountsBook
/-! # The counts of calls of the reductions -/
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Function Common LowerBounds.Exact Dispersal
set_option linter.unusedSectionVars false

namespace Counting
section
variable {Q Z α : Type} {R : Q → Type} {V : Z → Type}
/-- A mark on the calls that pass a private table. -/
def outer (o : Q → Bool) : Q ⊕ Z → Bool | .inl y => o y | .inr _ => false
theorem aside_calls (o : Q → Bool) (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} {m : ℕ} (hp : p.Calls (outer o) m) :
    (aside ν p).Calls o m := by
  refine Prog.Calls.map ((Prog.Calls.serve (o := outer o) (k := 1) ?_ hp _).mono (by simp))
  rintro (y | z) T
  · exact ((Prog.Calls.call y).mono (by simp [outer])).map
  · rw [keeps_inr]; exact look_calls _ _ _ _ _
theorem lift_calls (o : Q → Bool) {p : Prog Q R α} {m : ℕ} (hp : p.Calls o m) :
    (p.via fun y => call (R := Two R V) (.inl y)).Calls (outer o) m :=
  (Prog.Calls.via (o := o) (k := 1) (fun y => (Prog.Calls.call (R := Two R V) (.inl y)).mono (by simp [outer])) hp).mono (by simp)
end

theorem toOne_calls {K X : Type} {Y : X → Type} [Fintype K] [Nonempty K] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] {N : ℕ}
    (F : K → (x : X) → Y x) (C : Finset (Fin N)) (p : (Fin N → K) → Prog (Fin N × X) (fun x => Y x.2) Prop) (i : Fin N) {m : ℕ}
    (hp : ∀ ks, (p ks).Calls (fun x => x.1 = i) m) : (toOne F C p i).Calls (fun _ => true) m := by
  refine fun ks => aside_calls _ _ ((Prog.Calls.via (k := 1) (fun x => ?_) (hp ks)).mono (by simp))
  split_ifs with h₁ h₂
  · exact (Prog.Calls.call_one _).mono (by simp [h₁])
  · exact Prog.Calls.call_zero rfl _
  · trivial

variable {S : Signer} {F : Type} [Field F] [Fintype F] {ω : Wrap S F}

/-- The calls of G5 are those of its signer and of its source of blocks. -/
theorem ideal_calls {Q : Type} {R : Q → Type} (o : Q → Bool) (mark : ω.Low → Bool) (sign : Bytes → Prog Q R (Option S.Γ.Sig))
    (block : Bytes × Fin 25 → Prog Q R (Fin 136 → F)) (hide : Option ℕ) (A : ω.Opener) (pk : S.Γ.PK) {m : ℕ}
    (hs : ∀ msg, (sign msg).Calls o (mark (.sign msg)).toNat) (hb : ∀ x, (block x).Calls o (mark (.block x)).toNat)
    (hp : ∀ eta ks, (ω.played hide A pk eta ks).Calls mark m) : (ω.ideal sign block hide A pk).Calls o m := by
  refine fun eta ks => aside_calls _ _ ((Prog.Calls.via (k := 1) (fun x => ?_) (hp eta ks)).mono (by simp))
  rcases x with msg | x | (mu | ⟨i, x⟩ | ⟨B, e⟩)
  · exact (lift_calls o (hs msg)).mono (by simp)
  · exact (lift_calls o (hb x)).mono (by simp)
  · exact Prog.Calls.call_zero rfl _
  · dsimp only; split_ifs
    · trivial
    · exact Prog.Calls.call_zero rfl _
  · exact Prog.Calls.call_zero rfl _

theorem judged_calls (mark : ω.Low → Bool) (A : ω.Opener) (pk : S.Γ.PK) (eta : Key F) (ks : Fin ω.N → Key F) {m a : ℕ}
    (hp : (ω.played none A pk eta ks).Calls mark m) (hs : ∀ msg, (mark (.sign msg)).toNat ≤ a) :
    (ω.judged A pk eta ks).Calls mark (m + a) := by
  refine hp.bind fun r => Prog.Calls.bind_le (a := a) (b := 0) ?_ (fun _ => elim_calls _ _ _ _) le_rfl
  cases r.2.kept (S.rep pk r.1.1)
  · exact (Prog.Calls.call (R := Wrap.Low.Ans) (.sign r.1.1)).mono (hs _)
  · trivial
end Counting
open Counting

theorem counts : Counts := by
  intro S Λ F _ _ ρ E _ Qs Qm Qt _ ε B D hB hT A
  have outs : ∀ v, (A.run v).Calls Sum.isLeft Qs := opener_calls B D _ _ (fun v => (hB v).1)
    (fun i msg A φ h _ => by simpa [Params.answered] using h) (by simp)
  have toks : ∀ v, (A.run v).Calls (Counting.given B.corrupt) Qt :=
    opener_calls B D _ _ hT (by simp [Counting.given]) fun x h => h
  refine ⟨fun pk => ?_, ?_, ?_, fun i => ⟨toOne_calls _ _ _ _ fun _ => ?_, toOne_calls _ _ _ _ fun ks => ?_⟩⟩
  · refine Prog.Calls.bind_le (b := 0) (ideal_calls _ isSign _ _ _ _ _ (fun msg => Prog.Calls.call_one _) (fun _ => trivial)
      fun eta ks => ?_) (fun _ => trivial) le_rfl
    exact sign_calls none pk _ _ ∅ (values B D hB (pk, eta, ρ.held A.corrupt ks)) _ (by simp)
  · unfold Wrap.toStream
    refine Prog.Calls.sample_bind fun j => Prog.Calls.bind_le (a := 0) (b := 25) (elim_calls _ _ _ _) (fun k => ?_) le_rfl
    refine Prog.Calls.bind_le (a := 25) (b := 0) (ideal_calls _ isBlock _ _ _ _ _ (fun msg => elim_calls _ _ _ _)
      (fun _ => Prog.Calls.call_one _) fun eta ks => ?_) (fun r => Prog.Calls.sample_bind fun c =>
        Prog.Calls.sample_bind fun c' => (Prog.Calls.sample _ _).map) le_rfl
    simpa [Wrap.played] using block_calls j k.1 A.corrupt (A.run (k.1, eta, ρ.held A.corrupt ks)) ⟨0, fun _ => none, [], []⟩
  · unfold Wrap.toMaster
    refine Prog.Calls.bind_le (a := 0) (b := ρ.N * 1 + 1 * (2 * Qs + 1)) (elim_calls _ _ _ _) (fun k => ?_) (by omega)
    refine Prog.Calls.sample_bind fun eta => Prog.Calls.bind (Prog.Calls.each fun i => Prog.Calls.call_one _) fun ks => ?_
    refine Prog.Calls.via (o := isMaster) (fun x => ?_)
      (judged_calls isMaster A k.1 eta ks (a := 1) (Prog.Calls.serve (master_reply k.1 _) (outs _) _) fun _ => le_rfl)
    rcases x with msg | x | (mu | ⟨i, x⟩ | ⟨B, e⟩)
    · exact (Prog.Calls.call_one _).map
    · trivial
    · exact Prog.Calls.call_one _
    · trivial
    · trivial
  · unfold Params.withNoise
    refine Prog.Calls.bind_le (a := 0) (b := 1 * Qs + 0) (elim_calls _ _ _ _) (fun k => ?_) (by simp)
    refine Prog.Calls.sample_bind fun key => Prog.Calls.sample_bind fun eta => Prog.Calls.sample_bind fun pd =>
      Prog.Calls.sample_bind fun ct => Prog.Calls.sample_bind fun sh => ?_
    refine Prog.Calls.bind (Prog.Calls.serve (o := ρ.answered B.corrupt) ?_ (hB _).1 _) fun _ => elim_calls _ _ _ _
    rintro (⟨⟨j, msg, A⟩, φ⟩ | x) g
    · dsimp only; split_ifs with h
      · exact Prog.Calls.bind_le (b := 0) (Prog.Calls.call_one _) (fun _ => trivial) (by simp [Params.answered, h])
      · trivial
    · trivial
  · unfold Wrap.withTokens
    refine Prog.Calls.bind_le (a := 0) (b := 1 * (1 * (Qs + Qt) + 0)) (elim_calls _ _ _ _) (fun k => ?_) (by simp)
    refine Prog.Calls.sample_bind fun eta => aside_calls _ _ ?_
    refine Prog.Calls.via (o := isToken i) (fun x => ?_) (judged_calls (isToken i) A k.1 eta ks (a := 0)
      (Prog.Calls.serve (token_reply i k.1 _) ((outs _).or (toks _)) _) fun _ => le_rfl)
    rcases x with msg | x | (mu | ⟨j, x⟩ | ⟨B, e⟩)
    · exact elim_calls _ _ _ _
    · trivial
    · exact Prog.Calls.call_zero rfl _
    · exact (Prog.Calls.call _).mono (by simp [outer, isToken])
    · trivial

end LowerBounds.Generic.Dispersed
