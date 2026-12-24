import Rime.Proof.Shake.RowsLead
import Rime.Reasons.Proof.Bound.Full
import Rime.Reasons.Proof.Shake.Pass
import Rime.Reasons.Proof.Shown.Pass
open Common.Hop Rime.Model Rime.Reasons
noncomputable section
namespace Rime.Shake.Rows
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Keygen Rime.Shake.Passing
section
variable {ρ : Row} {W : World ρ.n} (C : Whole.Coding (signer ρ W))
namespace Shown
theorem leads_down {O : Type} (Rep : O → Type) (j) :
    ShapedAbove (Reasons.down ρ W Rep) Sum.isLeft Sum.isLeft (fun _ => ()) (fun _ => True) id 0 2 j False := by
  refine ⟨fun _ => fun
      | .inl o => .ask (.inl (.inl o)) .ret
      | .inr y => Prod.fst <$> Reasons.relay y ⟨0, fun _ => none, fun _ => none, fun _ => none⟩, fun _ => True, ⟨?_, ?_⟩,
    ⟨fun _ => trivial, ?_, fun _ _ _ => trivial⟩, ⟨fun _ => trivial, ?_, fun _ _ _ => trivial⟩, fun _ _ => trivial, False.elim⟩
  · rintro s (o | y) h
    exacts [rfl, nomatch h]
  · rintro t (o | y) k h
    exacts [⟨rfl, le_rfl, fun _ => trivial⟩, nomatch h]
  · rintro (o | y) s h -
    · exact absurd rfl h
    · exact spends_of (no_side.symm ▸ down_quiet y s) (leaves_true _)
  · rintro (o | y) s h -
    · exact absurd rfl h
    · exact spends_of (relay_calls _ 2 (fun _ => le_rfl) (fun _ _ => rfl) y s) (leaves_true _)
theorem leads_mat (j) : ShapedAbove (Shown.toMat C) (Wide.Ask.isOra Sum.isLeft) Sum.isLeft (fun _ => ()) (fun _ => True) (· + 1) 0 1 j False :=
  ⟨_, _, Wide.narrow_reads fun _ => rfl, Wide.narrow_steps _ _ fun _ o => (congrArg Bool.toNat (Bool.eq_false_iff.2 o)).le,
    Wide.narrow_steps _ _ fun _ _ => Bool.toNat_le _, fun _ _ => trivial, False.elim⟩
theorem leads_spots (j) :
    ShapedAbove (Shown.toSpots C) Sum.isLeft (Wide.Ask.isOra Sum.isLeft) (fun _ => ()) (fun _ => True) (max · 1) 0 1 j False := by
  have s (c) (n) (e : ∀ y h, (c (.inl (.send (.inr y) h))).toNat ≤ n) : (Shown.toSpots C).Steps Sum.isLeft c (fun _ => True) n :=
    ⟨fun _ => trivial, fun | .inl _, _, o, _ => (o rfl).elim | .inr y, _, _, _ => ⟨e y _, fun _ => trivial⟩, fun _ _ _ => trivial⟩
  exact ⟨_, _, Tops.spots_reads C, s _ 0 fun _ _ => le_rfl, s _ 1 fun _ _ => le_rfl, fun _ _ => trivial, False.elim⟩
end Shown
end
variable {ρ : Row} {σ VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} (C : Whole.Coding (signer ρ (marked W₀ lab σ))) {S : Coded C.L VK σ} {c : ℕ}
namespace Shown
theorem leads_marker (ok : S.Ok c) (j) :
    ShapedAbove (Shown.marker C S) Sum.isLeft Plan.onHash (fun _ => ()) (fun _ => True) id (ρ.n * (c + 3) + 3) 2 j False := by
  have b : Bits (W₀ := W₀) (lab := lab) (σ := σ) Plan.onHash true false false := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have b' : Bits (W₀ := W₀) (lab := lab) (σ := σ) (!Plan.onHash ·) false true true := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  refine ⟨fun _ => fun | .inl z => .ask (.inl (.inl (.inl z))) .ret | .inr y => Prod.fst <$> Shown.relay C S y ⟨fun _ => none, none, []⟩,
    fun _ => True, ⟨?_, ?_⟩, no_side.symm ▸ ⟨fun _ => trivial, ?_, fun a s _ => ?_⟩, ⟨fun _ => trivial, ?_, fun a s _ => ?_⟩,
    fun _ _ => trivial, False.elim⟩
  · rintro s (z | y) h
    exacts [rfl, nomatch h]
  · rintro t (z | y) k h
    exacts [⟨rfl, le_rfl, fun _ => trivial⟩, nomatch h]
  · rintro (z | y) s u -
    · exact (u rfl).elim
    · exact Shake.Passing.Shown.some_of _ (Shake.Passing.Shown.on_relay _ ok b y s) (by simp)
  · exact Law.calls_mono (Shake.Passing.Shown.on_last _ ok b a s) (by simp)
  · rintro (z | y) s u -
    · exact (u rfl).elim
    · exact Shake.Passing.Shown.some_of _ (Shake.Passing.Shown.on_relay _ ok b' y s) (by simp)
  · exact Law.calls_mono (Shake.Passing.Shown.on_last _ ok b' a s) (by simp)
theorem rekey_still (x s) : Leaves (·.2 = s) ((Shown.rekey C S).inner Nothing x s) := by
  rcases x with (((z | x) | ⟨j, m, rnd⟩) | e)
  · exact leaves_right (Whole.leaves_fmap (leaves_true _) fun _ _ => rfl)
  · refine leaves_right ?_
    cases x
    case name p => obtain ⟨a, _ | τ⟩ := s; exacts [rfl, fun _ => rfl]
    all_goals exact fun _ => rfl
  · exact leaves_right (Whole.leaves_fmap (leaves_true _) fun _ _ => rfl)
  · exact e.elim
theorem leads_lift (ok : S.Ok c) (j) :
    ShapedAbove (Shown.lift C S) Sum.isLeft Sum.isLeft (·.2.2) (Carried ρ.n) id ((ρ.n + 1) * (c + 4)) 1 j False := by
  have l : ρ.n * (c + 3) + 3 + c ≤ (ρ.n + 1) * (c + 4) := by ring_nf; omega
  have l' : ρ.n * c ≤ (ρ.n + 1) * (c + 4) := by ring_nf; omega
  have side : (Sum.elim Sum.isLeft fun _ : (Shown.lift C S).Z => true) =
      onBelow (Sum.isLeft (α := Hash) (β := Model.Move ρ (marked W₀ lab σ))) :=
    funext fun | .inl _ => rfl | .inr (.inl e) => e.elim | .inr (.inr e) => e.elim
  have first (vk) : Leaves (fun y => Carried ρ.n y.2.2.2) ((Shown.lift C S).first vk) :=
    leaves_bind (leaves_right (Whole.leaves_fmap (B := fun y => Carried ρ.n y.2.2) (leaves_true _) fun _ _ _ => carrying_length))
      fun y h => (h : Carried ρ.n y.2.2)
  have host (y s) (h : Carried ρ.n s.2.2) : Leaves (fun r => Carried ρ.n r.2.2.2) ((Shown.lift C S).host (.inr y) s) :=
    Whole.leaves_fmap (serve_still (rekey_still C) _ s.2) fun r e => by rw [← e] at h; exact h
  refine ⟨fun τ => fun
      | .inl z => Prod.fst <$> (Shown.lift C S).host (.inl z) (⟨fun _ => none, none, []⟩, fun _ => none, τ)
      | .inr y => Prod.fst <$> (Shown.lift C S).host (.inr y) (⟨fun _ => none, none, []⟩, fun _ => none, τ),
    fun s => Carried ρ.n s.2.2, ⟨?_, ?_⟩, side.symm ▸ ⟨fun i => ?_, ?_, fun a s _ => ?_⟩, ⟨fun i => ?_, ?_, fun a s _ => ?_⟩,
    fun _ h => h, False.elim⟩
  · rintro s ((z | z) | y) h
    exacts [rfl, rfl, nomatch h]
  · rintro t ((z | z) | y) k h
    exacts [⟨rfl, le_rfl, fun _ => trivial⟩, ⟨rfl, le_rfl, fun _ => trivial⟩, nomatch h]
  · exact spends_of (Law.calls_mono (Shake.Passing.Shown.on_start _ (h := true) (fun _ => rfl) ok i) (by simpa using l')) (first i)
  · rintro (z | y) s u h
    · exact (u rfl).elim
    · exact spends_of (Law.calls_mono (Shake.Passing.Shown.on_host _ (h := true) (y := false) (fun _ => rfl) (fun _ => rfl) ok y s) (by simpa using l))
        (host y s h)
  · exact Law.calls_mono (Shake.Passing.Shown.on_end _ (h := true) (y := false) (fun _ => rfl) (fun _ => rfl) ok a s) (by simp; omega)
  · exact spends_of (Law.calls_mono (Shake.Passing.Shown.on_start _ (h := false) (fun _ => rfl) ok i) (by simp)) (first i)
  · rintro (z | y) s u h
    · exact (u rfl).elim
    · exact spends_of (Law.calls_mono (Shake.Passing.Shown.on_host _ (h := false) (y := true) (fun _ => rfl) (fun _ => rfl) ok y s) (by simp)) (host y s h)
  · exact Law.calls_mono (Shake.Passing.Shown.on_end _ (h := false) (y := true) (fun _ => rfl) (fun _ => rfl) ok a s) (by simp)
end Shown
end Rime.Shake.Rows
