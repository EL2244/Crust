import Nunatak.Engine.Keygen.Proof.Bind.Early
import Nunatak.Engine.Keygen.Proof.Bind.Kept
import Nunatak.Engine.Keygen.Proof.Bind.Steps
import Nunatak.Engine.Keygen.Proof.Bind.Inside
/-! # One pair is one run of the byte game -/
noncomputable section
namespace Nunatak.Engine.Keygen.Bind
open Classical Function Common Nunatak.Protocol Nunatak.Whole Sound
variable {G : FieldQ} {κ : Kem} {Yb Y α : Type} {L : ℕ}
variable {c : Party} (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ) {K : Party → ℕ} {w : Draws κ}
variable [Fintype Yb] [Nonempty Yb] in
theorem in_step {s : Runs G κ Yb L} {u : Both G κ Yb L} (l : Left c K w s) (r : Right c K w u) (n : Near c K w s u) (x) :
    InStep c C nm Mac F expandA dg K w x s u := by
  rcases x with x | ρ | ⟨k, i, bad, peer, d, src, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩
  · exact step_oracle C nm Mac F expandA dg n x
  · exact step_start C nm Mac F expandA dg l r n ρ
  · by_cases h : k ≠ K i ∨ i = c ∨ ∀ r, s[k]? = some r → (r.run.party i).done
    · exact step_outside C nm Mac F expandA dg n h ..
    · simp only [not_or, not_not, not_forall] at h
      obtain ⟨rfl, hi, v, e, live⟩ := h
      exact step_inside C nm Mac F expandA dg l r n hi e live ..
  · exact step_share C nm Mac F expandA dg l n k i
  · exact step_batch C nm Mac F expandA dg l n k i p x
  · exact step_link C nm Mac F expandA dg l n k i
  · exact step_opens C nm Mac F expandA dg n k i
theorem one_pair : OnePair := by
  intro G κ Yb _ _ L C nm Mac F expandA c dg B K
  rw [chance_eq, side_eq, ((early_left c C nm Mac F expandA dg K B).map _).pr, ((early_right c C nm Mac F expandA dg K B _).map _).pr,
    map_bind, map_bind]
  have l (w : Draws κ) : Left c K w ([] : Runs G κ Yb L) := ⟨nofun, fun _ _ _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
  have r (w : Draws κ) : Right c K w ((([], fun _ => none), []) : Both G κ Yb L) :=
    ⟨nofun, fun _ _ _ _ e => (by cases e), fun _ => rfl, fun e => absurd e (Nat.not_lt_zero _)⟩
  have n (w : Draws κ) : Near c K w ([] : Runs G κ Yb L) (([], fun _ => none), []) :=
    ⟨⟨rfl, fun _ _ _ e => by cases e⟩, fun e => absurd e (Nat.not_lt_zero _)⟩
  refine le_antisymm (Prog.Below.pr (Prog.Below.right _ fun w => ?_) _) (Prog.Below.pr (Prog.Below.right _ fun w => ?_) _)
  · exact until_lost (I := Left c K w) (I' := Right c K w) (Near := Near c K w)
      (Lost := fun s => Broken c K w (s.map Run.note)) (E := fun g s => g ∧ Clean c (s.map Run.note) K)
      (E' := fun g u => g ∧ Clean c (u.1.1.map Run.note) K)
      (fun x s i => leaves_mono (Left.next C nm Mac F expandA dg i x) fun _ e => ⟨e.1, fun b => b.more e.2⟩)
      (fun x u i => leaves_mono (Right.next C nm Mac F expandA dg i x) fun _ e => e.1)
      (fun x s u i i' n => (in_step C nm Mac F expandA dg i i' n x).imp_right And.left)
      (fun _ _ i b e => b.unclean i.owns e.2) (fun _ _ _ n e => ⟨e.1, n.1.notes ▸ e.2⟩) B (l w) (r w) (n w)
  · exact until_lost (I := Right c K w) (I' := Left c K w) (Lost := fun u => Broken c K w (u.1.1.map Run.note))
      (E' := fun g s => g ∧ Clean c (s.map Run.note) K)
      (E := fun g u => g ∧ Clean c (u.1.1.map Run.note) K) (Near := fun u s => Near c K w s u)
      (fun x u i => leaves_mono (Right.next C nm Mac F expandA dg i x) fun _ e => ⟨e.1, fun b => b.more e.2⟩)
      (fun x s i => leaves_mono (Left.next C nm Mac F expandA dg i x) fun _ e => e.1)
      (fun x u s i i' n => (in_step C nm Mac F expandA dg i' i n x).imp (fun a => a.flip.mono fun _ _ e => ⟨e.1.symm, e.2⟩) And.right)
      (fun _ _ i b e => b.unclean i.owns e.2) (fun _ _ _ n e => ⟨e.1, n.1.notes ▸ e.2⟩) B (r w) (l w) (n w)
end Nunatak.Engine.Keygen.Bind
