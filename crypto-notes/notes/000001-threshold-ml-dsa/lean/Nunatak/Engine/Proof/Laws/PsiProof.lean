import Nunatak.Engine.Proof.Laws.Data
/-! # The view is uniform (the core of `Next`)

The tags read the keys alone, and the dealt halves and halves read the fixed and drawn parts alone. The tags are uniform
on their shape, and for every fixed part the dealt halves and halves are uniform on theirs. -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit Local Slot Dealt)

variable {F : Field₂} {M : EtaMac}

namespace Setting
variable (S : Setting F M)

theorem dealt_keys (e : ZMod (8 * q) ≃ Fin q × Fin 8) (κ : Keys M) (f : Free) (r : Drawn) :
    S.dealt (build e κ f r : Hidden M) = S.dealt (build e 0 f r : Hidden M) := by
  funext s k c
  cases s
  · simp only [S.dealt_apply, hidIndex_nonce_build]; rfl
  · simp only [S.dealt_apply, hidIndex_commit_build]; rfl

theorem viewDealt_keys (e : ZMod (8 * q) ≃ Fin q × Fin 8) (κ : Keys M) (f : Free) (r : Drawn) :
    S.viewDealt (build e κ f r : Hidden M) = S.viewDealt (build e 0 f r : Hidden M) := by
  unfold viewDealt; rw [S.dealt_keys]

theorem locAt_keys (e : ZMod (8 * q) ≃ Fin q × Fin 8) (κ : Keys M) (f : Free) (r : Drawn) (s : Side) (k : Fin cap)
    (c : Fin s.coords) : S.locAt (build e κ f r : Hidden M) s k c = S.locAt (build e 0 f r : Hidden M) s k c := by
  rw [S.locAt_eq, S.locAt_eq, S.dealt_keys]
  cases s
  · rfl
  · simp only [hidIndex_commit_build]; rfl

theorem rAt_keys (hB : Facts.Bridge) (hC : Facts.Causal) (e : ZMod (8 * q) ≃ Fin q × Fin 8) (κ : Keys M) (f : Free)
    (r : Drawn) (t : List (Opening .commit)) (s : Side) (k : Fin cap) (c : Fin s.coords) :
    S.rAt (build e κ f r : Hidden M) t s k c = S.rAt (build e 0 f r : Hidden M) t s k c :=
  S.rAt_of_nonce hB hC (ω := build e κ f r) (ω' := build e 0 f r) rfl rfl t s k c

theorem halves_keys (hB : Facts.Bridge) (hC : Facts.Causal) (e : ZMod (8 * q) ≃ Fin q × Fin 8) (κ : Keys M) (f : Free)
    (r : Drawn) (t : List (Opening .commit)) :
    S.halves (build e κ f r : Hidden M) t = S.halves (build e 0 f r : Hidden M) t := by
  funext o k c
  show S.half _ t o.val k c = S.half _ t o.val k c
  rw [S.half_eq hB hC, S.half_eq hB hC]
  simp only [S.locAt_keys e κ f r, S.rAt_keys hB hC e κ f r t]

/-- **The view is uniform** (`Psi`), from the plain facts of the batch. -/
theorem psi_of (hB : Facts.Bridge) (hC : Facts.Causal) (hSp : Facts.Split) (hM : Facts.Mod) : Psi F M := by
  intro S _ t
  obtain ⟨e, he⟩ := hSp.2 8 (Or.inl rfl)
  set ν := (unif (((s : Side) → Halves s) × (Fin S.total → Opening .commit))).map
    fun x => (S.shapeDealt x.1, fun o => S.shapeOpening o.val (x.2 o)) with hν
  rw [unif_hidden_split e (fun κ => S.tags (keyShell κ))
    (fun f r => (S.viewDealt (build e 0 f r : Hidden M), S.halves (build e 0 f r) t)) ν _
    (fun κ f r => by
      simp only [S.viewDealt_keys e κ f r, S.halves_keys hB hC e κ f r t]
      rw [S.tags_congr (ω := build e κ f r) (ω' := keyShell κ) rfl rfl])
    (fun f => S.data_law hB hC hSp hM e he f t), S.tags_unif]
  rw [show (fun x : Tags M × ((s : Side) → Halves s) × (Fin S.total → Opening .commit) =>
      (S.shapeTags x.1, S.shapeDealt x.2.1, fun o => S.shapeOpening o.val (x.2.2 o))) =
      fun x => (S.shapeTags x.1, (fun _ (y : ((s : Side) → Halves s) × (Fin S.total → Opening .commit)) =>
        (S.shapeDealt y.1, fun o => S.shapeOpening o.val (y.2 o))) x.1 x.2) from rfl,
    unif_map_tri S.shapeTags _ ν fun _ => rfl]
end Setting
end Nunatak.Engine.Laws
