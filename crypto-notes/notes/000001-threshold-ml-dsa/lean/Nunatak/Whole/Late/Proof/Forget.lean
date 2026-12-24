import Nunatak.Whole.Late.Proof.Hosts
/-! # What the reduction forgets -/
noncomputable section
namespace Nunatak.Whole.Late.Steps
open Classical Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Whole.Bytes (Both wired)
open Nunatak.Whole.Bound (BindCall BindReply paired pairAt Kept)
open Nunatak.Engine.Keygen (third)
open Nunatak.Engine.Keygen.Bind (OProg Draws Wired draws plant low sideOn Left Right Near Broken Owns Tidy More plain ahead)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α : Type} (c : Party)
  (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
  (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat) (dg : Keygen.Bind.Digest G κ)
  (pk : Nunatak.Key) (k : ℕ)
open Nunatak.Engine.Keygen.Bind (Twins Alike)
variable {c} {K : Party → ℕ} {w : Draws κ} {s s' : Instances G κ L L'}
theorem forget_get (m : ℕ) : (s.mapIdx (forget c K))[m]? = (s[m]?).map (forget c K m) := List.getElem?_mapIdx
theorem forget_notes : (s.mapIdx (forget c K)).map (·.note) = s.map (·.note) := by
  refine List.ext_getElem? fun m => ?_
  rw [List.getElem?_map, List.getElem?_map, forget_get]
  cases s[m]? <;> rfl
theorem forget_stage (m : ℕ) (r : Keygen.Bind.Run G κ (Both L L')) {i : Party} (hi : i ≠ c) :
    ((forget c K m r).run.party i).stage = (r.run.party i).stage ∧ ((forget c K m r).run.party i).stopped = (r.run.party i).stopped := by
  simp only [forget, if_neg hi]
  split <;> exact ⟨rfl, rfl⟩
theorem forget_done (m : ℕ) (r : Keygen.Bind.Run G κ (Both L L')) {i : Party} (hi : i ≠ c) :
    ((forget c K m r).run.party i).done ↔ (r.run.party i).done := by
  rw [Keygen.PState.done, Keygen.PState.done, (forget_stage m r hi).1, (forget_stage m r hi).2]
theorem forget_tidy (h : ∀ r ∈ s, Tidy r) : ∀ r ∈ s.mapIdx (forget c K), Tidy r := fun r hr j hj => by
  obtain ⟨m, l, rfl⟩ := List.mem_mapIdx.1 hr
  by_cases x : j = c
  · subst x
    exact absurd (by simp [forget, Keygen.PState.stop]) hj
  · rw [(forget_stage _ _ x).2] at hj
    rw [(forget_stage _ _ x).1]
    exact h _ (List.getElem_mem l) j hj
theorem more_forget : More s (s.mapIdx (forget c K)) := fun m r e => ⟨forget c K m r, by rw [forget_get, e]; rfl, .refl _⟩
theorem twins_forget (h : Twins c K s s') : Twins c K s (s'.mapIdx (forget c K)) := by
  refine ⟨List.length_mapIdx.trans h.1, fun m r r' e e' => ?_⟩
  rw [forget_get] at e'
  obtain ⟨u, eu, rfl⟩ := Option.map_eq_some_iff.1 e'
  obtain ⟨n, a⟩ := h.2 m r u e eu
  refine ⟨n, fun i hi => ?_⟩
  obtain ⟨a₁, a₂, a₃, a₄⟩ := a i hi
  refine ⟨Eq.trans (if_pos ⟨rfl, hi, rfl⟩) a₁, (forget_stage _ _ hi).1.trans a₂, (forget_stage _ _ hi).2.trans a₃, fun x => ?_⟩
  exact ⟨Eq.trans (if_pos ⟨hi, x⟩) (a₄ x).1, Eq.trans (if_pos ⟨hi, x⟩) (a₄ x).2⟩
theorem twins_refl : Twins c K s s := ⟨rfl, fun _ _ _ e e' => by
  obtain rfl := Option.some.inj (e.symm.trans e')
  exact ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩⟩
/-- Twins are equal once both have forgotten. -/
theorem forget_twins (h : Twins c K s s') : s'.mapIdx (forget c K) = s.mapIdx (forget c K) := by
  refine List.ext_getElem? fun m => ?_
  rw [forget_get, forget_get]
  rcases e : s[m]? with _ | r
  · rw [h.none e]
  obtain ⟨r', e', n, a⟩ := h.get e
  rw [e', Option.map_some, Option.map_some]
  simp only [forget, n]
  congr 3
  · funext i
    split
    · next x => exact ((a i x.1).2.2.2 x.2).2
    · rfl
  · funext i
    split
    · next x => exact ((a i x.1).2.2.2 x.2).1
    split
    · rfl
    · next x => rw [(a i x).2.1, (a i x).2.2.1]
  · funext m i j
    split
    · next x => obtain ⟨rfl, hi, rfl⟩ := x; exact (a i hi).1
    · rfl
variable {k}
theorem trim_length (x : BindCall G κ L) (t : Kept G κ L L') : (trim c k x t).1.length = t.1.length := by
  rcases x with x | _ | _ | _ | _ | _ | _ <;> first | rfl | exact List.length_mapIdx
theorem trim_notes (x : BindCall G κ L) (t : Kept G κ L L') : (trim c k x t).1.map (·.note) = t.1.map (·.note) := by
  rcases x with x | _ | _ | _ | _ | _ | _ <;> first | rfl | exact forget_notes
theorem trim_kept (x : BindCall G κ L) (t : Kept G κ L L') {i : Party} (hi : i ≠ c) : (trim c k x t).2 i = t.2 i := by
  rcases x with x | _ | _ | _ | _ | _ | _ <;> first | rfl | exact update_of_ne hi _ _
theorem trim_tidy (x : BindCall G κ L) {t : Kept G κ L L'} (h : ∀ r ∈ t.1, Tidy r) : ∀ r ∈ (trim c k x t).1, Tidy r := by
  rcases x with x | _ | _ | _ | _ | _ | _ <;> first | exact h | exact forget_tidy h
theorem trim_more (x : BindCall G κ L) (t : Kept G κ L L') : More t.1 (trim c k x t).1 := by
  rcases x with x | _ | _ | _ | _ | _ | _ <;> first | exact .refl _ | exact more_forget
theorem near_trim (x : BindCall G κ L) {t : Kept G κ L L'} {l} (h : Near c (pairAt c k) w s (t, l)) :
    Near c (pairAt c k) w s (trim c k x t, l) := by
  rcases x with x | _ | _ | _ | _ | _ | _ <;> first | exact h | exact ⟨twins_forget h.1, h.2⟩
theorem right_trim (x : BindCall G κ L) {t : Kept G κ L L'} {l} (h : Right c (pairAt c k) w (t, l)) :
    Right c (pairAt c k) w (trim c k x t, l) :=
  ⟨trim_tidy x h.tidy, by rw [trim_notes]; exact h.owns, fun a => h.before (trim_length x t ▸ a),
    fun a i hi ρ => (trim_kept x t hi).trans (h.kept (trim_length x t ▸ a) i hi ρ)⟩
end Nunatak.Whole.Late.Steps
