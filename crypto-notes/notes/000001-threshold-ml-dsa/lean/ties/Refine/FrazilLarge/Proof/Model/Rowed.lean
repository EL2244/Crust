import Refine.FrazilLarge.Proof.Model.RowedProfile
import Refine.FrazilLarge.Proof.Model.RowedRings
/-! # Each row is a profile of the model -/
noncomputable section
namespace Refine.FrazilLarge.Model
open Aeneas Aeneas.Std Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open Refine.SeedEngine.Proof Refine.LargeEngine.Proof Refine.LargeEngine.Proof.Model
open _root_.LargeTables.Wire (Rings)

variable {p : Profile} (h : Listed p) (at' : ℕ → ℕ)
/-- The rings of a row. -/
@[reducible] def ringsOf : Rings (profileOf p at') where
  σ := Fin p.terms.slots.val
  base := ⟨0, h.valid.slots.1⟩
  K := K
  fieldK := isField_K.toField
  ptsK := pointsBy toK h.valid
  slotK := toK (slotAt .Bit 0)
  enc := .refl K
  short := ring .Small (2 ^ 17) nofun h.valid
  long := ring .Wide (pub .Wide) nofun h.valid
  up := ⟨raise, fun _ => raise_mul _, fun _ => raise_mul _⟩
  lane b := b
  first := (0 : Fin 4)
  ptsQ := pointsBy toQ h.valid
  slotsQ := slotsBy toQ h.valid
  κz := turnsOf p
  zslot := Fin.castLEEmb h.seated.turns_le.2.1
def readingOf : Reading (ringsOf h at') := ⟨LargeEngine.Proof.Model.cut .Small _, LargeEngine.Proof.Model.cut .Wide _, .id _, Fin.val, Fin.val, Fin.val⟩
theorem reads : Reads (readingOf h at') p where
  sizes := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  numbers := ⟨Fin.isLt, rfl, fun _ => rfl, Fin.isLt, Fin.isLt, fun _ => rfl⟩
  points _ := ⟨rfl, rfl, toQ_eq _, (RingHom.id_apply _).trans (toK_eq _)⟩
  slots := ⟨(RingHom.id_apply _).trans (toK_eq _), fun _ => ⟨rfl, rfl, toQ_eq _⟩⟩
  values := ⟨rfl, rfl, cut_bijective, trace_eq .Wide (pub .Wide), fun y => out_eq .Small (2 ^ 17) y, fun y => out_eq .Wide (pub .Wide) y,
    fun f => raise_eq (elem .Small f)⟩
theorem rings_ok (c : p.few = false) : (ringsOf h at').Ok := by
  have s := h.seated.signers c
  have a := h.panels (a := 0) (by omega)
  have b := h.panels (a := 1) (by omega)
  have n := h.sizes
  unfold LargeEngine.deg at s a b
  refine ⟨show 2 * p.terms.f.val + 1 ≤ p.t.val by omega, show 2 ≤ p.t.val by omega, ?_, (slotsBy toK h.valid).slot ⟨0, h.valid.slots.1⟩, ⟨rfl, rfl⟩,
    raise_out, h.seated.turns_dvd⟩
  show ∀ T ∈ [p.t.val, panelSize p 0, panelSize p 1], p.terms.f.val + Fintype.card (Fin p.terms.slots.val) ≤ T
  simp only [Fintype.card_fin, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  omega

theorem rowed : Rowed := fun p h c => ⟨chains_fit (honest h (by omega)) (honest h (by omega)), fun at' =>
  ⟨profileOf p at', profile_ok h c at', rfl, rfl, fun _ _ _ => mem_senders, fun _ _ _ => mem_senders,
    ringsOf h at', readingOf h at', reads h at', rings_ok h at' c, Function.bijective_id,
    Fintype.card_fin _, fun b hb => ⟨⟨(⟨b, hb⟩ : Fin 4), rfl⟩, (⟨b, hb⟩ : Fin 4), rfl⟩⟩⟩

end Refine.FrazilLarge.Model
