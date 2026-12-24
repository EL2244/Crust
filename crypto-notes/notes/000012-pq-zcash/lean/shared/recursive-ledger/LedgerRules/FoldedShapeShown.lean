import LedgerRules.StaticPrivacyHalf
import LedgerRules.FrameUniqueness
import LedgerRules.ModelSlotLaw
/-! Either layout: wide runs show shapeM of X* (outputs to the change key folded) and nothing else. -/
namespace LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Own
/-- shapeM read on X* -/
def shapeMX (P : Par) : Leak := fun C x => shapeM C (foldX P x)
theorem shapeMX_U {P : Par} (h : P.own = false) : shapeMX P = shapeM := by funext C x; simp [shapeMX, foldX, h]
theorem shapeX_eq {P : Par} {C x} (h : noAgg x = true) : shapeX P C x = shapeMX P C x := shape_eq C _ (by
  unfold foldX; split
  · refine List.all_eq_true.2 (List.forall_mem_map.2 fun e m => ?_)
    have := List.all_eq_true.1 h e m
    cases e with | agg => exact this | reveal z => cases z <;> rfl | _ => rfl
  · exact h)
section
variable {P : Par} {Hs : Hist} {Ok : OrdC} (hP : P.Ok) (hv : P.vt = .empty) (l : PLaw P Hs Ok)
include hP hv l
theorem wide_X (k : Keeps fun lt => Ok (symOps lt)) {B : List Ev → Bool} {L : Leak} {a C}
    (m : ∀ x, B x = true → inPlain x = true ∧ rigid C x.reverse = true) (e : ∀ x, B x = true → L C x = shapeMX P C x) :
    PrivAtO (designH P Hs) (fun lt => Ok (symOps lt)) .fresh B L a C ∧ CountAtO (designH P Hs) (fun lt => Ok (symOps lt)) .fresh B L a C := by
  cases h : P.own
  · exact wide_H hP hv l h k m (shapeMX_U h ▸ e)
  have := l.weak
  have s := PlanWorlds.ReadBack.static_wide (P := P) (Hs := Hs) (accts := a) ⟨fun _ _ _ g r => let ⟨F, S, M⟩ := PlanWorlds.ReadBack.forms_K hP g; ⟨F, PlanWorlds.ReadBack.table_design (Bool.and_eq_true_iff.1 g).2 r hP (hv ▸ rfl) l F S M⟩,
    fun _ _ p q g g' => PlanWorlds.pub_K hP.on hv p q (plain_disk (Bool.and_eq_true_iff.1 g).2) (plain_disk (Bool.and_eq_true_iff.1 g').2)⟩ m
  have z := privXO_of (L := L) k (rerun_H hP hv l) (s.congr fun x b => (e x b).trans (by simp [shapeMX, foldX, h])) fun x b => plain_disk (m x b).1
  exact ⟨z.at (admit_H hv l) fun x b => plain_disk (m x b).1, countAtO_of (fun p r kp kr g => PlanWorlds.ReadBack.RigidRuns.unique_K hP hv l (rerun_H hP hv l) p r kp kr (wide_good m g).1 (wide_good m g).2) z⟩
end
theorem privAtO_all {D mde A L a C} : PrivAtO D (fun _ => True) mde A L a C ↔ PrivAt D mde A L a C := by
  simp only [PrivAtO, PrivAt, true_and, true_imp_iff]
theorem countAtO_all {D mde A L a C} : CountAtO D (fun _ => True) mde A L a C ↔ CountAt D mde A L a C := by
  simp only [CountAtO, CountAt, FrO, Fr, true_and, true_imp_iff]
variable {B : List Ev → Bool} {L : Leak} {a : List Acct} {C : List Role} {P : Par}
  (s : ∀ x, B x = true → inPlain x = true ∧ rigid C x.reverse = true) (e : ∀ x, B x = true → L C x = shapeMX P C x)
include s e
/-- the model history slot, every order (the device) -/
theorem own_K {two} (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (R) : PrivAt (design P two R) .fresh B L a C ∧ CountAt (design P two R) .fresh B L a C :=
  designH_hGap ▸ (wide_X hP hv (hGap_plaw hP hl) (fun _ _ _ _ => trivial) s e).imp privAtO_all.1 countAtO_all.1
/-- the built history slot, orders with ends (the device) -/
theorem ownQuad {two d m R} (h : P.QuadOk two false d m R) : PrivAtO (designQuad P two false d m R) ends .fresh B L a C ∧ CountAtO (designQuad P two false d m R) ends .fresh B L a C :=
  ends_eq ▸ wide_X h.ok h.live.vt (hQuad_plaw h.ok h.start) (ends_eq ▸ keeps_ends) s e
end LedgerRules.PassiveSlot
#print axioms LedgerRules.PassiveSlot.own_K
#print axioms LedgerRules.PassiveSlot.ownQuad
