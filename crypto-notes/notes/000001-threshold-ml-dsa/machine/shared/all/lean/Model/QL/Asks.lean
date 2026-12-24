import Model.QL.Defs
import Model.PF2.Asks
/-! The calls of H that the forger makes. -/
namespace E2E.QM
open MM Fields Classical Skel Skel.Q Skel.Prog E2E.PF2
open Lighter (CallS AnsS)
namespace As
def isO : Bytes ⊕ CallS → Nat | .inl _ => 1 | .inr _ => 0
theorem askF_bud {α : Type} (q : CallS) {k : AnsS → OP α} (h : ∀ a, Budget isO (k a) 0) : Budget isO (askF q k) 0 :=
  ⟨Nat.le_refl _, fun a => by
    cases a with
    | inl _ => exact budget_fail _ _
    | inr b => exact h b⟩
theorem readF_bud (l : List Bytes) : Budget isO (readF l) 0 := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    refine askF_bud _ fun a => ?_
    split
    · exact bud_map ih _
    · exact budget_fail _ _
theorem wrapO_bud (A : Mat) (s : WO) (q : CallS) : Budget isO (wrapO A s q) q.isHash := by
  unfold wrapO
  split
  · split
    · trivial
    · refine ⟨Nat.le_refl _, fun a => ?_⟩
      cases a with
      | inl _ => trivial
      | inr _ => exact budget_fail _ _
  · refine askF_bud _ fun a => ?_
    split <;> trivial
  · refine askF_bud _ fun a => ?_
    split
    · exact bud_map (readF_bud _) _
    · trivial
  · exact Budget.mono (askF_bud _ fun _ => trivial) (Nat.zero_le _)
section
variable (H : AnaL) (E : Env) (ρ : Rho) (sd : Nat → Nat) (m : Nat → Int) (y : Y) (n : Nat)
theorem privS_bud (t : List Fq) (s : Lw.S2) (q : Bytes ⊕ CallS) : Budget (fun _ => 1) (privS H E ρ sd m y t s q) (isO q) := by
  cases q with
  | inl x => exact ⟨Nat.le_refl _, fun _ => trivial⟩
  | inr q => exact fun _ _ => trivial
theorem servedQ_bud {α : Type} (t s) {T : FS α} {k : Nat} (h : Budget CallS.isHash T k) :
    Budget (fun _ => 1) (servedQ H E ρ sd m y t s T) k :=
  bud_map (Budget.via (privS_bud H E ρ sd m y t) (Budget.via (wrapO_bud _) h _) _) _
theorem funC_bud (s : SC) (q : Q2) : Budget isH (funC H E ρ sd m y n s q) (costW 1 0 q) := by
  have go : ∀ ot : Option (List Fq), Budget isH ((liftB (servedQ H E ρ sd m y (ot.getD []) s.2.2
      (funW (E.xa ρ) ρ (ot.getD []) n s.2.1 q))).map fun r => (r.1.1, ot, r.1.2, r.2)) (costW 1 0 q) := fun ot =>
    bud_map (liftB_bud (servedQ_bud H E ρ sd m y _ _ (funW_bud costHash ..))) _
  unfold funC
  dsimp only
  split
  · refine ⟨Nat.zero_le _, fun a => ?_⟩
    cases a with
    | inl _ => exact budget_fail _ _
    | inr t => exact go (some t)
  · exact go _
theorem endC_bud (r : Sg × SC) : Budget isH (endC H E ρ sd m y r) (1 * 2) :=
  bud_map (liftB_bud (servedQ_bud H E ρ sd m y _ _ (finW_bud costHash ..))) _
end
end As
theorem asksq : StAsksQ := fun _ H n q m T hT sb M xa _ sd _ w _ y _ =>
  QP.Budget.mono (n := q + 2 * m + 1 * 2) ((QP.Budget.via _ (As.funC_bud H _ _ sd w y n)
    (Budget_le (fun x => by cases x <;> simp [costW, Q2.isHash, Q2.isMsg]) (by omega) ((hT _).1.add ((hT _).2.scale 2))) _).bind fun _ =>
      .ofProg (As.endC_bud ..)) (by omega)

end E2E.QM
