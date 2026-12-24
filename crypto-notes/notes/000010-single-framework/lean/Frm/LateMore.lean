import Frm.RunMore
import Frm.QuoLss
namespace Frm.Late
open Skel Skel.Prog Comp
variable {Pt Pb In Sl X O HX HY A C α : Type}

def pCost (h k : Nat) : LH Pt In Sl X O HX → Nat | .inr _ => h | .inl (.opn ..) => k | _ => 0
theorem infos_budget (h k : Nat) (i : Pt) : ∀ l, Budget (pCost h k) (infos i l : LP Pt Pb In Sl X O HX HY _) 0
  | [] => trivial
  | _ :: l => budget_ask0 rfl fun a => by
    split
    · exact budget_map (infos_budget h k i l) _
    · trivial
theorem request_budget (h k : Nat) (i : Pt) (p m vs r) : Budget (pCost h k) (request i p m vs r : LP Pt Pb In Sl X O HX HY _) k :=
  ⟨Nat.le_refl _, fun _ => trivial⟩
theorem advance_budget {Γ : Prg Pt Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L) (h k : Nat) (i a p W m vs) :
    Budget (pCost h k) (advance Γ i a p W m vs) (h * L + k) :=
  Prog.Budget.bind (budget_inR (by simpa [pCost] using (hL a p m vs).scale h)) fun o => by
    cases o with
    | none => trivial
    | some φ => exact request_budget h k ..
theorem party_budget {Γ : Prg Pt Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L) (h k : Nat) (ok Z i n l s x) :
    Budget (pCost h k) (party Γ ok Z i n l s x) (h * L + k) := by
  cases x with
  | begin a W m =>
    simp only [party]; split
    · refine (Prog.Budget.bind (infos_budget h k i _) (m := h * L + k) fun o => ?_).mono (by omega)
      split
      · split
        · refine budget_map ?_ _; split
          · exact (request_budget h k ..).mono (by omega)
          · exact advance_budget hL h k ..
        · trivial
      · trivial
    · trivial
  | next a m =>
    simp only [party]; split
    · refine budget_ask0 rfl fun b => ?_; split
      · exact budget_map (advance_budget hL h k ..) _
      · trivial
    · trivial
theorem holdAll_budget (h b o : Nat) (c : A → Nat) (i : Pt) :
    ∀ l, Budget (iCost h b o c) (holdAll i l : IP Pt Pb In Sl O HX HY A C _) 0
  | [] => trivial
  | g :: l => Prog.Budget.bind (m := 0) (n := 0) (budget_ask0 rfl fun _ => trivial) fun x => by
    split
    · exact holdAll_budget h b o c i l
    · trivial
theorem impl_budget (Γ : Prg Pt Pb In Sl X O HX HY) (B : BoxPar Pt X O) (h b o : Nat) (c : A → Nat) (t q) :
    Budget (iCost h b o c) (impl (C := C) Γ B t q) (pCost h (b + o) q) := by
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, n, r⟩) | x
  · exact budget_map (P := hold i g) (n := 0) ⟨Nat.le_refl _, fun _ => trivial⟩ _
  · simp only [impl, pCost]; split
    · refine (Prog.Budget.bind (holdAll_budget h b o c i _) (m := b + o) fun y => ?_).mono (by omega)
      split
      · refine budget_map ?_ _
        unfold value; split
        · trivial
        · split
          · trivial
          · exact ⟨Nat.le_add_right _ _, fun _ => ⟨by simp [iCost], fun a => by dsimp only; split; trivial; exact budget_fail _ _⟩⟩
      · trivial
    · trivial
  · trivial
  · exact ⟨Nat.le_refl _, fun a => by dsimp only; split; trivial; exact budget_fail _ _⟩
/-- **Calls of the simulator**: for each event at most L calls of H, one bind and one opn. -/
theorem sim_cost {Γ : Prg Pt Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O) (h b o : Nat)
    (c : A → Nat) : (sim Γ P Z B A C).Cost (Sum.elim (fun _ => h * L + (b + o))
      (Sum.elim (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) c)) fun _ => h)) (iCost h b o c) := fun s q => by
  rcases q with (⟨i, n, x⟩ | ⟨i, n, n'⟩) | (l | ((_ | ⟨i, r, V⟩) | a)) | x
  · simp only [sim]; split
    · refine budget_ask0 rfl fun a => ?_; split
      · exact budget_map (Prog.Budget.via (fun t q => impl_budget Γ B h b o c t q) (party_budget hL h (b + o) ..) _) _
      · exact budget_fail _ _
    · trivial
  · trivial
  · trivial
  · trivial
  · simp only [sim]; split <;> trivial
  · exact ⟨Nat.le_refl _, fun a => by dsimp only; split; trivial; exact budget_fail _ _⟩
  · exact ⟨Nat.le_refl _, fun a => by dsimp only; split; trivial; exact budget_fail _ _⟩

abbrev TotL (p : LP Pt Pb In Sl X O HX HY α) : Prop := Tot (Sum.elim any any) (sides anyA anyA) p fun _ => True
theorem tot_infos (i : Pt) : ∀ l, TotL (infos i l : LP Pt Pb In Sl X O HX HY _)
  | [] => trivial
  | _ :: l => ⟨trivial, fun a _ => by
    dsimp only; split
    · exact (tot_infos i l).map fun _ _ => trivial
    · trivial⟩
theorem tot_advance (Γ : Prg Pt Pb In Sl X O HX HY) (i a p W m vs) : TotL (advance Γ i a p W m vs) :=
  (tot_hp _).inR.bind fun o _ => by
    cases o with
    | none => trivial
    | some φ => exact ⟨trivial, fun _ _ => trivial⟩
theorem tot_party (Γ : Prg Pt Pb In Sl X O HX HY) (ok Z i n l s x) : TotL (party Γ ok Z i n l s x) := by
  cases x with
  | begin a W m =>
    simp only [party]; split
    · refine (tot_infos i _).bind fun o _ => ?_
      split
      · split
        · refine Tot.map (R := fun _ => True) ?_ fun _ _ => trivial; split
          · exact ⟨trivial, fun _ _ => trivial⟩
          · exact tot_advance ..
        · trivial
      · trivial
    · trivial
  | next a m =>
    simp only [party]; split
    · refine ⟨trivial, fun b _ => ?_⟩; dsimp only; split
      · exact (tot_advance ..).map fun _ _ => trivial
      · trivial
    · trivial
/-- **The scheme with late signer sets and copies stops only where its MPC layer stops.** -/
theorem scheme_live (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) {uY : List HY} (h : uY ≠ [])
    {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A C} {okA c n} (l : Live R any anyA okA c n) :
    Live (scheme Γ P Z uY R) any anyA (Sum.elim any (Sum.elim (Sum.elim any okA) any))
      (Sum.elim (fun _ => 0) (Sum.elim (Sum.elim (fun _ => 0) c) fun _ => 0)) n :=
  ((l.on proc (okH' := any) (sh' := anyA) (okN := any) (fun t q _ => by
      cases q with
      | info i g => exact (Tot.call (ok := any) (sh := anyA) trivial).map fun _ _ => trivial
      | opn i r => exact (Tot.call (ok := any) (sh := anyA) trivial).map fun _ _ => trivial
      | get i k r =>
        simp only [proc]; split
        · exact (Tot.call (ok := any) (sh := anyA) trivial).map fun _ _ => trivial
        · trivial) fun _ _ _ => trivial).par (live_oracle h n)).on (run Γ P Z) (fun t q _ => by
    cases q with
    | hash x => exact (Tot.call (ok := any) (sh := anyA) trivial).inR.map fun _ _ => trivial
    | approve a => trivial
    | key i => exact ⟨trivial, fun _ _ => trivial⟩) fun t q _ => by
    cases q with
    | act i k x =>
      simp only [run]; split
      · exact (tot_party ..).map fun _ _ => trivial
      · trivial
    | copy i k k' => trivial

end Frm.Late
