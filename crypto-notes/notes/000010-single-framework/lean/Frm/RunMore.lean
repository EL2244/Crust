import Frm.RunMain
namespace Frm
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY A C α : Type}

/-- The program calls H at most L times to find its next map. -/
def Prg.Calls (Γ : Prg Pt Pb In Sl X O HX HY) (L : Nat) : Prop := ∀ a p m vs, Budget (fun _ => 1) (Γ.next a p m vs).prog L
def pCost (h k : Nat) : RH Pt In Sl X O HX → Nat | .inr _ => h | .inl (.opn ..) => k | _ => 0
theorem budget_ask0 {Q Y : Type} {c : Q → Nat} {q : Q} {k : Y → Prog Q Y α} {n : Nat} (h : c q = 0) (hk : ∀ a, Budget c (k a) n) :
    Budget c (.ask q k) n := ⟨by omega, fun a => by rw [h]; exact hk a⟩
theorem infos_budget (h k : Nat) (i : Pt) : ∀ l, Budget (pCost h k) (infos i l : RP Pt Pb In Sl X O HX HY _) 0
  | [] => trivial
  | _ :: l => budget_ask0 rfl fun a => by
    split
    · exact budget_map (infos_budget h k i l) _
    · trivial
theorem opn_budget (h k : Nat) (i : Pt) (r) : Budget (pCost h k) (opn i r : RP Pt Pb In Sl X O HX HY _) k := ⟨Nat.le_refl _, fun _ => trivial⟩
theorem advance_budget {Γ : Prg Pt Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L) (h k : Nat) (i a p W m vs) :
    Budget (pCost h k) (advance Γ i a p W m vs) (h * L + k) :=
  Prog.Budget.bind (budget_inR (by simpa [pCost] using (hL a p m vs).scale h)) fun o => by
    cases o with
    | none => trivial
    | some φ => exact budget_map (opn_budget h k i _) _
theorem party_budget {Γ : Prg Pt Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L) (h k : Nat) (ok i s x) :
    Budget (pCost h k) (party Γ ok i s x) (h * L + k) := by
  cases x with
  | begin a m =>
    simp only [party]; split
    · refine (Prog.Budget.bind (infos_budget h k i _) (m := h * L + k) fun o => ?_).mono (by omega)
      split
      · split
        · refine budget_map ?_ _; split
          · exact budget_map ((opn_budget h k i _).mono (by omega)) _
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
/-- h for a call of H, b for bind, o for opn, and c for the calls at the source. -/
def iCost (h b o : Nat) (c : A → Nat) : IA Pt In Sl HX A → Nat
  | .inr (.inr _) => h | .inr (.inl a) => c a | .inl (.bind ..) => b | .inl (.opn ..) => o | _ => 0
theorem hold_budget (h b o : Nat) (c : A → Nat) (i : Pt) (g : Nat) :
    Budget (iCost h b o c) (hold i g : IP Pt Pb In Sl O HX HY A C _) 0 :=
  budget_ask0 rfl fun a => by split; trivial; exact budget_fail _ _
theorem holdAll_budget (h b o : Nat) (c : A → Nat) (i : Pt) :
    ∀ l, Budget (iCost h b o c) (holdAll i l : IP Pt Pb In Sl O HX HY A C _) 0
  | [] => trivial
  | g :: l => Prog.Budget.bind (m := 0) (hold_budget h b o c i g) fun x => by
    split
    · exact holdAll_budget h b o c i l
    · trivial
theorem impl_budget (Γ : Prg Pt Pb In Sl X O HX HY) (B : BoxPar Pt X O) (h b o : Nat) (c : A → Nat) (t q) :
    Budget (iCost h b o c) (impl (C := C) Γ B t q) (pCost h (b + o) q) := by
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, r⟩) | x
  · exact budget_map (hold_budget h b o c i g) _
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
  · exact budget_map (budget_inR (budget_inR (budget_call (fun _ => h) x))) _
/-- **Calls of the simulator**: for each activation at most L calls of H, one bind and one opn. -/
theorem simRun_cost {Γ : Prg Pt Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L) (P : Pol Pt) (B : BoxPar Pt X O) (h b o : Nat)
    (c : A → Nat) : (simRun Γ P B A C).Cost
      (Sum.elim (fun _ => h * L + (b + o)) (Sum.elim (Sum.elim (fun _ => 0) c) fun _ => h)) (iCost h b o c) := fun s q => by
  rcases q with ⟨i, x⟩ | ((_ | ⟨i, r⟩) | a) | x
  · simp only [simRun]; split
    · trivial
    · refine budget_ask0 rfl fun a => ?_; split
      · exact budget_map (Prog.Budget.via (fun t q => impl_budget Γ B h b o c t q) (party_budget hL h (b + o) ..) _) _
      · exact budget_fail _ _
  · trivial
  · simp only [simRun]; split <;> trivial
  · exact budget_map (budget_inR (budget_inL (budget_call c a))) _
  · exact budget_map (budget_inR (budget_inR (budget_call (fun _ => h) x))) _

abbrev any {Q : Type} : Q → Prop := fun _ => True
abbrev anyA {Q Y : Type} : Q → Y → Prop := fun _ _ => True
theorem tot_hp (h : HP HX HY α) : Tot any anyA h.prog fun _ => True := by
  induction h with
  | ret a => trivial
  | ask x k ih => exact ⟨trivial, fun y _ => ih y⟩
abbrev TotP (p : RP Pt Pb In Sl X O HX HY α) : Prop := Tot (Sum.elim any any) (sides anyA anyA) p fun _ => True
theorem tot_infos (i : Pt) : ∀ l, TotP (infos i l : RP Pt Pb In Sl X O HX HY _)
  | [] => trivial
  | _ :: l => ⟨trivial, fun a _ => by
    dsimp only; split
    · exact (tot_infos i l).map fun _ _ => trivial
    · trivial⟩
theorem tot_opn (i : Pt) (r) : TotP (opn i r : RP Pt Pb In Sl X O HX HY _) := ⟨trivial, fun _ _ => trivial⟩
theorem tot_advance (Γ : Prg Pt Pb In Sl X O HX HY) (i a p W m vs) : TotP (advance Γ i a p W m vs) :=
  (tot_hp _).inR.bind fun o _ => by
    cases o with
    | none => trivial
    | some φ => exact (tot_opn i _).map fun _ _ => trivial
theorem tot_party (Γ : Prg Pt Pb In Sl X O HX HY) (ok i s x) : TotP (party Γ ok i s x) := by
  cases x with
  | begin a m =>
    simp only [party]; split
    · refine (tot_infos i _).bind fun o _ => ?_
      split
      · split
        · refine Tot.map (R := fun _ => True) ?_ fun _ _ => trivial; split
          · exact (tot_opn i _).map fun _ _ => trivial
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
theorem live_oracle {uY : List HY} (h : uY ≠ []) (n : Nat) : Live (oracle (HX := HX) uY) any anyA any (fun _ => 0) n := by
  have m : ∀ (τ : Table HX HY) x, (lazy uY τ x).mass = 1 := fun τ x => by
    unfold lazy; split
    · exact mass_pure _
    · exact (Unif.map_mass _ _).trans (mass_unif h)
  exact Live.plain (mass_pure _) m m n
/-- **The scheme stops only where its MPC layer stops.** -/
theorem scheme_live (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) {uY : List HY} (h : uY ≠ [])
    {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A C} {okA c n} (l : Live R any anyA okA c n) :
    Live (scheme Γ P uY R) any anyA (Sum.elim any (Sum.elim okA any)) (Sum.elim (fun _ => 0) (Sum.elim c fun _ => 0)) n :=
  (l.par (live_oracle h n)).on (run Γ P) (fun t q _ => by
    cases q with
    | hash x => exact (Tot.call (ok := any) (sh := anyA) trivial).inR.map fun _ _ => trivial
    | approve a => trivial
    | key i => exact ⟨trivial, fun _ _ => trivial⟩) fun t q _ => by
    simp only [run]; split
    · trivial
    · exact (tot_party ..).map fun _ _ => trivial
theorem tot_read1 (c : Cache Pb X) (i : Pt) (g : Nat) : Tot any anyA (read1 c i g) fun _ => True :=
  ⟨trivial, fun a _ => by cases a <;> trivial⟩
theorem tot_readAll (i : Pt) : ∀ l (c : Cache Pb X), Tot any anyA (readAll i l c) fun _ => True
  | [], _ => trivial
  | g :: l, c => (tot_read1 c i g).bind fun r _ => by split; exact tot_readAll i l _; trivial
/-- F_open stops only where its source stops. -/
theorem box_live {L : Type} (B : BoxPar Pt X O) {S : Src Pt Pb X A C} {okA c n} (l : Live S any anyA okA c n) :
    Live ((box (L := L) B).on S) any anyA (Sum.elim any okA) (Sum.elim (fun _ => 0) c) n :=
  l.on (box B) (fun t q _ => by
    cases q with
    | info i g => exact (tot_read1 _ i g).map fun _ _ => trivial
    | opn i r => simp only [box]; split; exact (tot_readAll i _ _).map fun _ _ => trivial; trivial
    | get i r => trivial) fun t q _ => by
    cases q with
    | log => trivial
    | allow i r => simp only [box]; split <;> trivial

end Frm
