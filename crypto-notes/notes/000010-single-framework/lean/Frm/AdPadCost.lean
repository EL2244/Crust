import Frm.AdWCostAll
import Frm.AdPadLev
import Frm.AdTagTop
namespace Frm.Ad.Pad
open Skel Skel.Prog Comp Lean.Grind Arith Frm.Ev
section
variable {K Pt X Y In HX HY A' C' : Type} [Field K] [Mod K X] [Mod K Y]
/-- **Calls of the EUF-CMA adversary for Schnorr signatures on sums**, for every simulator σ of the layer: one signature and one
call of H for each activation of a party, and one call of H for each call of T. -/
theorem schnorr_calls (S : Sig.Sigma K X Y In HX HY) (ok fit : List Pt → Prop) (B : BoxPar Pt X (Y × X)) (n : Nat) (σ : Simu A' C' _ _)
    {T : GP Pt (Sig.Pub Pt Y) In HX HY _ _ _} {qH qS} (h1 : Budget (tCost 1 1) T qH) (h2 : Budget (tCost 0 1) T qS) (p) :
    let Z := toCma ((Std.simStd (Sig.late S) (pol ok []) Sig.mkSlot some n (Sig.simLate (K := K))).absorb
      (toStill (Sig.late S) ok fit ((((σ.left HX HY).right _ _).comp (W.simA (Sig.late S) ok B _ _)).absorb T))) p
    Budget (Sum.elim (fun _ => 1) fun _ => 0) Z qH ∧ Budget (Sum.elim (fun _ => 0) fun _ => 1) Z qS := by
  refine W.cma_budget (L := 1) (c := 0) (sim := Sig.simLate (K := K)) (fun a p m vs => ?_) ok fit B _ _ n (fun _ _ _ _ => trivial) (0, 0) σ h1 h2 p
  simp only [Sig.late]; split
  · trivial
  · exact ⟨Nat.le_refl _, fun _ => trivial⟩
  · trivial
end
section
variable {K Pt G₁ G₂ In HX Nm A' C' : Type} [Field K] [Mod K G₁] [Mod K G₂]
/-- **The same for BLS signatures.** -/
theorem bls_calls (gen : Dist K) (g₂ : G₂) (enc : G₂ → In → HX) (once : Bool) (mk : List Pt → G₂) (ok fit : List Pt → Prop)
    (B : BoxPar Pt K G₁) (σ : Simu A' C' _ _) {T : GP Pt G₂ In HX G₁ _ _ _} {qH qS} (h1 : Budget (tCost 1 1) T qH)
    (h2 : Budget (tCost 0 1) T qS) (p) :
    let F := bls (G₁ := G₁) gen g₂ enc
    let Γ := F.prg (Pt := Pt) (Nm := Nm) once 0
    let Z := toCma ((Std.simStd Γ (pol ok []) mk (fun _ => none) 0 F.sim).absorb
      (toStill Γ ok fit ((((σ.left HX G₁).right _ _).comp (W.simA Γ ok B _ _)).absorb T))) p
    Budget (Sum.elim (fun _ => 1) fun _ => 0) Z qH ∧ Budget (Sum.elim (fun _ => 0) fun _ => 1) Z qS := by
  intro F Γ
  refine W.cma_budget (L := 1) (c := 0) (sim := F.sim) (fun a p m vs => ?_) ok fit B _ _ 0 (fun _ _ _ _ => trivial) none σ h1 h2 p
  simp only [Γ, Lev.prg]; split
  · exact ⟨Nat.le_refl _, fun _ => trivial⟩
  · trivial
end

section
variable {Pt L N X O A C T τ Q Y Q' Y' : Type}
theorem drawn_cost {D : Dist τ} {step : τ → Q' → Prog Q Y (Y' × τ)} {c' c} (h : ∀ t q, Budget c (step t q) (c' q)) :
    (Mv.drawn D step).Cost c' c := fun t q => by
  cases t with
  | none => exact fun b _ => budget_map (h b q) _
  | some t => exact budget_map (h t q) _
/-- A call to the simulator of the pads reads the corrupt set, the log and the value on one label. -/
theorem sim_cost [IntModule N] [IntModule X] [IntModule O] (P : Sum.Par Pt L N X O) (D : Dist N) (ps : List (Pads Pt O)) (k : Nat) :
    (sim P D ps A C).Cost (fun _ => 3 * k) fun _ => k := drawn_cost fun t q => by
  rcases q with (e | a) | _
  · refine ⟨by dsimp only; omega, fun a => ⟨by dsimp only; omega, fun b => ?_⟩⟩
    dsimp only; split
    · refine (Prog.Budget.bind (n := k) (m := 0) ?_ fun _ => by unfold reply; exact fun _ _ => trivial).mono (by omega)
      unfold Sum.peek; split
      · exact ⟨Nat.le_refl _, fun a => by dsimp only; split; trivial; exact budget_fail _ _⟩
      · trivial
    · exact budget_fail _ _
  · exact ⟨by dsimp only; omega, fun a => by dsimp only; split; trivial; exact budget_fail _ _⟩
  · exact ⟨by dsimp only; omega, fun a => by dsimp only; split; trivial; exact budget_fail _ _⟩
theorem tagSim_cost (u : List T) (e pass) (no : C) (k : Nat) :
    (tagSim (Pt := Pt) (L := L) (A := A) u e pass no O).Cost (fun _ => 2 * k) fun _ => k := fun t q => by
  rcases q with (i | x | a) | _ <;> dsimp only
  · exact ⟨by dsimp only; omega, fun a => by dsimp only; split; trivial; exact budget_fail _ _⟩
  · exact ⟨by dsimp only; omega, fun a => ⟨by dsimp only; omega, fun b => by
      dsimp only; split; exact fun _ _ => trivial; exact budget_fail _ _⟩⟩
  · split
    · exact ⟨by dsimp only; omega, fun a => by dsimp only; split; trivial; exact budget_fail _ _⟩
    · trivial
  · exact ⟨by dsimp only; omega, fun a => by dsimp only; split; trivial; exact budget_fail _ _⟩
theorem asksSim_cost (B : BoxPar Pt X O) : (asksSim L B A C).Cost (fun _ => 1) fun _ => 1 := fun t q => by
  rcases q with ((_ | r) | a) | _ <;> exact ⟨Nat.le_refl _, fun a => by dsimp only; split; trivial; exact budget_fail _ _⟩
theorem macSim_cost {K : Type} [CommRing K] [Mod K X] [Mod K O] (B : BoxPar Pt X O) (m d DK DM) :
    (macSim (K := K) B m d DK DM L A C).Cost (fun _ => 4) fun _ => 1 := drawn_cost fun t q => by
  refine ⟨by simp, fun a => ?_⟩
  dsimp only; split
  · refine ⟨by simp, fun b => ?_⟩
    dsimp only; split
    · rcases q with ((_ | r) | (⟨j, r, y, u⟩ | _ | _ | a)) | _ <;> simp only [macAct] <;> try trivial
      · exact ⟨by simp, fun a => by dsimp only; split; trivial; exact budget_fail _ _⟩
      · split
        · refine ⟨by simp, fun a => ?_⟩
          dsimp only; split
          · split
            · exact ⟨by simp, fun _ => trivial⟩
            · trivial
          · exact budget_fail _ _
        · trivial
      · exact ⟨by simp, fun a => by dsimp only; split; trivial; exact budget_fail _ _⟩
    · exact budget_fail _ _
  · exact budget_fail _ _
end
/-- **Calls of the simulators of the layers for sums**: at most 3, 12 and 24 calls of any kind for each call of the adversary,
whatever the length of the log. -/
theorem layer_calls {K Pt L X O A C T : Type} [Field K] [Mod K X] [Mod K O] [FinT K] [FinT Pt] [FinT X] [FinT O] [FinT T] {m g : Nat}
    {B : BoxPar Pt X O} {pt : Pt → K} (h : Degree K pt B m g) (d e : Nat) :
    (plainSim L A C h).Cost (fun _ => 3) (fun _ => 1) ∧ (sharesSim L A C h d).Cost (fun _ => 12) (fun _ => 1) ∧
      (taggedSim L T A C h d e).Cost (fun _ => 24) fun _ => 1 := by
  letI := Sum.ofMod K X; letI := Sum.ofMod K O
  exact ⟨(sim_cost _ _ _ 1).comp (asksSim_cost B), (sim_cost _ _ _ 4).comp (macSim_cost B _ _ _ _),
    (sim_cost _ _ _ 8).comp ((tagSim_cost _ _ _ _ 4).comp (macSim_cost B _ _ _ _))⟩
end Frm.Ad.Pad

namespace Frm.Ad.W
open Skel Skel.Prog Comp
/-- One party opens one value. -/
def onePrg : Prg Unit Unit Unit Unit Unit Unit Unit Unit :=
  ⟨false, fun _ => [], fun _ _ => some [()], fun _ _ _ vs => .ret (if vs = [] then some fun _ => () else none), ()⟩
def oneReq : Req Unit (Lab Unit Unit) Unit Unit := ⟨((), (), 1), [()], [], fun _ => ()⟩
abbrev OneP := GP Unit Unit Unit Unit Unit (SQ Unit Unit Unit Unit Unit Unit Unit) (SD Unit Unit Unit Unit Unit Unit Unit Unit) Unit
def again : Nat → OneP
  | 0 => .ret ()
  | k + 1 => .ask (.inr (.inr (.inl (.inl (.inl (.look oneReq)))))) fun _ => again k
/-- Approve, activate the party once if act, and look at the sum k times. -/
def lookAt (act : Bool) (k : Nat) : OneP := .ask (.inl (.inl (.approve ((), (), none)))) fun _ =>
  if act then .ask (.inr (.inl (.inl ((), .begin () ())))) fun _ => again k else again k
/-- **The count is met.** After one activation any number of looks opens once at most, and one look does open. With no activation
nothing opens. -/
theorem looks_open_once :
    let red := fun T : OneP => toStill onePrg (fun _ => True) (fun _ => True)
      (((((Simu.id _ _).left Unit Unit).right _ _).comp (simA onePrg (fun _ => True) ⟨fun _ => false, fun _ => True, fun _ _ => True, ()⟩
        Unit Unit)).absorb T)
    (∀ k, Budget (sCost 0 1) (red (lookAt true k)) 1) ∧ ¬ Budget (sCost 0 1) (red (lookAt true 1)) 0 ∧
      ∀ k, Budget (sCost 0 1) (red (lookAt false k)) 0 := by
  intro red
  have c : onePrg.Calls 0 := fun _ _ _ _ => trivial
  have a : ∀ k, Budget (tCost 0 (0 * 0 + 1)) (again k) 0 := fun k => by
    induction k with
    | zero => trivial
    | succ k ih => exact ⟨Nat.le_refl _, fun _ => ih⟩
  refine ⟨fun k => reduction_budget 0 1 c _ _ _ _ ⟨Nat.zero_le _, fun _ => ⟨Nat.le_refl _, fun _ => a k⟩⟩, fun b => ?_,
    fun k => reduction_budget 0 1 c _ _ _ _ ⟨Nat.zero_le _, fun _ => a k⟩⟩
  simp [red, lookAt, again, toStill, Simu.absorb, Simu.comp, Simu.left, Simu.right, Simu.id, simA, simAt, simRun, Prog.via, Prog.map,
    Prog.bind, inL, inR, call, still, pass, lf, party, pstep, infos, advance, opn, impl, holdAll, HP.prog, onePrg, pol, par, mem,
    Approved, ans, All, value, oneReq, Prg.name, Run.nmOf, TS.Ready, pubsP, Pol.Signed, Pol.Gate, approveAll, Budget, sCost, iCost] at b
  replace b := b (.inl .unit)
  simp [Simu.id, simAt, simRun, Prog.via, Prog.map, Prog.bind, inL, inR, call, still, pass, lf, party, pstep, infos, advance, opn, impl,
    holdAll, HP.prog, pol, par, mem, Approved, ans, All, value, Prg.name, Run.nmOf, approveAll, Budget, sCost] at b
  split at b
  · replace b := b.2 (.inr (.inl (.bit true)))
    simp [Prog.via, Prog.bind, inL, inR, still, pass, Budget, sCost, iCost] at b
  · simp [Prog.via, Prog.bind, inL, inR, still, pass, Budget, sCost, iCost] at b
end Frm.Ad.W
