import Sylvanite.Proof.Math.Quantum.SimMain
import Sylvanite.Proof.Math.Quantum.ListShort
import Sylvanite.Spec.Final.QClaimsAim
/-! Only superposition queries size the lists. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Quantum Suite Suite.QPrf Seeding Bridge Function Model Scheme QPrf Sylvanite.Cost
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {u : ℕ} {M : Reg Bytes}
  {α : Type}

section
variable {G : Type} {RG : G → Type} {β : Type} {A : (Qrom M).Adv G RG β} {q : ℕ}

theorem Aims.ops (h : Aims A q) :
    Cost (TS.onOps (M' := T.qmodel M) (Qrom M).cost) (upA T.β.lower askStr A : (T.qmodel M).Adv G RG β) q := by
  refine Cost.subst ?_ h
  rintro (((_ | _) | _) | _) <;> exact (Cost.ask _).mono (by first | exact le_rfl | exact Nat.zero_le _)

variable {U : Thin C N} {π J} {B : RestS T M α} {h V o e : ℕ} {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]

theorem Thin.FrugalM.aims (H : U.FrugalM T π J u B A V o e) (hA : Aims A q) (two) (m : ℕ+) (k) :
    (expG (u := u) T U.E U.read (standIn π) J B two m k).Cost wMulti q :=
  (H.plain (fun _ => 0) (fun _ => 0) 1 q (Comp.Cost.mono_weight (h := hA) (by
    rintro (((_ | _) | b) | _)
    exacts [le_rfl, le_rfl, (ite_self _).trans_le (Nat.zero_le _), le_rfl])) two m k).mono_weight (by
    rintro ((_ | _ | _ | _ | _) | _) <;> first | exact le_rfl | exact Nat.zero_le _)

/-- Any two bounds on the superposition queries give the same searches. -/
theorem Thin.stops_eq (κ₁ : ∀ u, (regE T U.E (u + 1) M).D ↪ K₁) (κ₂ : ∀ u, domO C N (u + 1) M ↪ K₂) {two}
    {m : ℕ+} (a : ∀ k, (expG (u := u) T U.E U.read (standIn π) J B two m k).Cost wMulti h)
    (b : ∀ k, (expG (u := u) T U.E U.read (standIn π) J B two m k).Cost wMulti V) :
    U.stops T π κ₁ κ₂ J u B h two m = U.stops T π κ₁ κ₂ J u B V two m :=
  Thin.playWith_congr fun k L F => (eval_algoE T U.E _ _ (a k) L F).trans (eval_algoE T U.E _ _ (b k) L F).symm

theorem Thin.FrugalM.short_aim (H : U.FrugalM T π J u B A V o e) (hA : Aims A q) (h₁ : q ≤ h)
    (κ₁ : ∀ u, (regE T U.E (u + 1) M).D ↪ K₁) (κ₂ : ∀ u, domO C N (u + 1) M ↪ K₂) (two m) :
    U.stops T π κ₁ κ₂ J u B h two m = U.stops T π κ₁ κ₂ J u B V two m :=
  Thin.stops_eq κ₁ κ₂ (fun k => (H.aims hA two m k).mono h₁) fun k =>
    (H.counts two m k).queries.mono_weight (by rintro ((_ | _ | _ | _ | _) | _) <;> exact le_rfl)
end

namespace QPrf.TS
variable {E : (C.suite N).cl.Thin}
  {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}
  {Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F} {hT : Tags T}
  {d : (C.suite N).ServerKey} {K₁ : Type} [LinearOrder K₁] (κ : (M.on (inD T u E M)).D ↪ K₁) {n : ℕ}

open Classical in
theorem thin_aim (hs : Single T.β E) (h₁ : Singles T) {dl cm}
    (hX : (E.qext _ _ _ : QExtractor C N u).Sound (C.suite N).RelCl dl cm) (hρ : ∀ x, (ρ x).Det)
    (hPt : ∀ p, Pt.grp p = (p.1, p.2.1)) {A : (Qrom M).Adv Srv (Srv.Ans ℕ) α}
    (hu : Calls A Srv.wKey u) {q} (hq : Aims A q) (hn : 6 * q < n) (W : α → Prop)
    (hl : ∀ O, gameM T E T.β.read Pt hT d (T.sch.slimRest T.lst T.sim (echo T.W T.Good)
      (upA T.β.lower askStr A)) W O = gameM T E ρ Pt hT d (T.sch.slimRest T.lst T.sim
      (echo T.W T.Good) (upA T.β.lower askStr A)) W O) :
    (Ex (phase T u) fun o => if Distinct u o.1 ∧ failed u o.1 = [] then
      Ex (PMF.uniformOfFintype _) fun Z => val4Z T (E.qext _ _ _) (Par.real T d Pt)
        (T.restFrom [] (upA T.β.lower askStr A)) o.1
        (fun r => if (E.qext _ _ _ : QExtractor C N u).ok r.2 ∧ W r.1 then 1 else 0) Z o.2 else 0) ≤
    Pr ((T.sch.lower T.β.lower).ideal (T.thinOuter u (thinSim T E ρ Pt hT d κ n)).simulator A) W := by
  rw [Setting.ideal_thin (thinSim_steady κ) hu]
  have e : T.restFrom [] (upA T.β.lower askStr A) = fun m => T.hat (T.sch.slimRest T.lst T.sim
      (echo T.W T.Good) (upA T.β.lower askStr A) m) := funext (T.slimRest_hatFrom [] _)
  rw [e, phase, keysQ_eq]
  refine thin_ge_of κ hs h₁ hX hρ hPt (slimRest_slim _) (fun m => ?_) hn W hl
  refine (ops_slimRest (M' := T.qmodel M) (Qrom M).cost hq.ops m).mono_weight ?_
  rintro (((_ | _) | _) | _) <;> exact le_rfl

end QPrf.TS
end Sylvanite.Final
