import OneOracle.Count
import Moulin.TTop
import Moulin.TQTwo
import Moulin.JBudget
import Model.PH.Legal
/-! The counts for the reductions. -/
namespace Threshold.Moulin.OneOracle
open Skel Skel.Q Skel.Dist Classical E2E E2E.QM E2E.RO E2E.Fig Quant.Cnt
open Target (still)
attribute [local irreducible] unifT MM.FinT.elems simQ progQ xaLaw envLaw a1025 forger forgerQ solveOf stmQ advR advH advT advQ advTQ clocked

section
variable {U : Setup} {q n k r g b c d : Nat}
def Few (q n : Nat) (s : Sb → Mat → List Fields.Fq → Prog Bytes Y Sol) : Prop :=
  ∀ M t, Quant.Uses (3 * (q + 2 ^ 33 * (n + 1))) fun sb => (.ofProg (s sb M t) : QP still Bytes Y Sol)
theorem few_of {α : Type} {A : E2E.Adv α} {fin} {cap : Caps} {U' : Setup} (hf : ∀ a b g o s, Prog.Budget (PG.cv a b g) (fin o s) g)
    (h : ∀ E, (A E).Budget E2E.Cmd.isHash (q + 2 ^ 31 * n + 600 * (2 * n)) ∧ (A E).Budget E2E.Cmd.isMsg (2 ^ 18 * (2 * n)))
    (hr : ∀ xa, RP (fun c : E2E.Cmd => 2 * c.isHash) False none' (q + 2 ^ 31 * n) fun sb => A ⟨xa, sb⟩) :
    Few q n (solveOf (forger U' cap a1025 false A fin)) := fun M t =>
  uses_of (.more (readsC a1025 U' cap fin (fun j E => by unfold advF; exact PG.both_bud U' cap false E j A fin hf (h E).1 (h E).2) hr M t) (by omega))
theorem forge_few (hn : n ≤ 2 ^ 59) {B : RAdv K (E2E.Key × Bytes × Bytes)} (h : RWithin B (q + 2 ^ 31 * n) b (2 * n) c)
    (hr : ∀ xa, RP none' False none' (q + 2 ^ 31 * n) fun sb => B ⟨xa, sb⟩) : let cap := Lim.cap ⟨n, k, r, g⟩
    Few q n (solveOf (forger (wide U cap) cap a1025 false (simP K codec U cap n k r false B) (forged (Signed (wide U cap))))) := by
  intro cap
  exact few_of (fun a b g => PG.forged_bud a b g _) (fun E => (SR.hopRef K codec U cap n k r false (by omega)).2.2 _ B E _ _ (h E).1 (h E).2.2.1)
    fun xa => upper xa U codec cap false (hr xa) n k r _
theorem guess_few (hn : n ≤ 2 ^ 59) {B : RAdv K ((Party × Nat) × E2E.Vec)} (h : RWithin B (q + 2 ^ 31 * n) b (2 * n) c)
    (hr : ∀ xa, RP none' False none' (q + 2 ^ 31 * n) fun sb => B ⟨xa, sb⟩) : let cap := Lim.cap ⟨n, k, r, g⟩
    Few q n (solveOf (forger (wide U cap) cap a1025 false (SR.simS K codec U cap n k r B) (guessedC (wide U cap)))) := by
  intro cap
  exact few_of (guessedC_bud _) (fun E => (SR.hopRefS K codec U cap n k r B (by omega)).2 E _ _ (h E).1 (h E).2.2.1)
    fun xa => upper xa U codec cap false (hr xa) n k r _
def FewQ {R : HReg} (q n : Nat) (s : Env → Mat → List Fields.Fq → QP R Bytes Y Sol) : Prop :=
  ∀ M t, Quant.Uses (3 * (q + 2 ^ 33 * (n + 1))) fun sb => QP.coin xaLaw fun xa => s ⟨xa, sb⟩ M t
theorem forge_fewQ {G : Reg XQ Y} {B : S2.Adv2 (reg2 G) (E2E.Key × Bytes × Bytes)} (h : S2.Within2 B (q + 2 ^ 31 * n) d b (2 * n) c) (t t')
    (hr : ∀ xa, RW (fun c : E2E.Cmd => 2 * c.isHash) none' (q + 2 ^ 31 * n) fun sb =>
      S2.Sp.simE codec U (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ t t' false B ⟨xa, sb⟩) : let cap := Lim.cap ⟨n, k, r, g⟩
    FewQ q n (stmQ (forgerQ (wide U cap) cap a1025 false (S2.Sp.simE codec U cap ⟨n, k, r⟩ t t' false B) (forged (Signed (wide U cap))))) := by
  intro cap
  have w : E2E.QM.Within (S2.Sp.simE codec U cap ⟨n, k, r⟩ t t' false B) (q + 2 ^ 31 * n + 600 * (2 * n)) (2 ^ 18 * (2 * n)) := by
    unfold S2.Sp.simE
    exact S2.Sp.run_within codec U cap ⟨n, k, r⟩ t t' false h _
  generalize S2.Sp.simE codec U cap ⟨n, k, r⟩ t t' false B = A at w hr
  exact fun M v => uses_of (.coin _ fun xa _ => .more (readsS a1025 _ cap _ (fun a b g => PG.forged_bud a b g _) w hr xa M v) (by omega))
end

variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {Rep} (hR : Refines code room Rep) (W : Num → Com)
  {q n : Nat} (k r g : Nat)
include hR
theorem cost_le : ∀ e, ∃ n, n ≤ 2 ^ 31 ∧ (code e).cost = some n := fun e => let ⟨m, a, b⟩ := hR.cost e; ⟨m, Nat.le_of_lt a, b⟩
theorem reduce_few {A} (hn' : n ≤ 2 ^ 59) (hq : A.Budget Cmd.isXof q) (hn : A.Budget Cmd.isCall n) :
    Few q n (reduce code room W A n k r g).solve :=
  forge_few hn' (advR_budget code room W _ _ hR.cost A q n hq hn) fun xa => by
    unfold advR; exact .of_vp (adv_vp xa code room W _ (cost_le hR) hq hn _)
theorem reduceH_few {A} (hn' : n ≤ 2 ^ 59) (hq : A.Budget Cmd.isXof q) (hn : A.Budget Cmd.isCall n) :
    Few q n (reduceH code room W A n k r g).solve :=
  guess_few hn' (by unfold advH; exact adv_budget code room W _ _ hR.cost A _ q n hq hn) fun xa => by
    unfold advH; exact .of_vp (adv_vp xa code room W _ (cost_le hR) hq hn _)
theorem reduceT_few (C) {A} (hn' : n ≤ 2 ^ 59) (hq : A.Budget (·.cost Cmd.isXof) q) (hn : A.Budget (·.cost Cmd.isCall) n) :
    Few q n (reduceT code room W C A n k r g).solve :=
  forge_few hn' (by unfold clocked; exact ((advT_within hR _ A hq hn).timed C.model).drop2)
    fun xa => clocked_rp xa code room W _ (cost_le hR) C hq hn
variable {G : Reg XQ Y}
theorem reduceQ_few {A} (hq : A.Budget Cmd.isXof 1 q) (hn : A.Budget Cmd.isCall 0 n) (t t') :
    FewQ q n ((reduceQ code room G W A n k r g).solve t t') :=
  forge_fewQ (advQ_within _ _ hR.cost A q n hq hn) t t' fun xa => upperQ xa code room W _ (cost_le hR) codec _ false _ t t' hq hn
theorem reduceTQ_few (C) {A} (hq : A.Budget (·.cost Cmd.isXof) 1 q) (hn : A.Budget (·.cost Cmd.isCall) 0 n) (t t') :
    FewQ q n ((reduceTQ code room G W C A n k r g).solve t t') :=
  forge_fewQ (S2.Ck.less_within (S2.Ck.timed_within C.model (advTQ_within hR _ A hq hn))) t t'
    fun xa => upperTQ xa code room W _ (cost_le hR) codec _ false _ t t' C hq hn
end Threshold.Moulin.OneOracle
