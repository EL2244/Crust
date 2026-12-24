import Sylvanite.Proof.Math.Leak.LawsLast
import Sylvanite.Proof.Math.Leak.ClientSmallZero
import Sylvanite.Proof.Math.Final.LawsCost
import Sylvanite.Proof.Math.Final.Fresh
import Sylvanite.Proof.Math.Final.Kdf
/-! Query bounds and the remaining laws for the parties with the leakage of the code. -/
open ENNReal
namespace Sylvanite.Final
open Function (partialInv)
open Suite Seeding Bridge Consts Hash Params _root_.Sylvanite.Comp Weigh
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {a b : ℕ}

namespace Setting
variable (T : Setting C N) {L : N.Shows} (hL : L.Ok) {w : TQ C N → ℕ} (h : Under w a b)

include T in
theorem qb_proveCl (st K wit y r) : (N.proveCl st K wit y r).QBound T.cp := by
  have := T.costCl.prove st K wit y
  erw [T.faithful.cl] at this
  exact Cost.of_sample this r

include hL h

theorem wL_keyGen (s) : ((T.SL L).keyGen s).Cost w (a * (T.cKey + 1)) := by
  dsimp only [SL, typed]; split
  · exact .pure _ _
  refine h.up (.bind' (m := a) (Leak.cost_keyGenLoad hL (a := a) (fun _ => le_rfl)
    (keyGen_cost T.faithful T.costPk _)) (fun o => ?_)
    (by rw [cKey, mul_add a, mul_add a, mul_one]; rfl))
  rcases o with ⟨l, _ | ⟨i, k⟩⟩
  exacts [.pure _ _, (extra_cost _).bind (m := 0) fun _ => .pure _ _]

theorem wL_upkeep (k) : ((T.SL L).upkeep k).Cost w (a * (T.cKey + 1)) :=
  ((h.up (Leak.cost_upkeep hL (a := a) (fun _ => le_rfl)
    (keyGen_cost T.faithful T.costPk))).map _).mono
    (by rw [cKey, mul_add a, mul_add a, mul_one]; change a + a * (P.keyTries * _) ≤ _; omega)

theorem wL_start (k t l) : ((T.XL L).start k t l).Cost w (a * T.cBlind) := by
  dsimp only [XL, Leak.clientSim]; split
  swap; · exact .pure _ _
  split_ifs
  · exact .pure _ _
  refine ((h.up (lift_cost (Leak.cost_dummyBlind hL (a := a) (n := a * T.cp) le_rfl
    fun st K wit y r => ((T.qb_proveCl st K wit y r).smul a).mono_weight
      fun _ => by simp [ws]))).map _).mono ?_
  rw [cBlind]; nlinarith [Nat.zero_le (a * P.nMain), Nat.zero_le (a * P.blindTries)]

omit hL
theorem wL_validate (pk r) : ((T.SL L).validate pk r).Cost w (a * T.cLoad) :=
  (h.up ((validate_cost T.W T.costPk _).map _)).map _

theorem wL_blindEval (k t r) : ((T.SL L).blindEval k t r).Cost w (a * T.cEval) :=
  h.up ((evaluate_cost T.W T.costCl ..).map _)

theorem wL_finish (st r) : ((T.XL L).finish st r).Cost w a := (T.w_finish h st r).map _

theorem wL_afterTag (r t n l) : (Leak.afterTag T.W r t n l).Cost w a := by
  unfold Leak.afterTag; split
  exacts [(h.up (lift_cost (Weigh.hc _))).map _, .pure _ _]

theorem wL_verdict (r t n m v) : ((T.LL L).verdict r t n m v).Cost w a := by
  dsimp only [LL, Leak.lastT]; split_ifs
  exacts [(T.wL_afterTag h ..).map _, .pure _ _]

omit h

theorem lastCosts_leak {e} (he : T.cLoad + T.cEval ≤ e) :
    (T.SL L).LastCosts (T.LL L) (T.XL L) (T.EL L) 0 e 4 where
  name _ := .pure _ _
  point _ _ _ := (T.qb_point ..).mono (by omega)
  permit _ _ _ := (T.wL_afterTag under_one ..).mono (by omega)
  verdict _ _ _ _ _ := (T.wL_verdict under_one ..).mono (by omega)
  reply _ := (T.qb_reply _).mono (by simp only [cLoad] at he; omega)
  again _ _ _ _ := (Cost.of_mapped (T.qb_again ..)).map _ |>.mono he

theorem patch_leak [∀ q, Fintype (TR C N q)] [∀ q, Nonempty (TR C N q)] :
    (T.SL L).Patch (T.LL L) (2 ^ num(digestBits))⁻¹ := ⟨T.patch.law, T.patch.out, T.patch.rare⟩

theorem permits_leak : Leak.Permits L T (T.LL L) := by
  intro H ref tag len l g
  dsimp only [LL, Leak.lastT, Leak.afterTag] at g
  dsimp only [lastT]
  split at g
  swap; · cases may_pure g
  rename_i kid t h1 h2
  obtain ⟨r, g1, e⟩ := may_map g
  obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 (Prod.mk.inj e).2
  simp only [h1, h2]
  rw [if_neg (not_le.2 (of_decide_eq_true e2))]
  exact ⟨0, e1 ▸ may_map_of (fun r => (0, ((C.suite N).H.toH r).isSome)) g1⟩

include hL

theorem costs_leak :
    (T.SL L).Costs (T.XL L) (T.cKey + 1) T.cLoad T.cBlind T.cEval (P.nMain + 1) 4 where
  derive := T.costs.derive
  keyGen s := by simpa using T.wL_keyGen hL under_one s
  upkeep k := by simpa using T.wL_upkeep hL under_one k
  validate pk r := by simpa using T.wL_validate under_one pk r
  shorten := T.costs.shorten
  stored sh r := ((under_one.up ((w_loadShort sh).map _)).map _).mono (by simp [cLoad])
  blind k t xs := .bind' (.coin _ 0) (fun _ => (under_one.up (Leak.cost_blind hL T.W
    (blind_cost T.W T.faithful T.costCl ..))).map _) (by simp [cBlind]; rfl)
  start k t l := by simpa using T.wL_start hL under_one k t l
  blindEval k t r := by simpa using T.wL_blindEval under_one k t r
  finalize st r := by
    cases st
    · exact .pure _ _
    · exact ((under_one.up ((finalize_cost T.W ..).map _)).map _).mono (by rw [mul_one, add_comm]; rfl)
  finish st r := (T.wL_finish under_one st r).mono (by omega)
  evaluate _ _ _ := ((under_one.up (Leak.cost_evaluate T.W (a := 1)
    (by rintro (_ | _ | _ | _ | _ | _) <;> exact le_rfl))).map _).mono (by omega)
  verify _ _ _ _ := under_one.up (Leak.cost_verify T.W (a := 1) (fun _ _ => le_rfl) (prf_cost T.W ..))
  xfn _ _ _ _ := (T.costs.xfn ..).mono (by omega)
  fn pk r t x := (T.costs.fn pk r t x).mono (by omega)

theorem apart_leak : (T.SL L).Apart (T.LL L) (T.XL L) isH2 where
  keyGen s := (T.wL_keyGen hL T.under_touch s).mono (by simp)
  name _ := .pure _ _
  upkeep k := (T.wL_upkeep hL T.under_touch k).mono (by simp)
  blindEval k t r := (T.wL_blindEval T.under_touch k t r).mono (by simp)
  validate pk r := (T.wL_validate T.under_touch pk r).mono (by simp)
  start k t l := (T.wL_start hL T.under_touch k t l).mono (by simp)
  finish := T.wL_finish T.under_touch
  point := T.w_point T.under_touch
  permit _ _ _ := T.wL_afterTag T.under_touch ..
  verdict := T.wL_verdict T.under_touch
  parse := T.apart.parse

theorem freshCore_leak (h : P.keyTries = 256) : (T.SL L).FreshCore T.model (1 / 2 ^ num(digestBits - 23)) :=
  T.freshCore_closed h _ fun s H => (T.plain_leak hL).keyGen H s

end Setting
end Sylvanite.Final
