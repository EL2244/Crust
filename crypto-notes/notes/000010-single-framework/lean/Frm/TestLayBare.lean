import Frm.TestBox
import Frm.LssBare
import Frm.MacFree
import Frm.MacBare
/-! Tests of the layers that take lists only for some requests, and of the parties with no cap on deliveries. -/
namespace Frm.Test.LayBare
open Skel Skel.Prog Skel.Dist Comp Comp.Tests
open Frm.Lss (Par msum tags checkEach lookup who getLog deal Vis.at Vis.fix Par.share Par.ent Par.entry Par.Code Par.row Par.value)

/-- Committee 0 shares x on the line x + ρ t, and row k is its value at t = 4 − k. Party 3 holds rows 0 and 1, party 4 row 2 and party 9
row 3. Committee 1 (parties from 10 on) shares on 2 x + ρ₀ k + ρ₁. The second column of committee 0 lies outside its dimension. -/
def line : Par Nat (Fin 4) Int where
  com i := i / 10
  rows i := if i % 10 = 3 then [0, 1] else if i % 10 = 4 then [2] else if i % 10 = 9 then [3] else []
  one c _ := c + 1
  mat c k j := if c = 0 then (if j = 0 then 4 - k else 1) else if j = 0 then k else 1
  dim c := c + 1
  κ c j := if c = 0 then -1 else j + 5
def row4 (a b c d : Int) : Fin 4 → Int | 0 => a | 1 => b | 2 => c | 3 => d
private theorem ext4 {f g : Fin 4 → Int} : f = g ↔ f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 ∧ f 3 = g 3 :=
  ⟨fun h => by simp [h], fun ⟨a, b, c, d⟩ => funext fun | 0 => a | 1 => b | 2 => c | 3 => d⟩

private theorem code (e : Nat → Fin 4 → Int) : ((∃ v, line.Code 0 [4, 9] e v) ↔ True) ∧ line.value 0 [4, 9] e = 2 * e 9 3 - e 4 2 := by
  have k (v) : line.Code 0 [4, 9] e v ↔ v = 2 * e 9 3 - e 4 2 := by
    simp +decide [Par.Code, Par.row, line, msum, Mod.smul, List.range_succ]
    exact ⟨fun ⟨ρ, h⟩ => by omega, fun h => ⟨fun _ => e 4 2 - e 9 3, by dsimp only; omega⟩⟩
  have h : ∃ v, line.Code 0 [4, 9] e v := ⟨_, (k _).2 rfl⟩
  exact ⟨iff_true_intro h, by rw [Par.value, dif_pos h]; exact (k _).1 (Classical.choose_spec h)⟩
private theorem facts : (line.com 3 = 0 ∧ line.com 4 = 0 ∧ line.com 9 = 0) ∧ (line.rows 3 = [0, 1] ∧ line.rows 4 = [2] ∧ line.rows 9 = [3]) ∧
    (∀ (x : Int) ρ k, line.row 0 x ρ k = x + (4 - k) * ρ 0) ∧ (∀ k, line.ell 0 k = k - 3) ∧ ∀ a b : Int, Mod.smul (self := selfMod) a b = a * b := by
  simp +decide [Par.row, line, msum, Mod.smul, List.range_succ]
/-- Party i holds the records below its last digit. The t-th read of g gives the public data g + t and the value 10 g + t. -/
def src : Src Nat Nat Int Unit Nat :=
  ⟨Nat, .pure 0, fun t q => .pure (if q.2 < q.1 % 10 then some (q.2 + t, 10 * q.2 + t) else none, t + 1), fun t _ => .pure (t, t)⟩
/-- The resource R with its answers read through f and g. -/
@[reducible] def see {H B A C B' C' : Type} (f : B → B') (g : C → C') (R : Res H B A C) : Res H B' A C' :=
  ⟨R.σ, R.init, fun s q => (R.hon s q).map fun r => (f r.1, r.2), fun s q => (R.adv s q).map fun r => (g r.1, r.2)⟩
/-- Party 9 is corrupt, and all requests are admitted. -/
def bpar : BoxPar Nat Int Int := ⟨(· == 9), fun _ => True, fun _ _ => True, 77⟩
def rq (l : Nat) : Req Nat Nat Int Int := ⟨l, [4, 9], [1, 2], fun v => v 1 + 100 * v 2⟩
/-- The opening shares of x₁ + 100 x₂ = 2110 with all visible coins 0. -/
def lst (i : Nat) : Fin 4 → Int := if i = 4 then row4 0 0 (-2110) 0 else row4 0 0 0 0
def bit {α : Type} : Bool ⊕ α → Option Bool := Sum.getLeft?

/-- Lists are taken for the label 0, by honest receivers, and not for the label 1. -/
def plainCalls : List ((BH Nat Nat Int Int ⊕ Lss.EA Nat (Fin 4) Nat Int Int (Lss.DN Nat Int ⊕ Unit)) × Option (BB Nat Int ⊕ Option Bool)) :=
  [hon (.opn 4 (rq 0)) (.bit true), hon (.opn 4 (rq 1)) (.bit true), adv (.inl (4, rq 1, lst)) (some false), adv (.inl (9, rq 0, lst)) (some false),
   adv (.inl (4, rq 0, lst)) (some true), hon (.get 4 (rq 0)) (.val (some 2110)), hon (.get 4 (rq 1)) (.val none), hon (.get 3 (rq 0)) (.val none),
   adv (.inr (.inr ())) none]
/-- The parties with tags give these answers, and so does their simulator. -/
theorem plain : Says (see id bit ((Lss.partiesV line bpar (·.lab = 0)).on (((deal line bpar.cor 77).on src).par (tags bpar.cor _)))) plainCalls ∧
    Says (see id bit (Simu.on ⟨_, fun _ => none, Lss.stepV line bpar.cor (·.lab = 0) Unit Nat⟩ ((box bpar).on src))) plainCalls := by
  constructor <;> steps [Simu.on, plainCalls, see, bit, Lss.partiesV, Lss.paV, Lss.paH, Lss.paN, Lss.onCall, Lss.onList, Lss.stepV, Lss.step, getLog, box, BSt.Asked,
    Par.entry, checkEach, lookup, who, tags, deal, src, bpar, rq, readAll, read1, Cache.keep, Cache.val, Vis.at, Vis.fix, Par.share, Par.ent, facts, code,
    lst, row4, ext4]

/-- The same with MACs in one coordinate and a cap of two deliveries, toward which the lists that are not taken do not count. -/
def macCalls : List ((BH Nat Nat Int Int ⊕ Mac.EA Nat (Fin 4) Nat Int Int (Mac.DN Nat (Fin 4) Int Int ⊕ Unit)) × Option (BB Nat Int ⊕ Option Bool)) :=
  let m : Mac.Tri Nat (Fin 4) Int := fun _ _ t => t
  [hon (.opn 4 (rq 0)) (.bit true), hon (.opn 4 (rq 1)) (.bit true), adv (.inl (4, rq 1, lst, m)) (some false), adv (.inl (9, rq 0, lst, m)) (some false),
   adv (.inl (4, rq 0, lst, m)) (some true), hon (.get 4 (rq 0)) (.val (some 2110)), hon (.get 4 (rq 1)) (.val none), hon (.get 3 (rq 0)) (.val none),
   stops (.inl (4, rq 0, lst, m)), adv (.inl (4, rq 1, lst, m)) (some false), adv (.inr (.inr ())) none]
noncomputable abbrev dealing := Mac.dealM line bpar.cor 77 (.pure fun j i t => 10 * j + i + t) (fun _ => none, none) src
local macro "runs" : tactic => `(tactic| steps [Simu.on, dealing, macCalls, Mac.dealerSim, Mac.emb, Lss.drawStep, Prog.fail, see, bit, Mac.engineV, Mac.partiesV, Mac.partiesU, Mac.paV, Mac.paH, Mac.paN, Mac.onCall,
  Mac.onList, Mac.MacOk, Mac.onB, Mac.simV, Mac.stepV, Mac.step, Mac.SimOk, Mac.sent, Mac.visE, Mac.visM, getLog, box, BSt.Asked, checkEach, lookup, who,
  tags, Mac.dealM, Mac.hold, Mac.full, src, bpar, rq, readAll, read1, Cache.keep, Cache.val, Mac.Fix.at, Mac.Fix.keys, Mac.Fix.fix, Par.share, Par.ent,
  facts, code, lst, row4, ext4])
/-- The parties with MACs give these answers. -/
theorem mac : Says (see id bit (Mac.engineV line bpar 1 2 (·.lab = 0) dealing)) macCalls := by runs
/-- Their simulator gives the same answers. -/
theorem mac_sim : Says (see id bit ((Mac.simV line bpar.cor 1 2 (·.lab = 0) (fun _ => none, none) Unit Nat).on ((box bpar).on src))) macCalls := by runs

/-- The simulator for the dealer that draws all choices has the same cap and tests the same coordinates. -/
theorem dealer_sim :
    let m (δ : Int) : Mac.Tri Nat (Fin 4) Int := fun _ _ t => t + δ
    Says (see id bit ((Mac.dealerSim line bpar.cor 1 2 (.pure (fun _ => none, none)) Unit Nat).on ((box bpar).on src)))
      [hon (.opn 4 (rq 0)) (.bit true), adv (.inl (4, rq 0, lst, m 1)) (some false), adv (.inl (4, rq 0, lst, m 0)) (some true), adv (.inr (.inl (.inl ()))) none,
       stops (.inl (4, rq 0, lst, m 0))] := by
  runs

/-- With no cap, honest receivers test each list and keep the value. -/
theorem uncapped :
    let m (δ : Int) : Mac.Tri Nat (Fin 4) Int := fun _ _ _ => δ
    Says (see id bit ((Mac.partiesU line bpar 1).on (dealing.par (tags bpar.cor _))))
      [hon (.opn 4 (rq 0)) (.bit true), adv (.inl (9, rq 0, lst, m 0)) (some false), adv (.inl (4, rq 0, lst, m 1)) (some false), hon (.get 4 (rq 0)) (.val none),
       adv (.inl (4, rq 0, lst, m 0)) (some true), hon (.get 4 (rq 0)) (.val (some 2110)), hon (.get 3 (rq 0)) (.val none)] := by
  runs

/-- The parties for verified sums with no cap, on a layer below that admits every sum. -/
theorem uncapped_sums :
    let yes : Res _ (BB Nat (Mac.Vs.Au Nat 1 Int)) Unit Unit := ⟨Unit, .pure (), fun _ _ => .pure (.bit true, ()), fun _ _ => .pure ((), ())⟩
    Says (see id (Sum.getLeft? · |>.bind bit) ((Mac.Vs.partiesU bpar (fun _ _ => (2 : Int)) fun g _ _ => g).on (yes.par (tags bpar.cor _))))
      [hon (.opn 4 (rq 0)) (.bit true), adv (.inl (.inl (4, rq 0, 5, fun _ => 210))) (some false), adv (.inl (.inl (4, rq 0, 5, fun _ => 211))) (some true),
       adv (.inl (.inl (4, rq 0, 6, fun _ => 213))) (some true), hon (.get 4 (rq 0)) (.val (some 6))] := by
  steps [see, bit, Mac.Vs.partiesU, Mac.Vs.parties, Mac.Vs.Tst, checkEach, lookup, tags, bpar, rq, facts]

/-- A delivery to a corrupt party is refused with no call below, whatever its state. -/
theorem corrupt_receiver (s t) (r : Req Nat Nat Int Int) (e m) : Lss.paN (Pb := Nat) line bpar s (9, r, e) = .ret (false, s) ∧
    Mac.paN (Pb := Nat) line bpar 1 (3, t) (9, r, e, m) = .ret (false, (2, t)) ∧ (Mac.partiesU line bpar 1).net t (9, r, e, m) = .ret (false, t) := ⟨rfl, rfl, rfl⟩

end Frm.Test.LayBare
