import Frm.TestBox
import Frm.MacMixDef
/-! Tests of verified sums from MACs on sums, with and without openings mixed in. -/
namespace Frm.Test.LaySum
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Mac.Vs
open Frm.Lss (tags checkEach lookup drawStep)
open Frm.Sum (gbox GReq GH JC AllAsked Holds)

/-- Party i holds the records below its last digit. The t-th read of g gives the public data g + t and the value 10 g + t. -/
def src : Src Nat Nat Int Unit Nat :=
  ⟨Nat, .pure 0, fun t q => .pure (if q.2 < q.1 % 10 then some (q.2 + t, 10 * q.2 + t) else none, t + 1), fun t _ => .pure (t, t)⟩
/-- The resource R with its answers read through f and g. -/
@[reducible] def see {H B A C B' C' : Type} (f : B → B') (g : C → C') (R : Res H B A C) : Res H B' A C' :=
  ⟨R.σ, R.init, fun s q => (R.hon s q).map fun r => (f r.1, r.2), fun s q => (R.adv s q).map fun r => (g r.1, r.2)⟩
/-- Party 9 is corrupt, sets have three or more members, and requests name at most two records. -/
def bpar : BoxPar Nat Int Int := ⟨(· == 9), (3 ≤ ·.length), fun G _ => G.length ≤ 2, 77⟩
def rq (l : Nat) (W G : List Nat) : Req Nat Nat Int Int := ⟨l, W, G, fun v => v 1 + 100 * v 2⟩
/-- The keys that the adversary chooses, the keys that are drawn, and the values β. -/
def chosen : Al Nat Int := fun j t => j + t + 1
def drawn : Al Nat Int := fun j t => 10 * j + t
def beta : Be Nat Int 2 := fun g j t => 1000 * g + 10 * j + t
def two (a b : Int) : Fin 2 → Int | 0 => a | 1 => b
def au (y : Au Nat 2 Int) : List Int := [y.1, y.2 3 0, y.2 3 1, y.2 4 0, y.2 9 1]
/-- The adversary's answers as numbers. -/
def seen : AC Nat Int Nat Int Int Nat 2 → List Int
  | .inl (.inl b) | .inr (.inl (.inl (.inl (.bit b)))) => [b.toNat]
  | .inl (.inr o) => (o.map fun k => [k.1 0, k.1 1, k.2 1 0, k.2 2 1]).getD []
  | .inr (.inl (.inl (.inl (.log l)))) => l.flatMap fun x => [↑x.1, ↑x.2.1.lab.lab] ++ au x.2.2
  | .inr (.inl (.inl (.inr (.log l)))) => l.flatMap fun x => [x.1, x.2.r.lab.lab, x.2.gate.toNat, x.2.chk.length]
  | .inr (.inl (.inl (.inr (.val o)))) => (o.map au).getD []
  | .inr (.inl (.inr n)) => [n]
  | .inr (.inr l) => l.flatMap fun x => [x.1, x.2.lab]
abbrev Calls := List ((BH Nat Nat Int Int ⊕ AQ Nat Nat Int Int Unit 2) × Option (BB Nat Int ⊕ List Int))

private theorem lin (l W) : Lin Int [1, 2] (low 2 (rq l W [1, 2])).r.fn ∧ Lin Int [1, 2] (opnR Int 2 (rq l W [1, 2])).fn := by
  have k (a b c d r : Int) : a + r * b + 100 * (c + r * d) = a + 100 * c + r * (b + 100 * d) := by grind
  refine ⟨⟨fun a b r => Prod.ext (k ..) (funext fun j => funext fun t => k ..), fun a b h => ?_⟩,
    fun a b r => Prod.ext (k ..) (funext fun j => funext fun t => show 0 = 0 + r * 0 by omega), fun a b h => ?_⟩ <;>
    (simp only [low, opnR, rq, h 1 (by simp), h 2 (by simp)]; rfl)
private def val (a : Int) (m : Nat → Fin 2 → Int) : Au Nat 2 Int := (a, m)
private theorem parts : (∀ a m, (val a m).1 = a ∧ (val a m).2 = m) ∧ (∀ l W G, (rq l W G).lab = l ∧ (rq l W G).W = W ∧ (rq l W G).G = G ∧ ∀ w, (rq l W G).fn w = w 1 + 100 * w 2) ∧
    ∀ r : Req Nat Nat Int Int, ((low 2 r).r.lab = r ∧ (low 2 r).r.W = r.W ∧ (low 2 r).r.G = r.G ∧ (low 2 r).gate = false ∧ (low 2 r).chk = [] ∧
      ∀ v, (low 2 r).r.fn v = val (r.fn fun g => (v g).1) fun j t => r.fn fun g => (v g).2 j t) ∧ (opnR Int 2 r).lab = r ∧ (opnR Int 2 r).W = r.W ∧
      (opnR Int 2 r).G = r.G ∧ ∀ v, (opnR Int 2 r).fn v = val (r.fn fun g => (v g).1) fun _ _ => 0 :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩, fun _ => ⟨⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl, rfl, rfl, fun _ => rfl⟩⟩
private theorem same : (∀ r r' : Req Nat Nat Int Int, (low 2 r = low 2 r' ↔ r = r') ∧ (opnR Int 2 r = opnR Int 2 r' ↔ r = r')) ∧
    (∀ l l' W G, (rq l W G = rq l' W G ↔ l = l') ∧ (low 2 (rq l W G)).r ≠ opnR Int 2 (rq l' W G)) ∧
    (∀ x c (r : Req Nat Nat Int Int), ⟨x, c, true⟩ ≠ low 2 r) ∧ ∀ a b : Int, Mod.smul (self := selfMod) a b = a * b :=
  ⟨fun _ _ => ⟨⟨congrArg fun x => (GReq.r x).lab, congrArg _⟩, congrArg Req.lab, congrArg _⟩, fun _ _ W G => ⟨⟨congrArg Req.lab, congrArg (rq · W G)⟩,
    fun h => absurd (show (101 : Int) = 0 from congrArg (fun x => (Req.fn x fun _ => (0, fun _ _ => 1)).2 0 0) h) (by decide)⟩,
    fun _ _ _ h => Bool.noConfusion (congrArg GReq.gate h), fun _ _ => rfl⟩

/-- Values with MAC values add and scale in each place, and the source gives β + α x beside x. -/
theorem values : au ((auMod (K := Int)).add (Mod.smul (2 : Int) (auth drawn beta 1 5)) (auth chosen beta 2 7)) = [17, 4418, 4438, 4555, 5260] ∧
    Says (see (Option.map fun x => (x.1, au x.2)) id (macSrc drawn beta src))
      [hon (3, 5) none, hon (3, 2) (some (3, [21, 2660, 2682, 2880, 4002])), adv () 2] :=
  ⟨by decide +kernel, by steps [see, macSrc, src]⟩

/-- Below there are no openings, and the sums are those of requests among admitted sets. -/
theorem below : ¬ (lowB Int 2 bpar).Q [3, 4, 9] ∧ lowQ bpar (low 2 (rq 0 [3, 4, 9] [1])) ∧ ¬ lowQ bpar (low 2 (rq 0 [3, 4] [1])) ∧
    ¬ lowQ bpar { low 2 (rq 0 [3, 4, 9] [1]) with gate := true } := by
  simp +decide [lowB, lowQ, same, parts, bpar]

/-- A resource below that admits all parties but 5. It answers a call for record 0 or for the label 7 with the wrong kind of answer. -/
def lax : Res (GH Nat (Req Nat Nat Int Int) (Au Nat 2 Int) (Au Nat 2 Int)) (BB Nat (Au Nat 2 Int)) Unit Nat :=
  ⟨Nat, .pure 0, fun n q => .pure (match q with
    | .inl (.info _ g) => if g = 0 then .bit true else .pub (some g)
    | .inl (.opn i r) => if r.lab.lab = 7 then .pub none else .bit (i != 5)
    | .inl (.get _ r) => if r.lab.lab = 7 then .pub none else .val (some (r.fn fun g => (g, fun _ _ => 1)))
    | .inr (i, x) => if x.r.lab.lab = 7 then .pub none else .bit (i != 5), n + 1), fun n _ => .pure (n, n)⟩
def tagged : VA Int Int 2 ⊕ Nat ⊕ List (Nat × Req Nat Nat Int Int) → List Nat
  | .inr (.inr l) => l.flatMap fun x => [x.1, x.2.lab]
  | .inr (.inl n) => [n]
  | _ => []

/-- The parties refuse what the resource for openings refuses before they call the layer below, and tag only what it admits. -/
theorem parties_refuse : Says (see id tagged ((parties bpar 1 drawn beta).on (lax.par (tags bpar.cor _))))
    [hon (.opn 9 (rq 0 [3, 4, 9] [1])) (.bit false), hon (.opn 6 (rq 0 [3, 4, 9] [1])) (.bit false), hon (.opn 3 (rq 0 [3, 4] [1])) (.bit false),
     hon (.opn 3 (rq 0 [3, 4, 9] [0, 1, 2])) (.bit false), adv (.inr (.inl ())) [0], hon (.opn 5 (rq 0 [3, 5, 9] [1])) (.bit false),
     hon (.opn 3 (rq 7 [3, 5, 9] [1])) (.bit false), adv (.inr (.inr ())) [], hon (.opn 3 (rq 0 [3, 5, 9] [1])) (.bit true), adv (.inr (.inr ())) [3, 0],
     hon (.info 3 0) (.pub none), hon (.info 3 2) (.pub (some 2))] := by
  steps [see, tagged, parties, lax, tags, bpar, rq, low]

/-- With mixed requests, those with an even label run as sums. The others pass below if their maps are admitted, and leave no tag. -/
theorem partiesM_pass : Says (see id tagged ((partiesM (· % 2 == 0) bpar 1 drawn beta).on (lax.par (tags bpar.cor _))))
    [hon (.opn 3 (rq 1 [3, 4, 9] [0, 1, 2])) (.bit false), adv (.inr (.inl ())) [0], hon (.opn 9 (rq 1 [3] [1])) (.bit true), hon (.opn 5 (rq 1 [3] [1])) (.bit false),
     hon (.opn 3 (rq 7 [3] [1])) (.bit false), adv (.inr (.inr ())) [], hon (.get 3 (rq 1 [3] [1])) (.val (some 201)), hon (.get 3 (rq 7 [3] [1])) (.val none),
     hon (.opn 3 (rq 0 [3, 5, 9] [1])) (.bit true), adv (.inr (.inr ())) [3, 0], hon (.get 3 (rq 0 [3, 5, 9] [1])) (.val none), hon (.info 3 2) (.pub (some 2))] := by
  steps [see, tagged, partiesM, parties, lax, tags, bpar, rq, low, opnR, lookup]

/-- A verified sum of x₁ + 100 x₂ = 2110. The adversary sees the value with its MAC sums once all honest members have asked. A receiver that has
asked accepts the value with its own MAC sums and the tags of the others. The tenth delivery stops the system. -/
def sum : Calls :=
  let r := rq 0 [3, 4, 9] [1, 2]
  [adv (.inl (.inl (3, r, 2110, two 267330 269541))) [0], hon (.opn 3 r) (.bit true), adv (.inr (.inr ())) [3, 0],
   adv (.inr (.inl (.inl (.inr .log)))) [3, 0, 0, 0], adv (.inr (.inl (.inl (.inr (.look (low 2 r)))))) [],
   adv (.inl (.inl (3, r, 2110, two 267330 269541))) [0], hon (.opn 4 r) (.bit true),
   adv (.inr (.inl (.inl (.inr (.look (low 2 r)))))) [2110, 267330, 269541, 289440, 233401],
   adv (.inr (.inl (.inl (.inr (.look { low 2 r with gate := true }))))) [], adv (.inl (.inl (3, r, 2111, two 267330 269541))) [0],
   adv (.inl (.inl (3, r, 2110, two 267331 269541))) [0], adv (.inl (.inl (3, r, 2110, two 267330 269540))) [0],
   adv (.inl (.inl (4, r, 2110, two 267330 269541))) [0], adv (.inl (.inl (9, r, 2110, two 210090 210191))) [0], hon (.get 3 r) (.val none),
   adv (.inl (.inl (3, r, 2110, two 267330 269541))) [1], hon (.get 3 r) (.val (some 2110)), hon (.get 4 r) (.val none),
   adv (.inl (.inl (4, r, 2110, two 289440 291651))) [1], hon (.get 4 r) (.val (some 2110)), hon (.get 3 r) (.val (some 2110)),
   adv (.inl (.inr 9)) [10, 11, 1090, 2091], adv (.inl (.inr 4)) [], adv (.inr (.inl (.inr ()))) [4], stops (.inl (.inl (4, r, 2110, two 289440 291651)))]
/-- The MAC values toward honest receivers for x₁ = 10 and x₂ = 21, and β of the corrupt one. -/
def masked : Be Nat Int 2 := fun g j t => beta g j t + if j = 9 then 0 else drawn j t * (11 * g - 1)

local macro "real" : tactic => `(tactic| steps [see, seen, au, engine, engineM, mix, keyOf, partiesM, parties, Tst, gbox, box, BSt.Asked, AllAsked, GReq.Ok, Holds,
  lowB, highB, lowQ, macSrc, auth, tags, checkEach, lookup, src, bpar, readAll, read1, Cache.keep, Cache.val, lin, parts, same, two, chosen, drawn, beta,
  Fin.forall_fin_two, List.cons_append, List.nil_append])
local macro "ideal" : tactic => `(tactic| steps [Simu.on, see, seen, au, sim, simM, drawStep, stepM, step, view, opnE, Ad.W.looks, vlog, vlook, shown, Ad.vbox,
  Ad.W.mbox, Ad.W.Shown, Ad.All, box, BSt.Asked, src, bpar, readAll, read1, Cache.keep, Cache.val, parts, same, two, chosen, drawn, beta, masked, Prog.fail,
  Fin.forall_fin_two, List.cons_append, List.nil_append])

/-- The layer on the resource for sums gives these answers. -/
theorem engine_sum : Says (see id seen (engine bpar 9 chosen (.pure drawn) (.pure beta) fun α β => (gbox (lowB Int 2 bpar) (lowQ bpar)).on (macSrc α β src))) sum := by
  unfold sum; real
/-- The simulator on the resource for verified sums gives the same answers, and shows no openings below. -/
theorem sim_sum : Says (see id seen ((sim bpar.cor 9 chosen (.pure masked) Unit Nat).on ((Ad.vbox bpar).on src)))
    (sum ++ [adv (.inr (.inl (.inl (.inl .log)))) [], adv (.inr (.inl (.inl (.inl (.allow 3 (low 2 (rq 0 [3, 4, 9] [1, 2])).r))))) [0]]) := by
  unfold sum; ideal

/-- The view of the marked requests hides the others and releases none of them. -/
theorem view_run :
    let r := rq 1 [3, 4, 9] [1, 2]
    Says (Simu.on ⟨Unit, (), view (· == 0)⟩ ((Ad.W.mbox (· == 0) bpar).on src))
      [hon (.opn 3 r) (.bit true), hon (.opn 4 r) (.bit true), adv (.inl .log) (.inl (.log [])), adv (.inl (.look r)) (.inl (.val none)),
       adv (.inl (.allow 3 r)) (.inl (.bit false)), hon (.get 3 r) (.val none)] := by
  ideal

/-- An opening with the label 1 beside a sum with the label 0. The opening shows at the first request with no MAC values, leaves no tag, and is
released below. Neither request passes for the other kind. -/
def mixed : Calls :=
  let r := rq 1 [3, 4, 9] [1, 2]
  let r' := rq 0 [3, 4, 9] [1, 2]
  [hon (.opn 3 r) (.bit true), hon (.opn 3 r') (.bit true), adv (.inr (.inl (.inl (.inl .log)))) [3, 1, 2110, 0, 0, 0, 0],
   adv (.inr (.inl (.inl (.inr .log)))) [3, 0, 0, 0], adv (.inr (.inr ())) [3, 0], adv (.inr (.inl (.inl (.inl (.allow 3 (opnR Int 2 r)))))) [0],
   hon (.opn 4 r) (.bit true), hon (.opn 4 r') (.bit true),
   adv (.inr (.inl (.inl (.inl (.allow 3 (opnR Int 2 r')))))) [0], adv (.inr (.inl (.inl (.inr (.look (low 2 r)))))) [],
   adv (.inl (.inl (3, r, 2110, two 267330 269541))) [0], adv (.inl (.inl (3, r', 2110, two 0 0))) [0], hon (.get 3 r) (.val none), hon (.get 3 r') (.val none),
   adv (.inr (.inl (.inl (.inl (.allow 3 (opnR Int 2 r)))))) [1], hon (.get 3 r) (.val (some 2110)),
   adv (.inr (.inl (.inl (.inr (.look (low 2 r')))))) [2110, 267330, 269541, 289440, 233401],
   adv (.inl (.inl (3, r', 2110, two 267330 269541))) [1], hon (.get 3 r') (.val (some 2110)), adv (.inr (.inl (.inr ()))) [8],
   stops (.inl (.inl (3, r', 2110, two 267330 269541)))]

/-- The mixed layer gives these answers. -/
theorem engine_mixed : Says (see id seen (engineM (· == 0) bpar 3 chosen (.pure drawn) (.pure beta) fun α β =>
    (gbox (highB Int 2 bpar) (lowQ bpar)).on (macSrc α β src))) mixed := by
  unfold mixed; real
/-- Its simulator gives the same answers, and releases nothing for a request below that is no opening. -/
theorem sim_mixed : Says (see id seen ((simM (· == 0) bpar.cor 3 chosen (.pure masked) Unit Nat).on ((Ad.W.mbox (· == 0) bpar).on src)))
    (mixed ++ [adv (.inr (.inl (.inl (.inl (.allow 4 (low 2 (rq 1 [3, 4, 9] [1, 2])).r))))) [0]]) := by
  unfold mixed; ideal

end Frm.Test.LaySum
