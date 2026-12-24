import Frm.TestProg
import Frm.LssTagWhole
/-! Tests of MAC openings under the ordinary dealer and of openings on replicated shares, all coins drawn from one-element lists. -/
namespace Frm.Test.LayOpen
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Mac
open Frm.Lss (Par shamir msum ksum tags checkEach lookup who getLog drawStep)

abbrev F := ZP 7
/-- The resource R with its answers read through f and g. -/
@[reducible] def see {H B A C B' C' : Type} (f : B → B') (g : C → C') (R : Res H B A C) : Res H B' A C' :=
  ⟨R.σ, R.init, fun s q => (R.hon s q).map fun r => (f r.1, r.2), fun s q => (R.adv s q).map fun r => (g r.1, r.2)⟩
/-- Party 1 is corrupt. The points are 1 and 2, and the key is 1. -/
def bpar : BoxPar (Fin 2) F F := ⟨(· == 1), fun _ => True, fun _ _ => True, 0⟩
def pt (i : Fin 2) : F := if i = 0 then 1 else 2
noncomputable abbrev born := Dl.stdBorn (Pt := Fin 2) (.pure (1 : F)) (fun _ => ()) .pure (fun _ => ()) 0
def rq : Req (Fin 2) Unit F F := ⟨(), [0, 1], [0], (· 0)⟩
/-- The opening shares a and b, and the MAC values c and d in the two coordinates. -/
def lst (a b c d : F) : Dlv (Fin 2) (Fin 2) Unit F F :=
  (0, rq, fun j k => if j = k then (if j = 0 then a else b) else 0, fun _ _ t => if t = 0 then c else if t = 1 then d else 6)
def seen : Mac.EC (Fin 2) (Fin 2) Unit F F (Peek (Fin 2) (Fin 2) F F ⊕ Unit ⊕ Bool) → List F
  | .inl b => [if b then 1 else 0]
  | .inr (.inl (.inl (some (a, some h)))) => [a 0 1, a 0 2, h.1 1, h.2.2 0 0 1, h.2.2 0 0 2]
  | _ => []
private theorem code (inv bad) (e : Fin 2 → Fin 2 → F) :
    let S := shamir (fun _ => 0) (fun _ => 1) pt inv bad
    ((∃ v, S.Code 0 [0, 1] e v) ↔ True) ∧ S.value 0 [0, 1] e = 2 * e 0 0 - e 1 1 := by
  intro S
  have k (v) : S.Code 0 [0, 1] e v ↔ ∃ ρ : Nat → F, e 0 0 = 1 * v + (1 ^ 1 * ρ 0 + 0) ∧ e 1 1 = 1 * v + (2 ^ 1 * ρ 0 + 0) := by
    simp only [Par.Code, S, shamir, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; rfl
  have h : ∃ v, S.Code 0 [0, 1] e v := ⟨2 * e 0 0 - e 1 1, (k _).2 ⟨fun _ => e 1 1 - e 0 0, by grind, by grind⟩⟩
  refine ⟨iff_true_intro h, ?_⟩
  obtain ⟨ρ, a, b⟩ := (k _).1 (Classical.choose_spec h)
  rw [Par.value, dif_pos h]; grind
private theorem ext2 {f g : Fin 2 → F} : f = g ↔ f 0 = g 0 ∧ f 1 = g 1 := ⟨fun h => by simp [h], fun ⟨a, b⟩ => funext fun | 0 => a | 1 => b⟩
private theorem parts (inv bad i) :
    let S := shamir (fun _ => 0) (fun _ => 1) pt inv bad
    S.com i = 0 ∧ S.rows i = [i] ∧ (∀ (x : F) ρ, S.row 0 x ρ i = x + pt i * ρ 0) ∧ S.ell 0 i = 1 + pt i * Lss.coef inv (bad 0) 0 :=
  ⟨rfl, rfl, fun x ρ => show 1 * x + (pt i ^ 1 * ρ 0 + 0) = _ by grind, show 1 + (pt i ^ 1 * Lss.coef inv (bad 0) 0 + 0) = _ by grind⟩

/-- With degree 1 and two coordinates, party 0 accepts the shares a and b with the MAC values c, refuses another value in the second coordinate, and
gets the key. -/
def calls (a b c : F) : List ((BH (Fin 2) Unit F F ⊕ Mac.EA (Fin 2) (Fin 2) Unit F F ((Nat × Fin 2) ⊕ Std.SA (Fin 2))) × Option (BB Unit F ⊕ List F)) :=
  [adv (.inr (.inl (.inr (.give 0)))) [], adv (.inr (.inl (.inl (0, 1)))) [3, 0, b, 2, 0], hon (.opn 0 rq) (.bit true), adv (.inl (lst a b c (c + 1))) [0],
   adv (.inl (lst a b c c)) [1], hon (.get 0 rq) (.val (some 1))]
local macro "walks" : tactic => `(tactic| (
  dsimp only [Says, Res.sys, Proto.on, Simu.on, Res.par, calls, see, openings, simOpenings, uncapped, partiesU, shamirDealer, Simu.comp, Simu.left, Simu.right, dealSim,
    dealSimAt, sim, box, tags, Std.stdSrc, List.cons_append, List.nil_append]
  refine ⟨_, fun G => by unfolds [keyLaw, prodF, iid, E_one]; rfl, ?_⟩
  repeat first
    | exact True.intro
    | refine ⟨_, fun G => by unfolds [seen, born, onCall, onList, MacOk, onB, oH, oA, held, Dl.plain, Dl.stdBorn, keyLaw, betaLaw, dealLaw, Lss.coins, prodF, iid, setAt, E_one,
        drawStep, oS, Mac.seen, Mac.hold, step, SimOk, sent, visE, visM, Fix.at, Fix.keys, getLog, BSt.Asked, checkEach, lookup, who, bpar, rq, lst, readAll, read1,
        Cache.keep, Cache.val, Par.share, Par.ent, code, parts, ext2, Nat.forall_lt_succ_right]; rfl, ?_⟩
    | refine And.intro (fun G => by unfolds [lst, step, Prog.fail]) ?_))

/-- The shares of 1 on the line 1 + 2 t are 3 and 5, and the MAC value of 5 under the key 3 and β = 2 is 3. -/
theorem openings_run : Says (see id seen (openings 1 2 pt bpar [0, 1] [3] [2] born Unit)) (calls 3 5 3) := by
  walks
/-- The simulator shows party 1 the share 4 of 0, fits the share 6 of party 0 to the key, accepts the MAC value 2 that it chose, and stops at its cap of
three deliveries. -/
theorem simOpenings_run : Says (see id seen ((simOpenings 1 2 pt bpar [0, 1] [3] [2] born Unit 3).on ((box bpar).on (Std.stdSrc (.pure 1) (fun _ => ()) .pure (fun _ => ()) 0))))
    (calls 6 4 2 ++ [adv (.inl (lst 6 4 2 2)) [1], stops (.inl (lst 6 4 2 2))]) := by
  walks

/-- The key 7 has three summands with the coins 2, party 1 holds the first and the last, there are no slots, and the one tag is 0. -/
theorem repOpens_run : Says (see id (fun | .inr (.inl (.inl (some y))) => [y 0, y 1, y 2] | .inr (.inl (.inr (.inr b))) => [b.toNat] | .inr (.inr (.key (some k))) => [k.2.val] | _ => [])
      (Tag.repOpens Int Unit 0 3 (fun t => [t]) (⟨(· == 1), fun _ => True, fun _ _ => True, 0⟩ : BoxPar Nat Int Int) (.pure 2) (.pure 7) (fun _ => ()) fun _ => ()))
    [adv (.inr (.inl (.inr (.give 0)))) [1], adv (.inr (.inl (.inl (0, 1)))) [3, 0, 2], adv (.inr (.inl (.inr (.new 0 [1])))) [0],
     adv (.inr (.inr (.key (0, 1, (⟨(), [], [], fun _ => 0⟩, fun _ => 0), 0)))) [0]] := by
  steps [see, Tag.repOpens, Tag.withMacs, Lss.parties, Dl.dealerG, Dl.dealerAt, Dl.gA, Dl.ensure, Dl.plain, Dl.stdBorn, Std.stdSrc, Lss.coins, Lss.replicated, Par.row,
    msum, List.range_succ, Tag.mA, Sum.draw, Tag.Tab.at, E_one, show List.finRange 1 = [0] from rfl]

/-- A tag on an opening share is the key times the share plus the value that is dealt for the request. -/
theorem opens_run (G : List (Option F) → Rat) :
    let Y : Src (Fin 2) Unit (Fin 2 → F) Unit Unit := ⟨Unit, .pure (), fun _ _ => .pure (some ((), fun _ => 4), ()), fun _ _ => .pure ((), ())⟩
    let u : List (Fin 1 → Fin 2 → F) := [fun _ _ => 1, fun _ _ => 2]
    ((script [.inl (.opn 0 rq), .inr (.inr (.inr (.tag 0 1 0))), .inr (.inr (.inr (.key (0, 1, rq, 0))))]).out
      (Tag.opens (S := shamir (fun _ => 0) (fun _ => 1) pt pt fun _ => []) (B := bpar) [0, 1] [3] u (fun _ => True) Y).sys).E (fun l => G (l.map fun
        | .inr (.inr (.inr (.tag (some t)))) => some (t 0 0)
        | .inr (.inr (.inr (.key (some k)))) => some (k.2 0 0)
        | _ => none)) = (unif u).E fun b => G [none, some (3 * 4 + b 0 0), some (b 0 0)] := by
  unfolds [Tag.opens, Tag.withMacs, Tag.pass, Tag.mH, Tag.mA, Tag.nth, Tag.cnt, Tag.Tab.at, Tag.linear, Sum.draw, Lss.partiesV, Lss.paH, Lss.onCall, who, keyLaw, prodF,
    iid, setAt, E_one, bpar, rq, readAll, read1, Cache.keep, Cache.val]
  exact E_congr _ fun b => congrArg (fun x => G [none, some x, _]) (congrArg (3 * · + b 0 0) (by simp [Par.ent, parts, Cache.val, put]))

end Frm.Test.LayOpen
