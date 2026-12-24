import Frm.TestProg
import Frm.LssServe
import Frm.DlMacServe
import Frm.DlMacInst
import Frm.DlStd
/-! Tests of the honest networks that deliver opening shares, and of the dealer with Shamir polynomials. -/
namespace Frm.Test.LayServe
open Skel Skel.Prog Skel.Dist Comp Comp.Tests
open Frm.Lss (Par msum tags checkEach lookup who deal Vis.at Vis.fix Par.share Par.ent Par.list Par.Code Par.row Par.value)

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

/-- The network takes the opening share of party 4 from the tags and that of party 9 from its shares, delivers the list and returns the value
x₁ + 100 x₂ = 2110. Party 3 is outside the set and gets nothing. -/
theorem relay_tags : Says (Simu.on ⟨Unit, (), Lss.relayStep line bpar.cor (fun i r _ e => (i, r, e)) Unit Nat⟩
      (Lss.engine line bpar (Lss.dealt line bpar.cor 77 (.pure fun k => some fun _ => k.1 + 4) src)))
    [hon (.opn 4 (rq 0)) (.bit true), hon (.get 4 (rq 0)) (.val none), adv (.inl (rq 0, [4, 9])) (.inl 2110), hon (.get 4 (rq 0)) (.val (some 2110)),
     hon (.get 3 (rq 0)) (.val none), adv (.inr ()) (.inr 2)] := by
  steps [Simu.on, Lss.relayStep, Lss.peeks, Lss.shown, Lss.corShares, Lss.hand, honest, Par.list, Lss.engine, Lss.dealt, Lss.parties, Lss.onCall, Lss.onList,
    checkEach, lookup, who, tags, deal, src, bpar, rq, readAll, read1, Cache.keep, Cache.val, Vis.at, Vis.fix, Par.share, Par.ent, facts, code]

/-- A list holds 0 for an honest member that has sent nothing for the request, and so do shares that were not read or not shown. An adversary that
only reads passes its calls on. -/
theorem list_defaults : line.list bpar.cor [(4, rq 1, row4 0 0 5 0), (3, rq 0, row4 6 7 0 0)] (fun _ _ => 1) (rq 0) 4 = row4 0 0 0 0 ∧
    (∀ G : List Int → Rat, ((Lss.peeks (K := Int) id (fun b : Nat => if b = 1 then none else some (row4 b b b b)) [(1, 9), (2, 9)]).run
      (fun (_ : Unit) q => .pure (q.1, ())) ()).E (fun y => G [y.1 (1, 9) 0, y.1 (2, 9) 0, y.1 (3, 9) 0]) = G [0, 2, 0]) ∧
    Says (see id (Sum.map (Option.map (· 3)) id) ((Lss.reading _ _ _ _ _).on ((deal line (· == 9) 77).on src)))
      [adv (.inl (1, 9)) (.inl (some 0)), adv (.inl (1, 4)) (.inl none), adv (.inr ()) (.inr 0)] := by
  refine ⟨by simp [Par.list, lookup, bpar, rq, ext4, row4], fun G => by unfolds [Lss.peeks, row4], ?_⟩
  steps [Simu.on, see, Lss.reading, deal, src, Cache.val, Vis.at, Par.share, facts]

/-- The MAC values of prover i toward j, and the keys of the verifiers. -/
def macv (i j : Nat) (k : Fin 4) (t : Nat) : Int := 1000 * i + 100 * j + 10 * k + t
def keys : Mac.Keys Nat Int := fun j i t => 10 * j + i + 100 * t
local macro "relays" : tactic => `(tactic| steps [Simu.on, Mac.relay, Mac.posted, Mac.deliver, Mac.fromView, Mac.fromHoldings, Mac.holdings, honest, Mac.engine,
  Mac.parties, Mac.onCall, Mac.onList, Mac.MacOk, Mac.onM, Mac.onB, Mac.dealM, Mac.hold, Mac.full, Mac.Fix.at, Mac.Fix.keys, Mac.Fix.fix, Mac.dealer, Mac.dealerAt,
  Mac.oH, Mac.oA, Mac.held, Dl.plain, Dl.stdBorn, Std.stdSrc, checkEach, lookup, who, tags, src, bpar, rq, readAll, read1, Cache.keep, Cache.val, Par.share, Par.ent,
  facts, code, macv, keys, Prog.fail])

/-- With MACs, the network takes the messages of party 9 from the view of the dealing, and stops if no honest party is named. -/
theorem relay_view : Says ((Mac.relay line bpar.cor (Mac.fromView line (.inl .look)) fun a => inR (call a)).on
      (Mac.engine line bpar 1 1 (Mac.dealM line bpar.cor 77 (.pure keys) (fun k => some (fun _ => k.1 + 4, macv), none) src)))
    [hon (.opn 4 (rq 1)) (.bit true), hon (.opn 4 (rq 0)) (.bit true), stops (.inl (rq 0, [9])), adv (.inl (rq 0, [4, 9])) (.inl 2110),
     hon (.get 4 (rq 0)) (.val (some 2110)), adv (.inr ()) (.inr 4)] := by
  relays

/-- On the ordinary dealer, it takes them from what party 9 holds of the two slots, and stops if a slot has not been dealt. -/
theorem relay_holdings : Says ((Mac.relay line bpar.cor (Mac.fromHoldings line bpar.cor) fun a => inR (call a)).on
      (Mac.engine line bpar 1 1 (Mac.dealer line bpar.cor (.pure keys) (.pure (fun _ => 5, macv))
        (Dl.stdBorn (.pure (5 : Int)) (fun _ => 0) (fun k => .pure (k + 10)) (List.length (α := Nat)) 2))))
    [adv (.inr (.new 0 [4, 9])) (.inr (.inr true)), stops (.inl (rq 0, [4, 9])), adv (.inr (.new 1 [4, 9])) (.inr (.inr true)),
     adv (.inr (.hand 0 4)) (.inr (.inr true)), adv (.inr (.hand 1 4)) (.inr (.inr true)), hon (.opn 4 (rq 0)) (.bit true),
     adv (.inl (rq 0, [4, 9])) (.inl 1515), hon (.get 4 (rq 0)) (.val (some 1515))] := by
  relays

/-- The posted message is that of the sender and request named, with its MAC values, and each receiver gets the values toward it. -/
theorem posted_delivered :
    let m (c : Int) : Mac.Tri Nat Unit Int := fun j _ _ => c + j
    let T : List (Nat × Mac.Msg Nat Unit Nat Int Int) := [(4, rq 0, fun _ => 1, none), (3, rq 0, fun _ => 2, some (m 20)), (4, rq 1, fun _ => 3, some (m 30)),
      (4, rq 0, fun _ => 4, some (m 40))]
    ((Mac.posted T 4 (rq 0)).map fun x => (x.1 (), x.2 0 () 0)) = some (4, 40) ∧ Mac.posted T 5 (rq 0) = none ∧
      ((Mac.deliver (A' := Unit) (C' := Unit) (rq 0) (fun j => (fun _ => j, m (10 * j))) [3, 4]).run (fun (l : List Int) q => .pure (.inl true, match q with
        | .inl q => [↑q.1, q.2.2.1 9 (), q.2.2.2 9 () 0] ++ l
        | _ => l)) []).atoms = [(((), [3, 9, 93, 4, 9, 94]), 1)] := by
  refine ⟨by simp [Mac.posted, rq], by simp [Mac.posted], by decide +kernel⟩

/-- The messages of a member come from the choices for its own committee. -/
theorem view_committee (G : List Int → Rat) : ((Mac.fromView (C := Unit) line () (rq 0)).run
    (fun (_ : Unit) _ => .pure (.inl (some (fun k => (fun _ => k.2 + 1, fun i j _ _ => 100 * k.2 + 10 * i + j), keys)), ())) ()).E
      (fun y => G [(y.1 13).1 1, (y.1 13).2 4 0 0]) = G [404, 23634] := by
  unfolds [Mac.fromView, rq, Par.row, msum, List.range_succ, facts, line]

/-- With degree 2 and one coordinate, where all coefficients are 2 and all keys 3: the share of 5 at the point 2 is 5 + 2 · 2 + 2 · 4, and keys and
values β have one coordinate. -/
theorem shamir_dealer (G) : ((script [.inr (.inr (.give 2)), .inl (.inl (2, 0)), .inl (.inr 2)]).out
      (see (Sum.elim (fun o => (o.map fun x => [x.2.1 2, x.2.2.1 1 2 0, x.2.2.2 1 1 0, x.2.2.2 1 1 1]).getD []) fun a => [a 1 0, a 1 1]) (fun _ => ())
        (Mac.shamirDealer 2 1 (fun i : Nat => (i : Rat)) (fun _ => false) [1, 2] [3] [(2 : Rat)] (Dl.stdBorn (.pure 5) (fun _ => ()) .pure (fun _ => ()) 0))).sys).E G =
    G [.inr (), .inl [17, 53, 2, 0], .inl [3, 0]] := by
  unfolds [Mac.shamirDealer, Mac.oH, Mac.oA, Mac.held, Dl.plain, Dl.stdBorn, Std.stdSrc, Mac.keyLaw, Mac.betaLaw, Mac.dealLaw, Lss.coins, prodF, iid, setAt,
    E_one, Lss.shamir, Par.row, msum, List.range_succ]
  exact congrArg G (by decide +kernel)

end Frm.Test.LayServe
