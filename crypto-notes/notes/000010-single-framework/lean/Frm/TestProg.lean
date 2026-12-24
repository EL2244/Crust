import Frm.TestBox
import Frm.Game
/-! Tests of the ideal execution, the parties' protocol, the scheme as an oracle and the forgery games on a small program. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests

theorem E_one {α : Type} (y : α) (f) : (unif [y]).E f = f y := by simp [E, unif]; grind
/-- Party i holds the records g below i, with public data g + 1 and value 10 g + 3. -/
def still : Src Nat Nat Nat Unit Nat :=
  ⟨Unit, .pure (), fun _ q => .pure (if q.2 < q.1 then some (q.2 + 1, 10 * q.2 + 3) else none, ()), fun _ _ => .pure (0, ())⟩
def pol : Pol Nat := ⟨(· == 9), (· = [3, 4, 9])⟩
/-- Slot a reads the records 0 and a and opens three values. Slot 2 has a set that is not allowed, and slot 5 has none for its data. -/
def prg (once : Bool) : Prg Nat Nat Nat Nat Nat Nat Nat Nat where
  once := once
  G a := [0, a]
  W a p := if p = (if a = 5 then [] else [1, a + 1]) then some (if a = 2 then [3, 4, 5] else [3, 4, 9]) else none
  next a _ m vs := match vs with
    | [] => .ask m fun y => .ret (some fun v => v 0 + y)
    | [x] => .ret (some fun v => v a + x + m + v 4)
    | [x, y] => .ret (some fun _ => 2 * x + y)
    | _ => .ret none
  o0 := 55

theorem approvals : honest pol.cor [3, 9, 4] = [3, 4] ∧
    (pol.Signed true [(3, 8, none), (4, 8, some [3, 4, 9])] 8 ∧ ¬ pol.Signed true [(3, 8, none), (4, 8, some [3, 4])] 8 ∧
      ¬ pol.Signed true [(3, 8, none), (4, 6, none), (9, 8, none)] 8) ∧
    pol.Signed false [(4, 8, none)] 8 ∧ ¬ pol.Signed false [(9, 8, none), (5, 8, none), (3, 6, none), (4, 8, some [])] 8 := by
  simp [honest, pol, Pol.Signed, Pol.Gate, Approved]

/-- A one-time slot binds once, to an input that all honest members approved, and then opens the values in order. -/
theorem exec_once : Says (ideal (prg true) pol 77 [7] still)
    [hon (.key 0) (.key none), adv (.inl (.bind 1 8)) (.inl (.bit false)), hon (.key 3) (.key (some 1)), hon (.hash 2) (.y 7),
     adv (.inl (.hold 3 0)) (.inl (.pub (some 1))), adv (.inl (.hold 1 1)) (.inl (.pub none)), adv (.inl (.hold 3 1)) (.inl (.pub (some 2))),
     adv (.inl (.bind 1 8)) (.inl (.bit false)), hon (.approve (3, 8, none)) .unit, adv (.inl (.bind 1 8)) (.inl (.bit false)),
     hon (.approve (4, 8, none)) .unit, adv (.inl .appr) (.inl (.appr [(4, 8, none), (3, 8, none)])),
     adv (.inl (.opn 1 8)) (.inl (.val none)), adv (.inl (.bind 1 6)) (.inl (.bit false)), adv (.inl (.bind 1 8)) (.inl (.bit true)),
     adv (.inl (.bind 1 8)) (.inl (.bit false)), hon (.approve (3, 6, none)) .unit, hon (.approve (4, 6, none)) .unit,
     adv (.inl (.bind 1 6)) (.inl (.bit false)), adv (.inl (.opn 1 6)) (.inl (.val (some 10))), adv (.inl (.opn 1 6)) (.inl (.val (some 108))),
     adv (.inl (.opn 1 8)) (.inl (.val (some 128))), adv (.inl (.opn 1 8)) (.inl (.val none)), adv (.inl (.opn 1 8)) (.inl (.val none)),
     adv (.inl (.bind 1 8)) (.inl (.bit false))] := by
  steps [ideal, exec, oracle, lazy, look, E_one, still, pol, prg, read1, Cache.keep, Cache.val, pubs, ESt.Ready, Prg.name, HP.prog,
    Pol.Signed, Pol.Gate, Approved]

/-- A slot binds only if it has a set and one honest party holds all its records. A reusable slot serves each approved input. -/
theorem exec_many : Says (ideal (prg false) pol 77 [7] still)
    [hon (.approve (4, 8, none)) .unit, adv (.inl (.hold 9 0)) (.inl (.pub (some 1))), adv (.inl (.hold 9 3)) (.inl (.pub (some 4))),
     adv (.inl (.bind 3 8)) (.inl (.bit false)), adv (.inl (.hold 3 0)) (.inl (.pub (some 1))), adv (.inl (.hold 3 3)) (.inl (.pub none)),
     adv (.inl (.hold 4 3)) (.inl (.pub (some 4))), adv (.inl (.bind 3 8)) (.inl (.bit false)), hon (.key 4) (.key (some 1)),
     adv (.inl (.bind 3 8)) (.inl (.bit false)), adv (.inl (.hold 4 0)) (.inl (.pub (some 1))), adv (.inl (.bind 3 8)) (.inl (.bit true)),
     adv (.inl (.bind 3 6)) (.inl (.bit false)), hon (.approve (3, 6, none)) .unit, adv (.inl (.opn 3 6)) (.inl (.val none)),
     adv (.inl (.bind 3 6)) (.inl (.bit true)), adv (.inl (.opn 3 6)) (.inl (.val (some 10))), adv (.inl (.opn 3 8)) (.inl (.val (some 10))),
     adv (.inl (.opn 3 6)) (.inl (.val (some 126))), adv (.inl (.opn 3 8)) (.inl (.val (some 128))),
     adv (.inl (.hold 6 0)) (.inl (.pub (some 1))), adv (.inl (.hold 6 5)) (.inl (.pub (some 6))), adv (.inl (.bind 5 8)) (.inl (.bit false))] := by
  steps [ideal, exec, oracle, lazy, look, E_one, still, pol, prg, read1, Cache.keep, Cache.val, pubs, ESt.Ready, Prg.name, HP.prog,
    Pol.Signed, Pol.Gate, Approved, and_or_left, or_and_right, exists_or]

abbrev Rq := Req Nat (Lab Nat Nat) Nat Nat
def r0 (m : Nat) : Rq := ⟨(1, m, 0), [3, 4, 9], [], fun _ => 55⟩
def r1 (m : Nat) : Rq := ⟨(1, m, 1), [3, 4, 9], [0, 1], fun v => v 0 + 7⟩
def r2 (m : Nat) : Rq := ⟨(1, m, 2), [3, 4, 9], [0, 1], fun v => v 1 + 10 + m + v 4⟩
def r3 : Rq := ⟨(1, 8, 3), [3, 4, 9], [0, 1], fun _ => 128⟩
abbrev Line := (SH Nat Nat Nat ⊕ (Nat × Act Nat Nat) ⊕ (BN Nat (Lab Nat Nat) Nat Nat ⊕ Unit) ⊕ Nat) ×
  Option (SB Nat Nat ⊕ Unit ⊕ (BD Nat (Lab Nat Nat) Nat Nat ⊕ Nat) ⊕ Nat)
abbrev wake (i : Nat) (x : Act Nat Nat) : Line := adv (.inl (i, x)) (.inl ())
abbrev logs (l : List (Nat × Rq × Nat)) : Line := adv (.inr (.inl (.inl .log))) (.inr (.inl (.inl (.log l))))
abbrev lets (i : Nat) (r : Rq) : Line := adv (.inr (.inl (.inl (.allow i r)))) (.inr (.inl (.inl (.bit true))))

/-- It takes every request and tells the adversary who made one. -/
def spy : Res (BH Nat (Lab Nat Nat) Nat Nat) (BB Nat Nat) Unit (List Nat) :=
  ⟨List Nat, .pure [], fun l q => .pure (match q with | .info _ g => (.pub (some (g + 1)), l) | .opn i _ => (.bit true, i :: l) | _ => (.val none, l)),
    fun l _ => .pure (l, l)⟩

/-- A party begins only if it is honest, in the allowed set of the slot, holds the records and approved the input. -/
theorem run_refuses : Says (scheme (prg true) pol [7] ((box par).on still))
    [hon (.key 0) (.key none), hon (.key 3) (.key (some 1)), hon (.hash 2) (.y 7), wake 3 (.begin 1 8), wake 3 (.next 1 8),
     hon (.approve (4, 8, none)) .unit, hon (.approve (3, 8, some [3, 4])) .unit, hon (.approve (3, 6, none)) .unit, wake 3 (.begin 1 8),
     hon (.approve (9, 8, none)) .unit, wake 9 (.begin 1 8), hon (.approve (6, 8, none)) .unit, wake 6 (.begin 1 8), wake 6 (.begin 5 8),
     wake 4 (.begin 2 8), wake 4 (.begin 4 8), logs [], wake 4 (.begin 1 8), logs [(4, r0 8, 55)]] ∧
    Says (scheme (prg true) pol [7] spy)
      [hon (.approve (9, 8, none)) .unit, adv (.inl (9, .begin 1 8)) (.inl ()), hon (.approve (6, 8, none)) .unit,
       adv (.inl (6, .begin 1 8)) (.inl ()), hon (.approve (4, 8, none)) .unit, adv (.inl (4, .begin 2 8)) (.inl ()),
       adv (.inl (4, .begin 1 8)) (.inl ()), adv (.inr (.inl ())) (.inr (.inl [4]))] := by
  constructor <;> steps [scheme, run, party, infos, opn, advance, box, readAll, oracle, still, pol, par, prg, read1, lazy, look, E_one, Cache.keep, Cache.val,
    Prg.name, Approved, r0, spy]

/-- On a one-time slot the echo comes first, each step waits for its delivery, and a second input is not begun. -/
theorem run_once : Says (scheme (prg true) pol [7] ((box par).on still))
    [hon (.approve (3, 8, none)) .unit, hon (.approve (3, 6, none)) .unit, hon (.approve (4, 8, some [3, 4, 9])) .unit,
     wake 3 (.begin 1 8), wake 3 (.begin 1 6), wake 3 (.next 1 8), wake 4 (.begin 1 8), logs [(4, r0 8, 55), (3, r0 8, 55)],
     lets 3 (r0 8), lets 4 (r0 8), wake 3 (.next 1 6), wake 3 (.begin 1 8), wake 3 (.next 1 8), wake 4 (.next 1 8),
     logs [(4, r1 8, 10), (3, r1 8, 10), (4, r0 8, 55), (3, r0 8, 55)], lets 3 (r1 8), lets 4 (r1 8), wake 3 (.next 1 8), wake 4 (.next 1 8),
     lets 3 (r2 8), lets 4 (r2 8), wake 3 (.next 1 8), wake 4 (.next 1 8), lets 3 r3, wake 3 (.next 1 8), wake 3 (.next 1 8), wake 3 (.begin 1 6),
     logs [(4, r3, 128), (3, r3, 128), (4, r2 8, 108), (3, r2 8, 108), (4, r1 8, 10), (3, r1 8, 10), (4, r0 8, 55), (3, r0 8, 55)]] := by
  steps [scheme, run, party, infos, opn, advance, box, readAll, oracle, still, pol, par, prg, read1, lazy, look, E_one, Cache.keep, Cache.val,
    Prg.name, Approved, HP.prog, BSt.Asked, r0, r1, r2, r3]

/-- On a reusable slot there is no echo, and each input has its own session. -/
theorem run_many : Says (scheme (prg false) pol [7] ((box par).on still))
    [hon (.approve (3, 8, none)) .unit, hon (.approve (3, 6, none)) .unit, hon (.approve (4, 6, none)) .unit, wake 3 (.begin 1 8),
     wake 3 (.begin 1 6), wake 3 (.begin 1 6), wake 4 (.begin 1 6), lets 3 (r1 6), wake 3 (.next 1 8), wake 3 (.next 1 6),
     logs [(3, r2 6, 106), (4, r1 6, 10), (3, r1 6, 10), (3, r1 8, 10)]] := by
  steps [scheme, run, party, infos, opn, advance, box, readAll, oracle, still, pol, par, prg, read1, lazy, look, E_one, Cache.keep, Cache.val,
    Prg.name, Approved, HP.prog, BSt.Asked, r1, r2]

/-- Honest callers, the adversary and the program call the same H, in the ideal execution and in the protocol. -/
theorem run_hash : (∀ G, ((script [.inl (.approve (3, 8, none)), .inr (.inl (.hold 3 0)), .inr (.inl (.hold 3 1)), .inr (.inl (.bind 1 8)),
      .inl (.hash 9), .inr (.inl (.opn 1 8)), .inl (.hash 8), .inr (.inr (.inr 9))]).out (ideal (prg false) pol 77 [3, 4] still).sys).E G =
    (unif [3, 4]).E fun a => (unif [3, 4]).E fun b => G [.inl .unit, .inr (.inl (.pub (some 1))), .inr (.inl (.pub (some 2))),
      .inr (.inl (.bit true)), .inl (.y a), .inr (.inl (.val (some (3 + b)))), .inl (.y b), .inr (.inr (.inr a))]) ∧
    ∀ G, ((script [.inl (.approve (3, 8, none)), .inl (.hash 9), .inr (.inl (3, .begin 1 8)), .inl (.hash 8), .inr (.inr (.inr 9)),
      .inr (.inr (.inl (.inl .log)))]).out (scheme (prg false) pol [3, 4] ((box par).on still)).sys).E G =
    (unif [3, 4]).E fun a => (unif [3, 4]).E fun b => G [.inl .unit, .inl (.y a), .inr (.inl ()), .inl (.y b), .inr (.inr (.inr a)),
      .inr (.inr (.inl (.inl (.log [(3, ⟨(1, 8, 1), [3, 4, 9], [0, 1], fun v => v 0 + b⟩, 3 + b)]))))] := by
  constructor
  · unfolds [ideal, exec, oracle, lazy, look, still, pol, prg, read1, Cache.keep, Cache.val, pubs, ESt.Ready, Prg.name, HP.prog, Pol.Signed,
      Pol.Gate, Approved]
  · unfolds [scheme, run, party, infos, opn, advance, box, readAll, oracle, still, pol, par, prg, read1, lazy, look, Cache.keep, Cache.val,
      Prg.name, Approved, HP.prog]

/-- The key is 5, the public key 6, and the output on m is the key, m and H(m). -/
def alg : Alg Nat Nat Nat (Nat × Nat × Nat) Nat Nat := ⟨.pure 5, (· + 1), fun k m => .ask m fun y => .ret (k, m, y)⟩

/-- The scheme as an oracle answers on accepted inputs and stops on others. -/
theorem alg_res : Says (alg.res pol true [7])
    [hon (.key 3) (.key none), adv .pub (.pub 6), adv (.give 3) .unit, adv (.give 4) .unit, hon (.key 3) (.key (some 6)), hon (.key 5) (.key none),
     stops (.eval 8), hon (.approve (3, 8, none)) .unit, stops (.eval 8), hon (.approve (4, 8, none)) .unit,
     adv .appr (.appr [(4, 8, none), (3, 8, none)]), stops (.eval 6), adv (.eval 8) (.out (5, 8, 7)), adv (.eval 8) (.out (5, 8, 7)),
     hon (.key 4) (.key (some 6)), hon (.hash 1) (.y 7), adv (.hash 1) (.y 7), adv .appr (.appr [(4, 8, none), (3, 8, none)])] ∧
    Says (alg.res pol false [7]) [stops (.eval 8), hon (.approve (3, 8, none)) .unit, adv (.eval 8) (.out (5, 8, 7))] := by
  constructor <;> steps [Alg.res, alg, pol, lazy, look, E_one, Pol.Signed, Pol.Gate, Approved]

/-- Honest parties, the adversary and the algorithm call the same H. -/
theorem alg_hash (G) : ((script [.inl (.approve (3, 8, none)), .inl (.hash 1), .inr (.hash 1), .inr (.hash 2), .inl (.hash 2), .inr (.eval 8),
      .inr (.hash 8), .inr (.eval 8)]).out (alg.res pol false [3, 4]).sys).E G =
    (unif [3, 4]).E fun a => (unif [3, 4]).E fun b => (unif [3, 4]).E fun c =>
      G [.inl .unit, .inl (.y a), .inr (.y a), .inr (.y b), .inl (.y b), .inr (.out (5, 8, c)), .inr (.y c), .inr (.out (5, 8, c))] := by
  unfolds [Alg.res, alg, pol, lazy, look, Pol.Signed, Pol.Gate, Approved]

/-- It accepts (k, m', y) on m if k + 1 is the public key, m' ≤ m and y = H(m'). -/
def vf (p m : Nat) (o : Nat × Nat × Nat) : Prog Nat Nat Bool := .ask o.2.1 fun y => .ret (o.1 + 1 == p && o.2.1 ≤ m && y == o.2.2)

/-- A forgery counts if the named party has the key, the verifier accepts with the same H, and the input is not accepted. -/
theorem forge_values :
    let T (i m : Nat) : Prog (SH Nat Nat Nat ⊕ FA Nat Nat Nat) (SB Nat Nat ⊕ FC Nat Nat Nat (Nat × Nat × Nat) Nat) (Nat × Nat × Nat × Nat × Nat) :=
      .ask (.inr (.give 3)) fun _ => .ask (.inl (.approve (3, 8, none))) fun _ => .ask (.inl (.approve (3, 10, none))) fun _ =>
        .ask (.inr (.eval 8)) fun a => match a with | .inr (.out o) => .ret (i, m, o) | _ => Prog.fail
    let R := alg.res pol false [3, 4]
    forge pol false vf R (T 3 9) = 1 ∧ forge pol false vf R (T 3 8) = 0 ∧ forge pol false vf R (T 3 10) = 0 ∧ forge pol true vf R (T 3 8) = 1 ∧
      forge pol false vf R (T 4 9) = 0 ∧ forge pol false vf R (T 3 7) = 0 := by
  unfolds [forge, game, note, viaHash, vf, Alg.res, alg, pol, lazy, look, Pol.Signed, Pol.Gate, Approved]
  decide +kernel

theorem cma_values :
    let B (m : Nat) (p : Nat) : Prog (Nat ⊕ Nat) (Nat ⊕ Nat × Nat × Nat) (Nat × Nat × Nat × Nat) :=
      .ask (.inr 8) fun a => .ask (.inr 10) fun _ => .ask (.inl 9) fun _ => match a with | .inr o => .ret (m, p - 1, o.2) | _ => Prog.fail
    cma alg vf [3, 4] (B 9) = 1 ∧ cma alg vf [3, 4] (B 8) = 0 ∧ cma alg vf [3, 4] (B 10) = 0 ∧ cma alg vf [3, 4] (B 7) = 0 ∧
      cma alg vf [3, 4] (fun _ => .ask (.inl 2) fun a => match a with | .inl y => .ret (2, 5, 2, y) | _ => Prog.fail) = 1 ∧
      cma alg vf [3, 4] (fun _ => .ret (2, 5, 2, 3)) = 1 / 2 := by
  unfolds [cma, vf, alg, lazy, look]
  decide +kernel

end Frm.Test
