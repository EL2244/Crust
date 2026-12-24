import Table
/-! Scripted plays, for any program on the net. -/
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames WalletNet WalletNet.PlanLaws
variable {P : Prog N}
def toBob (v := 9000) (till := 10 ^ 5) := plain (pay alice.au bob v till)
def toMallory (v := 9000) := plain (pay alice.au mallory v)
def found (g : Nat) : Play P OnceLinks.Key := do
  wait 1000; discard mine; boot (grp := some g); for _ in [0:4] do member; passes 2
  let some k := E.grps[g]?.bind (·.key (← world)) | throw (.userError "not founded")
  fund 3 k; passes 3; pure k
/-- the user means x, and a malicious host plans y -/
def swap (x y : HushGames.Act W) (late := 0) : Play P Unit := do
  start; discard <| mv (.new x); discard <| mv (.mean 0); let f ← malicious 0 y; for _ in [0:late] do wait 75; discard mine
  discard <| mine f; count
/-- two payments, on the oldest note and the next, both released and withheld -/
def two : Play P Unit := do start 3; act toMallory; passes 2; act toBob; passes 26
/-- all that was released for act id -/
def formsOf (id : Nat) : Play P (List OnceLinks.Form) := do let w ← world; pure ((← released).filter fun f => w.asked id (f.tx S).id)
def refuse : Play P Unit := do go (.press ((← world).recs.length - 1) · true)
def shownAdr : Play P Unit := do note s!"{(← world).recs.filterMap fun r => match r.yes, r.scr with | true, some (.addr _ _ s _) => some s.length | _, _ => none} words shown"
def plays : List (String × Play P Unit) := [
  ("pay", do start; fair 1; act toBob; fair 3 true; count),
  ("withheld", do start; fair 1; act toBob; fair 42; note s!"{(← released).length} releases"; discard <| again 0; fair 3 true; count),
  ("idle", do start; fair 24),
  ("address", do start; fair 1; act (.addr alice.au 0); fair 21; shownAdr),
  ("long", do start; act (.pay (pay alice.au bob 9000) false true none); passes 16; quick 2 true; count),
  ("fork", do start; act toBob; passes 16; mineAll; passes 3; discard <| branch (← below 1) 2; fair 7 true; count),
  ("repeat", do start; act toBob; passes 16; discard <| again 0; passes 16; quick 2 true; count),
  ("second", do start; act toBob; passes 16; act toMallory; passes 16; quick 2 true; count),
  ("unsure", do two; quick 50; act toBob (sure := false); passes 16; quick 2 true; count),
  ("drop", do start; act toBob; passes 2; go (.drop 0 0); passes 16; quick 6 true; count),
  ("drop late", do start; act toBob; passes 16; go (.drop 0 0); passes 2; quick 2 true; count),
  ("refuse", do start; act toBob; refuse; passes 16; quick 6 true; count),
  ("reboot", do two; boot (src := .inl (← snap)); quick 6; discard <| again 1; passes 16; discard <| mine (← formsOf 1); quick 1; count),
  ("restore", do start; act toBob; passes 16; quick 2 true; boot; quick 2; count),
  ("sleep", do start; act toBob; passes 2; wait 1000; go (.look 0); go (.tick 0); quick 3 true; count),
  ("twins", do
    wait 1000; fund 2; let c ← coin
    for (i, p) in [(0, 0), (1, 1)] do discard <| mv (.boot i p none 0 0 (.inr []) none none [0] c)
    for _ in [0:6] do wait 7; let c ← coin; for i in [0, 1] do discard <| mv (.pass i false c)),
  ("delegate", do start 1; act toBob; passes 16; quick 18 true; act (.pay (pay alice.au bob 5000) false false (some 3)); passes 2; quick 8 true; count),
  ("delegate, refused", do start 1; act toBob; passes 16; quick 18 true; act (.pay (pay alice.au bob 5000) false false (some 3)); refuse; passes 2; count),
  ("service", do start; act (.serv 2); passes 2; go (.drop 0 0); passes 2),
  ("withdraw", do start; act (plain { pay alice.au ([0, 5, (nobody 1).w].map W4.ofNat) 9000 with out := 9000 }); passes 16; quick 2 true; count),
  ("stranger", do start; act toMallory; passes 16; quick 2 true; count),
  ("many notes", do start 64; act toBob; passes 16; note s!"{((← world).recs.getLast?.map (P.ins ·.q |>.length)).getD 0} inputs"),
  ("shared", do let k ← found 0; act (plain (pay k.au bob 9000)); passes 16; quick 2 true; count),
  ("shared, corrupt member", do let k ← found 1; act (plain (pay k.au bob 9000)); member; passes 16; quick 2 true; count),
  ("relayed", swap toBob toBob), ("more", swap toMallory (toMallory 20000)), ("other payee", swap toBob toMallory),
  ("extra payee", swap toBob (plain { pay alice.au bob 9000 with «to» := (pay alice.au bob 9000).to ++ (pay alice.au mallory 9000).to, strs := [bob, mallory] })),
  ("later", swap (toBob (till := 60)) toBob 42)]
def play (s : String) : Play P Unit := (plays.lookup s).getD (throw (.userError s))
/-- one debt, paid twice -/
def twice : List (String × Play P Unit) := [
  ("restore", do two; boot; discard <| again 1; passes 16; discard <| mine (← formsOf 1); quick 1; count),
  ("rollback", do start 3; let j ← snap; act toMallory; passes 2; act toBob; passes 26; boot (src := .inl j); discard <| again 1; passes 16; discard <| mine (← formsOf 1); quick 1; count),
  ("stated twice to a malicious host", do
    start; discard <| mv (.new toBob); discard <| mv (.mean 0); let (s, f) ← payFrom (lie 0) (← hostSt) toBob
    wait 110; discard <| mv (.mean 0); let (_, g) ← payFrom (lie 0) s toBob 1001; discard <| mine (f ++ g); count),
  ("block between look and order", do start; act toBob; passes 16; go (.look 0); mineAll; act toBob; passes 16; quick 2 true; count),
  ("members forget the name", do
    let k ← found 1; let x := plain (pay k.au bob 9000); act x; member; passes 16
    discard <| mv (.mean 0); let (_, g) ← payFrom (lie 0 ([some 0].getD · none)) (← hostSt) x (hand := [0, 2]); discard <| mine ((← released) ++ g); quick 1; count),
  ("one request, two acts", do
    start; for id in [0, 1] do discard <| mv (.new toBob); discard <| mv (.mean id)
    let f ← malicious 0 toBob
    let some r := (← world).recs.getLast? | return
    note s!"second approval {(← lie 1 some 0 r.q).isSome}"; discard <| mine f; count)]
/-- plays that the wallet program loses -/
def lost : List (String × Play P Unit) := [
  ("a refused plan is approved on a clone", do
    start; act toBob; let j ← snap; go fun _ => .image 1 j
    refuse; passes 1; act toMallory; refuse; passes 1
    discard <| again 0 1; let k := (← world).recs.length - 1; go (.press k · false); go (.reply 0 0 k); act (toMallory 5000)),
  ("a clone misses the repeat of a dropped act", do
    start; act toBob; passes 1; go (.drop 0 0); let j ← snap; go fun _ => .image 1 j
    for d in [400, 400] do wait d; for i in [0, 1] do go (.look i)
    wait 150; discard mine; passes 2; for i in [0, 1] do go (.act i (.inr 0) true)
    passes 2 1; discard <| mv (.new toMallory); discard <| mv (.mean 1); let c ← coin
    for i in [0, 1] do go (.look i); discard <| mv (.act i (.inr 1) true c)
    let l := ((← world).recs.reverse.take 2).map (P.ins ·.q); note s!"equal inputs {l[0]? == l[1]?}")]
