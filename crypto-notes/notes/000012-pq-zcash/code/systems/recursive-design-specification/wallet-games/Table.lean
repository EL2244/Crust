import WalletProgram.StandardPrimitives
/-! The table on which the games are played: the settings, an honest miner, and the coalition's common sequences of moves. -/
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames WalletNet WalletNet.PlanLaws
instance : Prims := Standard.prims
/-- settings that std_run covers -/
def as := ["lgE=12", "C=4", "dI=25", "win=2", "D=8", "L=0", "lag=511", "own=0", "ts=1", "hd=13", "m=8", "two=0", "K=1024", "lanes=2", "lane=bytes", "pay=st"]
def bs := ["r=16", "strs=32", "ccap=4095", "prof=R", "feem=10", "fin=100", "lg=8,10,56"]
def cf0 : Conf := confOf (dial as) bs 0
def au1 : Auth := { ChainCircuits.box with au := fun o s => (solo o s (o.H 300 [s])).au o 4 }
def cf : Conf := { cf0 with au := au1 }
def b0 : Branch W := ⟨{ cf0.d.P with off := fun _ => false }, .sc, 0, 0, false, false, [], .z, 0, 0, 0, 0, fun _ => rfl⟩
def X : Xt := xOf cf0 b0
abbrev S := setup cf X
abbrev N := netW cf X
abbrev wallet (st := false) : Prog N := (linkK cf X st).prog
def o := cf.d.o
def seed (i : Nat) : W := hh "seed" [.ofNat i]
def key (p i : Nat) := OnceLinks.one S (seed p) i
/-- an address string of k, and a payment to it -/
def adr (k : OnceLinks.Key) (n := 0) : List W := let V := vsN 2; V.s.putA o (adrV o cf.d.P k.au k.vr (V.s.issue o (V.s.key o k.vr 0 0) (.ofNat n)) V)
def mintTo (k : OnceLinks.Key) (d v : Nat) : Lane.Out Nat := let n := (cf.tb.m.mint o cf.d.P k.au k.vr (d + 2 ^ 96, 0, .z, 0)).nt; ⟨1, v, d, (kOf (val o) n.rcm n.pk).toNat⟩
def pay (src : W) (s : List W) (v : Nat) (till := 10 ^ 5) (cap := 1000) : Pay W := { src, «to» := [(OnceLinks.fpOf S s, v, if s.length == 3 then [] else [.z, .z])], out := 0, cap, till, strs := [s] }
def plain (x : Pay W) : HushGames.Act W := .pay x false false none
def nobody (v : Nat) : Lane.Out Nat := TransparentLane.addr FixedLane.prim 2 2 0 v
/-- a valid block on c with these forms -/
def block (c : Chain N) (t : Nat) (fs : List OnceLinks.Form) (pay : Nat → Lane.Out Nat) (salt : String) : Option OnceLinks.Blk := do
  let s := OnceLinks.state S c; let P := cf.d.P; let L := TransparentLane.laneNet S.net o S.c
  let (a, bare) := fs.partition (·.y.isSome); let a := a.mergeSort fun x y => !o.lt (y.tx S).id (x.tx S).id
  let ks : Blk W := a.map (·.y.toList)
  let (lb, ms) ← TransparentLane.mine S.net o S.c s.2 s.1.n ((ks.heads o P).zip (a.map (·.sec))) (bare.filterMap (·.sec)) pay
  let l := ks.map (·, W4.z.bytes); let h := header P o (← (apply o P cf.d.hs s.1 ks (ms.map (mintCm o))).toOption) l ms
  pure (hxK ⟨tipOf c, c.length, salt, .ofNat (2 * t / 15), h.2, h.1, L.word lb⟩, printBlk P l ms, lb)

structure Sim (P : Prog N) where (w : World P := {}) (n : Nat := 0) (barred : Nat := 0) (ms : List (Move P) := []) (notes : List String := [])
abbrev Play (P : Prog N) := StateT (Sim P) IO
/-- three honest seeds, and two 2-of-3 accounts, the second with a corrupt member -/
def E : Env N := ⟨[seed 0, seed 1, seed 2], [⟨labelOf (seed 8), 2, [some 0, some 1, some 2]⟩, ⟨labelOf (seed 9), 2, [some 0, some 1, none]⟩]⟩
def alice := key 0 0
def bob := adr (key 1 0)
def mallory := adr (key 7 0)
variable {P : Prog N}
def coin : Play P W := modifyGet fun s => (hh "coin" [.ofNat s.n], { s with n := s.n + 1 })
def world : Play P (World P) := (·.w) <$> get
def note (s : String) : Play P Unit := modify fun z => { z with notes := z.notes ++ [s] }
/-- one move; false if the rules bar it -/
def mv (m : Move P) : Play P Bool := modifyGet fun s => match step E s.w m with
  | some w => (true, { s with w, ms := m :: s.ms }) | none => (false, { s with barred := s.barred + 1 })
def go (f : N.I → Move P) : Play P Unit := do discard <| mv (f (← coin))
def wait (d : Nat) : Play P Unit := discard <| mv (.wait d)
/-- mine on the chain with tip par (default: the best), taking these forms where they are valid; the new tip -/
def mine (fs : List OnceLinks.Form := []) (par : Option W := none) (pay := nobody) : Play P W := do
  let s ← get; let c := (par.bind s.w.chain).getD s.w.best
  let fs := fs.foldl (fun l f => if valid E s.w c f && l.all (fun g => (g.spends S).all (!(f.spends S).contains ·)) then l ++ [f] else l) []
  let some b := block c s.w.now fs pay (toString s.n) | throw (.userError "no block")
  unless ← mv (.mine (tipOf c) b (fs.flatMap (·.tb))) do throw (.userError "block refused")
  discard coin; pure (N.id b)
def released : Play P (List OnceLinks.Form) := do pure ((← world).forms.map (·.2))
def mineAll : Play P Unit := do discard <| mine (← released)
def passes (k : Nat) (i := 0) (d := 7) : Play P Unit := for _ in [0:k] do wait d; go (.pass i false)
/-- blocks at the pace that LIVE asks for, or quick ones; take: the miner takes what is released -/
def fair (n : Nat) (take := false) : Play P Unit := for _ in [0:n] do (if take then mineAll else discard mine); passes 11
def quick (n : Nat) (take := false) (i := 0) : Play P Unit := for _ in [0:n] do (if take then mineAll else discard mine); passes 2 i 38
/-- n blocks on par, with these forms in the first -/
def branch (par : W) (n : Nat) (fs : List OnceLinks.Form := []) : Play P W := do
  let mut t := par
  for k in [0:n] do wait 15; t ← mine (if k == 0 then fs else []) t
  pure t
def below (k : Nat) : Play P W := do pure (tipOf ((← world).best.drop k))
def boot (i := 0) (own := 0) (src : Nat ⊕ List Nat := .inr []) (grp : Option Nat := none) (ro : Option N.Ro := none) : Play P Unit := do
  go (.boot i own grp 0 0 src none ro (if grp.isSome then [0, 1, 2] else [0])); passes (if grp.isSome then 6 else 3) i
/-- n notes of 48,000 for k, then 18 empty blocks -/
def fund (n : Nat) (k := alice) : Play P Unit := do
  for j in [0:n + 18] do wait 75; discard <| mine (pay := if j < n then mintTo k j else nobody)
def start (n := 2) : Play P Unit := do wait 1000; fund n; boot
def act (a : HushGames.Act W) (i := 0) (sure := true) : Play P Unit := go (.act i (.inl a) sure)
def again (id : Nat) (i := 0) : Play P Bool := do mv (.act i (.inr id) false (← coin))
def snap : Play P Nat := do pure ((← world).snaps.length - 1)
/-- mined txids that an approval covers, on the best chain -/
def paid : Play P (List W) := do let w ← world; pure ((mined w.best).filter fun m => !(w.pressed m).isEmpty)
def count : Play P Unit := do note s!"{(← paid).length} mined"
/-! Hosts of the coalition run the same program outside the game. -/
abbrev Ans (P : Prog N) := Nat → P.Req → Play P (Option (P.Rep × HushGames.Sigs W))
/-- the device of a corrupt seed; an honest device, asked for act id through a malicious host -/
def corrupt (sd : Nat) : Ans P := fun _ q => do pure ((P.dev (seed sd) q (← coin)).map (·.2))
def lie (id : Nat) (who : Nat → Option Nat := some) : Ans P := fun m q => match who m with
  | none => corrupt 7 m q
  | some p => do discard <| mv (.lie p id q); let k := (← world).recs.length - 1; go (.press k · false); pure ((← world).recs[k]?.bind (·.ans.join))
/-- feed one input at time t, answering requests by ans and fetches from chain c; the state and the forms sent -/
partial def drive (ans : Ans P) (c : Chain N) (t : Nat) (y : P.St × List (Out N P.Get P.Req P.Job)) : Play P (P.St × List OnceLinks.Form) := do
  let mut s := y.1; let mut fs := []
  for o in y.2 do
    let i : Option (In N P.Msg P.Req P.Rep) ← match o with
      | .ask m _ q => (some <| .rep m q ·) <$> ans m q | .get _ g => let r := P.serve c g; pure (some (.net 0 r.1 r.2.1 r.2.2)) | _ => pure none
    if let .send _ f := o then fs := fs ++ [f]
    if let some i := i then let r ← drive ans c t (P.step s t (← coin) i); s := r.1; fs := fs ++ r.2
  pure (s, fs)
/-- state s is told to pay x, and runs until the form leaves -/
def payFrom (ans : Ans P) (s : P.St) (x : HushGames.Act W) (tag := 1000) (hand : List Nat := []) : Play P (P.St × List OnceLinks.Form) := do
  let w ← world; let mut r ← drive ans w.best w.now (P.step s w.now (← coin) (.act tag x false hand))
  for k in [1:16] do let y ← drive ans w.best (w.now + 7 * k) (P.step r.1 (w.now + 7 * k) (← coin) .tick); r := (y.1, r.2 ++ y.2)
  pure r
def hostSt (i := 0) : Play P P.St := do
  let some h := (← world).hosts[i]? | throw (.userError "no host")
  pure h.st
/-- a copy of host 0 plans x, and shows it to the honest device as act id -/
def malicious (id : Nat) (x : HushGames.Act W) : Play P (List OnceLinks.Form) := do pure (← payFrom (lie id) (← hostSt) x).2
/-- the wallet of a corrupt seed, at the best tip -/
def outsider (sd : Nat) : Play P P.St := do let w ← world; pure (← drive (corrupt sd) w.best w.now (P.boot ⟨none, 0, 0, 0⟩ [] P.adv0 none)).1
/-- the corrupt member answers what host i asked of it -/
def member (i := 0) : Play P Unit := do
  for (r, k) in (← world).recs.zipIdx do if r.h == i && !r.lie && r.who.isNone && !r.back then
    modify fun s => { s with w.recs := s.w.recs.modify k ({ · with back := true }) }
    go (.forge i r.m r.q (← corrupt 7 r.m r.q))
/-- The move that repeats an act, with the rule read from the screen: the act is not shown as paid, and none of the spends listed is its. -/
def againByScreen (id : Nat) (i := 0) : Play P Bool := do
  let w ← world
  let some (h : Host P) := w.hosts[i]? | return false
  let some x := w.acts[id]? | return false
  unless h.shown.any fun s => w.now ≤ s.2.1 + 600 && s.1 == P.tip h.st && s.2.2.2.lookup id != some .paid && s.2.2.1.all (!w.asked id ·) do return false
  let v := feed E i (← coin) (tell E w id x) (.act id x true []); modify ({ · with w := v }); pure true
def games : List HushGames.Game := [.loss, .once, .consent, .keys, .hush, .show, .told, .live, .quiet]
def name (g : HushGames.Game) : String := (((repr g).pretty.splitOn ".").getLast!).toUpper
def flags (w : World P) : String := match games.filter w.alarm.contains with | [] => "no flag" | l => " ".intercalate (l.map name)
def run (P : Prog N) (p : Play P Unit) : IO (Sim P) := (·.2) <$> p.run {}
def say (s : String) (z : Sim P) : IO Unit := do IO.println s!"  {s}: {flags z.w}{String.join (z.notes.map ("; " ++ ·))}"; (← IO.getStdout).flush
