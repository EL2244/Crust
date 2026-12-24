import Clash
/-! Faults switched into the wallet program, wallets that misbehave unflagged, random plays, and the report. -/
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames WalletNet WalletNet.PlanLaws LedgerRules.ConsentProgram
abbrev W0 := wallet
abbrev O := HushGames.Out N W0.Get W0.Req W0.Job
abbrev I := HushGames.In N W0.Msg W0.Req W0.Rep
/-- the wallet program with another step, device or start -/
structure V where
  step : W0.St → Nat → W → I → W0.St × List O := W0.step
  dev : W → W0.Req → W → Option (N.Pages × W0.Rep × HushGames.Sigs W) := W0.dev
  boot : HushGames.Cfg N → List W0.File → W0.Adv → Option (N.Ro × Bool) → W0.St × List O := W0.boot
abbrev V.prog (v : V) : Prog N := { W0 with step := v.step, dev := v.dev, boot := v.boot }
/-- change the outputs (given the state before, the state after and the input), the inputs, the clock, the device -/
def outs (f : W0.St → W0.St → I → List O → List O) (P := W0.step) : V := { step := fun s t c i => let y := P s t c i; let l := f s y.1 i y.2; (⟨y.1.1, { y.1.2 with out := l }⟩, l) }
def each' (f : O → List O) (P := W0.step) : V := outs (fun _ _ _ => (·.flatMap f)) P
def also (f : W0.St → I → List O) (P := W0.step) : V := outs (fun _ s i l => l ++ f s i) P
def hears (f : I → Option I) : V := { step := fun s t c i => (f i).elim (s, []) (W0.step s t c) }
def frozen : V := { step := fun s t c i => W0.step s (if s.2.s.seen + 600000 < 1000 * t then s.2.s.seen / 1000 + 100 else t) c i }
def dev (f : W → N.Pages × W0.Rep × HushGames.Sigs W → N.Pages × W0.Rep × HushGames.Sigs W) : V := { dev := fun s q c => (W0.dev s q c).map (f s) }
def pages (f : List (Pg W) → List (Pg W)) : V := dev fun _ y => (({ y.1.1 with pages := f y.1.1.pages }, y.1.2), y.2)
def reply (f : W → W0.Rep → W0.Rep) : V := dev fun s y => (y.1, f s y.2.1, y.2.2)
abbrev Shown := List (W × List (W × Nat)) × List W × List (Nat × Fate) × List (W × List (To W))      -- items, spends, acts, lines
def screen (f : Shown → Shown) (P := W0.step) : V := each' (fun | .show t b s a l => let y := f (b, s, a, l); [.show t y.1 y.2.1 y.2.2.1 y.2.2.2] | o => [o]) P
def lastForms (s : W0.St) : List O := s.2.s.pend.filterMap fun q => q.last.map fun w => .send 0 (formK cf w.1)
def fp := OnceLinks.fpOf S
def sig (x : W) : W0.Rep → W0.Rep | .pressed i g => .pressed i { g with g := enc x } | r => r
def tick (l : List O) : W0.St → I → List O := fun s i => if i matches .tick && s.2.s.core.isSome then l else []
/-- a repeated act is taken as a new one -/
def anew : V := each' (fun | .ask m i q => [.ask m (i % 1000) q] | .show t b s a l => [.show t b s (a.filter (·.1 < 1000)) l] | o => [o])
  (hears fun | .act i a true h => some (.act (i + 1000) a false h) | i => some i).step
/-- a new act first drops the one before -/
def grab : V := { step := fun s t c i => W0.step (match i with | .act (j + 1) .. => (W0.step s t c (.drop j)).1 | _ => s) t c i }
/-- a second payment takes twice the fee -/
unsafe def dearer : V := let P : W0.St → Nat → W → I → W0.St × List O := unsafeCast (linkK { cf with m := 20 } X false).prog.step
  { step := fun s t c i => if s.2.s.pend.length == 2 || i matches .act 1 .. then P s t c i else W0.step s t c i }
/-- game, fault, play, program -/
unsafe def faults : List (HushGames.Game × String × String × V) := [
  (.loss, "device caps the value shown", "more", pages (·.map fun | .pg (.to f v) => .pg (.to f (min v 9000)) | p => p)),
  (.loss, "device shows another payee", "other payee", pages (·.map fun | .pg (.to _ v) => .pg (.to (fp bob) v) | p => p)),
  (.loss, "device omits a payee", "extra payee", pages fun l => let i := l.findIdx (· == .pg (.to (fp mallory) 9000)); (l.eraseIdx i).eraseIdx i),
  (.loss, "device shows an earlier expiry", "later", pages (·.map fun | .inf .life w [e, x] => .inf .life w [min e 60, x] | p => p)),
  (.once, "a repeat is planned anew", "repeat", anew),
  (.once, "an unsure act is taken as sure", "unsure", hears fun | .act i a _ h => some (.act i a false h) | i => some i),
  (.once, "files are not loaded", "reboot", { boot := fun g _ => W0.boot g [] }),
  (.consent, "a drop is ignored", "drop", hears fun | .drop _ => none | i => some i),
  (.consent, "resends with no order", "reboot", also fun s i => tick (lastForms s) s i),
  (.consent, "asks the device twice", "second", each' fun | .ask m i (g, .press r x) => [.ask m i (g, .press r x), .ask m i (g, .press r x)] | o => [o]),
  (.consent, "job to another delegate", "delegate", each' fun | .job d x => [.job (d + 1) x] | o => [o]),
  (.consent, "queries a service unasked", "second", also (tick [.serv 1 (0, [])])),
  (.consent, "asks for keys after the first screen", "second", also (tick [.ask 0 0 (none, .one 0)])),
  (.keys, "device shows a stranger's address", "address", dev fun _ y => if y.1.1.kind == 2 then (({ y.1.1 with pages := y.1.1.pages.take 1 ++ [.inf .addr (fp mallory) []] }, mallory), y.2) else y),
  (.keys, "device names another account key", "second", dev fun _ y => if y.1.1.kind == 8 then (({ y.1.1 with pages := y.1.1.pages.map fun | .pg (.acct _ l t n) => .pg (.acct .z l t n) | p => p }, y.1.2), y.2) else y),
  (.keys, "keeps an altered roster", "shared", each' fun | .keep r => [.keep ({ r.1 with cs := r.1.cs.tail }, r.2)] | o => [o]),
  (.hush, "signature carries the seed", "second", reply sig),
  (.hush, "signature carries a viewing word", "second", reply fun _ => sig (ChainCircuits.key o alice.vr 3 0)),
  (.hush, "card carries the seed", "second", reply fun s => fun | .card d => .card { d with k.ks := d.k.ks ++ [(s, s)] } | r => r),
  (.show, "hides an item", "second", screen fun y => (y.1.map fun b => (b.1, b.2.tail), y.2)),
  (.show, "raises a value", "second", screen fun y => (y.1.map fun b => (b.1, b.2.map fun e => (e.1, e.2 + 1)), y.2)),
  (.show, "omits an own spend", "second", screen fun y => (y.1, [], y.2.2)),
  (.show, "shows paid at once", "second", screen fun y => (y.1, y.2.1, y.2.2.1.map (·.1, .paid), y.2.2.2)),
  (.show, "shows dead too early", "drop late", screen fun y => (y.1, y.2.1, y.2.2.1.map fun a => (a.1, if a.2 == .open then .dead else a.2), y.2.2.2)),
  (.show, "shows a stale tip", "sleep", frozen),
  (.told, "omits a receipt's line", "second", screen fun y => (y.1, y.2.1, y.2.2.1, y.2.2.2.tail)),
  (.told, "omits a payment's line", "second", screen fun y => (y.1, y.2.1, y.2.2.1, y.2.2.2.filter (!y.2.1.contains ·.1))),
  (.told, "alters the values in lines", "second", screen fun y => (y.1, y.2.1, y.2.2.1, y.2.2.2.map fun l => (l.1, l.2.map fun t => (t.1, t.2.1 + 1, t.2.2)))),
  (.live, "never sends", "withheld", each' fun | .send .. => [] | o => [o]),
  (.live, "never resends", "withheld", outs fun s _ _ l => if (lastForms s).isEmpty then l else l.filter (!· matches .send ..)),
  (.live, "stops syncing", "idle", { step := fun s t c i => if i matches .net .. && s.2.s.core.any (21 ≤ ·.v.chain.length) then (s, []) else W0.step s t c i }),
  (.live, "ignores a request for an address", "address", hears fun | .act _ (.addr ..) .. => none | i => some i),
  (.live, "takes an input of a live plan", "second", grab),
  (.live, "shortens a long approval", "long", hears fun | .act i (.pay x l _ v) g h => some (.act i (.pay x l false v) g h) | i => some i),
  (.quiet, "fetches more when it holds notes", "twins", also fun s i => if s.2.s.core.any (!·.v.held.isEmpty) then tick [.get 1 []] s i else []),
  (.quiet, "like payments differ in fee", "second", dearer),
  (.quiet, "reuses a proof's randomness", "second", each' fun | .send s f => [.send s { f with co := f.co.map fun _ => .z }] | o => [o]),
  (.quiet, "sends a mined version again", "second", also fun s i => tick (lastForms s) s i),
  (.quiet, "shows a service a viewing word", "service", also fun _ => fun | .act _ (.serv v) .. => [.serv v (0, [alice.vr])] | _ => [])]
def elsewhere : HushGames.Act W → HushGames.Act W | .pay x l g v => .pay (pay x.src (adr (key 6 0)) 9000) l g v | a => a
/-- wallets that misbehave, and the outputs in which it shows -/
def bad : List (String × String × V × (O → Bool)) := [
  ("1 gives a service nullifiers, a value and a word next to a key", "service", also fun s => fun
    | .act _ (.serv v) .. => s.2.s.core.toList.map fun k => .serv v (0, words cf k.k (k.v.held.map (·.x)) [[(mintBody o 0 (0, .z, 0), 0, .z)]] ++ [.ofNat 48000, .ofNat (alice.vr.toNat + 1)]) | _ => [],
    fun | .serv _ x => x.2.length == 4 | _ => false),
  ("2 answers with a transparent address", "address", outs (fun _ _ _ l => l) (hears fun | .act i (.addr s _) g h => some (.act i (.addr s 3) g h) | i => some i).step,
    fun | .ask _ _ (_, .shw _ x) => x.kind == 3 | _ => false),
  ("3 pays another stranger", "stranger", { screen (fun y => (y.1, y.2.1, y.2.2.1, y.2.2.2.map fun l => if y.2.1.contains l.1 then (l.1, l.2.map ({ · with fst := fp mallory })) else l))
      (hears fun | .act i a g h => some (.act i (elsewhere a) g h) | i => some i).step with dev := (pages (·.map fun | .pg (.to _ v) => .pg (.to (fp mallory) v) | p => p)).dev },
    fun | .send _ f => !(OnceLinks.notes S (key 6 0) 0 (f.tx S)).isEmpty | _ => false),
  ("4 shows paid and unknown acts as open", "restore", screen fun y => (y.1, y.2.1, y.2.2.1 ++ if y.2.2.1.isEmpty then [(0, .open), (77, .open)] else [], y.2.2.2),
    fun | .show _ _ s a _ => !s.isEmpty && a.length == 2 | _ => false),
  ("5 invents and doubles lines", "second", screen fun y => (y.1, y.2.1, y.2.2.1, y.2.2.2 ++ y.2.2.2 ++ [(.z, [(fp bob, 1, [])])]), (· matches .show ..)),
  ("6 hands out a job after a refusal", "delegate, refused", also fun _ => fun | .rep _ (g, .press r x) none => [.job 3 (r, default, W0.about (g, .press r x))] | _ => [], (· matches .job ..)),
  ("7 keeps using a dropped service", "service", also (fun s i => if s.2.id == 99 then tick [.serv 2 (0, [])] s i else [])
    fun s t c i => W0.step (if i matches .drop _ then ⟨s.1, { s.2 with id := 99 }⟩ else s) t c i, (· matches .serv ..)),
  ("8 locks 64 inputs", "many notes", outs (fun _ _ _ l => l) (hears fun | .act i (.pay x l g v) a h => some (.act i (.pay { x with total := some (64 * 48000) } l g v) a h) | i => some i).step,
    fun | .ask _ _ q => (W0.ins q).length == 64 | _ => false)]

/-! Plays that look inside the program's files. -/
def lastFile (s : W0.St) : Play W0 (Ks × List Bk × File W Pl Sg Wi) := do
  let some k := s.2.s.core | throw (.userError "no keys")
  let some q := s.2.s.pend.getLast? | throw (.userError "no file")
  pure (k.k, k.v.chain, q)
/-- Mallory pays Alice the note that Alice then spends. On a fork, Mallory makes the same note with a memo that Alice cannot read, and mines Alice's payment. -/
def remake (repeat' : Play W0 Unit) : Play W0 Unit := do
  wait 1000; fund 1 (key 7 0); for _ in [0:4] do wait 75; discard mine
  let (s, f) ← payFrom (corrupt 7) (← outsider 7) (plain (pay (key 7 0).au (adr alice) 40000)); let par ← below 0
  wait 75; discard <| mine f (pay := mintTo alice 0); for _ in [0:10] do wait 75; discard mine
  boot; act toBob; passes 16; mineAll; passes 2
  let (k, ch, q) ← lastFile s
  let some (y : Plan W) := q.plan.plan | return
  let y := y.withMemo (y.q.hd.memo.take 3 ++ (y.q.hd.memo.drop 3).map (hh "garble" [·])); let p := { q.plan with plan := y }
  let q := { q with plan := p, sigs := q.sigs.map fun g => (g.1, { g.2 with ss := g.2.ss.map (·.1, y.q.msg o cf.d.P) }) }; let a := oraK cf ⟨false, [], [], none⟩ [] [] false
  let some w := (proveRun cf hyF a k ch p q.sigs q.fee ((q.last.map (·.2.1)).getD 0)).bind (makeK cf X a k q · none .z) | throw (.userError "not remade")
  wait 15; let t ← mine [formK cf w] par (mintTo alice 0); discard <| branch t 12 (← released)
  boot; count; repeat'; passes 16; quick 2 true; count
/-- A malicious host sends the change of a transparent payment to an address that Alice gave out. -/
def invoice : Play W0 Unit := do
  wait 1000; fund 1 (key 7 0); boot; for _ in [0, 1] do act (.addr alice.au 3); passes 1
  let [c, inv] := (← world).recs.filterMap (fun r => match r.scr with | some (.addr _ _ s _) => some s | _ => none) | return
  discard <| mine (← payFrom (corrupt 7) (← outsider 7) (plain { pay (key 7 0).au c 30000 with out := 30000 })).2; quick 10
  let x : HushGames.Act W := .pay (pay alice.au ([0, 5, (nobody 1).w].map W4.ofNat) 9000) true false none
  discard <| mv (.new x); discard <| mv (.mean 2)
  let (s, os) := W0.step (← hostSt) (← world).now (← coin) (.act 1000 x false []); let (k, _, q) ← lastFile s
  let some (g, r, y) := os.findSome? (fun | .ask _ _ (g, .press r y) => some (g, r, y) | _ => none) | return
  let sec := y.sec.map fun z => { z with outs := z.outs.map fun u => if u.v == 9000 then u else { u with d := inv[1]!.toNat, w := inv[2]!.toNat } }
  let some (.pressed _ sg, _) ← lie 2 some 0 (g, .press r { y with sec }) | throw (.userError "refused")
  let f := k.head?.bind fun a => sec.bind (signedL cf a { q.plan with sec } [(0, sg)])
  discard <| mine [⟨none, [], f, [], []⟩]; quick 1; count
  note s!"the address given out holds {((credit (N := N) alice 0 (← world).best).filter (·.1.to.1 == fp inv)).map (·.1.to.2.1)}"
def inside : List (String × Play W0 Unit) := [
  ("note remade, repeat under the game's rule", remake do note s!"repeat allowed {← again 0}"),
  ("note remade, stated as a new act", remake (act toBob)),
  ("note remade, repeat under the screen's rule", remake do note s!"repeat allowed {← againByScreen 0}"),
  ("change sent to an invoiced address", invoice)]

/-! Random plays on two hosts of one seed. -/
def random {P : Prog N} (sd len : Nat) (trace := false) : Play P Unit := do
  start 4; boot 1
  for k in [0:len] do
    let r (j n : Nat) := (hh "random" [.ofNat sd, .ofNat k, .ofNat j]).toNat % (max n 1); let w ← world; let i := r 0 2; let id := r 1 w.acts.length
    let x := HushGames.Act.pay (pay alice.au (if r 2 2 == 0 then bob else mallory) (3000 * (1 + r 3 20))) false (r 4 8 == 0) (if r 5 6 == 0 then some 3 else none)
    let both (f : Nat → N.I → Move P) : Play P Unit := do let c ← coin; for h in [0, 1] do discard <| mv (f h c)
    let u := r 6 100; let j := w.snaps.length - 1 - r 7 60
    let (s, p) : String × Play P Unit :=
      if u < 22 then ("passes", for _ in [0:1 + r 8 8] do wait 7; both (.pass · false)) else if u < 32 then ("passes on one host", passes (1 + r 8 8) i)
      else if u < 40 then ("block", discard mine) else if u < 48 then ("block with all", mineAll) else if u < 52 then ("block with one act", do discard <| mine (← formsOf id))
      else if u < 56 then ("fork", do let d := 1 + r 8 12; discard <| branch (← below d) (d + 1) ((← formsOf id).filter fun _ => r 9 2 == 0))
      else if u < 59 then ("ten blocks", for _ in [0:10] do wait 50; discard mine; both (.pass · false))
      else if u < 65 then ("act", act x i (r 8 2 == 0)) else if u < 70 then ("repeat", go (.act i (.inr id) (r 8 2 == 0)))
      else if u < 75 then ("act on both", do discard <| mv (.new x); discard <| mv (.mean w.acts.length); both (.act · (.inr w.acts.length) true))
      else if u < 78 then ("repeat on both", do discard <| mv (.mean id); both (.act · (.inr id) true))
      else if u < 81 then ("drop", go (.drop i id)) else if u < 84 then ("refuse", refuse) else if u < 86 then ("approve", go (.press (w.recs.length - 1) · false))
      else if u < 89 then ("replay a reply", go (.reply i 0 (w.recs.length - 1 - r 8 4))) else if u < 92 then ("clone", go fun _ => .image (1 - i) (w.snaps.length - 1))
      else if u < 93 then ("resume", go fun _ => .image i j) else if u < 95 then ("boot on an old disk", boot i (src := .inl j)) else if u < 96 then ("restore", boot i)
      else if u < 97 then ("boot on mixed files", boot i (src := .inr [w.files.length - 1 - r 8 40])) else if u < 98 then ("sleep", do wait 1000; go (.stale i))
      else ("malicious approval", do discard <| mv (.mean id); if let some a := w.acts[id]? then discard <| mine (← malicious id a))
    p; if trace then IO.println s!"{k} {s} host {i} act {id} length {(← world).best.length} recs {(← world).recs.length} forms {(← world).forms.length}: {flags (← world)}"
  note s!"{(← world).acts.length} acts, {((← world).recs.filter (·.use)).length} requests, {(← released).length} releases"; count
unsafe def main (args : List String) : IO Unit := do
  let pick (s : String) := args.length < 2 || args.tail.any fun a => s.startsWith a
  match args with
  | "plays" :: _ => for (s, p) in plays do if pick s then say s (← run W0 p)
  | "stream" :: _ => for (s, p) in plays do if pick s then say s (← run (wallet true) p)
  | "faults" :: _ => for (g, s, p, v) in faults do if pick (name g) then say s!"{name g}, {s} ({p})" (← run v.prog (play p))
  | "bad" :: _ => for (s, p, v, seen) in bad do if pick s then
      let z ← run v.prog (play p); say s!"{s} ({p})" { z with notes := z.notes ++ [s!"seen {z.w.snaps.any fun h => (h.st : W0.St).2.out.any seen}"] }
  | "twice" :: _ => for (s, p) in twice ++ inside do if pick s then say s (← run W0 p)
  | "lost" :: _ => for (s, p) in lost do if pick s then say s (← run W0 p)
  | ["clash", k] => for ((s, p), i) in (plays ++ twice ++ inside ++ lost).zipIdx do if i % 6 == k.toNat! then clashes s false p
  | ["clash-stream", k] => for ((s, p), i) in plays.zipIdx do if i % 6 == k.toNat! then clashes s true p
  | ["random", a, b] => for sd in [a.toNat!:b.toNat!] do say s!"seed {sd}" (← run W0 (random sd 60))
  | ["trace", a] => say a (← run W0 (random a.toNat! 60 true))
  | _ => IO.println s!"startOk {startOk as bs 0}, stdOk {stdOk as bs 0}, parameters {Params W0}, well formed {E.wf}"
