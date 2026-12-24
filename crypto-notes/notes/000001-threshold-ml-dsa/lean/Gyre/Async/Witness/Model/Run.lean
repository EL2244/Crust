import Gyre.Async.Witness.Model.Fast

namespace Gyre.Async

namespace Wit

def committee1 : Committee ℕ := ⟨[0, 1, 2, 3], 1, 3⟩

def committee2 : Committee ℕ := ⟨[0, 1, 2], 1, 3⟩

def lives : List (Option ℕ) := [some 0, some 1, some 2, none]

def keygenSid : Sd := ⟨⟨0, .keygen, committee1, 5, 1, lives⟩, []⟩

def each (g : ℕ → List Ac) : List Ac := [0, 1, 2].flatMap g

def reading (e : Entry ℕ Z) : List Ac := each fun a => [.read a 0 e]

def ar (a : ℕ) (y : Calc ℕ Z) : Ac := .loc a (.arith y)

def keys (a : ℕ) : List (List Z) := [1, 2, 3, 4].map fun l : ℕ => [((7 * a + l + 1 : ℕ) : Z), ((a + 3 * l : ℕ) : Z)]

def joining (S : St → Sd) (tasks : List (Task ℕ Z)) : List (St → List Ac) :=
  [fun σ => (each fun a => tasks.map (.approve a)) ++ reading (.opn (S σ)) ++ each fun a => [.loc a (.join (S σ))]]

def goodsOf (σ : St) (s : Sd) (b a : ℕ) (ds : List ℕ) : List Ac :=
  ((σ.procs[a]?).map fun x => (ds.filter fun i => i ≠ a + 1).filterMap fun i =>
    (x.firstHd s b i).map fun H => .loc a (.deal (.good s i H))).getD []

def stmtsAt (σ : St) (s : Sd) (b : ℕ) (hs : List ℕ) : Stmts ℕ Z :=
  hs.filterMap fun h => ((σ.procs[h - 1]?).bind fun x => x.lastSaid s b).map fun st => (h, st)

def deciding (S : St → Sd) (k : Dec) (e : St → Entry ℕ Z) : List (St → List Ac) :=
  [fun σ => reading (e σ) ++ each fun a => [.loc a (.echo (S σ) k)], fun σ => each fun a => [.loc a (.hold (S σ) k)]]

def dealingNo (b : ℕ) (S : St → Sd) : List (St → List Ac) :=
  [fun σ => each fun a => [.loc a (.deal (.deal (S σ) b ((keys (a + 3 * (b - 1))).take (S σ).n) [(a + 1) % 3 + 1]))],
    fun σ => each fun a => goodsOf σ (S σ) b a [1, 2, 3] ++ [.loc a (.deal (.state (S σ) b))]] ++
  deciding S (.deal b) fun σ => .deal (S σ) b (stmtsAt σ (S σ) b [1, 2, 3])

def dealing (S : St → Sd) : List (St → List Ac) := dealingNo 1 S

def kingPhases (S : St → Sd) (st : Step) (k : ℕ) : List (St → List Ac) :=
  [fun σ => each fun a => [ar a (.part (S σ) st)],
    fun σ => [ar k (.kingSum (S σ) st)],
    fun σ => each fun a => [ar a (.digestEcho (S σ) st)],
    fun σ => each fun a => [ar a (.digestHold (S σ) st), ar a (.check (S σ) st)],
    fun σ => each fun a => [1, 2, 3].map fun j => ar a (.proofEcho (S σ) st 1 j),
    fun σ => each fun a => [1, 2, 3].flatMap fun j =>
      [ar a (.proofHold (S σ) st 1 j), ar a (.endsShow (S σ) st 1 j)],
    fun σ => each fun a => [1, 2, 3].map fun j => ar a (.endsDec (S σ) st 1 j [1, 2, 3]),
    fun σ => each fun a => [ar a (.take (S σ) st [1, 2, 3])]]

def colsCount (σ : St) (a : ℕ) (s : Sd) (st : Step) : ℕ :=
  ((σ.procs[a]?).bind fun x => (x.vecOf s (a + 1) (10, some st, 1, 0)).map (·.length)).getD 0

def colsAt (σ : St) (a : ℕ) (s : Sd) (st : Step) (run : ℕ := 1) : List (List Z) :=
  ((σ.procs[a]?).map fun x =>
    List.zipWith (fun y1 y2 => [2 * y1 - y2, y2 - y1]) ((x.vecOf s 1 (11, some st, run, 0)).getD [])
      ((x.vecOf s 2 (11, some st, run, 0)).getD [])).getD []

def secondRun (S : St → Sd) (st : Step) : List (St → List Ac) :=
  [fun σ => each fun a => [ar a (.mulSend (S σ) st [a + 1, a + 5, a + 9, a + 13])],
    fun σ => each fun a => [1, 2, 3].map fun j => ar a (.proofEcho (S σ) st 2 j),
    fun σ => each fun a => [1, 2, 3].flatMap fun j =>
      [ar a (.proofHold (S σ) st 2 j), ar a (.endsShow (S σ) st 2 j)],
    fun σ => each fun a => ([1, 2, 3].map fun j => ar a (.endsDec (S σ) st 2 j [1, 2, 3])) ++
      [ar a (.mulKing (S σ) st [1, 2, 3] 1)],
    fun σ => each fun a => [ar a (.mulTake (S σ) st [1, 2, 3] (colsAt σ a (S σ) st 2))]]

def opening (S : St → Sd) (st : Step) : List (St → List Ac) :=
  [fun σ => each fun a => [ar a (.toKings (S σ) st)],
    fun σ => each fun a => [ar a (.king (S σ) st [1, 2, 3] (colsCount σ a (S σ) st))],
    fun σ => each fun a => [ar a (.opened (S σ) st [1, 2, 3] (colsAt σ a (S σ) st))]]

def giving (S : St → Sd) (n' : ℕ) : List (St → List Ac) :=
  [fun σ => each fun a => (List.range' 1 n').map fun j => .loc a (.out (.give (S σ) j)),
    fun σ => each fun a => [.loc a (.out (.decode (S σ) [1, 2, 3])), .loc a (.out (.ack (S σ)))]]

def acksOf (σ : St) (s : Sd) : Acks Z :=
  (σ.sigs.takeWhile fun y => match y.x with
    | .ack .. => true
    | _ => false).reverse.filterMap fun y => match y.x with
    | .ack s' r v => if s' = s then (positionIn s.hd.target y.p).map fun j => (j, r, v) else none
    | _ => none

def madeOut (σ : St) (s : Sd) : Option (Out ℕ Z) :=
  σ.sigs.findSome? fun y => match y.x with
    | .out o => if o.sid = s then some o else none
    | _ => none

def showing (S : St → Sd) (r : Committee ℕ) : List (St → List Ac) :=
  [fun σ => each fun a => [.loc a (.out (.endorse (S σ)))],
    fun σ => ((madeOut σ (S σ)).map fun o =>
      reading (.cert o [1, 2]) ++ each fun a => [.loc a (.out (.holdOut o r [1, 2]))]).getD []]

def keygenDeal : List (St → List Ac) :=
  [fun _ => each fun a => [.start a 0]] ++
  joining (fun _ => keygenSid) [.committee committee1, .task .keygen 5 none committee1 committee1] ++ dealing fun _ => keygenSid

def keygenKing : List (St → List Ac) := kingPhases (fun _ => keygenSid) (.pre 0) 0

def keygenRest : List (St → List Ac) :=
  giving (fun _ => keygenSid) 4 ++ deciding (fun _ => keygenSid) .fix (fun σ => .fix keygenSid (acksOf σ keygenSid)) ++
  opening (fun _ => keygenSid) .coms ++ showing (fun _ => keygenSid) committee1

def shiftPid (k : ℕ) : Ac → Ac
  | .start p life => .start p life
  | .stop pid => .stop (k + pid)
  | .approve pid y => .approve (k + pid) y
  | .loc pid b => .loc (k + pid) b
  | .arrive pid idx => .arrive (k + pid) idx
  | .inject pid q m => .inject (k + pid) q m
  | .read pid w e => .read (k + pid) w e

def lift (k : ℕ) (ps : List (St → List Ac)) : List (St → List Ac) :=
  ps.map fun p σ => (p { σ with procs := σ.procs.drop k }).map (shiftPid k)

def rejoining (s : Sd) (o : Out ℕ Z) (r : Committee ℕ) (tasks : List (Task ℕ Z)) : List (St → List Ac) :=
  [fun _ => each fun a => [.start a 0] ++ tasks.map (.approve a) ++
    [.loc a (.out (.holdOut o r [1, 2])), .read a 0 (.opn s), .loc a (.join s)]]

def wiresAt (s : Sd) (ys : ℕ → Z) : Wire → Z
  | .a _ r g => ([1, 2, 3].map fun i : ℕ =>
      (i : Z) ^ g * ctx.dealTot s i [] [i % 3 + 1] ((keys (i - 1)).take s.n) [] (.a r)).sum
  | .key k => ys k
  | .pk .. => 0

def outAt (s : Sd) (k : ℕ) (vals : List (Step × List Z)) (x : Wire → Z) : Out ℕ Z :=
  let acks : Acks Z := [1, 2, 3].map fun j =>
    (j, k + j - 1, ctx.encryptShare (j - 1) s j (k + j - 1) (ctx.newShare s ⟨2, true, 3⟩ vals x j))
  let rho := padded 1 (ctx.omegaOn fun c => x (.key c))
  ctx.mkOut Faults.none s acks (ctx.comsVals Faults.none s ⟨2, true, 3⟩ vals acks x) rho
    (padded 1 (ctx.teeOn rho fun c => x (.key c)))

def keygenWires : Wire → Z := wiresAt keygenSid fun _ => 0

def keygenVals : List (Step × List Z) := [(.pre 0, [keygenWires (.a 1 0 0) * keygenWires (.a 1 0 1) - keygenWires (.a 1 1 1), 0])]

def blankVal (k : ℕ) : Z := ctx.newVal keygenSid ⟨2, true, 3⟩ keygenVals keygenWires k

def blankOut : Out ℕ Z := outAt keygenSid 0 keygenVals keygenWires

def reshareSid : Sd := ⟨⟨0, .reshare, committee2, 6, 1, [some 3, some 4, some 5, none]⟩, blankOut.chain⟩

def keyedOut : Out ℕ Z := outAt reshareSid 3 [] (wiresAt reshareSid blankVal)

def keyedKey : Z × Z := keyedOut.body.key.getD (0, 0)

def showsOf (o : Out ℕ Z) (k : ℕ) : List (Ev ℕ (Signed ℕ Z)) := [2, 1, 0].map fun a => ⟨k + a, a, .out o⟩

def resharePhases : List (St → List Ac) := lift 3 (
  rejoining reshareSid blankOut committee1 [.committee committee1, .committee committee2, .task .reshare 6 (some blankOut) committee1 committee2] ++
  dealing (fun _ => reshareSid) ++ giving (fun _ => reshareSid) 3 ++
  deciding (fun _ => reshareSid) .fix (fun σ => .fix reshareSid (acksOf σ reshareSid)) ++ opening (fun _ => reshareSid) .coms ++
  opening (fun _ => reshareSid) .rho ++ opening (fun _ => reshareSid) .pub ++ showing (fun _ => reshareSid) committee1)

def signSid : Sd := ⟨⟨0, .sign, Committee.empty, 7, 1, [some 6, some 7, some 8]⟩, keyedOut.chain⟩

def showingStep (S : St → Sd) (st : Step) (m : ℕ) : List (St → List Ac) :=
  [fun σ => each fun a => [ar a (.showPts (S σ) st)], fun σ => each fun a => [ar a (.showDec (S σ) st [1, 2, 3] m)]]

def attemptSetTests (S : St → Sd) (rs : List ℕ) : List (St → List Ac) :=
  [fun σ => each fun a => rs.map fun r => ar a (.showPts (S σ) (.w r)),
    fun σ => each fun a => rs.flatMap fun r =>
      [ar a (.showDec (S σ) (.w r) [1, 2, 3] 1), ar a (.toKings (S σ) (.psi r))],
    fun σ => each fun a => rs.map fun r => ar a (.king (S σ) (.psi r) [1, 2, 3] 1),
    fun σ => each fun a => rs.map fun r => ar a (.opened (S σ) (.psi r) [1, 2, 3] (colsAt σ a (S σ) (.psi r)))]

def signing (S : St → Sd) (r : ℕ) : List (St → List Ac) :=
  showingStep S (.lam r) 1 ++ [fun σ => each fun a => [.loc a (.attempts (.result (S σ) r))]]

def signDeal : List (St → List Ac) := lift 6 (
  rejoining signSid keyedOut committee2 [.committee committee2, .task .sign 7 (some keyedOut) committee2 Committee.empty,
    .msg keyedKey 5, .msg keyedKey 6] ++ dealing fun _ => signSid)

def signStart : List (St → List Ac) := signDeal ++ lift 6 (deciding (fun _ => signSid) (.msg 1) fun _ => .msg signSid 1 5)

def moveSid : Sd := ⟨⟨0, .reshare, committee1, 8, 1, [some 6, some 7, some 8]⟩, keyedOut.chain⟩

def movePhases : List (St → List Ac) := lift 6 (
  rejoining moveSid keyedOut committee2 [.committee committee2, .committee committee1, .task .reshare 8 (some keyedOut) committee2 committee1] ++
  dealing (fun _ => moveSid) ++ giving (fun _ => moveSid) 4 ++
  deciding (fun _ => moveSid) .fix (fun σ => .fix moveSid ((acksOf σ moveSid).take 2 ++ [(4, 0, [(0, 0)])])) ++
  opening (fun _ => moveSid) .coms ++ showing (fun _ => moveSid) committee2)

def committee4 : Committee ℕ := ⟨[0, 1, 2, 4], 1, 3⟩

end Wit

end Gyre.Async
