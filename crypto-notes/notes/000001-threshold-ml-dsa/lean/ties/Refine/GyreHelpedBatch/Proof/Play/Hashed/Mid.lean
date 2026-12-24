import Refine.GyreHelpedBatch.Statement.Play.Oracle
import Refine.GyreHelpedBatch.Proof.Play.All
import Refine.GyreHelped.Proof.OracleTools
/-! # The game between the code and the model -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal
variable {c : Scene}

/-! ## Spots -/
/-- The first values of a stream that the model's coin hash or `G` gives. -/
def cut (z : Inp) : ℕ := if z.1 = label "coin" ∨ z.1 = label "degree" then 16 else if z.1 = label "lock" then 640 else 0
/-- A digest, a MAC or a part of a stream of the function, or a value under a hidden key of a run, named with zero for the key. -/
inductive Spot (c : Scene) | dig (z : Inp) | mac (z : Inp) | front (z : Inp) | back (z : Inp) | hid (r : Run c.p) (z : Point)
abbrev Spot.V : Spot c → Type
  | .dig _ => Dig | .mac _ => Fin 32 → Fin 256 | .front z => Fin (cut z) → Fq | .back _ => Stream | .hid _ z => z.V
def Spot.law : (s : Spot c) → PMF s.V
  | .dig _ => unif _ | .mac _ => unif _ | .front _ => unif _ | .back _ => unif _ | .hid _ z => z.law
/-- A spot is read, or it is taken as a fresh value of the model. -/
abbrev Use (c : Scene) := Spot c × Bool
abbrev Use.V (x : Use c) : Type := x.1.V
abbrev Reads (c : Scene) := Prog (Use c) Use.V
/-- What the game notes of its uses: the spots used, the digests with their values, the strings named, and the flags. -/
structure Trace (c : Scene) where
  (read fresh : List (Spot c)) (named : List Bytes) (bad twice : Prop)
abbrev Traced (c : Scene) (α : Type) := Trace c → Reads c (α × Trace c)
/-- The digest in a value, and the strings in an input. -/
def Spot.value : (s : Spot c) → s.V → Option Bytes
  | .dig _, v => some (ofFn v) | .hid _ (.dig _), v => some (ofFn v) | _, _ => none
def Spot.parts : Spot c → List Bytes | .dig z => [z.2.headD [], z.2.getD 1 []] | .back z => [z.2.headD []] | _ => []
/-- The two parties whose key an input takes, by its label and numbers. -/
def pairOf (c : Scene) (z : Inp) : Option (Role c.p × Role c.p) :=
  let h (i : ℕ) : Option (Role c.p) := if e : number (z.2.getD i []) < c.M then some (.inl ⟨_, e⟩) else none
  let s (i : ℕ) : Option (Role c.p) := if e : number (z.2.getD i []) < c.N then some (.inr ⟨_, e⟩) else none
  let both (x y : Option (Role c.p)) := x.bind fun a => y.map (a, ·)
  if z.1 = label "deal" then both (h 3) (h 4) else if z.1 = label "echo" then both (h 2) (h 3) else if z.1 = label "nonce" then both (h 1) (h 1)
  else if z.1 = label "hand-off" ∨ z.1 = label "mac" then both (h 1) (s 2) else if z.1 = label "pad" then both (s 1) (s 2)
  else if z.1 = label "draw" then both (s 2) (s 2) else if z.1 = label "signer-nonce" then both (s 1) (s 1) else none
def Point.inp : Point → Inp | .dig z | .mac z | .val z => z
def zeroKey : Bytes := ofFn (0 : Fin 32 → Fin 256)
/-- The input takes the key of two honest parties. -/
def Shaped (c : Scene) (z : Inp) : Prop := ∃ x ∈ pairOf c z, ¬ x.1.Bad ∧ ¬ x.2.Bad
/-- A hidden spot is out of place if it names no honest pair with zero for the key, or if another run has used it. -/
def Trace.astray (t : Trace c) : Spot c → Prop
  | .hid r z => ¬ (Shaped c z.inp ∧ z.inp.2.head? = some zeroKey) ∨ ∃ r' ≠ r, Spot.hid r' z ∈ t.read ++ t.fresh
  | _ => False
/-- A read. A digest that is new and meets a string named before, or in its own input, is bad. -/
def use (s : Spot c) : Traced c s.V := fun t => do
  let v ← call (R := Use.V) (s, false)
  let named := t.named ++ s.parts
  pure (v, { t with read := s :: t.read, named := named ++ (s.value v).toList, twice := t.twice ∨ s ∈ t.fresh ∨ t.astray s,
                    bad := t.bad ∨ (s ∉ t.read ∧ ∃ d ∈ s.value v, d ∈ named) })
def fresh (s : Spot c) : Traced c s.V := fun t => do
  let v ← call (R := Use.V) (s, true)
  pure (v, { t with fresh := s :: t.fresh, twice := t.twice ∨ s ∈ t.fresh ∨ s ∈ t.read ∨ t.astray s })
instance : Monad (Traced c) := inferInstanceAs (Monad (StateT (Trace c) (Reads c)))
def draw {α : Type} (l : PMF α) : Traced c α := fun t => (·, t) <$> sample l
def flag (P : Trace c → Prop) : Traced c Unit := fun t => pure ((), { t with bad := t.bad ∨ P t })
def note (l : List Bytes) : Traced c Unit := fun t => pure ((), { t with named := t.named ++ l })
/-- The reduction's tables. A stream of the function is read in two parts. -/
def own : (x : Point ⊕ Run c.p × Point) → Traced c (Own c x)
  | .inl (.dig z) => use (.dig z)
  | .inl (.mac z) => use (.mac z)
  | .inl (.val z) => do
    let s : Stream ← use (.back z)
    (fun v => lead v s) <$> use (.front z)
  | .inr x => use (.hid x.1 x.2)

/-! ## The model's values from fresh spots -/
def flat (s : Stream) : ℕ → Fq := fun i => if h : i < 2 ^ 30 then s ⟨i, h⟩ else 0
/-- The place of holder `i`'s lock in a stream: in the order of `S`, and after all of these for the others. -/
def lockPlace (S : List (Fin c.N)) (i : Fin c.N) : ℕ := if i ∈ S ∧ S.idxOf i < 1024 then S.idxOf i else 1024 + i
def shareIn (S : List (Fin c.N)) (s : Stream) : Share c.N := let v := flat s
  (fun k => v k, fun k => v (1280 + k), fun k => v (2816 + k), fun k => v (3124 + k), fun i => elem fun b => v (3764 + 11 * lockPlace S i + b))
def thirdIn (S : List (Fin c.N)) (s : Stream) : Third c.N := let v := flat s
  (fun k => v k, fun i => elem fun b => v (640 + 11 * lockPlace S i + b))
/-- A fresh stream under a hidden key of the run of a request. -/
def hidden (r : Option (Run c.p)) (z : Inp) : Traced c Stream := match r with
  | some r => fresh (.hid r (.val z))
  | none => draw (unif Stream)
/-- One value for each pair: from the stream of an honest pair of signers under the digest `d`, and drawn for the others. -/
def pairsAt {Γ : Type} [Fintype Γ] [Nonempty Γ] (r : Option (Run c.p)) (P : Finset (Fin c.N)) (d : Bytes) (f : Stream → Γ) : Traced c (Pairs c.N Γ) :=
  each c.N fun a => each c.N fun b => if a < b ∧ a ∈ P ∧ b ∈ P then f <$> hidden r (padInp zeroKey a b d) else draw (unif Γ)
/-- The first `n` values of the function at `z`. -/
def frontAt (n : ℕ) (z : Inp) : Traced c (Fin n → Fq) :=
  if h : cut z = n then (fun v i => v (i.cast h.symm)) <$> fresh (.front z) else draw (unif _)
/-- What a request tells of the places of the values that the model asks: the input of a coin, of `G`, the label and the order of
the signers, and the digest of a round. -/
structure Where (c : Scene) where
  (coinIn : List (Input c.k) → Tag → Traced c Inp) (lockIn : GIn c.p lock → Traced c Inp) (labelIn : Traced c (Option Dig))
  (S : List (Fin c.N)) (link : Traced c Bytes) (rid : Traced c Bytes) (run : Option (Run c.p))
def Where.raw (w : Where c) : (x : Oracle c.p lock) → Traced c (Raw x)
  | .coin (.inl y, t) => do frontAt 16 (← w.coinIn y.2 t)
  | .coin (.inr y, t) => draw (Raw.law (.coin (.inr y, t)))
  | .g y => do frontAt 640 (← w.lockIn y)
  | .stream lab g a j => do match ← w.labelIn with
    | some l => shareIn w.S <$> hidden w.run (maskAt zeroKey a j l g).inp
    | none => draw (Raw.law (.stream lab g a j))
  | .pad1 d => do pairsAt w.run (d.1.1.req.signers \ c.Cs) (← w.link) fun s k => flat s k
  | .pad2 d => do pairsAt w.run (d.1.1.req.signers \ c.Cs) (← w.link) fun s => (fun k => flat s k, fun k => flat s (1280 + k))
  | .pad3 d => do pairsAt w.run (d.1.1.req.signers \ c.Cs) (← w.link) (thirdIn w.S)
/-- The streams of dealings that were taken from spots, by batch, take, use and pair. -/
abbrev Cells (c : Scene) := Rid c.p → Fin 2 → Fin 3 → Fin c.M → Fin c.M → Option Stream
/-- The table with these streams in their places. -/
def tableOf (ω : Table c.p lock) (C : Cells c) : Table c.p lock := (fun s => match s with
  | (r, .inl d, k, .inl a, .inl b, x) => if h : k.val < 2 ∧ x.val.unpair.1 < 3 then
      ((C ⟨r, d.1, d.2⟩ ⟨k, h.1⟩ ⟨_, h.2⟩ a b).map (flat · x.val.unpair.2)).getD (ω.1 s) else ω.1 s
  | _ => ω.1 s, ω.2)
/-- The model's side: its record, the table of its oracles, and the streams. -/
structure Back (c : Scene) where (s : Rec c) (T : Tab c) (C : Cells c)
/-- The model's oracles: the value in the table, or one from fresh spots. -/
def cached (w : Where c) : (x : W.Q ⊕ Oracle c.p lock) → Tab c → Traced c (Two W.R Oracle.Reply x × Tab c)
  | .inl y, _ => y.elim
  | .inr x, T => match T x with
    | some v => pure (cook x v, T)
    | none => (fun v => (cook x v, update T x (some v))) <$> w.raw x
/-- Runs a program with a host in `Traced`. -/
def serveT {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → Traced c (R x × σ)) : Prog Q R α → σ → Traced c (α × σ)
  | .ret a, s => pure (a, s)
  | .draw l k, s => do serveT h (k (← draw l)) s
  | .ask x k, s => do let r ← h x s; serveT h (k r.1) r.2

/-! ## One request -/
variable (ω : Table c.p lock)
/-- The streams of a batch between helper `j` and the honest helpers, each taken once. -/
def takeCells (run : Option (Run c.p)) (ρ : Rid c.p) (j : Fin c.M) (rid : Bytes) (C : Cells c) : Traced c (Cells c) :=
  ((univ : Finset (Fin 2 × Fin 3 × Fin c.M × Fin c.M)).toList.filter fun x => (x.2.2.1 = j ∨ x.2.2.2 = j) ∧ x.2.2.1 ∉ c.Ch ∧ x.2.2.2 ∉ c.Ch).foldlM
    (fun C x => if (C ρ x.1 x.2.1 x.2.2.1 x.2.2.2).isSome then pure C else
      (fun v ρ' t u a b => if (ρ', t, u, a, b) = (ρ, x) then some v else C ρ' t u a b) <$> hidden run (label "deal",
        [zeroKey, rid, [.ofNat 256 (x.1 + 1), .ofNat 256 x.2.1], le 4 x.2.2.1, le 4 x.2.2.2])) C
/-- Round 3 of the model's signer answers. -/
def Goes (s : Rec c) (a : Engine.Name c.p) (j : Fin c.N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) : Prop :=
  ¬ Leaves (·.1 = none) (answerAt 0 ω (.round3 a j psi psi') s)
/-- A move of the model. A join takes streams, and round 3 takes its seed, which is bad if `G` was read there. -/
def back (w : Where c) : (mv : Move c.p lock) → Back c → Traced c (mv.Reply × Back c)
  | .join n ns, B => do
    let y ← serveT (cached w) (answer H GyreHelped.expand slots (tableOf ω B.C) (.join n ns) B.s) B.T
    match y.1.2.batches[n]? with
    | some ⟨.inl j, r, t, some ns', _, _, _, _, _, _, _⟩ => do pure (y.1.1, ⟨y.1.2, y.2, ← takeCells w.run ⟨r, t, ns'⟩ j (← w.rid) B.C⟩)
    | _ => pure (y.1.1, ⟨y.1.2, y.2, B.C⟩)
  | .round3 a j psi psi', B => do
    let g : F11 ← if Goes (tableOf ω B.C) B.s a j psi psi' then do
        let d ← w.link
        let s ← hidden w.run (label "draw", [zeroKey, d, le 4 j])
        let g := elem fun b => flat s b
        flag fun t => w.run.isSome ∧ ¬ t.twice ∧ Spot.front (lockInp d j g) ∈ t.read
        pure g
      else pure 0
    let y ← serveT (cached w) (answerAt g (tableOf ω B.C) (.round3 a j psi psi') B.s) B.T
    pure (y.1.1, ⟨y.1.2, y.2, B.C⟩)
  | mv, B => do
    let y ← serveT (cached w) (answer H GyreHelped.expand slots (tableOf ω B.C) mv B.s) B.T
    pure (y.1.1, ⟨y.1.2, y.2, B.C⟩)
def digAt (z : Inp) : Traced c Bytes := (fun v : Dig => ofFn v) <$> use (.dig z)
def linkAt (n : GyreHelped.Name) (msg : Bytes) : List (List Fq) → Traced c Bytes
  | [] => digAt (firstInp n msg)
  | x :: l => do digAt (nextInp (← linkAt n msg l) x)
def Where.none : Where c := ⟨fun _ _ => pure ([], []), fun _ => pure ([], []), pure .none, [], pure [], pure [], .none⟩
variable (key : Keys c) (k : Notes c)
/-- The parts that the label of a hand-off hashes. -/
def handInput (e : Entry c) (q : GyreHelped.Request) : List Bytes := match e.blank blank key with
  | .pass o => [ofFn (dig e.r), e.y.rid, q.bytes,
      (q.groups.filterMap fun g => if h : g.val < e.t.val then some (o ⟨_, h⟩) else none).flatMap fun z => (readyOf z).shown]
  | _ => []
/-- The places for a request. -/
def whereOf : Query c → Where c
  | .inr (.val x) => { Where.none with lockIn := fun _ => pure x, coinIn := fun V t => pure (if t = .degree then x else
      coinInput (g := c.g) ⟨.running, [], x.2.headD [], V, [], [], 0⟩ t) }
  | .inl ⟨.round n b, _⟩ => match k.procs n with
    | some e => { Where.none with
        run := some e.r, rid := digAt (label "batch", [ofFn (dig e.r), ofFn e.given.2, b]),
        coinIn := fun V t => do
          let d ← if e.blank blank key matches .show .. | .list .. then digAt (label "common", [e.y.dg, b]) else pure e.y.dg
          pure (coinInput { e.y with dg := d, view := e.y.view ++ V.getLast?.toList } t) }
    | none => .none
  | .inl ⟨.handOff n b, _⟩ => match k.procs n, readRequest b with
    | some e, some q => { Where.none with
        labelIn := (some <$> use (.dig (label "label", handInput key e q)) : Traced c (Option Dig)), S := q.S (c.setting e.r 0),
        run := some e.r }
    | _, _ => .none
  | .inl ⟨.round1 _ r msg b, _⟩ => match read request1 b with
    | some (n, _) => { Where.none with link := linkAt n msg [], run := some r }
    | none => .none
  | .inl ⟨.round2 i r b, _⟩ => match read request2 b, k.signers i r with
    | some (n, e), some z => match z.held[z.place n]? with
      | some (_, _, .first msg) => { Where.none with link := linkAt n msg [ofFn e], run := some r }
      | _ => .none
    | _, _ => .none
  | .inl ⟨.round3 i r b, _⟩ => match read request3 b, k.signers i r with
    | some (n, psi, psi'), some z => match z.held[z.place n]? with
      | some (_, S, .second msg e) => let d := linkAt n msg [ofFn psi ++ ofFn psi', ofFn e]
        { Where.none with link := d, S := S, run := some r, lockIn := fun y => (lockInp · y.2.1 y.2.2) <$> d }
      | _ => .none
    | _, _ => .none
  | _ => .none
/-- A MAC that its honest author has not made is read, and it is bad if it is the one that the forger needs. -/
def probe (r : Run c.p) (z : Inp) (v : Bytes) : Traced c Unit := fun t =>
  if Spot.hid r (.mac z) ∈ t.read then pure ((), { t with twice := True }) else
    (do let u : Fin 32 → Fin 256 ← use (.hid r (.mac z)); flag fun _ => ofFn u = v : Traced c Unit) t
def macOf (r : Run c.p) (x : Point × Bool) : Traced c Bytes := match x with
  | (.mac z, true) => (fun u : Fin 32 → Fin 256 => ofFn u) <$> use (.hid r (.mac z))
  | (.mac z, false) => (fun u : Fin 32 → Fin 256 => ofFn u) <$> use (.mac z)
  | _ => pure []
/-- The tries at a forged MAC in a request. -/
def probes : Query c → Traced c Unit
  | .inl ⟨.round n b, _⟩ => match k.procs n with
    | some e => if e.y.stage = .running ∧ Small b then match e.blank blank key with
        | .echo f => match readDelivery (if f matches .take _ then fun i => sentCount (g := c.g) (e.y.counts.getLastD ⟨0, 0⟩) i e.j else 0) b,
            (List.finRange c.M).find? fun a => a ≠ e.j ∧ a ∉ c.Ch ∧ (a, e.rid, e.y.view) ∉ k.echoes with
          | some (_, t), some a => probe e.r (label "echo", [zeroKey, e.y.rid, le 4 a, le 4 e.j, le 4 (e.y.echoStage (.echo f)), e.y.dg]) (t a)
          | _, _ => pure ()
        | _ => pure ()
      else pure ()
    | none => pure ()
  | .inl ⟨.take i r b, _⟩ => match k.signers i r, read (takeBytes c.k) b with
    | some z, some ⟨(q, rid, shown, given), _⟩ =>
      let P := c.setting r 0
      let A : List (Fin c.M) := q.A P
      let input := [ofFn (dig r), rid, q.bytes, shown]
      if Small b ∧ Small z.held ∧ q.Rules P ∧ i ∈ q.S P ∧ (read (shownBytes (g := q.groups.length) (k := c.k)) shown).isSome ∧
          q.nonces.getD ((q.S P).idxOf i) [] ∈ z.live then
        match A.find? fun a => a ∉ c.Ch ∧ ∀ x ∈ k.labels.find? (·.1 = input), (a, x) ∉ k.spoken with
        | some a₀ => do
          let l : Dig ← use (.dig (label "label", input))
          let rest ← (A.erase a₀).mapM fun a => macOf r (macAt (ofFn (key r (.inr i) (.inl a))) a i l, decide (a ∉ c.Ch))
          probe r (label "mac", [zeroKey, le 4 a₀, le 4 i, ofFn l]) (xorAll (given :: rest))
        | none => pure ()
      else pure ()
    | _, _ => pure ()
  | _ => pure ()
/-- The calls of the reduction, served by the model's side and by spots. -/
def serve (w : Where c) : (x : Call c) → Back c → Traced c (Two Move.Reply (Own c) x × Back c)
  | .inl mv, B => back ω w mv B
  | .inr x, B => (·, B) <$> own x
/-- The forger's call for a stream, as `query`. Its first part is read only if the model does not give it. -/
def streamAt (x : Inp) (B : Back c) : Traced c ((Stream × Notes c) × Back c) :=
  let w := whereOf key k (.inr (.val x))
  match some? fun y => x ∉ k.asked ∧ Locks k x y with
  | some y => do
    let v ← back ω w (.oracle y) B
    let s : Stream ← use (.back x)
    pure ((lead v.1 s, k), v.2)
  | none => do
    let y ← serveT (serve ω w) (coinAt k x) B
    let s : Stream ← use (.back x)
    match y.1.1 with
    | some v => pure ((lead v s, y.1.2), y.2)
    | none => (fun f => ((lead f s, { y.1.2 with asked := x :: y.1.2.asked }), y.2)) <$> use (.front x)
def served : (q : Query c) → Back c → Traced c ((q.Reply × Notes c) × Back c)
  | .inr (.val x), B => streamAt ω key k x B
  | q, B => serveT (serve ω (whereOf key k q)) (shim key q k) B
/-- One request of the game between. -/
def step (q : Query c) (st : Notes c × Back c) : Traced c (q.Reply × Notes c × Back c) := do
  probes key st.1 q
  let y ← served ω key st.1 q st.2
  note (y.1.2.strange.drop st.1.strange.length)
  flag fun _ => 2 ^ 511 ≤ y.1.2.strange.length
  pure (y.1.1, y.1.2, y.2)
def Notes.empty : Notes c := ⟨.empty, 0, 0, [], [], [], [], [], []⟩
def Back.empty : Back c := ⟨.empty, fun _ => none, fun _ _ _ _ _ => none⟩
def Trace.empty : Trace c := ⟨[], [], [], False, False⟩
/-- The model's test of a forgery. -/
def Wins (count n : ℕ) (out : Run c.p × Bytes × Bytes) (s : Rec c) : Prop :=
  let pk := keyOf GyreHelped.expand ω s out.1
  let x := Fips204.sigDecode Fips204.ml65 out.2.2
  accepts W.hash 55 (PK.of pk.1 pk.2) out.2.1 (Fips204.toSig x.1 x.2.1 (x.2.2.getD (.replicate _ (.replicate _ false)))) = pure True ∧
    out.1 ∈ s.born ∧ ¬ s.Signed out.1 out.2.1 ∧ s.born.length ≤ count ∧ ∀ r' ∈ s.born, (s.lanes r').length ≤ n
/-- **The game between**: whether the forger wins, and the trace. -/
def mid (named : Keys c) (count n : ℕ) (B : Forger c) : Reads c (Prop × Trace c) := do
  let ω ← sample (tables c.p lock)
  let ((out, _, bk), t) ← serveT (step ω (keysOf named 0)) B (.empty, .empty) .empty
  pure (Wins ω count n out bk.s, t)
end Refine.GyreHelpedBatch.Play.Hashed
