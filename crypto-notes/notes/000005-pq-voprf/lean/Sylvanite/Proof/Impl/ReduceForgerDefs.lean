import Sylvanite.Proof.Impl.ReduceDummyDefs
import Sylvanite.Proof.Impl.ReduceTable
import Sylvanite.Proof.Impl.ReduceRoutedRel
import Sylvanite.Spec.Cost.LayerForger
/-! The invariant of forger.rs, and how its state is read as the state of `Scheme.forger`. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl.Forger
open Final Cost Scheme Trie Table

def pairKey (i : ℕ) (t : Bytes) : Bytes := num i ++ num t.length ++ t
def tripleKey (p : Triple) : Bytes := pairKey p.1 p.2.1 ++ p.2.2
/-- Numbers that have 16 bytes. -/
def Fit (i : ℕ) (t : Bytes) : Prop := i < 2 ^ 128 ∧ t.length < 2 ^ 128

/-- The shape of an answer. -/
def ReplyOk (m : List Bytes) : Prop := Cost.Short m ∧ 4 ≤ m.length ∧ (m.getD 1 []).length = 4 ∧ size m ≤ 2 ^ 26

/-- Calls that the layer can take. -/
def Small : Bytes ⊕ Srv → Prop
  | .inl b => b.length < 2 ^ 30
  | .inr q => (srvMsg q).2.length < 2 ^ 30 ∧ (∀ b ∈ (srvMsg q).2, b.length < 2 ^ 30) ∧ match q with
    | .key src => ∀ x ∈ src, x.1 < 2 ^ 128
    | .corrupt i | .upkeep i | .eval i .. | .value i .. | .check i .. | .session i .. | .start i ..
    | .finish i _ => i < 2 ^ 128

/-- Answers of the game below that survive being written and that accept a check only if its tag and input are shorter
than 65535 bytes. -/
def Good (q : Srv) (r : q.Ans ℕ) : Prop :=
  clip (Reply.of q r).enc = (Reply.of q r).enc ∧ (∀ n ∈ (Reply.of q r).leak, n < 256) ∧
    ∀ i t x y, q = .check i t x y → (Reply.of q r).ok → t.length < 65535 ∧ x.length < 65535

variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ℝ≥0∞} (K : ClientCode cx S L X E ε)

structure KeysWf (c : ℕ) (k : forger.Keys) : Prop where
  ok : Ok k.made ∧ Ok k.names ∧ Ok k.live ∧ Ok k.labels
  given : k.given.val ≤ c
  made : ∀ b m, lookB k.made b = some m → ReplyOk (ofMsg m)
  names : ∀ b i, lookB k.names b = some i → i.length = 16

/-- Key number, tag, input, output and hash value. -/
def Found (m : RMsg) : Prop := ∃ i t x y v, ofMsg m = [i, t, x, y, v] ∧ i.length = 16 ∧
  t.length < 2 ^ 30 ∧ x.length < 2 ^ 30 ∧ y.length = num(digestBytes) ∧ v.length = 136

def Brief (m : RMsg) : Prop := ((ofMsg m).getD 1 []).length < 65535 ∧ ((ofMsg m).getD 2 []).length < 65535

/-- What keeps the code from panicking. `c` bounds the counters; hash calls do not raise it. -/
structure StWf (c : ℕ) (s : forger.St) : Prop where
  keys : KeysWf c s.keys
  ok : Ok s.book.corrupt ∧ Ok s.book.seen ∧ Ok s.book.cnt ∧ Ok s.cl.sessions ∧ Ok s.cl.replies ∧
    Ok s.fun.table ∧ Ok s.fun.used ∧ Ok s.fun.paid ∧ Ok s.fun.found
  cnt : ∀ b n, lookB s.book.cnt b = some n → n.val ≤ c
  paid : ∀ b n, lookB s.fun.paid b = some n → n.val ≤ 1024 * c
  started : s.cl.started.val ≤ c
  sessions : ∀ b d, lookB s.cl.sessions b = some (some d) → ∃ st, K.Dm d st
  replies : ∀ b r, lookB s.cl.replies b = some r → r.length < 2 ^ 20
  table : ∀ b y, lookB s.fun.table b = some y → y.length = num(digestBytes)
  found : ∀ b m, lookB s.fun.found b = some m →
    ∃ x y, ofMsg m = [x, y] ∧ x.length < 65535 ∧ y.length = num(digestBytes)
  forgery : ∀ m, s.forgery = some m → Found m ∧ Brief m

/-- `m` holds the strings of a small call with opcode `op`. -/
def IsCall (op : U8) (m : RMsg) : Prop := ∃ q, Small q ∧ (srvCodec false).enc q = (op, ofMsg m)

def sessionOp (whole : Bool) : U8 := if whole then 8#u8 else 9#u8

/-- An answer without outputs. -/
def Bare (m : RMsg) : Prop := ∃ r : Reply, r.outs = none ∧ ofMsg m = r.enc

def Wf (u : U128) (c : ℕ) : forger.ForgerPhase → Prop
  | .Fresh => True
  | .Making k n => KeysWf c k ∧ n.val < u.val
  | .Ready s | .Relay s => StWf K c s
  | .Checked s m => StWf K c s ∧ Found m
  | .Last s m => StWf K c s ∧ Found m ∧ Brief m
  | .Patch s k v => StWf K c s ∧ v.length = 136 ∧ k.length < 2 ^ 31 + 32
  | .Evaluated s m => StWf K c s ∧ IsCall 5#u8 m
  | .Valued s m => StWf K c s ∧ IsCall 6#u8 m
  | .Tested s m => StWf K c s ∧ IsCall 7#u8 m
  | .Trying s m whole key tw a => StWf K c s ∧ IsCall (sessionOp whole) m ∧ m.length ≤ 1027 ∧
      (∃ ck, K.Key key ck) ∧ (∃ h, K.Tw tw ((ofMsg m).getD 1 []) h) ∧ a.val < 32
  | .Made s m whole key a req d => StWf K c s ∧ IsCall (sessionOp whole) m ∧ m.length ≤ 1027 ∧
      (∃ ck, K.Key key ck) ∧ a.val ≤ 32 ∧ req.length < 2 ^ 24 ∧ ∃ st, K.Dm d st
  | .Picking s m ans d => StWf K c s ∧ IsCall 8#u8 m ∧ m.length ≤ 1027 ∧ ReplyOk (ofMsg ans) ∧
      Bare ans ∧ ∃ st, K.Dm d st
  | .Closing s m ans d src => StWf K c s ∧ IsCall 8#u8 m ∧ m.length ≤ 1027 ∧ ReplyOk (ofMsg ans) ∧
      Bare ans ∧ (∃ st, K.Dm d st) ∧ ∃ x, K.Src src x
  | .Outs s m ans ys j => StWf K c s ∧ IsCall 8#u8 m ∧ m.length ≤ 1027 ∧ ReplyOk (ofMsg ans) ∧
      Bare ans ∧ j.val < m.length ∧ ys.length ≤ j.val ∧ ∀ y ∈ ys.val, y.length = num(digestBytes)
  | .Opening s m => StWf K c s ∧ IsCall 10#u8 m
  | .Finishing s m src => StWf K c s ∧ IsCall 10#u8 m ∧ ∃ x, K.Src src x
  | .Rest s p _ => StWf K c s ∧ p.length < 2 ^ 16 + 32

/-- The input that a phase expects. -/
def In (op : U8) (m : RMsg) (w : alloc.vec.Vec U64) : forger.ForgerPhase → Prop
  | .Making .. | .Relay _ | .Checked .. | .Evaluated .. => ReplyOk (ofMsg m)
  | .Ready _ => IsCall op m ∨ op = 255#u8
  | .Patch .. | .Valued .. | .Tested .. | .Outs .. => w.length = num(digestWords)
  | _ => True

/-- No step hashes more strings than the driver allows. -/
def Few (u : U128) : Prop := ∀ c s op m w O, c < 2 ^ 111 → Wf K u c s → In op m w s →
  ((forgerProgram cx u).code s op m w O).asked.length ≤ Env.fuel

/-- The outputs found for a key and a tag, newest first. -/
def foundFor (f : S.Forging X) (i : ℕ) (t : Bytes) : List (Bytes × Bytes) :=
  f.found.filterMap fun o => if (o.1.1, o.1.2.1) = (i, t) then some (o.1.2.2, o.2) else none

structure MadeRep (made : List (Named ℕ)) (k : forger.Keys) : Prop where
  len : made.length < 2 ^ 128
  good : ∀ x ∈ made, Good (.key none) x.1 ∧ x.2 = x.1.2.map Prod.snd
  entry : ∀ n < 2 ^ 128, (lookB k.made (num n)).map ofMsg =
    made[n]?.map fun x => (Reply.of (.key none) x.1).enc
  names : ∀ r, (lookB k.names r).map bv = ((made.map Prod.snd).idxOf? (some r)).map num

structure Rep (made : List (Named ℕ)) (s : forger.St) (f : S.Forging X) : Prop where
  keys : MadeRep made s.keys
  given : s.keys.given.val = f.live.length
  booked : f.book.keys = f.live.length
  live : ∀ i < 2 ^ 128, (lookB s.keys.live (num i)).map (Prod.map bv bv) = f.live.getD i none
  labels : ∀ j < 2 ^ 128, ∀ l, (lookB s.keys.labels (num j ++ l)).isSome ↔ (j, l) ∈ f.labels
  corrupt : ∀ i < 2 ^ 128, (lookB s.book.corrupt (num i)).isSome ↔ i ∈ f.book.corrupt
  seen : ∀ p : Triple, Fit p.1 p.2.1 → ((lookB s.book.seen (tripleKey p)).isSome ↔ p ∈ f.book.seen)
  cnt : ∀ i t, Fit i t → ((lookB s.book.cnt (pairKey i t)).map (·.val)).getD 0 = f.book.cnt i t
  started : s.cl.started.val = f.sessions.length
  sessions : ∀ j < 2 ^ 128, Option.Rel (fun o st => o.elim (st = K.spent) (K.Dm · st))
    (lookB s.cl.sessions (num j)) f.sessions[j]?.join
  replies : ∀ p : Triple, Fit p.1 p.2.1 → (lookB s.cl.replies (tripleKey p)).map bv = f.replies.lookup p
  table : ∀ p : Triple, Fit p.1 p.2.1 → (lookB s.fun.table (tripleKey p)).map bv = f.fn.table.get p
  used : ∀ p : Triple, Fit p.1 p.2.1 → ((lookB s.fun.used (tripleKey p)).isSome ↔ p ∈ f.fn.used)
  paid : ∀ i t, Fit i t → ((lookB s.fun.paid (pairKey i t)).map (·.val)).getD 0 =
    (f.fn.used.countP fun u => (u.1, u.2.1) = (i, t)) ∧
    (foundFor f i t).length = f.fn.used.countP fun u => (u.1, u.2.1) = (i, t)
  found : ∀ i t, Fit i t → ∀ n < 2 ^ 128, n < (foundFor f i t).length →
    (lookB s.fun.found (pairKey i t ++ num n)).map ofMsg =
      (foundFor f i t).reverse[n]?.map fun a => [a.1, a.2]
  forgery : Option.Rel (fun m g => ∃ i t x y v, i < 2 ^ 128 ∧ ofMsg m = [num i, t, x, y, v] ∧
    g = (i, t, (x, y) :: foundFor f i t)) s.forgery f.forgery

/-- Between calls. `m` calls that raise counters may follow. -/
def Φ (u : U128) (made : List (Named ℕ)) (m : ℕ) (f : S.Forging X) (o : Option forger.ForgerPhase) : Prop :=
  ∃ s c, o = some (.Ready s) ∧ StWf K c s ∧ c + 64 * m ≤ 2 ^ 110 ∧ Rep K made s f

def wBlind : Srv → ℕ | .session .. => 32 | .start .. => 32 | _ => 0

/-- The calls that may raise a counter. -/
def grows : Srv → ℕ | .key _ => 1 | .eval .. => 1 | .session .. => 1 | .start .. => 1 | _ => 0

/-- Before a forgery is recorded, the layer answers a small call `q` as the forger does, except with chance `32 ε` at
`session` and `start`. -/
def Answers (u : U128) (q : Bytes ⊕ Srv) : Prop :=
  ∀ H made m f o, Small q → Φ K u made (q.elim (fun _ => 0) grows + m) f o → f.forgery = none →
    Sim Good (fun a b => a.1 = b.1 ∧ Φ K u made m a.2 b.2) (q.elim (fun _ => 0) wBlind * ε)
      (match q with
        | .inl b => fix H (S.forgeHash (M := timed) L X made b f)
        | .inr q => fix H ((fun o => (o.1, { o.2 with book := S.note f.book q o.1 })) <$>
            S.forgeCall (M := timed) L X E made q f) :
        Comp Srv (Srv.Ans ℕ) (SumR (fun _ => Block) (Srv.Ans ℕ) q × S.Forging X))
      (fix H ((layerEnv (forgerProgram cx u) srvBelow).answer (forgerProgram cx u) (srvCodec false) q o))

/-- The steps that may raise a counter. -/
def bump (op : U8) : forger.ForgerPhase → ℕ
  | .Ready _ => if op = 2#u8 ∨ op = 5#u8 ∨ op = 8#u8 ∨ op = 9#u8 then 1 else 0
  | .Evaluated .. | .Trying .. | .Made .. => 1
  | _ => 0

/-- A bound on the steps that remain in a call. -/
def rank (u : U128) : forger.ForgerPhase → ℕ
  | .Fresh => u.val + 2
  | .Making _ n => u.val - n.val + 1
  | .Ready _ => 1200
  | .Trying _ _ _ _ _ a => 1150 - a.val
  | .Made .. => 1090
  | .Picking .. => 1080
  | .Closing .. => 1070
  | .Outs _ _ _ _ j => 1030 - j.val
  | .Checked .. | .Opening .. => 3
  | _ => 1

/-- The call of the game below that a step may make. -/
def Down (op : U8) (m : RMsg) (q : Srv) : forger.ForgerPhase → Prop
  | .Fresh | .Making .. => q = .key none
  | .Ready _ => (srvMsg q = (op, ofMsg m) ∧ (op = 3#u8 ∨ op = 4#u8 ∨ op = 5#u8) ∧ Small (.inr q)) ∨
      (op = 1#u8 ∧ ∃ i t x y, q = .check i t x y ∧ i < 2 ^ 128 ∧
        t.length + x.length ≤ ((ofMsg m).getD 0 []).length ∧ y.length = num(digestBytes))
  | _ => False

/-- The phases that follow one another within a call. -/
def Edge (op : U8) : forger.ForgerPhase → forger.ForgerPhase → Prop
  | .Ready _, .Checked .. => op = 1#u8
  | .Ready _, .Relay _ => op = 3#u8 ∨ op = 4#u8
  | .Ready _, .Evaluated .. => op = 5#u8
  | .Ready _, .Valued .. => op = 6#u8
  | .Ready _, .Tested .. => op = 7#u8
  | .Ready _, .Trying .. => op = 8#u8 ∨ op = 9#u8
  | .Ready _, .Opening .. => op = 10#u8
  | .Fresh, .Making .. | .Making .., .Making .. | .Checked .., .Patch .. | .Trying .., .Trying ..
  | .Trying .., .Made .. | .Made .., .Picking .. | .Picking .., .Closing .. | .Closing .., .Outs ..
  | .Outs .., .Outs .. | .Opening .., .Finishing .. => True
  | _, _ => False

/-- The bytes of the call that is being served. -/
def load (m : RMsg) (s : forger.ForgerPhase) (incoming : Bool) : ℕ :=
  match s with
  | .Ready _ => if incoming then size (ofMsg m) else 0
  | .Checked _ x | .Evaluated _ x | .Valued _ x | .Tested _ x | .Trying _ x .. | .Made _ x ..
  | .Picking _ x .. | .Closing _ x .. | .Outs _ x .. | .Opening _ x | .Finishing _ x _ => size (ofMsg x)
  | .Patch _ k _ => k.length
  | _ => 0

/-- What a step from `s` asks of the driver, and the phase that it leaves. -/
def Next (u : U128) (op : U8) (m : RMsg) (s : forger.ForgerPhase) :
    forger.ForgerPhase × act.Act → Prop
  | (s', .Return a) => match s, s' with
    | .Ready _, .Last .. => op = 255#u8 ∧ ((ofMsg a).getD 0 []).length = 16 ∧ size (ofMsg a) ≤ 2 ^ 17
    | .Last t _, .Rest t' _ n => t' = t ∧ size (ofMsg a) ≤ 2 ^ 17 ∧
        (n.val = 0 ∨ ∃ b, lookB t.fun.paid b = some n)
    | .Rest _ _ n, .Rest _ _ n' => size (ofMsg a) ≤ 2 ^ 17 ∧ (ofMsg a = [] ∨ n'.val < n.val)
    | .Last .., _ | .Rest .., _ => False
    | _, .Ready _ => size (ofMsg a) ≤ 2 ^ 27 ∧ match s with
        | .Ready _ => (op = 255#u8 → ofMsg a = []) ∧ (op = 1#u8 → size (ofMsg a) ≤ 137)
        | .Checked .. | .Patch .. => size (ofMsg a) ≤ 137
        | _ => True
    | _, _ => False
  | (s', .Draw k b) => rank u s' < rank u s ∧ Edge op s s' ∧ load m s' false ≤ load m s true + 256 ∧ match s' with
    | .Patch .. | .Valued .. | .Tested .. | .Outs .. => k.val = num(digestWords) ∧ b = false
    | .Trying .. | .Picking .. | .Opening .. => k.val = 0 ∧ b = true
    | _ => False
  | (s', .Echo a) => rank u s' < rank u s ∧ Edge op s s' ∧ load m s' false ≤ load m s true + 256 ∧ ofMsg a = [] ∧ match s' with
    | .Made .. | .Closing .. | .Finishing .. => True
    | _ => False
  | (s', .Ask a) => rank u s' < rank u s ∧ Edge op s s' ∧ load m s' false ≤ load m s true + 256 ∧ (∃ q, ofMsg a = [(srvMsg q).1.bv] :: (srvMsg q).2 ∧ Down op m q s) ∧
    match s' with
    | .Making .. | .Relay _ | .Checked .. | .Evaluated .. => True
    | _ => False
  | _ => False

/-- The step returns and keeps the invariant. -/
def Keeps (u : U128) (s : forger.ForgerPhase) (op : U8) : Prop := ∀ c m w O, c < 2 ^ 111 → Wf K u c s →
  In op m w s → @forger.step (Hasher.oracle O) cx u s op m w ⦃ r =>
    Wf K u (c + bump op s) r.1 ∧ Next u op m s r ⦄

end Sylvanite.Impl.Forger
