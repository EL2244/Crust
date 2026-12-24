import Sylvanite.Spec.Final.Scheme
/-!
What the web server and the service share: the calls that a party makes, hashing, encodings, the randomised
password, envelopes, the service's path to an evaluation and its quota.
-/
namespace Sylvanite.Pw
open Final

inductive Err
  | malformed | denied | limited (seconds : ℕ) | unknownKey | conflict | badServer | oprf
  deriving DecidableEq

/-- Argon2id costs. -/
structure Stretch where
  (kib passes lanes : ℕ)
  deriving DecidableEq

/-- The calls on the OPRF. `K` is a validated public key, `St` a client session, `SK` a secret key. -/
inductive OQ (K St SK : Type)
  | gen
  | corrupt (sk : SK)
  | evaluate (sk : SK) (tag req : Bytes)
  | validate (pk kref : Bytes)
  | blind (k : K) (tag x : Bytes)
  | finalize (st : St) (resp : Bytes)

/-- `gen` gives the secret key, the public key and the reference; `corrupt` the encoded secret key. -/
abbrev OR {K St SK : Type} : OQ K St SK → Type
  | .gen => Option (SK × Bytes × Bytes)
  | .corrupt _ => Bytes
  | .evaluate .. => Option Bytes
  | .validate .. => Option K
  | .blind .. => Option (Bytes × St)
  | .finalize .. => Option Bytes

/-- The calls of an honest party: a block of the hash function, random bytes, Argon2id, the OPRF. Games
also toss coins of their own. -/
inductive Call (K St SK : Type)
  | block (s : Bytes)
  | rand (n : ℕ)
  | hard (c : Stretch) (salt input : Bytes)
  | oprf (q : OQ K St SK)

abbrev Call.Ans {K St SK : Type} : Call K St SK → Type
  | .block _ => Block
  | .rand _ => Bytes
  | .hard .. => Bytes
  | .oprf q => OR q

/-- Programs of honest parties, and those that may fail. -/
abbrev Hon (K St SK : Type) := Comp (Call K St SK) Call.Ans
abbrev Party (K St SK : Type) := ExceptT Err (Hon K St SK)

/-- What a key reference says about its scheme; lengths in bytes. -/
structure Shape where
  verifiable : Bool
  (minReq maxReq resp : ℕ)

variable {K St SK α β : Type}

def call (q : Call K St SK) : Party K St SK q.Ans := ExceptT.lift (Comp.ask q)
def rand (n : ℕ) : Party K St SK Bytes := call (.rand n)
def need (e : Err) : Option α → Party K St SK α
  | some a => pure a
  | none => throw e
def check (e : Err) (p : Bool) : Party K St SK Unit := if p then pure () else throw e

/-! ### Encodings -/

def str (s : String) : Bytes := s.toList.map fun c => BitVec.ofNat 8 c.toNat
def le64 (n : ℕ) : Bytes := Fips202.bytesOfLane (BitVec.ofNat 64 n)
def be32 (n : ℕ) : Bytes := [n / 2 ^ 24, n / 2 ^ 16, n / 2 ^ 8, n].map (BitVec.ofNat 8)
def ofBe (b : Bytes) : ℕ := b.foldl (fun n x => 256 * n + x.toNat) 0
def xor (a b : Bytes) : Bytes := List.zipWith (· ^^^ ·) a b

def put8 (f : Bytes) : Except Err Bytes :=
  if f.length < 256 then pure (BitVec.ofNat 8 f.length :: f) else throw .malformed
def put32 (f : Bytes) : Bytes := be32 f.length ++ f

abbrev Parser := StateT Bytes (Except Err)
def take (n : ℕ) : Parser Bytes := fun b =>
  if n ≤ b.length then pure (b.take n, b.drop n) else throw .malformed
def num (n : ℕ) : Parser ℕ := ofBe <$> take n
def field8 : Parser Bytes := num 1 >>= take
def field32 : Parser Bytes := num 4 >>= take
/-- Parses the whole string. -/
def Parser.all (p : Parser α) (b : Bytes) : Except Err α := do
  let (a, r) ← p b
  if r = [] then pure a else throw .malformed
def lift : Except Err α → Party K St SK α := ExceptT.mk ∘ pure

/-! ### Hashing -/

/-- A length in eight bytes. The second case makes the encoding injective; no machine reaches it. -/
def len64 (n : ℕ) : Bytes :=
  if n < 2 ^ 64 - 1 then le64 n else le64 (2 ^ 64 - 1) ++ List.replicate n 1 ++ [0]
/-- Every string that a party hashes starts with this; `block s` is the hash of `domain ++ s`. -/
def domain : Bytes := str "Sylvanite-v1-Password" ++ [0]
def frame (label : String) (fields : List Bytes) : Bytes :=
  (str label :: fields).flatMap fun f => len64 f.length ++ f
/-- The first `n ≤ 136` bytes of a block. -/
def first (n : ℕ) (b : Block) : Bytes := (Hash.bytes (List.ofFn b)).take n

def hash (n : ℕ) (label : String) (fields : List Bytes) : Party K St SK Bytes :=
  first n <$> call (.block (frame label fields))
/-- `data` xor a key stream of 136-byte blocks. -/
def mask (label : String) (fields : List Bytes) (data : Bytes) : Party K St SK Bytes := do
  let blocks ← (List.range ((data.length + 135) / 136)).mapM fun i => hash 136 label (fields ++ [le64 i])
  pure (xor data blocks.flatten)

/-! ### The randomised password -/

def Stretch.bytes (c : Stretch) : Bytes := be32 c.kib ++ be32 c.passes ++ be32 c.lanes
def Stretch.ok (c : Stretch) : Bool :=
  19 * 2 ^ 10 ≤ c.kib ∧ c.kib ≤ 2 ^ 21 ∧ 38 * 2 ^ 10 ≤ c.kib * c.passes ∧ c.kib * c.passes ≤ 2 ^ 22 ∧
    1 ≤ c.lanes ∧ c.lanes ≤ 16
def Stretch.read : Parser Stretch := do
  let c : Stretch := ⟨← num 4, ← num 4, ← num 4⟩
  if c.ok then pure c else throw .malformed

/-- The OPRF input for a password. -/
def input (pw : Bytes) : Party K St SK Bytes := hash num(digestBytes) "input" [pw]
/-- The public tag of an evaluation. -/
def tag (role : String) (a b : Bytes) : Except Err Bytes := do
  pure ((← put8 (str role)) ++ (← put8 a) ++ (← put8 b))

/-- `rw` from the input `x` and the OPRF output `y`. -/
def rw (c : Stretch) (kref tag x y : Bytes) : Party K St SK Bytes := do
  let salt ← hash 32 "salt" [kref, tag]
  let hard ← call (.hard c salt y)
  hash num(digestBytes) "rw" [kref, tag, c.bytes, salt, x, y, hard]

/-! ### Envelopes: nonce, encrypted 32-byte secret, tag -/

def enclose (key : Bytes) (context : List Bytes) (secret : Bytes) : Party K St SK Bytes := do
  let nonce ← rand 32
  let head := nonce ++ (← mask "envelope pad" [key, nonce] secret)
  pure (head ++ (← hash num(digestBytes) "envelope tag" (key :: head :: context)))

def disclose (key : Bytes) (context : List Bytes) (e : Bytes) : Party K St SK Bytes := do
  check .denied (e.length = num(64 + digestBytes))
  check .denied ((← hash num(digestBytes) "envelope tag" (key :: e.take 64 :: context)) = e.drop 64)
  mask "envelope pad" [key, e.take 32] ((e.drop 32).take 32)

/-! ### The client's side of an evaluation -/

/-- A validated key with its reference, and a session with the length of its response. -/
abbrev Key (K : Type) := Bytes × K
abbrev Pending (St : Type) := St × ℕ

variable (shape : Bytes → Option Shape)

/-- A plain suite asks twice at enrolment and compares, to catch faults. -/
def enrolment (kref : Bytes) : Party K St SK ℕ := do
  pure (if (← need .unknownKey (shape kref)).verifiable then 1 else 2)

/-- The request with its length, and the session. -/
def ask (k : Key K) (tag x : Bytes) : Party K St SK (Bytes × Pending St) := do
  let s ← need .unknownKey (shape k.1)
  let (req, st) ← need .oprf (← call (.oprf (.blind k.2 tag x)))
  check .oprf (req.length < 2 ^ 32)
  pure (put32 req, st, s.resp)

/-- Reads one response for each session. Returns the outputs and what is left. -/
def finalize : List (Pending St) → Bytes → Party K St SK (List Bytes × Bytes)
  | [], b => pure ([], b)
  | (st, n) :: ps, b => do
    check .badServer (n ≤ b.length)
    let y ← need .badServer (← call (.oprf (.finalize st (b.take n))))
    let (ys, r) ← finalize ps (b.drop n)
    pure (y :: ys, r)

/-- The output, if all responses give the same one. -/
def agree (ps : List (Pending St)) (b : Bytes) : Party K St SK Bytes := do
  let (ys, r) ← finalize ps b
  let y ← need .malformed ys.head?
  check .badServer (r = [] ∧ ∀ y' ∈ ys, y' = y)
  pure y

/-! ### The server's side -/

/-- The one or two requests that end a message. -/
def requests : Parser (List Bytes) := do
  let a ← field32
  if (← get) = [] then pure [a] else pure [a, ← field32]

/-- Answers in turn, from the cache `seen` or by evaluating, up to the first invalid request or
answer of the wrong length. Returns all the
answers or none, and the new cache entries. -/
def answers (seen : Bytes → Option Bytes) (tag : Bytes) :
    List (SK × Bytes × Bytes × ℕ) → Party K St SK (Option Bytes × List (Bytes × Bytes))
  | [] => pure (some [], [])
  | (sk, req, id, len) :: ws =>
    match (seen id).filter (·.length = len) with
    | some r => Prod.map (Option.map (r ++ ·)) (·) <$> answers seen tag ws
    | none => do
      let some r ← call (.oprf (.evaluate sk tag req)) | pure (none, [])
      if r.length ≠ len then pure (none, [(id, r)]) else
      Prod.map (Option.map (r ++ ·)) ((id, r) :: ·) <$> answers seen tag ws

/-- Answers all the pairs of key reference and request, or none if one is invalid; the valid requests before
it are counted and cached all the same. `budget n false` asks for `n` units and `budget n true` takes them. -/
def evaluate (keys : List (Key SK)) (seen : Bytes → Option Bytes) (tag : Bytes)
    (asks : List (Bytes × Bytes)) (budget : ℕ → Bool → β → Party K St SK β) (b : β) :
    Party K St SK (Option Bytes × List (Bytes × Bytes) × β) := do
  let work ← asks.mapM fun a => do
    let sk ← need .unknownKey (keys.lookup a.1)
    let s ← need .unknownKey (shape a.1)
    check .malformed (s.minReq ≤ a.2.length ∧ a.2.length ≤ s.maxReq)
    pure (sk, a.2, ← hash num(digestBytes) "seen" [a.1, tag, a.2], s.resp)
  let n := work.countP fun w => ((seen w.2.2.1).filter (·.length = w.2.2.2)).isNone
  if 0 < n then discard (budget n false b)
  let (out, fresh) ← answers seen tag work
  let b ← if fresh = [] then pure b else budget fresh.length true b
  pure (out, fresh, b)

/-- Lists the reference, tag and request of each evaluation. Secret keys carry their reference. -/
def logged : ∀ q : Call K St (Key SK), List (Bytes × Bytes × Bytes) →
    Hon K St SK (q.Ans × List (Bytes × Bytes × Bytes))
  | .block s, l => (·, l) <$> Comp.ask (R := Call.Ans) (.block s)
  | .rand n, l => (·, l) <$> Comp.ask (R := Call.Ans) (.rand n)
  | .hard c a y, l => (·, l) <$> Comp.ask (R := Call.Ans) (.hard c a y)
  | .oprf .gen, l => (fun o => (o.map fun k => ((k.2.2, k.1), k.2), l)) <$> Comp.ask (R := Call.Ans) (.oprf .gen)
  | .oprf (.corrupt k), l => (·, l) <$> Comp.ask (R := Call.Ans) (.oprf (.corrupt k.2))
  | .oprf (.evaluate k t r), l => (fun o => (o, if o.isSome then (k.1, t, r) :: l else l)) <$>
      Comp.ask (R := Call.Ans) (.oprf (.evaluate k.2 t r))
  | .oprf (.validate pk r), l => (·, l) <$> Comp.ask (R := Call.Ans) (.oprf (.validate pk r))
  | .oprf (.blind k t x), l => (·, l) <$> Comp.ask (R := Call.Ans) (.oprf (.blind k t x))
  | .oprf (.finalize st r), l => (·, l) <$> Comp.ask (R := Call.Ans) (.oprf (.finalize st r))

/-- At most `burst` units at once, and one more every `every` milliseconds. -/
structure Rate where
  (burst every : ℕ)

/-- Arithmetic on 64-bit words that stops at the largest one. -/
def sat (n : ℕ) : ℕ := min n (2 ^ 64 - 1)

/-- A token bucket, stored as the time at which it is full again: that time after `n` more units, and the
wait in milliseconds if they are not there. -/
def Rate.charge (r : Rate) (old n now : ℕ) : ℕ × ℕ :=
  let new := sat (max old now + sat (n * r.every))
  (new, new - sat (now + sat (r.burst * r.every)))

def charge (r : Rate × Rate) (old : ℕ × ℕ) (n now : ℕ) : Except Err (ℕ × ℕ) :=
  let (a, b) := (r.1.charge old.1 n now, r.2.charge old.2 n now)
  if max a.2 b.2 = 0 then pure (a.1, b.1) else throw (.limited ((max a.2 b.2 + 999) / 1000))

/-- The table of buckets, by a hash of the name. -/
abbrev Quota := Bytes → ℕ × ℕ

/-- `full` says that the table has no room for this name. -/
def spend (r : Rate × Rate) (name : Bytes) (now : ℕ) (full : Bool) (n : ℕ) (commit : Bool) (q : Quota) :
    Party K St SK Quota := do
  let id ← hash 16 "quota" [name]
  let new ← lift (charge r (q id) n now)
  check (.limited 60) (!full)
  pure (if commit then Function.update q id new else q)

end Sylvanite.Pw
