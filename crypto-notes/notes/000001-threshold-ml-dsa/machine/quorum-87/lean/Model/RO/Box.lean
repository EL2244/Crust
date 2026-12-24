import Model.RO.Kem
namespace E2E.RO
open Lean.Grind MM Fields Classical Skel E2E

/-- One answer of the oracle; each use reads one part. -/
abbrev Big := (Fin (2 ^ 25) → Fin 256) × (Fin (2 ^ 22) → FP) × (Fin (2 ^ 22) → Fq) × (Fin 3840 × Fin 21 → Fin (2 ^ 128))
def Big.byte (b : Big) (n : Nat) : Nat := if h : n < 2 ^ 25 then (b.1 ⟨n, h⟩).val else 0
def Big.take (b : Big) (n : Nat) : Bytes := tab n b.byte
def Big.y (b : Big) : Y := fun i => b.1 ⟨i.val, by omega⟩
def xorB (a b : Bytes) : Bytes := List.zipWith (· ^^^ ·) a b
/-- The XOR of the view tags, of 64 bytes. -/
def sumOf (l : List Bytes) : Bytes := l.foldr xorB (List.replicate 64 0)

/-- An inner message without its seeds and run keys: the entries, and the echo tags by receiver. -/
abbrev Inner := Msg × List (Id × Bytes)
/-- The lengths of all parts of an inner message. -/
def Inner.shape (m : Inner) : List Nat :=
  let l := fun v : Vec => [v.p.length, v.q.length]
  l m.1.sum ++ l m.1.ent ++ l m.1.tell ++ l m.1.give ++ (List.finRange 256).flatMap (fun j => l (m.1.plain j) ++ l (m.1.kept j)) ++
    m.2.map (·.2.length)
/-- The bytes of an inner message. Only its length and range matter here. -/
structure Codec where
  enc : Inner → Bytes
  len : List Nat → Nat
  len_eq : ∀ m, (enc m).length = len m.shape
  len_le : ∀ l, len l ≤ 6 * l.sum
  byte : ∀ m, ∀ b ∈ enc m, b < 256
/-- 64 zero bytes and the inner message. Seeds and run keys stand first; the order of the fields is public and plays no part. -/
def Codec.plain (cd : Codec) (m : Inner) (keys : List Bytes) : Bytes := List.replicate 64 0 ++ keys.flatten ++ cd.enc m
/-- The private part of a reply: ciphertexts in round 1, later pieces and symbols (prv.ok is not read) and echo tags by sender. -/
inductive Part (CT : Type)
  | cts (l : List CT)
  | later (prv : Priv) (tags : Id → Bytes)
/-- false: view tag and view stream, on th. true: failed tag and failed stream, on rid. -/
abbrev Wt := Option Bool
/-- The task's bytes. -/
abbrev Tk := Head × Option Y

/-- A value of the key of a pair: the hash of a view tag, an echo tag, the hash of a run key, a term. -/
inductive Ty
  | view (y : Y) (w : Wt)
  | echo (th : Y) (nm : Tn) (x : Vec)
  | run (rid : Y)
  | term (rid : Y) (p h : Nat) (x : FP)
/-- i says that tau, which came from j, is not the value ty of the key with the fingerprint fp. -/
structure Claim where
  name : Y
  i : Id
  j : Id
  fp : Bytes
  ty : Ty
  tau : Bytes
/-- Calls on public inputs. The list of hashes stands in aux; a phase has none. -/
inductive PCall
  | rid (hd : Head) (name : Option Y) (ns : List Y)
  | first (rid : Y) (ns : List Y) (rc : List Y)
  | view (th : Y) (c : Common)
  | sign (th : Y) (I : List Nat) (M : Bytes)
  | claim (st : Claim)
  | ctx (desc : Nat) (name dg : Y)
  | rowd (name : Y) (me : Id) (fps : List Bytes)
  | task (hd : Head) (name : Option Y)
  | audit (rid : Y) (salt : Bytes)
  | tie (rid : Y) (sd : List FP) (l : Nat)
variable (K : Kem1)
/-- Calls under a key, a seed, a tag or a sum, without that part. m marks the modulus q. -/
inductive KCall
  | pair (i j : Id) (cx : Nat ⊕ Y) (lo hi : K.CT)
  | run (rid : Y) (lo hi : Id)
  | echo (nm : Tn) (i j : Id) (th : Y) (x : Vec)
  | late (rid : Y) (lo hi : Id) (m : Bool)
  | strm (l : Lab) (a b : Id) (m : Bool)
  | rkHash (rid : Y) (lo hi : Id)
  | seedHash (nonce : Y) (i : Id) (c : Nat)
  | dither (rid : Y) (salt : Bytes) (i : Id) (c : Nat)
  | wide
  /-- the layer: a tag from i to j; the stream of i under its sum; the hash of an expected tag, under that tag -/
  | vtag (i j : Id) (th : Y) (w : Wt)
  | stream (th : Y) (i : Id) (w : Wt)
  | thash (th : Y) (j i : Id)
  /-- XOF(private; inner private part‖sum_j), under the empty key -/
  | rcpt (x : Part K.CT) (sum : Bytes)
  /-- the draw (specs/moulin-majority-bytes.md, section 11): dr under the hedge, nonce and sv under dr, coins and seeds under sv -/
  | draw (kind : Nat) (nw : Bool) (per : Nat) (seed : Y)
  | nonce (e : K.EK) (per : Nat)
  | sv (e : K.EK) (per : Nat)
  | coins (tk : Tk) (i j : Id) (e : K.EK)
  | seed (th : Y) (i : Id) (c : Nat)
inductive Call
  | pub (c : PCall)
  | key (k : Bytes) (c : KCall K)

/-- Calls of the honest parties (and hash, ro and ek of the adversary). A natural number names a key in the store. -/
inductive BQ
  | hash (x : Bytes)
  | ro (c : Call K)
  | ek (p : Party)
  /-- the hedge of a party for its committee, drawn once -/
  | hedge (p : Party)
  /-- a new secret under h: run key, dr, sv, seed (64 bytes), or an expected tag (64 bytes) -/
  | derive (h : Nat) (c : KCall K)
  /-- encapsulate on coins under sv, to an honest party or to a key of the adversary -/
  | enc (sv : Nat) (tk : Tk) (i j : Id) (p : Party)
  | encTo (sv : Nat) (tk : Tk) (i j : Id) (e : K.EK)
  | dec (p : Party) (ct : K.CT)
  | pair (a b : Nat) (i j : Id) (cx : Nat ⊕ Y) (lo hi : K.CT)
  | eval (h : Nat) (c : KCall K)
  | check (h : Nat) (c : KCall K) (n : Nat) (tag : Bytes)
  /-- the sum of the tags that i expects under the keys l -/
  | vkey (th : Y) (i : Id) (w : Wt) (l : List (Id × Nat))
  /-- the message m with the secrets hs, under the stream of the sum sk -/
  | «seal» (sk : Nat) (th : Y) (i : Id) (w : Wt) (m : Inner) (hs : List Nat)
  /-- the test of the sum -/
  | sum (sk : Nat) (b : Bytes)
  /-- the adversary has named this string as a nonce; no effect in the real store -/
  | mention (y : Y)
  /-- the bytes of a pairwise key -/
  | tell (h : Nat)
inductive BA
  | y (y : Y)
  | big (b : Big)
  | ek (e : K.EK)
  | ct (ct : K.CT) (h : Nat)
  | h (h : Nat)
  | bit (b : Bool)
  | bytes (c : Bytes)

abbrev KP (α : Type) := Prog (KemQ K.toKem) (KemA K.toKem) α
structure BSt where
  τ : Table Bytes Y := []
  ro : Table (Call K) Big := []
  vals : List Bytes := []
  hedges : Table Party Y := []
  cnt : Party → Nat := fun _ => 0
variable {K}
/-- The length of a derived secret. -/
def KCall.len : KCall K → Nat | .vtag .. => 64 | _ => 64
noncomputable def roAt {α : Type} (s : BSt K) (c : Call K) (f : BSt K → Big → KP K α) : KP K α :=
  .coin (lazy (univ Big) s.ro c) fun r => f { s with ro := r.2 } r.1
def BSt.val (s : BSt K) (h : Nat) : Bytes := s.vals.getD h []
def BSt.give (s : BSt K) (v : Bytes) : KP K (BA K × BSt K) := .ret (.h s.vals.length, { s with vals := s.vals ++ [v] })
def coinsOf (b : Big) : Fin 32 → Fin 256 := fun i => b.1 ⟨i.val, by omega⟩
noncomputable def encOn (s : BSt K) (sv : Nat) (tk : Tk) (i j : Id) (e : K.EK) : KP K (BA K × BSt K) :=
  roAt s (.key (s.val sv) (.coins tk i j e)) fun s x =>
    .ret (.ct (K.encI e (coinsOf x)).1 s.vals.length, { s with vals := s.vals ++ [bytesOf (K.encI e (coinsOf x)).2] })
noncomputable def tagsAt {α : Type} (th : Y) (i : Id) (w : Wt) : List (Id × Nat) → BSt K → (BSt K → List Bytes → KP K α) → KP K α
  | [], s, f => f s []
  | x :: l, s, f => roAt s (.key (s.val x.2) (.vtag x.1 i th w)) fun s a => tagsAt th i w l s fun s r => f s (a.take 64 :: r)
/-- The game ends beyond cm ciphertexts on new coins for one party (specs/moulin-majority.md, section 15: ciphertexts count by draw and task). -/
noncomputable def box (cd : Codec) (cm : Nat) (s : BSt K) : BQ K → KP K (BA K × BSt K)
  | .hash x => .coin (lazy (univ Y) s.τ x) fun r => .ret (.y r.1, { s with τ := r.2 })
  | .ro c => roAt s c fun s b => .ret (.big b, s)
  | .ek p => .ask (.ek p) fun a => match a with | .ek e => .ret (.ek e, s) | _ => Prog.fail
  | .hedge p => .coin (lazy (univ Y) s.hedges p) fun r => BSt.give { s with hedges := r.2 } (bytesOf r.1)
  | .derive h c => roAt s (.key (s.val h) c) fun s x => s.give (x.take c.len)
  | .enc sv tk i j p => .ask (.ek p) fun a => match a with
      | .ek e => if (look s.ro (.key (s.val sv) (.coins tk i j e))).isSome then encOn s sv tk i j e
          else if cm ≤ s.cnt p then Prog.fail else encOn { s with cnt := upd s.cnt p (s.cnt p + 1) } sv tk i j e
      | _ => Prog.fail
  | .encTo sv tk i j e => encOn s sv tk i j e
  | .dec p ct => .ask (.dec p ct) fun a => match a with | .key k => s.give (bytesOf k) | _ => Prog.fail
  | .pair a b i j cx lo hi => roAt s (.key (s.val a) (.pair i j cx lo hi)) fun s x =>
      roAt s (.key (s.val b) (.pair j i cx lo hi)) fun s y => s.give (xorB (x.take 64) (y.take 64))
  | .eval h c => roAt s (.key (s.val h) c) fun s x => .ret (.big x, s)
  | .check h c n tag => roAt s (.key (s.val h) c) fun s x => .ret (.bit (decide (tag = x.take n)), s)
  | .vkey th i w l => tagsAt th i w l s fun s tags => s.give (sumOf tags)
  | .seal sk th i w m hs => roAt s (.key (s.val sk) (.stream th i w)) fun s z =>
      .ret (.bytes (xorB (cd.plain m (hs.map s.val)) (z.take (cd.plain m (hs.map s.val)).length)), s)
  | .sum sk b => .ret (.bit (decide (b = s.val sk)), s)
  | .mention _ => .ret (.bit true, s)
  | .tell h => .ret (.bytes (s.val h), s)
/-- The real store. The KEM serves keys and decapsulation; nk caps the parties. -/
noncomputable def boxSys (K : Kem1) (cd : Codec) (nk cm : Nat) : Sys (BQ K) (BA K) := over (box cd cm) {} (kemSys K.toKem nk 0 true)

end E2E.RO
