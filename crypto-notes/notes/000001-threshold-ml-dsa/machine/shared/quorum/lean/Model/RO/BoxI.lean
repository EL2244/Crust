import Model.RO.RGame
namespace E2E.RO
open Lean.Grind MM Fields Classical Skel E2E
variable (K : Kem1)

/-- The name of a key: known bytes; the key in a ciphertext for an honest party; a hedge; a derived secret; a pairwise key (i < j);
the sum of the tags under the keys l, where a key with bytes stands as (0, val of its tag). -/
inductive KN
  | val (v : Bytes)
  | base (n : Nat)
  | hedge (p : Party)
  | der (k : KN) (c : KCall K)
  | pair (a b : KN) (i j : Id) (cx : Nat ⊕ Y) (lo hi : K.CT)
  | vk (th : Y) (i : Id) (w : Wt) (ids : List Id) (l : List KN)
/-- A message under a waiting sum, with the names of its secrets and the bytes c that were shown. z, the stream with the message
added, counts only in the oldest entry of a sum. -/
structure Pend where
  sk : KN K
  m : Inner
  hs : List (KN K)
  z : Big
  c : Bytes
structure ISt where
  τ : Table Bytes Y := []
  ro : Table (Call K) Big := []
  names : List (KN K) := []
  /-- encapsulations by their coins; ciphertexts made for honest parties, with the name of their key; ciphertexts given to dec -/
  encs : Table ((KN K × Tk) × Id × Id × (Party ⊕ K.EK)) (K.CT × KN K) := []
  made : List (Party × K.CT × KN K) := []
  decd : List K.CT := []
  /-- answers under names; messages under waiting sums, the oldest last; bytes of names; a seed as another seed plus known bytes -/
  priv : Table (KN K × KCall K) Big := []
  pend : List (Pend K) := []
  opened : Table (KN K) Bytes := []
  link : Table (KN K) (KN K × Bytes) := []
  /-- nonces, outputs of calls on public inputs, and strings named as nonces -/
  seen : List Y := []
  /-- echo tags that were tested before they were made; only early reads or writes them -/
  early : Table (KN K × KCall K) Big := []

inductive HK | hedge | dr | sv | seed | out | inn | pair | run | tag | sk
  deriving DecidableEq
variable {K}
def KCall.makes : KCall K → Option (HK × HK)
  | .run .. => some (.pair, .run) | .draw .. => some (.hedge, .dr) | .sv .. => some (.dr, .sv) | .seed .. => some (.sv, .seed)
  | .vtag .. => some (.pair, .tag) | _ => none
/-- The kind of key under which the honest parties evaluate a call. -/
def KCall.kind : KCall K → Option HK
  | .echo .. => some .pair | .late .. => some .pair | .vtag .. => some .pair | .strm .. => some .run | .rkHash .. => some .run
  | .nonce .. => some .dr | .seedHash .. => some .seed | .dither .. => some .seed | .wide => some .seed | .thash .. => some .tag
  | _ => none
/-- Seeds, run keys and expected tags can open. Each answers for the calls of its kind. -/
def KN.opens : KN K → Option HK
  | .der _ (.seed ..) => some .seed | .der _ (.run ..) => some .run | .der _ (.vtag ..) => some .tag | _ => none
def zeros64 : Bytes := List.replicate 64 0

namespace ISt
variable (s : ISt K)
def name (h : Nat) : KN K := s.names.getD h (.val [])
def push (n : KN K) : ISt K := { s with names := s.names ++ [n] }
def give (n : KN K) : KP K (BA K × ISt K) := .ret (.h s.names.length, s.push n)
noncomputable def bytes : KN K → Option Bytes | .val v => some v | n => look s.opened n
/-- The opened name that answers the call c under the bytes v. -/
noncomputable def owner (v : Bytes) (c : KCall K) : Option (KN K) :=
  (s.opened.find? fun e => e.2 = v ∧ e.1.opens ≠ none ∧ e.1.opens = c.kind).map (·.1)
/-- The answer under a name. -/
noncomputable def under {α : Type} (n : KN K) (c : KCall K) (f : ISt K → Big → KP K α) : KP K α :=
  .coin (lazy (univ Big) s.priv (n, c)) fun r => f { s with priv := r.2 } r.1
/-- A call of the oracle. The game ends if a new answer on public inputs, or a new hash of a private part, starts with a string that
was seen. -/
noncomputable def call {α : Type} (c : Call K) (f : ISt K → Big → KP K α) : KP K α :=
  match (match c with | .key v c' => (s.owner v c').map fun n => (n, c') | _ => none), look s.ro c, c with
  | some x, _, _ => s.under x.1 x.2 f
  | none, some b, _ => f s b
  | none, none, .pub _ => .coin (unifT Big) fun b =>
      if b.y ∈ s.seen then Prog.fail else f { s with ro := (c, b) :: s.ro, seen := b.y :: s.seen } b
  | none, none, .key _ (.rcpt ..) => .coin (unifT Big) fun b =>
      if b.y ∈ s.seen then Prog.fail else f { s with ro := (c, b) :: s.ro, seen := b.y :: s.seen } b
  | none, none, .key .. => .coin (unifT Big) fun b => f { s with ro := (c, b) :: s.ro } b
noncomputable def half {α : Type} (n : KN K) (c : KCall K) (f : ISt K → KN K → KP K α) : KP K α :=
  match n with
  | .val v => s.call (.key v c) fun s x => f s (.val (x.take 64))
  | n => f s n
/-- Give the names l their bytes. The game ends if the adversary was there first or two names of a kind meet. -/
noncomputable def reveal {α : Type} : List (KN K × Bytes) → ISt K → (ISt K → KP K α) → KP K α
  | [], s, f => f s
  | x :: l, s, f =>
    if (∃ c b, c.kind = x.1.opens ∧ (.key x.2 c, b) ∈ s.ro) ∨ ∃ e ∈ s.opened, e.2 = x.2 ∧ e.1.opens = x.1.opens then Prog.fail
    else reveal l { s with opened := x :: s.opened } f
noncomputable def root (n : KN K) : KN K × Bytes := (look s.link n).getD (n, zeros64)
/-- Open a seed or run key, and all that is linked to it. -/
noncomputable def expose {α : Type} (n : KN K) (f : ISt K → KP K α) : KP K α :=
  if (s.bytes n).isSome then f s else .coin (unifT Y) fun y =>
    reveal (((s.root n).1, bytesOf y) :: (s.link.filter (·.2.1 = (s.root n).1)).map fun e => (e.1, xorB (bytesOf y) e.2.2)) s f
noncomputable def exposeAll {α : Type} : List (KN K) → ISt K → (ISt K → KP K α) → KP K α
  | [], s, f => f s
  | n :: l, s, f => s.expose n fun s => exposeAll l s f
noncomputable def vals (l : List (KN K)) : List Bytes := l.map fun n => (s.bytes n).getD []
/-- The XOR of the secrets a and b, where b is new in its place. -/
noncomputable def tie {α : Type} (a b : KN K) (f : ISt K → Bytes → KP K α) : KP K α :=
  if a = b then f s zeros64
  else if s.bytes a = none ∧ s.bytes b = none ∧ look s.link b = none ∧ ∀ e ∈ s.link, e.2.1 ≠ b then .coin (unifT Y) fun d =>
    f { s with link := (b, (s.root a).1, xorB (s.root a).2 (bytesOf d)) :: s.link } (bytesOf d)
  else s.expose a fun s => s.expose b fun s => f s (xorB ((s.bytes a).getD []) ((s.bytes b).getD []))
noncomputable def tieAll {α : Type} : List (KN K × KN K) → ISt K → (ISt K → List Bytes → KP K α) → KP K α
  | [], s, f => f s []
  | x :: l, s, f => s.tie x.1 x.2 fun s d => tieAll l s fun s r => f s (d :: r)

/-- The components of the name vk. -/
noncomputable def comps {α : Type} (th : Y) (i : Id) (w : Wt) :
    List (Id × KN K) → ISt K → (ISt K → List (Id × KN K) → KP K α) → KP K α
  | [], s, f => f s []
  | (j, .val v) :: l, s, f => s.call (.key v (.vtag j i th w)) fun s a => comps th i w l s fun s r => f s ((0, .val (a.take 64)) :: r)
  | x :: l, s, f => comps th i w l s fun s r => f s (x :: r)
/-- The tag of a component is known: it stands in the name, or it was sent. -/
def Known (th : Y) (i : Id) (w : Wt) (x : Id × KN K) : Prop :=
  (∃ v, x.2 = .val v) ∨ (look s.priv (x.2, .vtag x.1 i th w)).isSome
noncomputable def tagOf (th : Y) (i : Id) (w : Wt) : Id × KN K → Bytes
  | (_, .val t) => t
  | (j, n) => ((look s.priv (n, .vtag j i th w)).map (·.take 64)).getD []
/-- The stream that turns the bytes p into the first bytes of z. -/
def streamOf (p : Bytes) (z : Big) : Big :=
  (fun n => if n.val < p.length then Fin.ofNat 256 ((z.1 n).val ^^^ p.getD n 0) else z.1 n, z.2)
/-- The oldest message under the sum n. -/
noncomputable def oldest (n : KN K) : Option (Pend K) := (s.pend.filter (·.sk = n)).getLast?
/-- Give bytes to the waiting sum n, open the secrets of its messages, and enter its stream into the oracle. The game ends if the
adversary was there first. -/
noncomputable def unlock (cd : Codec) {α : Type} (n : KN K) (f : ISt K → KP K α) : KP K α :=
  match n with
  | .vk th i w ids l =>
      let v := sumOf ((ids.zip l).map (s.tagOf th i w))
      exposeAll ((s.pend.filter (·.sk = n)).flatMap (·.hs)) s fun s =>
      if (look s.ro (.key v (.stream th i w))).isSome then Prog.fail else
      f { s with
        opened := (n, v) :: s.opened
        ro := ((s.oldest n).map fun e => (.key v (.stream th i w), streamOf (cd.plain e.m (s.vals e.hs)) e.z)).toList ++ s.ro }
  | _ => f s
/-- The sums that wait and whose tags are all known. -/
noncomputable def due : List (KN K) := (s.names.filter fun n => match n with
  | .vk th i w ids l => s.bytes n = none ∧ ∀ x ∈ ids.zip l, s.Known th i w x
  | _ => False).eraseDups
noncomputable def unlockAll (cd : Codec) {α : Type} : List (KN K) → ISt K → (ISt K → KP K α) → KP K α
  | [], s, f => f s
  | n :: l, s, f => s.unlock cd n fun s => unlockAll cd l s f
/-- A tag under the secret key n is sent. -/
noncomputable def send (cd : Codec) {α : Type} (n : KN K) (c : KCall K) (f : ISt K → Big → KP K α) : KP K α :=
  match look s.priv (n, c) with
  | some x => f s x
  | none => .coin (unifT Big) fun x =>
      reveal (if .der n c ∈ s.names then [(.der n c, x.take 64)] else []) { s with priv := ((n, c), x) :: s.priv } fun s =>
      unlockAll cd s.due s fun s => f s x
noncomputable def sendAll (cd : Codec) {α : Type} : List (KN K × KCall K) → ISt K → (ISt K → KP K α) → KP K α
  | [], s, f => f s
  | x :: l, s, f => s.send cd x.1 x.2 fun s _ => sendAll cd l s f
/-- The waiting sums for the stream of i on th. -/
noncomputable def waiting (th : Y) (i : Id) (w : Wt) : List (KN K) := (s.names.filter fun n => match n with
  | .vk th' i' w' .. => th' = th ∧ i' = i ∧ w' = w ∧ s.bytes n = none
  | _ => False).eraseDups
/-- The tags under secret keys in a sum. -/
def secretTags : KN K → List (KN K × KCall K)
  | .vk th i w ids l => (ids.zip l).filterMap fun x => match x.2 with | .val _ => none | n => some (n, .vtag x.1 i th w)
  | _ => []
def again (c : K.CT × KN K) : KP K (BA K × ISt K) := .ret (.ct c.1 s.names.length, s.push c.2)
end ISt

noncomputable def boxI (cd : Codec) (kem : Bool) (s : ISt K) : BQ K → KP K (BA K × ISt K)
  | .hash x => .coin (lazy (univ Y) s.τ x) fun r => .ret (.y r.1, { s with τ := r.2 })
  | .ro c => s.call c fun s b => .ret (.big b, s)
  | .ek p => .ask (.ek p) fun a => match a with | .ek e => .ret (.ek e, s) | _ => Prog.fail
  | .mention y => .ret (.bit true, { s with seen := y :: s.seen })
  | .tell h => .ret (match s.name h with | .val v => .bytes v | _ => .bit false, s)
  | .hedge p => s.give (.hedge p)
  | .derive h c => match s.name h, c with
      | .val v, c => s.call (.key v c) fun s x => s.give (.val (x.take c.len))
      | n, .seed .. => if kem then s.give (.der n c) else s.under n c fun s x => s.give (.val (x.take 64))
      | n, .vtag .. => (match look s.priv (n, c) with | some x => s.give (.val (x.take 64)) | none => s.give (.der n c))
      | n, c => s.give (.der n c)
  | .enc sv tk i j p => match look s.encs ((s.name sv, tk), i, j, .inl p) with
      | some c => s.again c
      | none => .ask (.enc p) fun a => match a with
        | .ct ct k => if ct ∈ s.made.map (·.2.1) ∨ ct ∈ s.decd then Prog.fail else
            let n : KN K := if kem then .base s.names.length else .val (bytesOf k)
            ISt.again { s with encs := (((s.name sv, tk), i, j, .inl p), (ct, n)) :: s.encs, made := (p, ct, n) :: s.made } (ct, n)
        | _ => Prog.fail
  | .encTo sv tk i j e => match look s.encs ((s.name sv, tk), i, j, .inr e) with
      | some c => s.again c
      | none => .coin (K.enc e) fun r => ISt.again
          { s with encs := (((s.name sv, tk), i, j, .inr e), (r.1, .val (bytesOf r.2))) :: s.encs } (r.1, .val (bytesOf r.2))
  | .dec p ct => .ask (.dec p ct) fun a => match a, s.made.find? fun e => kem ∧ e.1 = p ∧ e.2.1 = ct with
      | .key _, some e => ISt.give { s with decd := ct :: s.decd } e.2.2
      | .key k, none => ISt.give { s with decd := ct :: s.decd } (.val (bytesOf k))
      | _, _ => Prog.fail
  | .pair a b i j cx lo hi => s.half (s.name a) (.pair i j cx lo hi) fun s u => s.half (s.name b) (.pair j i cx lo hi) fun s v =>
      match u, v with
      | .val x, .val y => s.give (.val (xorB x y))
      | u, v => s.give (if i < j then .pair u v i j cx lo hi else .pair v u j i cx lo hi)
  | .eval h c => match s.name h, c with
      | .val v, c => s.call (.key v c) fun s x => .ret (.big x, s)
      | n, .vtag .. => s.send cd n c fun s x => .ret (.big x, s)
      | n, .nonce .. => (match look s.priv (n, c) with
        | some x => .ret (.big x, s)
        | none => .coin (unifT Big) fun x => if x.y ∈ s.seen then Prog.fail else
            .ret (.big x, { s with priv := ((n, c), x) :: s.priv, seen := x.y :: s.seen }))
      | n, c => s.under n c fun s x => .ret (.big x, s)
  | .check h c n tag => match s.name h with
      | .val v => s.call (.key v c) fun s x => .ret (.bit (decide (tag = x.take n)), s)
      | k => .ret (.bit (match look s.priv (k, c) with | some x => decide (tag = x.take n) | none => false), s)
  | .vkey th i w l => ISt.comps th i w (l.map fun x => (x.1, s.name x.2)) s fun s r =>
      let n : KN K := .vk th i w (r.map (·.1)) (r.map (·.2))
      if s.bytes n = none ∧ n ∉ s.names ∧ ∀ x ∈ r, s.Known th i w x then
        ISt.give { s with opened := (n, sumOf (r.map (s.tagOf th i w))) :: s.opened } n
      else if n ∈ s.names ∨ s.waiting th i w = [] then s.give n
      else ISt.sendAll cd ((n :: s.waiting th i w).flatMap ISt.secretTags) s fun s =>
        ISt.give { s with opened := (n, sumOf (r.map (s.tagOf th i w))) :: s.opened } n
  | .seal sk th i w m hs =>
      let n := s.name sk; let l := hs.map s.name
      match s.bytes n, s.oldest n, s.pend.find? fun e => e.sk = n ∧ e.m = m ∧ e.hs = l with
      | some v, _, _ => ISt.exposeAll l s fun s => s.call (.key v (.stream th i w)) fun s z =>
          .ret (.bytes (xorB (cd.plain m (s.vals l)) (z.take (cd.plain m (s.vals l)).length)), s)
      | none, _, some e => .ret (.bytes e.c, s)
      | none, none, none => .coin (unifT Big) fun z =>
          let c := z.take (64 + 64 * l.length + (cd.enc m).length)
          .ret (.bytes c, { s with pend := ⟨n, m, l, z, c⟩ :: s.pend })
      | none, some e, none =>
          if e.m = m ∧ e.hs.length = l.length then ISt.tieAll (e.hs.zip l) s fun s ds =>
            let c := xorB e.c (List.replicate 64 0 ++ ds.flatten ++ List.replicate (cd.enc m).length 0)
            .ret (.bytes c, { s with pend := ⟨n, m, l, e.z, c⟩ :: s.pend })
          else ISt.exposeAll (e.hs ++ l) s fun s =>
            let p := cd.plain m (s.vals l)
            let c := xorB p ((ISt.streamOf (cd.plain e.m (s.vals e.hs)) e.z).take p.length)
            .ret (.bytes c, { s with pend := ⟨n, m, l, e.z, c⟩ :: s.pend })
  | .sum sk b => .ret (.bit (match s.bytes (s.name sk) with | some v => decide (b = v) | none => false), s)
/-- real: the KEM below is the real one. -/
noncomputable def boxISys (K : Kem1) (cd : Codec) (nk cm : Nat) (kem real : Bool) : Sys (BQ K) (BA K) :=
  over (boxI cd kem) {} (kemSys K.toKem nk cm real)

def KCall.isEcho : KCall K → Bool | .echo .. => true | _ => false
/-- An echo tag under a key without bytes has not been made. -/
def ISt.Unmade (s : ISt K) (h : Nat) (c : KCall K) : Prop := c.isEcho = true ∧ (∀ v, s.name h ≠ .val v) ∧ look s.priv (s.name h, c) = none
/-- The store bx, where a test of a tag that was not made draws the tag, and a hit ends the game. -/
noncomputable def early (bx : ISt K → BQ K → KP K (BA K × ISt K)) (s : ISt K) : BQ K → KP K (BA K × ISt K)
  | .check h c n tag => if s.Unmade h c ∧ n = 32 then .coin (lazy (univ Big) s.early (s.name h, c)) fun r =>
        if tag = r.1.take 32 then Prog.fail else .ret (.bit false, { s with early := r.2 })
      else bx s (.check h c n tag)
  | .eval h c => if s.Unmade h c then .coin (lazy (univ Big) s.early (s.name h, c)) fun r =>
        .ret (.big r.1, { s with priv := ((s.name h, c), r.1) :: s.priv, early := s.early.filter (·.1 ≠ (s.name h, c)) })
      else bx s (.eval h c)
  | q => bx s q
noncomputable def boxESys (K : Kem1) (cd : Codec) (nk cm : Nat) : Sys (BQ K) (BA K) :=
  over (early (boxI cd true)) {} (kemSys K.toKem nk cm false)

/-- The calls that made the handles, in order. -/
def makers : List (BQ K × BA K) → List (BQ K)
  | [] => []
  | (q, a) :: h => makers h ++ match a with | .h _ => [q] | .ct .. => [q] | _ => []
def BQ.hk : BQ K → Option HK
  | .hedge _ => some .hedge | .derive _ c => c.makes.map (·.2) | .enc .. => some .out | .encTo .. => some .out
  | .dec .. => some .inn | .pair .. => some .pair | .vkey .. => some .sk | _ => none
def kindAt (h : List (BQ K × BA K)) (n : Nat) : Option HK := ((makers h)[n]?).bind BQ.hk
/-- The chain of calls from a hedge to the handle n. -/
def chain (l : List (BQ K)) : Nat → Nat → Option (Party × List (KCall K))
  | 0, _ => none
  | f + 1, n => match l[n]? with
    | some (.hedge p) => some (p, [])
    | some (.derive h c) => (chain l f h).map fun x => (x.1, c :: x.2)
    | _ => none
def Fair (cd : Codec) (h : List (BQ K × BA K)) : BQ K → Prop
  | .derive k c => ∃ x o, c.makes = some (x, o) ∧ kindAt h k = some x
  | .enc sv tk i j p => kindAt h sv = some .sv ∧
      (∀ sv' e a, (.encTo sv' tk i j e, a) ∈ h → chain (makers h) 4 sv' ≠ chain (makers h) 4 sv) ∧
      ∀ sv' p' a, (.enc sv' tk i j p', a) ∈ h → chain (makers h) 4 sv' = chain (makers h) 4 sv → p' = p
  | .encTo sv tk i j e => kindAt h sv = some .sv ∧ K.ok e = true ∧
      ∀ sv' p a, (.enc sv' tk i j p, a) ∈ h → chain (makers h) 4 sv' ≠ chain (makers h) 4 sv
  | .pair a b i j _ lo hi => i ≠ j ∧ kindAt h a = some .out ∧ kindAt h b = some .inn ∧
      (∃ q, (q, .ct (if i < j then lo else hi) a) ∈ h) ∧ ∃ p, (.dec p (if i < j then hi else lo), .h b) ∈ h
  | .eval k c => kindAt h k = c.kind ∧ c.kind ≠ none
  | .check k c n _ => match c with
      | .echo .. => kindAt h k = some .pair ∧ n = 32
      | .vtag .. => kindAt h k = some .pair ∧ n = 64
      | _ => False
  | .vkey _ _ _ l => (l.map (·.1)).Nodup ∧ ∀ x ∈ l, kindAt h x.2 = some .pair
  | .seal sk th i w m hs => (∃ l, (makers h)[sk]? = some (.vkey th i w l)) ∧
      (∀ a ∈ hs, kindAt h a = some .seed ∨ kindAt h a = some .run) ∧ 64 + 64 * hs.length + (cd.enc m).length ≤ 2 ^ 25
  | .sum sk _ => kindAt h sk = some .sk
  | .tell k => kindAt h k = some .pair
  | _ => True
noncomputable def fair (cd : Codec) (S : Sys (BQ K) (BA K)) : Sys (BQ K) (BA K) where
  σ := List (BQ K × BA K) × S.σ
  init := S.init.map fun s => ([], s)
  step s q := if Fair cd s.1 q then (S.step s.2 q).map fun r => (r.1, ((q, r.1) :: s.1, r.2)) else .zero

end E2E.RO
