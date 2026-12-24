import MoulinUnaided.Whole.Pairwise.Prf
/-! # Channels with long-term keys bound during the game: the store of pairwise keys

This module defines the store of pairwise keys for the channels of the protocol when parties receive their long-term
keys during the game. The store holds a number of honest long-term keys, and a party keeps the first such key it is
given. The derivation of pairwise keys gives the key 0 in two cases: the deriving party has no long-term key, or the
ciphertext is under a key other than the receiver's. The ideal parts are decapsulation and the PRF, which the store
asks as oracles. From level 1 on, the store replaces decapsulation of ciphertexts between honest parties, drawn ahead,
by oracle queries for the PRF under their keys. From level 2 on, it replaces pairwise keys between honest parties by
named keys. From level 3 on, a test fails when its key is a named key and no honest party tagged the echo under that
key. Beyond the protocol, the adversary may give honest long-term keys to corrupt parties, ask for the PRF under keys
that an owner of a long-term key decapsulates, read stored keys that are marked, and set a flag that counts as a win. -/
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset
variable {G : Setup}

/-- The number of honest long-term keys, and the cap on the ciphertexts that honest parties send under one of them. -/
structure Hosts (G : Setup) where (count cap : ℕ)
variable (N : Hosts G)
/-- An honest long-term key, given by its index. -/
abbrev Host := Fin N.count
/-- A ciphertext between honest parties, drawn ahead. It consists of the honest long-term key under which it is made and
its number in the order of use. -/
abbrev Slot := Host N × Fin N.cap
/-- A ciphertext between honest parties, drawn ahead, with the parties that send and receive it. `honest` states that
`sender` and `receiver` are honest and distinct. -/
structure Use where (slot : Slot N) (sender receiver : Party G) (honest : sender ∉ G.C ∧ receiver ∉ G.C ∧ sender ≠ receiver)
variable {N} {T : Kinds}
/-- The queries that the store asks of the ideal parts. `dec` decapsulates `c` under the honest long-term key `a`. `table`
asks for the PRF under the key of a ciphertext drawn ahead, and `named` asks for the PRF under a named key. -/
inductive Ora (N : Hosts G) (T : Kinds)
  | dec (a : Host N) (c : Bytes) | table (s : Slot N) (x : Input G T) | named (k : Known G T) (x : Input G T)
/-- The reply to a query. Decapsulation returns a block, and a PRF query returns a value of the type that its input `x`
names. -/
abbrev Ora.Reply : Ora N T → Type | dec .. => Block | table _ x | named _ x => x.Val
instance (y : Ora N T) : Fintype y.Reply := by cases y <;> infer_instance
instance (y : Ora N T) : Nonempty y.Reply := by cases y <;> infer_instance
/-- Programs that ask the queries of `Ora` and receive their replies. -/
abbrev Asking (N : Hosts G) (T : Kinds) := Coin.Prog (Ora N T) Ora.Reply

/-- The calls to the store. `pair` derives the pairwise key of an honest sender with an honest receiver on a ciphertext
drawn ahead. `pairC` derives the pairwise key of party `j` with the corrupt party `i` from its own ciphertext and key
`own`. `outside`, `eval` and `test` evaluate the PRF or check a tag; `bind` gives long-term keys to parties that have
none; `read` reads a stored key; and `agree` and `lose` may set the flag that counts as a win. -/
inductive Svc (N : Hosts G) (T : Kinds)
  | pair (s : Use N) (label : T.L) (ct : Bytes) | pairC (j : Party G) (i : G.C) (own : Bytes × Block) (label : T.L) (ct : Bytes)
  | outside (a : Host N) (ct y : Bytes) | bind (h : Party G → Option (Host N)) | eval (h : ℕ) (x : Input G T) | test (h : ℕ) (e : Heard G T) (t : Block)
  | agree (h h' : ℕ) | lose | read (h : ℕ)
/-- The reply to a call. A derivation of a pairwise key returns the handle of the stored key, `outside` returns a block,
and `eval` returns a value of the type of its input. `test` returns a Boolean, `read` returns an optional block, and
the other calls return nothing. -/
abbrev Svc.Reply : Svc N T → Type
  | pair .. | pairC .. => ℕ | outside .. => Block | eval _ x => x.Val | test .. => Bool | read _ => Option Block | _ => Unit
/-- The state of the store. `keys` lists the stored keys, each a block or a named key, with a mark; a key is marked when a
corrupt party takes part in its derivation or when the derivation gave the key 0. `sent` lists the pairs of a named
key and an echo that honest parties tagged, and `lost` is the flag that counts as a win. The last field gives the
honest long-term key of each party that has one. -/
structure Vault (N : Hosts G) (T : Kinds) where
  (keys : List (Bool × (Block ⊕ Known G T))) (sent : List (Known G T × Heard G T)) (lost : Bool) (host : Party G → Option (Host N))
/-- The empty store: no keys, no tags, the flag unset, and no party with a long-term key. -/
def Vault.empty : Vault N T := ⟨[], [], false, fun _ => none⟩
/-- The key at handle `h`, or the block 0 when no key has that handle. -/
def Vault.key (v : Vault N T) (h : ℕ) : Block ⊕ Known G T := (v.keys.getD h (false, .inl 0)).2
/-- Appends the key `k` with the mark `shared` and returns its handle with the new store. -/
def Vault.add (v : Vault N T) (shared : Bool) (k : Block ⊕ Known G T) : ℕ × Vault N T :=
  (v.keys.length, { v with keys := v.keys ++ [(shared, k)] })
/-- Sets the flag that counts as a win when `p` holds, and leaves the flag set if it was already set. -/
def Vault.flag (v : Vault N T) (p : Prop) : Unit × Vault N T := ((), { v with lost := v.lost || decide p })
variable (f : Prf G T) (level : ℕ) (tab : Slot N → Bytes)
/-- The PRF on `x` under the key that the owner of the long-term key `a` decapsulates from `c`. From level 1 on, when `c`
is a ciphertext drawn ahead under `a`, the store instead asks the oracle for the PRF under the key of that ciphertext. -/
def opened (a : Host N) (c : Bytes) (x : Input G T) : Asking N T x.Val :=
  if h : 1 ≤ level ∧ ∃ s : Slot N, s.1 = a ∧ tab s = c then Coin.call (Ora.table h.2.choose x)
  else (f · x) <$> Coin.call (Ora.dec a c)
/-- The PRF on `x` under the key at handle `h`. The store computes it with `f` for a block and asks the oracle for it for
a named key. -/
def Vault.value (v : Vault N T) (h : ℕ) (x : Input G T) : Asking N T x.Val :=
  (v.key h).elim (fun k => pure (f k x)) fun k => Coin.call (Ora.named k x)
/-- From level 3 on, the key at handle `h` is a named key, and no honest party made a tag on `e` under it. -/
def Vault.Unsent (v : Vault N T) (h : ℕ) (e : Heard G T) : Prop := 3 ≤ level ∧ ∃ k, v.key h = .inr k ∧ (k, e) ∉ v.sent
/-- The store answers one call and updates its state. `pair` and `pairC` store the key 0 when the deriving party `j` has
no long-term key. `pair` also stores it when the receiver's long-term key is not the key of the ciphertext. Otherwise
`pair` stores a named key from level 2 on. Below level 2 it stores the sum of two PRF values: one under the key of the
ciphertext drawn ahead, and one under the key that the sender's long-term key decapsulates from `ct`. `pairC` stores a
marked sum of the PRF under its own key and the PRF under the key decapsulated from `ct`. `bind` gives long-term keys
to parties that have none. `read` returns a stored block only when it is marked. A test fails when the key is named,
the level is at least 3, and no honest party tagged the echo under that key. `agree` sets the flag that counts as a
win when two stored keys differ, and `lose` sets it at once. -/
def vault : (y : Svc N T) → Vault N T → Asking N T (y.Reply × Vault N T)
  | .pair s label ct, v => let j := s.sender; let i := s.receiver; let c := ctx j i (tab s.slot) ct
    match v.host j with
    | some b => if v.host i ≠ some s.slot.1 then pure (v.add true (.inl 0)) else
      if 2 ≤ level then pure (v.add false (.inr (.made (min i j) (max i j) label c))) else do
        let mine : Block ← Coin.call (Ora.table s.slot (.pair j i label c))
        pure (v.add false (.inl (mine + (← opened f level tab b ct (.pair i j label c)))))
    | none => pure (v.add true (.inl 0))
  | .pairC j i own label ct, v => let c := ctx j i own.1 ct
    match v.host j with
    | some b => do pure (v.add true (.inl (f own.2 (.pair j i label c) + (← opened f level tab b ct (.pair i j label c)))))
    | none => pure (v.add true (.inl 0))
  | .bind h, v => pure ((), { v with host := fun j => (v.host j).or (h j) })
  | .outside a ct y, v => (·, v) <$> opened f level tab a ct (.outside y)
  | .eval h x, v => (·, match x, v.key h with | .echo e, .inr k => { v with sent := (k, e) :: v.sent } | _, _ => v) <$>
      v.value f h x
  | .test h e t, v => if v.Unsent level h e then pure (false, v) else
      (fun t' : Block => (decide (t = t'), v)) <$> v.value f h (.echo e)
  | .agree h h', v => pure (v.flag (v.key h ≠ v.key h'))
  | .lose, v => pure (v.flag True)
  | .read h, v => pure ((v.keys[h]?.filter (·.1)).bind (·.2.getLeft?), v)
end MoulinUnaided.Whole.Pairwise.OnHosts
