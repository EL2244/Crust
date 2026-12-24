import Refine.Seed.Statement.Links
import Refine.Seed.Statement.Top
import Seed.Statement.LockMany

/-!
# The bounds on sealed messages hold for the games played with the code's calls

A sender seals with Key::seal, and a reader runs Key::released, Key::open and Opened::unseal. This file plays two games
of the model with these calls, on bytes: the game of one key (Seed.Statement.Timelock) and the game of many messages and
rows beside the seed's game (Seed.Statement.LockMany). H(tag; ·), H(mask; ·) and H(reject; ·) are random oracles: extOf
runs the code with the game's tables in place of these hashes, and its other outside calls are any that meet LocksAre
and KemIs, which says what the claims need of ML-KEM. A written-out wrapper turns each adversary of the code's game into
one of the model's game with the same view and no more calls, so the model's bounds carry. Where an answer holds what
the code returns, none says that it did not return, and some none that it, or the game, refused. An honest message to a
key of FIPS 203's distribution opens up to the KEM's failure rate, for any hashes. The committee's keys have this
distribution up to 2^-261, and a view has no key with chance below 2^-83 (Seed.Statement.Keys).

What stays the model's. (1) The values a and ω behind a key are ideal draws, and t = A s + e, the offset and P_v(0) are
computed from them and from the seed's game as the model does. The code makes the key from these (matrix_seed and
Key::new), writes its leaf and adds the offset. The key generation on shares, the keys' tree and the votes that open
P_v(0) are not in these games. The game of one key shows no offset, so it is a step of the proof and not a deployment.
(2) The seed's calls, its dealing and its capsules are the model's ideal ones, runs are fixed before the draw, and all
sessions share one setup. (3) ML-KEM is outside. Its security and failure rate are terms of the bounds, in which the
parts gen and prf of kem, which no code here calls, stand for G and PRF of FIPS 203's key generation. KemIs asks that
SampleNTT ends on each seed. (4) Labels have at most 2^20 bytes, senders are honest and draw uniform coins, and
adversaries are classical. The game's rule keeps a challenged row closed to the end. That a sender names the setup of a
live epoch and the highest view that may be open (up) is its own duty, and guards nothing here. (5) A reader's candidate is the true one. For a
candidate from anyone, see Verdicts in Refine.Seed.Statement.Links. (6) The game of many messages covers one message
to a row named at any time, at the factor R. The games of Seed.Statement.Lock, LockAdaptive and LockBatch give all rows
one H(reject; ·), where the code's reads run and view, so they are not played here, and nor is the sealed message of
Seed.Statement.Epoch.
-/

noncomputable section
namespace Refine.Seed.LockTop

open Aeneas Aeneas.Std Aeneas.Std.WP Classical Common
open _root_.Seed (chance share)
open _root_.Seed.Keys (Rho rho pack cbd)
open _root_.Seed.Timelock (Word Kem Ek Sent Draws sealMsg verdict cca toCca toFind advG advPrf fails failsStock)
open _root_.Seed.Setup (ManyDraws ManyCall ManyState KeyedRow manyHost nameRow point tail205 toTimelock toOne)

/-! ## Model values as the code's values -/

/-- The tables of H(tag; ·), H(mask; ·) and H(reject; ·) for one view. -/
abbrev Hashes := _root_.Seed.Timelock.Tables Label Capsule
/-- The 32 bytes whose bits are w. -/
def unbits (w : Word) : Key := epsilon fun k => bitsOf k = w
/-- A list as a slice, field values as words, and numbers below 256 as bytes. -/
def sliceOf {α : Type} (l : List α) : Slice α := if h : l.length ≤ Usize.max then .from l h else .from [] (by simp)
def wordsAt (l : List F) : Slice U16 := sliceOf (l.map word)
def octetsAt (l : List ℕ) : Slice U8 := sliceOf (l.map fun x => Rust.unbyte (.ofNat 256 x))
/-- What a call returns, or none if it does not return. -/
def ran {α : Type} (x : Result α) : Option α := if h : ∃ o, x = .ok o then some h.choose else none

/-- A vector in NTT form, as 1,024 values. -/
def ntts (t : _root_.Seed.Keys.Vec) : List F :=
  List.ofFn fun c : Fin 1024 => nttOne (t ⟨c.val / 256, by omega⟩) ⟨c.val % 256, Nat.mod_lt _ (by norm_num)⟩
/-- The 32 bytes of a matrix seed, low byte first, and FIPS 203's encapsulation key: t in NTT form, then the seed. -/
def rhoBytes (r : Rho) : List ℕ := List.ofFn fun i : Fin 32 => r.val / 256 ^ i.val % 256
def ekBytes (x : Ek) : List ℕ := encoded x.2 ++ rhoBytes x.1
/-- The 1,632 bytes of a sealed message. -/
def sentBytes (b : Sent Capsule) : List ℕ := sealedBytes (capsuleBytes b.1) (unbits b.2.1) (unbits b.2.2)

/-- What the claims need of ML-KEM: on the bytes of each key, Encaps and Decaps are those of the model's kem, and
SampleNTT gives the transforms of its matrix. -/
def KemIs [varve_keys.Ext] (L : Locks) (kem : Kem Capsule) : Prop :=
  (∀ x m, L.encaps (ekBytes x) m =
    some (capsuleBytes (kem.encaps x (bitsOf m)).2, unbits (kem.encaps x (bitsOf m)).1)) ∧
  (∀ x, DecapsIs L kem (ekBytes x) x) ∧
  ∀ (r : Rho) (s : Slice U8), Rust.nats s.val = rhoBytes r → ∀ i j : Usize, i.val < 4 → j.val < 4 →
    varve_keys.hash.matrix_entry s i j ⦃ e => e.length = 256 ∧ Reduced e.val ∧
      ∀ i' j' : Fin 4, i'.val = i.val → j'.val = j.val → block (fvs e.val) 0 = nttOne (kem.Ex r i' j') ⦄

/-- The code's outside calls with tables in place of three hashes: H(tag; ·) and H(reject; ·) read the tables that tb
gives for a run and view, H(mask; ·) reads mask, and base answers elsewhere. -/
abbrev extOf (base : varve_keys.Ext) (mask : Word × Word → Word) (tb : Dig → ℕ → Option (Hashes)) :
    varve_keys.Ext :=
  { base with
    hash_tag := fun r v κ l c m => match tb (dig r) v.val with
      | some T => if h : l.val.length ≤ 2 ^ 20 ∧ c.val.length = 1568 then .ok (keyArr (unbits (T.1 (bitsOf (key κ),
          ⟨⟨l.val.length, Nat.lt_succ_of_le h.1⟩, Rust.fixed _ l.val⟩, Rust.fixed 1568 c.val, bitsOf (key m)))))
        else base.hash_tag r v κ l c m
      | none => base.hash_tag r v κ l c m
    hash_mask := fun κ t => if t.val.length = 32 then
      .ok (keyArr (unbits (mask (bitsOf (key κ), bitsOf (Rust.fixed 32 t.val))))) else base.hash_mask κ t
    hash_reject := fun r v b => match tb (dig r) v.val, unpack12 (Rust.nats b.val) 205 with
      | some T, some u => .ok (keyArr (unbits (T.2.2 fun g => (u.getD g.val 0 : F))))
      | _, _ => base.hash_reject r v b }

/-! ## The code's calls on one key -/

/-- The code's key of a view, from the matrix seed, the vector t and the offset. The session's name, which no hash here reads, is zeros. -/
def keyAt [varve_keys.Ext] (run : Dig) (view : Usize) (ρ : Array U8 32#usize) (t : _root_.Seed.Keys.Vec)
    (offset : Fin 205 → F) : Result varve_keys.key.Key :=
  varve_keys.key.Key.new (digArr 0) (digArr run) view (wordsAt (ntts t)) ρ (wordsAt (List.ofFn offset))
/-- The same, with the matrix seed that the values ω give. -/
def codeKey [varve_keys.Ext] (run : Dig) (view : Usize) (ω : Fin 44 → F) (t : _root_.Seed.Keys.Vec)
    (offset : Fin 205 → F) : Result varve_keys.key.Key := do
  let ρ ← varve_keys.secret.matrix_seed (wordsAt (List.ofFn ω))
  keyAt run view ρ t offset
/-- A setup with the name that the key holds. Key::seal reads no other field (Seals). -/
def naming (k : varve_keys.key.Key) : varve.setup.Setup :=
  ⟨k.sid, 0#usize, 0#usize, 0#usize, ⟨0#usize, 0#usize, 0#usize, 0#usize, 0#usize, false⟩, ⟨.new _, .new _⟩, .new _⟩
/-- A sender seals M under the label l on these coins. It names the key's own session, and up as the highest view that may be open. -/
def codeSeal [varve_keys.Ext] (k : varve_keys.key.Key) (l : Label) (M : Key) (up : U64) (coins : Word) :
    Result (Option (List ℕ)) := do
  let r ← varve_keys.key.Key.seal k (naming k) (octetsAt (labelBytes l)) (keyArr M) up (keyArr (unbits coins))
  .ok (r.map fun y => Rust.nats y.val)
/-- A reader opens the key with a candidate and unseals the bytes b. -/
def codeRead [varve_keys.Ext] (k : varve_keys.key.Key) (cand : Slice U16) (l : Label) (b : Slice U8) :
    Result (Option Key) := do
  let o ← varve_keys.key.Key.open k cand
  match o with
  | none => .ok none
  | some o => do
    let m ← varve_keys.key.Opened.unseal o (octetsAt (labelBytes l)) b
    .ok (m.map key)
/-- A reader adds the key's offset to the tail of the opened value, opens the key with the sum and unseals. -/
def codeOpen [varve_keys.Ext] (k : varve_keys.key.Key) (value : List F) (l : Label) (b : Slice U8) :
    Result (Option Key) := do
  let c ← varve_keys.key.Key.released k (wordsAt value)
  match c with
  | none => .ok none
  | some c => codeRead k c.deref l b
/-- The three hashes, as an adversary calls them. -/
def codeTag [varve_keys.Ext] (run : Dig) (view : Usize) (κ : Key) (l : Label) (c : Capsule) (M : Key) : Option Key :=
  (ran (varve_keys.hash.tag (digArr run) view (keyArr κ) (octetsAt (labelBytes l)) (octetsAt (capsuleBytes c))
    (keyArr M))).map key
def codeMask [varve_keys.Ext] (κ t : Key) : Option Key :=
  (ran (varve_keys.hash.mask (keyArr κ) (octetsAt (List.ofFn fun i => (t i).val)))).map key
def codeReject [varve_keys.Ext] (run : Dig) (view : Usize) (u : Fin 205 → F) : Option Key :=
  (ran (varve_keys.hash.reject (digArr run) view (octetsAt (pack12 (List.ofFn fun g => (u g).val))))).map key
/-- What a view shows: the squares and, if they give a key, ω and bytes that the code wrote. -/
abbrev Shown := (Fin 8224 → F) × Option ((Fin 44 → F) × Option (List ℕ))

variable (base : varve_keys.Ext) (kem : Kem Capsule)

/-! ## One key -/

inductive OneCall
  | start | challenge (l : Label) (up : U64) (M₀ M₁ : Key) | verdict (l : Label) (b : Slice U8)
  | tag (κ : Key) (l : Label) (c : Capsule) (M : Key) | mask (κ t : Key) | reject (u : Fin 205 → F)
abbrev OneCall.Reply : OneCall → Type
  | .start => Shown | .challenge .. => Option (Option (List ℕ)) | .verdict .. => Option (Option Key)
  | .tag .. => Option Key | .mask .. => Option Key | .reject _ => Option Key

section One
variable (run : Dig) (view : Usize)
/-- The draw's tables at this run and view. -/
abbrev oneExt (T : Hashes) : varve_keys.Ext :=
  extOf base T.2.1 fun r u => if r = run ∧ u = view.val then some T else none
/-- The answer and the next state, which holds the label and bytes of the challenge once it is sealed. The first call
shows the key's bytes. The reader's candidate is the packed secret, and a verdict on the challenge itself is refused. -/
def oneHost (d : Draws Label Capsule) : (x : OneCall) → Option (Label × List ℕ) → x.Reply × Option (Label × List ℕ)
  | .start, σ => ((fun i => d.1 i * d.1 i, (_root_.Seed.Timelock.keyOf kem d).map fun y =>
      (d.2.1, (ran (@codeKey (oneExt base run view d.2.2.2.2) run view d.2.1 y.1.2 0)).map fun k =>
        Rust.nats k.ek.val)), σ)
  | .challenge l up M₀ M₁, σ => match _root_.Seed.Timelock.keyOf kem d, σ with
    | some y, none =>
      let r := ran (do
        let k ← @codeKey (oneExt base run view d.2.2.2.2) run view d.2.1 y.1.2 0
        @codeSeal (oneExt base run view d.2.2.2.2) k l (if d.2.2.2.1 then M₁ else M₀) up d.2.2.1)
      (r, r.join.map (l, ·))
    | _, σ => (some none, σ)
  | .verdict l b, σ => (match _root_.Seed.Timelock.keyOf kem d with
      | some y => if σ = some (l, Rust.nats b.val) then some none else ran (do
          let k ← @codeKey (oneExt base run view d.2.2.2.2) run view d.2.1 y.1.2 0
          @codeRead (oneExt base run view d.2.2.2.2) k (wordsAt (List.ofFn (pack y.2))) l b)
      | none => some none, σ)
  | .tag κ l c M, σ => (@codeTag (oneExt base run view d.2.2.2.2) run view κ l c M, σ)
  | .mask κ t, σ => (@codeMask (oneExt base run view d.2.2.2.2) κ t, σ)
  | .reject u, σ => (@codeReject (oneExt base run view d.2.2.2.2) run view u, σ)

/-- How the wrapper answers a call through the model's game. -/
def oneWrap : (x : OneCall) → Prog (_root_.Seed.Timelock.Call Label Capsule) _root_.Seed.Timelock.Call.Reply x.Reply
  | .start => (fun r => (r.1, r.2.map fun y => (y.1, some (ekBytes (rho y.1, y.2))))) <$>
      call (R := _root_.Seed.Timelock.Call.Reply) .start
  | .challenge l up M₀ M₁ => if view.val ≤ up.val then pure (some none) else (fun r => some (r.map sentBytes)) <$>
      call (R := _root_.Seed.Timelock.Call.Reply) (.challenge l (bitsOf M₀) (bitsOf M₁))
  | .verdict l b => if b.length = 1632 then (fun r => some (r.map unbits)) <$>
      call (R := _root_.Seed.Timelock.Call.Reply) (.verdict l (sentOf b.val)) else pure (some none)
  | .tag κ l c M => (fun r => some (unbits r)) <$>
      call (R := _root_.Seed.Timelock.Call.Reply) (.tag (bitsOf κ, l, c, bitsOf M))
  | .mask κ t => (fun r => some (unbits r)) <$> call (R := _root_.Seed.Timelock.Call.Reply) (.mask (bitsOf κ, bitsOf t))
  | .reject u => (fun r => some (unbits r)) <$> call (R := _root_.Seed.Timelock.Call.Reply) (.reject u)
end One

/-! ## Many messages and rows -/

section Many
variable {S : Type} (run : S → Dig) (st : varve.setup.Setup) {Q : ℕ}
/-- The keyed rows of the plan. A keyed view reads the row with its own number. -/
def keyed (v : RowN) : Prop := (rankOf st.plan v.val).isSome
def usz (v : RowN) : Usize := ⟨BitVec.ofNat _ v.val⟩
/-- The model's labels name the session and the row, since the code's tag reads run and view. -/
abbrev Lb (S : Type) := (S × RowN) × Label
abbrev Drawn (S : Type) (st : varve.setup.Setup) (Q : ℕ) := (setupOf S st).ManyDraws Key Key (Lb S) Capsule Q

variable (S) in
inductive CodeCall
  | game (x : (setupOf S st).Call Key) | keys (s : S) (v : RowN) | name (s : S) (v : RowN)
  | challenge (s : S) (v : RowN) (l : Label) (up : U64) (M₀ M₁ : Key)
  | verdict (s : S) (v : RowN) (l : Label) (b : Slice U8)
  | tag (s : S) (v : RowN) (κ : Key) (l : Label) (c : Capsule) (M : Key) | mask (κ t : Key)
  | reject (s : S) (v : RowN) (u : Fin 205 → F)
variable {st} in
abbrev CodeCall.Reply : CodeCall S st → Type
  | .game x => x.Reply Key | .keys .. => Option Shown | .name .. => Bool
  | .challenge .. => Option (Option (List ℕ)) | .verdict .. => Option (Option Key)
  | .tag .. => Option Key | .mask .. => Option Key | .reject .. => Option Key
variable (S) in
/-- The seed's game state, and the row, label and bytes of each challenge in order. -/
structure CodeState where
  game : (setupOf S st).State Key := {}
  sent : List ((S × RowN) × Label × List ℕ) := []

variable {st}
/-- The draw's tables for one row, and at all runs and rows. -/
def rowTables (d : Drawn S st Q) (s : S) (v : RowN) : Hashes :=
  (fun x => d.tag (x.1, ((s, v), x.2.1), x.2.2), d.mask, d.reject s v)
abbrev manyExt (d : Drawn S st Q) : varve_keys.Ext := extOf base d.mask fun r u =>
  if h : (∃ s, run s = r) ∧ u < 2 ^ 32 then some (rowTables d h.1.choose (r32 u)) else none
/-- The code's key of a row whose model key is y, with the offset pack(s) - tail once the session has its dealing. -/
def rowKey (d : Drawn S st Q) (σ : CodeState S st) (s : S) (v : RowN) (y : Ek × _root_.Seed.Keys.Vec) :
    Result varve_keys.key.Key :=
  @codeKey (manyExt base run d) (run s) (usz v) (d.rows s v).2 y.1.2
    ((σ.game.deal s).elim 0 fun D => pack y.2 - tail205 _ (point d.game s D v 0).2)

/-- The answer and the next state. β says which message each challenge seals. A keyed row with its dealing shows the leaf of its key, and other rows
show none. A reader
adds the offset to the tail of P_v(0), opens the key and unseals. The seed's calls and names are the model's. -/
def codeHost (β : Bool) (d : Drawn S st Q) : (x : CodeCall S st) → CodeState S st → x.Reply × CodeState S st
  | .game y, σ => let r := manyHost kem (keyed st) (fun _ => β) d (.game y) { game := σ.game }
    (r.1, { σ with game := r.2.game })
  | .keys s v, σ => (if keyed st v then (σ.game.deal s).map fun _ => (fun i => (d.rows s v).1 i * (d.rows s v).1 i,
      (d.key kem s v).map fun y => ((d.rows s v).2, (ran (do
        let k ← rowKey base run d σ s v y
        varve_keys.key.leaf (some k))).map fun b => Rust.nats b.val)) else none, σ)
  | .name s v, σ => let r := nameRow (K := Key) (Lb := Lb S) (C := Capsule) (keyed st) s v { game := σ.game }
    (r.1, { σ with game := r.2.game })
  | .challenge s v l up M₀ M₁, σ => if h : σ.sent.length < Q ∧ (s, v) ∈ σ.game.tailTests then
      match d.key kem s v with
      | some y =>
        let r := ran (do
          let k ← rowKey base run d σ s v y
          @codeSeal (manyExt base run d) k l (if β then M₁ else M₀) up (d.coins ⟨_, h.1⟩))
        (r, { σ with sent := σ.sent ++ (r.join.map fun b => ((s, v), l, b)).toList })
      | none => (some none, σ)
    else (some none, σ)
  | .verdict s v l b, σ => (match σ.game.deal s, d.key kem s v with
      | some D, some y => if keyed st v ∧ ((s, v), l, Rust.nats b.val) ∉ σ.sent then ran (do
          let k ← rowKey base run d σ s v y
          @codeOpen (manyExt base run d) k (padList (point d.game s D v 0)) l b) else some none
      | _, _ => some none, σ)
  | .tag s v κ l c M, σ => (@codeTag (manyExt base run d) (run s) (usz v) κ l c M, σ)
  | .mask κ t, σ => (@codeMask (manyExt base run d) κ t, σ)
  | .reject s v u, σ => (@codeReject (manyExt base run d) (run s) (usz v) u, σ)

/-- A call to the model's game. -/
def ask (x : (setupOf S st).ManyCall Key (Lb S) Capsule) :
    Prog ((setupOf S st).ManyCall Key (Lb S) Capsule) (ManyCall.Reply Key) (x.Reply Key) := call x
/-- How the wrapper answers a call through the model's game. -/
def manyWrap : (x : CodeCall S st) → Prog ((setupOf S st).ManyCall Key (Lb S) Capsule) (ManyCall.Reply Key) x.Reply
  | .game y => ask (.game y)
  | .keys s v => (fun r => r.map fun z => (z.1, z.2.map fun y =>
      (y.1, some (ekBytes (rho y.1, y.2.1) ++ pack12 (List.ofFn fun g => (y.2.2 g).val))))) <$> ask (.keys s v)
  | .name s v => ask (.name s v)
  | .challenge s v l up M₀ M₁ => if v.val ≤ up.val then pure (some none) else
      (fun r => some (r.map sentBytes)) <$> ask (.challenge s v ((s, v), l) (bitsOf M₀) (bitsOf M₁))
  | .verdict s v l b => if b.length = 1632 then
      (fun r => some (r.map unbits)) <$> ask (.verdict s v ((s, v), l) (sentOf b.val)) else pure (some none)
  | .tag s v κ l c M => (fun r => some (unbits r)) <$> ask (.tag (bitsOf κ, ((s, v), l), c, bitsOf M))
  | .mask κ t => (fun r => some (unbits r)) <$> ask (.mask (bitsOf κ, bitsOf t))
  | .reject s v u => (fun r => some (unbits r)) <$> ask (.reject s v u)
end Many

/-! ## The claims -/

/-- The code makes the key with the bytes of the model's key. -/
def KeyIs [varve_keys.Ext] : Prop := ∀ run view ω t offset,
  codeKey run view ω t offset ⦃ k => keyRun k = run ∧ k.view = view ∧ Rust.nats k.ek.val = ekBytes (rho ω, t) ∧
    Rust.nats k.offset.val = List.ofFn fun g => (offset g).val ⦄

/-- Sealing to a key with the bytes of the model's key x gives the bytes of the model's sealMsg on what the model's
Encaps gives, unless the view may be open. -/
def SealIs [varve_keys.Ext] : Prop := ∀ L kem, LocksAre L → KemIs L kem →
  ∀ (k : varve_keys.key.Key) x l M up coins, Rust.nats k.ek.val = ekBytes x →
    codeSeal k l M up coins ⦃ r => r = if k.view.val ≤ up.val then none else
      some (sentBytes (sealMsg (tablesOf L (keyRun k) k.view.val) (kem.encaps x coins) l (bitsOf M))) ⦄

/-- The code under extOf meets the premises of the claims on sealing, with the given tables as its hashes. -/
def TablesAre : Prop := ∀ (base : varve_keys.Ext) L kem mask tb, @LocksAre base L → @KemIs base L kem →
  ∃ L', @LocksAre (extOf base mask tb) L' ∧ @KemIs (extOf base mask tb) L' kem ∧
    ∀ r u, (tablesOf L' r u).2.1 = mask ∧ ∀ T ∈ tb r u, tablesOf L' r u = (T.1, mask, T.2.2)

/-- The premises on the outside calls leave kem free: each KEM of the model's shape has outside calls that meet them. -/
def KemExists : Prop := ∀ kem : Kem Capsule, ∃ (X : varve_keys.Ext) (L : Locks), @LocksAre X L ∧ @KemIs X L kem

/-- An honest message that the code seals to a key of FIPS 203's distribution opens to itself in the code, from the value
P that the view opens, up to the KEM's failure rate and for any hashes. -/
def CodeOpens [varve_keys.Ext] : Prop := ∀ L kem, LocksAre L → KemIs L kem →
  ∀ run (view : Usize) (up : U64) l M (P : (Fin 21 → F) × (Fin 205 → F)), up.val < view.val →
    share (fun d : Rho × (Fin 8192 → Bool) × Word =>
      let y := kem.keyOf d.1 (cbd d.2.1)
      ran (do
        let k ← keyAt run view (keyArr fun i => .ofNat 256 (d.1.val / 256 ^ i.val)) y.1.2 (pack y.2 - P.2)
        let b ← codeSeal k l M up d.2.2
        codeOpen k (padList P) l (octetsAt (b.getD []))) ≠ some (some M)) ≤ fails kem

/-- The game of one key on the code gives each adversary the view that the model's game gives its wrapper. -/
def OneIs : Prop := ∀ (base : varve_keys.Ext) L kem, @LocksAre base L → @KemIs base L kem →
  ∀ run view {α : Type} (𝒜 : Prog OneCall OneCall.Reply α) (E : α → Draws Label Capsule → Prop),
    chance (oneHost base kem run view) none 𝒜 (fun a d _ => E a d) =
      chance (fun (d : Draws Label Capsule) u h =>
        (_root_.Seed.Timelock.answer kem d.1 d.2.1 (((_root_.Seed.Timelock.keyOf kem d).map (·.1.2)).getD 0)
          (kem.encaps (((_root_.Seed.Timelock.keyOf kem d).map (·.1)).getD 0) d.2.2.1) d.2.2.2.1 d.2.2.2.2 h u,
          u.step h)) none (𝒜.via (oneWrap view)) fun a d _ => E a d

/-- Secrecy of one sealed message on the code, with the bound of Seed.Timelock.Hidden. N bounds the verdicts, and h the
calls of the three hashes with the verdicts. -/
def OneHidden : Prop := ∀ (base : varve_keys.Ext) L kem, @LocksAre base L → @KemIs base L kem →
  ∀ run view (𝒜 : Prog OneCall OneCall.Reply Bool) (h N : ℕ),
    𝒜.Calls (· matches .tag .. | .mask .. | .reject _ | .verdict ..) h → 𝒜.Calls (· matches .verdict ..) N →
      let ℬ := 𝒜.via (oneWrap view)
      |chance (oneHost base kem run view) none 𝒜 (fun b d _ => b = d.2.2.2.1) - 1 / 2| ≤
        1 / 2 ^ 261 + |cca kem (toCca kem ℬ) true - cca kem (toCca kem ℬ) false| +
          |cca kem (toFind kem ℬ) true - cca kem (toFind kem ℬ) false| + advG kem ℬ + advPrf kem ℬ + fails kem +
          failsStock kem + 2 * (N + h) / 2 ^ 256

/-- The game of many messages on the code gives each adversary the view that the model's game gives its wrapper. -/
def ManyIs : Prop := ∀ (base : varve_keys.Ext) L kem, @LocksAre base L → @KemIs base L kem →
  ∀ (S : Type) [Fintype S] (run : S → Dig), Function.Injective run → ∀ (st : varve.setup.Setup) (Q : ℕ) {α : Type}
    (𝒜 : Prog (CodeCall S st) CodeCall.Reply α) (E : α → Drawn S st Q × Bool → Prop),
    chance (fun z : Drawn S st Q × Bool => codeHost base kem run z.2 z.1) {} 𝒜 (fun a z _ => E a z) =
      chance (fun z : Drawn S st Q × Bool => manyHost kem (keyed st) (fun _ => z.2) z.1) {} (𝒜.via manyWrap)
        fun a z _ => E a z

/-- Secrecy of Q messages to at most R keyed rows on the code, with the bound of Seed.Setup.ManyEndToEnd: n bounds the
calls of H(key; ·) and H(pad; ·), r the verdicts, and h the calls of the three hashes with challenges and verdicts. -/
def ManyHidden : Prop := ∀ (base : varve_keys.Ext) L kem, @LocksAre base L → @KemIs base L kem →
  ∀ (S : Type) [Fintype S] (run : S → Dig), Function.Injective run → ∀ (st : varve.setup.Setup), SetupOk st →
  ∀ (Q R : ℕ) [NeZero Q] [Nonempty (KeyedRow S (keyed st))], Fintype.card (KeyedRow S (keyed st)) ≤ R →
  ∀ (𝒜 : Prog (CodeCall S st) CodeCall.Reply Bool) (n h r : ℕ),
    𝒜.Calls (· matches .game (.hashKey ..) | .game (.hashPad ..)) n →
    𝒜.Calls (· matches .tag .. | .mask .. | .reject .. | .challenge .. | .verdict ..) h →
    𝒜.Calls (· matches .verdict ..) r →
      let ℬ := toTimelock kem (keyed st) (toOne kem (keyed st) Q (𝒜.via manyWrap))
      |chance (fun z : Drawn S st Q × Bool => codeHost base kem run z.2 z.1) {} 𝒜 (fun b z _ => b = z.2) - 1 / 2| ≤
        Q * R * ((n + Fintype.card S * st.n.val ^ 2) / 2 ^ 256 + 1 / 2 ^ 261 +
          |cca kem (toCca kem ℬ) true - cca kem (toCca kem ℬ) false| +
          |cca kem (toFind kem ℬ) true - cca kem (toFind kem ℬ) false| + advG kem ℬ + advPrf kem ℬ + fails kem +
          failsStock kem + 2 * (r + 2 * h) / 2 ^ 256)

/-- The counted terms are small: with Q R at most 2^40, 2^64 calls of each kind, 2^32 sessions and 128 parties, they sum
to less than 2^-149. R counts the keyed rows of all sessions, and the KEM's terms take the factor Q R too. -/
def Small : Prop := ∀ Q R n h r s N : ℕ, Q * R ≤ 2 ^ 40 → n ≤ 2 ^ 64 → h ≤ 2 ^ 64 → r ≤ 2 ^ 64 → s ≤ 2 ^ 32 → N ≤ 128 →
  (Q : ℝ) * R * ((n + s * N ^ 2) / 2 ^ 256 + 1 / 2 ^ 261 + 2 * (r + 2 * h) / 2 ^ 256) ≤ 1 / 2 ^ 149

/-- All claims on sealed messages in games. -/
def Claim : Prop := (∀ [varve_keys.Ext], KeyIs ∧ SealIs ∧ CodeOpens) ∧ TablesAre ∧ KemExists ∧ OneIs ∧ OneHidden ∧
  ManyIs ∧ ManyHidden ∧ Small

end Refine.Seed.LockTop
