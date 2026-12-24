import Refine.GyreHelpedBatch.Statement.Keygen
import Refine.GyreHelpedBatch.Statement.Circuit
import Refine.GyreHelped.Statement.Game
import GyreHelped.Engine.Statement.Claims
/-! # The game on the code: names, requests and public records

A *scene* is a committee with its corrupt parties. A *book* holds what the coordinator can see of each process and signer, and a
*hint* says which ideal values a call reads. -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

/-- A committee, the corrupt helpers and holders, caps on runs and on the groups of a batch, any map `alt` that changes each
MAC, and the callers' choices: the number of groups that each task name stands for, and a new seed for each helper and each nonce. -/
structure Scene extends Committee where
  (valid : toCommittee.Valid) (Ch : Finset (Fin M)) (Cs : Finset (Fin N)) (runs groups : ℕ)
  (few : #Ch ≤ h ∧ #Cs < T ∧ (shared → ∀ (j : Fin M) (i : Fin N), j.val = i.val → (j ∈ Ch ↔ i ∈ Cs)))
  (caps : runs ≤ 2 ^ 512 ∧ groups < 2 ^ 32)
  (alt : Bytes → Bytes) (alt_ne : ∀ x, x.length = 32 → (alt x).length = 32 ∧ alt x ≠ x)
  (size : (Fin 32 → Fin 256) → Fin (groups + 1)) (seed : ℕ ⊕ ℕ → Fin 32 → Fin 256)
  (seed_new : Set.InjOn seed {x | x.elim id id < 2 ^ 255})
/-- The model's setup: one level, and nonces of 64 bytes. -/
@[reducible] def Scene.p (c : Scene) : Setup :=
  { M := c.M, h := c.h, κ := c.k, N := c.N, T := c.T, levels := [c.l], settingA := c.shared, Ch := c.Ch, Cs := c.Cs,
    runs := c.runs, procs := 2 ^ 512, groups := c.groups, len := 2 ^ 60 }
abbrev Scene.g (c : Scene) : Geometry := c.p.toGeometry
/-- A number in 64 bytes, and the number in 64 bytes. -/
def dig (n : ℕ) : Dig := fix 64 (le 64 n)
def nonceOf (b : Bytes) : Fin (2 ^ 512) := .ofNat _ (number b)
/-- A task name. The nonce of helper `n` is its number and its task name. A helper reads a listed nonce with its own task name taken
off the second half, so that its own entry reads `n`, and the nonce of a helper under another name reads as no process. A list that writes
each entry under its reader's own name reads as one batch under two names. By reading, this only adds moves for the forger. -/
abbrev TaskName := Fin 32 → Fin 256
def nonceAt (n : ℕ) (t : TaskName) : Dig := fix 64 (le 32 n ++ ofFn t)
def listed (t : TaskName) (b : Bytes) : Fin (2 ^ 512) :=
  .ofNat _ (number (b.take 32) + 2 ^ 256 * ((number (b.drop 32) + 2 ^ 256 - number (ofFn t)) % 2 ^ 256))
variable {c : Scene}
/-- The setting of run `r` under the key `(ρ, t)`. Its `kid` is the number of the run. -/
def Scene.setting (c : Scene) (r : Run c.p) (pk : Rho × Vec 6 Fq) : Setting :=
  c.toCommittee.setting c.valid (pk.1, GyreHelped.expand pk.1) pk.2 (dig r)
/-- The key that a party holds toward each party in each run. At its own place stands its private seed. The claims hold for any keys,
and MACs pass where both ends of a pair hold one key. -/
abbrev Keys (c : Scene) := Run c.p → Role c.p → Role c.p → Fin 32 → Fin 256
/-- An input of an oracle: a label and parts. -/
abbrev Inp := Bytes × List Bytes

/-! ## What the forger asks -/

/-- The moves of the model that the forger makes itself: calls of the coin hash and of `G`, and all of key generation. -/
def Free : Move c.p lock → Prop
  | .coin _ | .oracle _ | .keygen .. | .receive .. => True
  | .deal n _ | .take n .. | .send n | .shown n _ | .echo n | .pass n | .lists n _ | .sealed n _ | .toss n => n.isRight
  | _ => False
/-- A move of the model; a new helper for a batch under a task name; a message to a helper or to its sender; a new signer; and a nonce, a
take or a round of a signer (round 1 with the message that its caller approves). -/
inductive Ask (c : Scene)
  | model (mv : {mv : Move c.p lock // Free mv})
  | start (j : Fin c.M) (r : Run c.p) (t : TaskName)
  | round (n : ℕ) (b : Bytes)
  | handOff (n : ℕ) (b : Bytes)
  | enrol (i : Fin c.N) (r : Run c.p)
  | nonce (i : Fin c.N) (r : Run c.p)
  | take (i : Fin c.N) (r : Run c.p) (b : Bytes)
  | round1 (i : Fin c.N) (r : Run c.p) (msg b : Bytes)
  | round2 (i : Fin c.N) (r : Run c.p) (b : Bytes)
  | round3 (i : Fin c.N) (r : Run c.p) (b : Bytes)
abbrev Ask.Reply : Ask c → Type
  | .model mv => mv.1.Reply
  | .start .. => Option ℕ
  | .enrol .. => Bool
  | _ => Except Abort Bytes
/-- The forger names a run and outputs a message and a signature in bytes. -/
abbrev Forger (c : Scene) := Prog (Ask c) Ask.Reply (Run c.p × Bytes × Bytes)

/-! ## Public records -/

/-- A helper in a batch: its number, run and count of groups, the nonces that it joined, where it stands, the points that it opened last, the
groups that it handed off, and the index of its seed with its task name. -/
structure Entry (c : Scene) where
  (j : Fin c.M) (r : Run c.p) (t : TaskNo c.p) (ns : Fin c.M → Nonce c.p) (y : Helper c.g) (own : List Fq) (spent : List ℕ)
  (given : ℕ × TaskName)
def Entry.rid (e : Entry c) : Rid c.p := ⟨e.r, e.t, e.ns⟩
/-- The helper's part under the matrix `A`. -/
def Entry.part (key : Keys c) (e : Entry c) (A : Mat) : Part c.g (Fin e.t → Circuit.Out c.k Fq) :=
  ⟨e.j, fun a => ofFn (key e.r (.inl e.j) (.inl a)), ofFn (dig e.r), ofFn e.given.2, ofFn (c.seed (.inl e.given.1)), sizes c.k e.t,
    Circuit.groups (At c.k (helperPt e.j)) e.t A⟩
/-- A hand-off as the parts that its label hashes and as the model's label. -/
abbrev Spoken (c : Scene) := List Bytes × Label c.p
/-- A signer: its live nonces, its count, and each attempt's name, signers and stage. -/
structure Holder (c : Scene) where
  (live : List Bytes) (issued : ℕ) (held : List (GyreHelped.Name × List (Fin c.N) × GyreHelped.Stage))
/-- The book: helpers by number, the echoes made, the hand-offs in order of their first sender with who sent each, the holders
that stored a key in setting B, and the signers. -/
structure Book (c : Scene) where
  (procs : ℕ → Option (Entry c)) (echoes : List (Fin c.M × Rid c.p × List (Input c.k))) (labels : List (Spoken c))
  (spoken : List (Fin c.M × Spoken c)) (stored : List (Fin c.N × Run c.p)) (signers : Fin c.N → Run c.p → Option (Holder c))
def Book.empty : Book c := ⟨fun _ => none, [], [], [], [], fun _ _ => none⟩
/-- The model's attempt that a name stands for: its label is the number of a hand-off. -/
def Book.attempt (k : Book c) (n : GyreHelped.Name) : Option (Engine.Name c.p) :=
  (k.labels[number (ofFn n.1)]?).bind fun e => if h : n.2.2.val < c.k then some (e.2, n.2.1.val, ⟨_, h⟩) else none
/-- The model's request. -/
def requestOf (r : Run c.p) (q : GyreHelped.Request) : Engine.Request c.p :=
  let S : List (Fin c.N) := q.S (c.setting r 0)
  ⟨q.groups.map (·.val), S.toFinset, fun i => if i ∈ S then nonceOf (q.nonces.getD (S.idxOf i) []) else 0, q.level,
    q.H' (c.setting r 0)⟩

/-- Which call follows, and which ideal values it reads. -/
inductive Hint (c : Scene)
  /-- No call: the party is corrupt or absent, or a cap is passed. -/
  | skip
  /-- A call that reads no ideal value. -/
  | plain
  /-- A take that the book refuses, with its label, and a MAC that was given and that its author did not make. -/
  | refused (x : List Bytes) (l : Dig) (forged : Option (Inp × Bytes))
  /-- A call of helper `n`, with the coin that it draws, and the MACs that were given and that their authors did not make. -/
  | helper (n : ℕ) (e : Entry c) (coin : Option (Inp × Ext Fq)) (forged : List (Inp × Bytes))
  | nonce (x : Inp) (m : ℕ)
  /-- A hand-off or a take under label number `l`, with the streams between honest parties that it reads, each under a key. -/
  | masks (l : ℕ) (e : Spoken c) (S : List (Fin c.N)) (slots : List (Bytes × Fq × Fin c.M × Fin c.N))
  | pad1 (d : Bytes) (x : Bare.D1 (Engine.Name c.p))
  | pad2 (d : Bytes) (x : Bare.D2 (Engine.Name c.p))
  | pad3 (d : Bytes) (S : List (Fin c.N)) (x : Bare.D3 (Engine.Name c.p))
end Refine.GyreHelpedBatch.Play
