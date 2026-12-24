import Refine.Ogive.Statement.Keygen
import Refine.Ogive.Statement.Making
/-! # The uses of the framed hash in key generation and in pools lie apart

The claims on calls compare the crate with the files of this folder, so they hold as well for a crate and a text that both put two uses under one head or leave a value out
of an input. Refine.Ogive.Play.readable excludes this for the steps of a keeper. The claims here exclude it for the secrets of key generation and of the making of pools.
They give each value as bytes of the hash under a listed head on named parts, and show that an input fixes its head and parts.
They speak of the text alone, hold for all functions and bound no chance. The views of key generation, the proof of a pool and the purposes of F are outside. -/
noncomputable section
namespace Refine.Ogive
open Classical Common
open Rust (le fix)
open Rime (ascii)
open Rime.Encoding (frame)
open Refine.Mldsa (read)

def keygenTags : List String := ["identity", "description", "run", "draw", "pair", "pad", "tag", "give", "mac", "box", "entry", "round", "view", "group", "public", "certify"]
def formTags : List String := ["dkg/draw", "dkg/coin", "dkg/deal", "dkg/rho", "dkg/image", "dkg/pairkey", "root/key", "id", "piece/key", "piece", "pair", "common", "toss", "pool",
  "coins", "pool/pad", "pool/mac", "pool/seen", "pool/bit", "pool/blind", "pool/salt", "pool/first", "pool/second", "proof", "coin"]
def heads : List String := keygenTags.map ("rime/keygen/" ++ ·) ++ [Form.three, .pairs, .slots].flatMap fun F => formTags.map (F.head ++ ·)
def hk (tag : String) := frame ("rime/keygen/" ++ tag)
def hf (F : Form) (tag : String) := frame (F.head ++ tag)
/-- The bytes x are the first size bytes of the hash of these parts under a listed head, of key generation's frame or of the form F. -/
def IsHK (φ : Fns) (x : Bytes) (tag : String) (parts : List Bytes) (size := 64) : Prop := x = read (φ.h (hk tag parts)) 0 size ∧ tag ∈ keygenTags
def IsH (φ : Fns) (F : Form) (x : Bytes) (tag : String) (parts : List Bytes) (size := 64) : Prop := x = read (φ.h (hf F tag parts)) 0 size ∧ tag ∈ formTags
/-- **Framing.** An input fixes its head and its parts, and the titles of draws differ. -/
def Framed : Prop := heads.Nodup ∧ (["role", "nonce", "kem", "sig", "m", "coin", "root", "seed", "opening"].map ascii).Nodup ∧
  ∀ s ∈ heads, ∀ s' ∈ heads, ∀ p p' : List Bytes, (∀ x ∈ p ++ p', x.length < 2 ^ 64) → frame s p = frame s' p' → s = s' ∧ p = p'
/-- **Key generation.** -/
def KeysApart : Prop := ∀ φ : Fns,
  (∀ seed, ∃ y, IsHK φ y "identity" [seed] 32 ∧ identitySeed φ seed = fix 32 y) ∧
  (∀ key view i l ct, IsHK φ (pairSecret φ key view i l ct) "pair" [key, view, le 2 i, le 2 l, ct]) ∧
  (∀ ps x, (∃ y, IsHK φ y "pad" [ps] x.length ∧ padded φ ps x = xor y x) ∧ IsHK φ (dealTag φ ps x) "tag" [ps, x]) ∧
  (∀ F ps, (∃ y, IsHK φ y "give" [ps] ∧ IsH φ F (pairKey φ F ps) "dkg/pairkey" [y] 32) ∧ IsH φ F (rootKey φ F ps) "root/key" [ps] 32) ∧
  (∀ seed gid i x, ∃ m y, IsHK φ m "mac" [seed, gid, le 2 i, x] ∧ IsHK φ y "box" [seed, m] x.length ∧ closeBox φ seed gid i x = xor y x ++ m) ∧
  (∀ (t : Board) j op n, IsH φ t.d.τ.form (t.imagePad φ j op n) "dkg/image" [t.views[2]!, le 2 j, op] n) ∧
  (∀ u : KeyRun, let Dealt (y : Bytes) (title : String) (x : Bytes) (n : ℕ) := IsH φ u.τ.form y "dkg/draw" [u.role, ascii title, x] n
    Dealt (u.coin φ) "coin" [0, 0] 32 ∧ Dealt (u.root φ) "root" [0, 0] 32 ∧ (∀ U, Dealt (u.seedOf φ U) "seed" (le 2 U) 32) ∧
      Dealt (u.opening φ) "opening" u.t.views[2]! (48 * u.τ.deals u.i)) ∧
  (∀ seed d fresh u entry, KeyRun.start φ seed d fresh = .ok (u, entry) → IsHK φ u.run "run" [seed, u.t.d.did φ, fresh] ∧
    IsHK φ u.role "draw" [u.run, u.t.view, ascii "role"] ∧ ∃ y, IsHK φ y "draw" [u.run, u.t.view, ascii "nonce"] 32 ∧ y <+: entry) ∧
  (∀ (u u' : KeyRun) m, u.second φ = .ok (.round u' m) → IsHK φ u'.dz "draw" [u.run, u.t.view, ascii "kem"]) ∧
  ∀ (u : KeyRun) x, u.hidden φ = .ok x → ∃ y, x = xor y (u.t.imagePad φ u.i (u.opening φ) (u.τ.hiddenLen u.i))
/-- **Pools.** Pads and MACs read the key of the group, pid, the set, the round and the sender, a layer travels under its pad, and the random bits and blinds of wires have heads of their own. -/
def PoolsApart : Prop := ∀ φ : Fns,
  (∀ (o : Order) i n r, IsH φ o.form (o.digest φ i n r) "toss" [o.gid, le 2 o.set, le 2 o.J, le 2 o.kits, le 2 i, le 1 n, r]) ∧
  (∀ (o : Order) a b, IsH φ o.form (o.pid φ a b) "pool" [o.gid, le 2 o.set, le 2 o.J, le 2 o.kits, a, b]) ∧
  (∀ (r : Run) side round sender x more, let G := r.links[side]!
    (∃ y, IsH φ G.form y "pool/pad" [G.key, G.pid, le 2 G.set, le 2 round, le 2 sender] x.length ∧ r.hide φ side round sender x = xor y x) ∧
    IsH φ G.form (r.mac φ side round sender x more) "pool/mac" [G.key, G.pid, le 2 G.set, le 2 round, le 2 sender, r.seen[side]!, x, more] 32 ∧
    r.closed φ side round sender x more = r.hide φ side round sender x ++ r.mac φ side round sender (r.hide φ side round sender x) more) ∧
  (∀ (m : Making) r layer, ∃ m', m.send φ r layer = .round m' (r.hide φ 0 (m.round + 1) m.i (r.wires.terms layer))) ∧
  ∀ ρ p J (links : List Link) side, let G := links[side]!; let W := Wires.new φ ρ p J links
    IsH φ G.form (W.rand side) "pool/bit" [G.key, G.pid, le 2 G.set] (ρ.program.rands * (J / 8)) ∧
    IsH φ G.form (W.blind side) "pool/blind" [G.key, G.pid, le 2 G.set] (ρ.program.gates.length * (J / 8))
end Refine.Ogive
