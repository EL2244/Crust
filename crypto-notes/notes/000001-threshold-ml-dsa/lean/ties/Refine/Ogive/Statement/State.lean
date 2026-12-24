import Refine.Ogive.Statement.Draws
/-! # Groups, signers, pools and the memory of a keeper -/
noncomputable section
namespace Refine.Ogive
open Classical Finset Common
open Rust (le number fix)
open Fips204 (part)
open Refine.Mldsa (read)

/-- A description that decodes: its bytes, its terms and the identity keys in order. -/
structure Description where (bytes : Bytes) (τ : Terms) (keys : List Bytes)
def Description.did (φ : Fns) (d : Description) : Bytes := φ.HK "description" [d.bytes]

/-- The bytes of the identifiers that party j lists in round 3 of key generation. -/
def Terms.idsLen (τ : Terms) (j : ℕ) : ℕ := 64 * if τ.form = .three then (τ.dealt j).length else τ.N - j + 1

/-- What recovery data fix: names, the identifiers by party, the images by block, and the matrix of ExpandA. -/
structure Group where (τ : Terms) (did gid rho sid : Bytes) (ids : List Bytes) (images : List (Vec 6 Fq)) (A : Mat)
/-- What steering picks for one place. -/
structure Pick where (offset : Fin 4096) (w1 : Vec 6 (ZMod 16)) (ctilde : Bytes) (c : Rime.Challenge) deriving Inhabited
namespace Group
variable (g : Group)
def t : Vec 6 Fq := g.images.sum
def pk : Bytes := (PK.of (fix 32 g.rho, g.A) g.t).encode
def tr [Shake] : Bytes := read (Shake.h g.pk) 0 64
/-- Steer at the row's hid, under the filter of the all-live signer for three signers and under Rime's for two pairs. The choice
of the all-live signer reads hid alone of its row. -/
def steer [Shake] (mu : Bytes) (w : Vec 6 Fq) : Option Pick :=
  let C := Rime.cells g.A g.τ.row.hid w
  let ct (j : Fin 8) := take 48 (fips (mu ++ w1Encode (C.w1 j)))
  let c (j : Fin 8) := sampleInBall (fips (ct j))
  (if g.τ.form = .three then AllLive.Row.choose ⟨.stock, 0, 0, 0, 0, 0, g.τ.row.hid, 0, 0, [], 0, []⟩ g.t C c
    else Rime.choose g.τ.row.hid g.t C c).map fun j => ⟨C.shift, C.w1 j, ct j, c j⟩
end Group

/-- A party's keys of F by party, and its seeds and pieces by block. -/
structure Signer where (g : Group) (i : ℕ) (key : ℕ → Bytes) (seed : ℕ → Bytes) (piece : ℕ → Pair)
namespace Signer
variable (φ : Fns) (s : Signer)
/-- The parties outside S. -/
def outside (S : ℕ) : List ℕ := s.g.τ.parties.filter (¬ has S ·)
/-- Triple(S, m). -/
def triple (S m : ℕ) : Pair := 3 • s.piece (single m) + ((s.outside S).map fun u => s.piece (single u)).sum
/-- Scale of the one held piece, among two pairs. -/
def scaled : Pair := Rime.scaled (s.piece (s.g.τ.held s.i).head!)
/-- The key k_S of the common mask. -/
def common (pid : Bytes) (S : ℕ) : Bytes := φ.H s.g.τ.form "common" (pid :: (s.outside S).map fun u => s.seed (single u)) 32
/-- The group of the signer and party l in the pool pid. -/
def link (l : ℕ) (pid : Bytes) : Link := ⟨s.g.τ.form, φ.F (s.key l) POOL 0 pid 32, pid, single s.i ||| single l⟩
end Signer

/-- The masks and the pieces of the verdict bits in a kit, for the led and for the held group. Bit v holds b_G[v]. -/
structure Kit where (mask bits : ℕ × ℕ) deriving Inhabited
/-- A pool that a party keeps. p is its place, links and shares list the led and then the held group, or the one pair, J counts
attempts, and link is the own link key with taken as its string. -/
structure Pool where
  (gid : Bytes) (i : ℕ) (pid : Bytes) (set : ℕ) (places : List ℕ) (p : ℕ) (toss : Bytes) (links : List Link) (shares : List Pair)
  (J next : ℕ) (common : Bytes) (kits : List Kit) (counter : ℕ) (link : Option Bytes) (taken : Bytes)
  deriving Inhabited
def Pool.id (x : Pool) : Bytes := nameOf x.pid
/-- What the coordinator knows of a finished pool. -/
structure Seen where (gid pid : Bytes) (set : ℕ) (places : List ℕ) (J kits : ℕ)

/-- What a group draws for an attempt. Three signers keep zeros for coins, and two pairs zeros for noise. -/
structure Drawn where (y : Pair) (noise : Noise) (coins : Fin 64 → Rime.B 8) deriving Inhabited
structure Attempt where (pool : Bytes) (set j : ℕ) (ct : Bytes) (w : Vec 6 Fq) (drawn : List Drawn) deriving Inhabited
/-- A block between Commit and Take. After Open it holds the joined cm, the values of the sums and ct. -/
structure Block where
  (pool : Bytes) (first count : ℕ) (sd cm : Bytes) (drawn : List (List Drawn)) (opened : Option (Bytes × List ℕ × Bytes))
/-- The last stage of three signers: d, pb, the places with a pick, their picks, kits and own values o, then the seal and the
called place. -/
structure Stage where
  (d pb : Bytes) (places : List ℕ) (picks : List Pick) (kits : List Kit) (o : List (ℕ × ℕ)) (sealed : Bytes) (called : ℕ)
def Stage.new (d1 : Bytes) : Stage := ⟨d1, d1, [], [], [], [], zeros 32, 0⟩
/-- A place of two pairs whose body has left or was filled. -/
structure Body where (k : ℕ) (pick : Pick) (shown : Bytes) (flag sent : Bool)
/-- The next chain value, the link keys of the other pair, and the places so far. -/
structure Chain where (ch : Bytes) (far : List Bytes) (places : List Body)
def Chain.new : Chain := ⟨zeros 64, [], []⟩
inductive Last | listed | tested | released deriving DecidableEq
/-- An open list. done counts the places that requests have named. -/
structure Listing where
  (id pool d1 mu : Bytes) (slots : ℕ) (attempts : List Attempt) (last : Last) (coin opened : Bytes) (done : ℕ) (stage : Stage)
  (chain : Chain)
/-- A party at work, with the names of all pools that it has kept. -/
structure Keeper where
  (s : Signer) (pools : List Pool) (blocks : List Block) (free : List Attempt) (lists : List Listing) (named : List Bytes)
/-- What a List request asks for, with each attempt as the name of its pool and its index. -/
structure Asked where (set approvers : ℕ) (ctx msg pool : Bytes) (slots : ℕ) (attempts : List (Bytes × ℕ))

/-- The first entry of a list with a property, and the list without it. -/
def takeOut {α : Type} (l : List α) (p : α → Prop) : Option (α × List α) := (l.find? (p ·)).map fun x => (x, l.eraseP (p ·))
namespace Keeper
variable (K : Keeper)
/-- The attempts in all three states. -/
def load : ℕ := K.free.length + (K.blocks.map (·.count)).sum + (K.lists.map (·.attempts.length)).sum
/-- The place of a kept pool. -/
def pool (id : Bytes) : Step ℕ := must .refused (K.pools.findIdx? (·.id = id))
/-- A step on a list: it takes the list that the request names out of the keeper, and only a step that passes changes more. -/
def onList {α : Type} (b : Bytes) (step : Keeper → Listing → Step (Keeper × α)) : Keeper × Step α :=
  if b.length < 16 then (K, .error .malformed) else
  match takeOut K.lists (·.id = b.take 16) with
  | none => (K, .error .refused)
  | some (x, rest) => match step { K with lists := rest } x with
    | .ok (K', y) => (K', .ok y)
    | .error w => ({ K with lists := rest }, .error w)
end Keeper
end Refine.Ogive
