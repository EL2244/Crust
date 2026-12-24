import Refine.StatelessKeygen.Statement.Forms
import Refine.Mldsa.Statement.Listed
/-!
# The calls of key generation, and part A (sections 14.1, 14.2 and 14.4 of specs/nunatak-stateless.md; Table 14 and Algorithm 24)

The claims on the specification alone hold for all functions in the place of G', F, the MAC, the stream of a coin, the lasting
keys, ML-KEM and the identity keys, but Restarts and the clause ownForward of Honest take those that meet Calls.Sound. The claims on the crate take those that meet Laws.
-/
noncomputable section
namespace Refine.StatelessKeygen
open Common Rust Classical
open Refine.Stateless (str8 ascii xor Mac)
open Refine.Nunatak (Flow)
open Refine.Mldsa (read)
open _root_.Stateless.Sessions (Poly Tag)
open nunatak_stateless (Abort)

/-- The version R of the rules and the outside functions: G' under a version, F, the MAC, the stream of a coin, the lasting
keys of a seed, the four calls of ML-KEM, the name H(key, 64) of a public key and the name of the key that a secret gives, signing
under a secret for a given public key, and verifying, both under the context of key generation. -/
structure Calls where
  (rules : ℕ) (view : ℕ → Bytes → Bytes → Fin 64 → Fin 256) (prf : Bytes → Bytes → Bytes → Flow) (mac : Mac)
  (coin : Bytes → Flow) (lasting : Bytes → Bytes → ℕ → ℕ → (Poly → Fin 9 → Fin 256 → Fq) × (Poly → Fin 256 → Tag))
  (kemKey : Bytes → Bytes) (kemValid : Bytes → Bool) (encaps : Bytes → Bytes → Option (Bytes × Bytes))
  (decaps : Bytes → Bytes → Option Bytes) (nameOf : Bytes → Bytes) (secretName : Bytes → Option Bytes)
  (sign : Bytes → Bytes → Bytes → Option Bytes) (verify : Bytes → Bytes → Bytes → Bool)
structure Purpose where (task : Bytes) (ids : List Bytes) (rules : ℕ)
/-- Block k of 32 bytes. -/
def block (x : Bytes) (k : ℕ) : Bytes := (x.drop (32 * k)).take 32
/-- The values of f at the four places. -/
def four {α : Type} (f : ℕ → α) : List α := (List.range 4).map f

namespace Calls
variable (C : Calls)
def Gat (v : ℕ) (p : String) (x : Bytes) : Bytes := .ofFn (C.view v (ascii p) x)
def G (p : String) (x : Bytes) : Bytes := C.Gat C.rules p x
def F (k : Bytes) (p : String) (x : Bytes) : Flow := C.prf k (ascii p) x
def key (k : Bytes) (p : String) (x : Bytes) : Bytes := read (C.F k p x) 0 32
def M (k : Bytes) (p : String) (x : Bytes) : Bytes := .ofFn (C.mac k (ascii p) x)

/-- π. -/
def digest (u : Purpose) : Bytes := C.Gat u.rules "purpose" (str8 u.task ++ n4 4 ++ n4 1 ++ u.ids.flatMap str8)
def Serves (u : Purpose) : Prop := u.rules = C.rules ∧ u.task.length ≤ 4096 ∧ (∀ x ∈ u.ids, Mldsa.Filled Fips204.ml65 x) ∧ u.ids.Nodup
def purposeSeed (sk π : Bytes) (d : ℕ) (fresh : Bytes) : Bytes := C.G "purpose-seed" (str8 sk ++ π ++ n4 d ++ fresh)
def kappa (σ : Bytes) : Bytes := (C.G "own" σ).take 32
def kemSeed (σ : Bytes) (i d : ℕ) : Bytes := read (C.F (C.kappa σ) "kem" (n4 i ++ n4 d)) 0 64
def contribution (σ : Bytes) (l : ℕ) : Bytes := C.key (C.kappa σ) "contribution" (n4 l)
def part (σ : Bytes) (j : ℕ) : Bytes := C.key (C.kappa σ) "part" (n4 j)
def cookie (σ kd : Bytes) : Bytes := C.key (C.kappa σ) "cookie" kd
def keyHash (ek : Bytes) : Bytes := C.G "kem-key" ek
def helloHash (h : Hello) : Bytes := C.G "hello" h.body
def itemHash (x : Item) : Bytes := C.G "item" (n4 x.dest ++ x.hk ++ x.ct ++ str8 x.masked)
end Calls

/-- The calls, with the identity keys and π of one purpose. -/
structure Setting extends Calls where (ids : List Bytes) (π : Bytes)
def Calls.env (C : Calls) (u : Purpose) : Setting := ⟨C, u.ids, C.digest u⟩

/-- Signatures name distinct parties. -/
def Sigs.Distinct (s : Sigs) : Prop := (∀ x ∈ s, x.1 < 4) ∧ (s.map (·.1)).Nodup
/-- The contributions b_{i,l} that a party holds. -/
abbrev Held := ℕ → ℕ → Option Bytes
def Held.put (h : Held) (x : ℕ × ℕ) (b : Bytes) : Held := fun i l => if (i, l) = x then some b else h i l
/-- The blocks of a body, at the places that keys name in order. -/
def Held.putAll (h : Held) (keys : List (ℕ × ℕ)) (body : Bytes) : Held :=
  keys.zipIdx.foldl (fun h x => h.put x.1 (block body x.2)) h
/-- A contribution, or zeros if it is not held. -/
def Held.get (h : Held) (x : ℕ × ℕ) : Bytes := (h x.1 x.2).getD (zeros 32)
structure Part where (draw : ℕ) (p : Bytes)
abbrev Parts := ℕ → Option Part
/-- Of each peer the first part of the highest draw stays. -/
def Parts.keep (s : Parts) (i : ℕ) (x : Part) : Parts := if ∀ y ∈ s i, y.draw < x.draw then Function.update s i (some x) else s
def needed (L : Listed) (j : ℕ) : List (ℕ × ℕ) := L.flatMap fun h => (others h.src j).map (h.src, ·)
def shared (L : Listed) (h j : ℕ) : List (ℕ × ℕ) := (others h j).flatMap fun l => (L.filter (·.src ≠ l)).map (·.src, l)
/-- The header has the table that the list names for its dealer. -/
def Under (L : Listed) (h : Header) : Prop := ∃ g ∈ L, g.src = h.src ∧ g.table = h.table
/-- What Algorithm 24 gives, apart from what is lacking. -/
structure Found where (held : Held) (parts : Parts) (complaint : Option Complaint)
def lacking (L : Listed) (j : ℕ) (h : Held) : List (ℕ × ℕ) := (needed L j).filter fun x => h x.1 x.2 = none

namespace Setting
variable (E : Setting)

/-! ## Signatures -/

def covered (i : ℕ) (kind : String) (x : Bytes) : Bytes := E.G "signed" (E.π ++ n4 i ++ str8 (ascii kind) ++ str8 x)
def sig (sk : Bytes) (i : ℕ) (kind : String) (x : Bytes) : Except Abort Bytes :=
  (E.sign sk E.ids[i]! (E.covered i kind x)).elim (.error .Key) .ok
def Signed (i : ℕ) (kind : String) (x s : Bytes) : Prop := i < 4 ∧ E.verify E.ids[i]! (E.covered i kind x) s
/-- The signatures name distinct parties, and at least n hold. -/
def Enough (n : ℕ) (kind : String) (x : Bytes) (s : Sigs) : Prop :=
  s.Distinct ∧ n ≤ s.countP fun y => E.Signed y.1 kind x y.2
def certified (key Λ : Bytes) : Bytes := E.covered 4 "certificate" (E.nameOf key ++ Λ)
def Certifies (named : List Bytes) (Λ : Bytes) (c : Certificate) : Prop :=
  E.nameOf c.key ∈ named ∧ E.verify c.key (E.certified c.key Λ) c.sig ∧ E.Enough 3 "accept" Λ c.accepts

/-! ## Hellos, tables, lists -/

def hello (sk σ : Bytes) (j d : ℕ) : Except Abort Hello :=
  let h : Hello := ⟨j, d, four fun i => if i = j then [] else E.kemKey (E.kemSeed σ i d), []⟩
  (E.sig sk j "hello" h.body).map fun s => { h with sig := s }
def ValidHello (h : Hello) : Prop :=
  (∀ i ∈ others h.src h.src, E.kemValid h.keys[i]!) ∧ h.draw < 4 ∧ E.Signed h.src "hello" h.body h.sig
def entry (i l : ℕ) (b : Bytes) : Bytes := E.G "table-entry" (E.π ++ n4 i ++ n4 l ++ b)
def tableHash (i : ℕ) (t : List Bytes) : Bytes := E.G "table" (E.π ++ n4 i ++ apart i t)
def dealt (h : Header) : Bytes := n4 h.draw ++ E.tableHash h.src h.table ++ h.hashes.flatten
def ValidHeader (h : Header) : Prop :=
  h.draw < 4 ∧ h.table[h.src]! = zeros 64 ∧ h.hashes.length < 4 ∧ E.Signed h.src "deal" (E.dealt h) h.sig
def ValidList (L : Listed) : Prop :=
  2 ≤ L.length ∧ L.length ≤ 4 ∧ (∀ h ∈ L, E.ValidHeader h) ∧ L.Pairwise (·.src < ·.src)
/-- Λ. -/
def lambda (L : Listed) : Bytes := E.G "list" (E.π ++ n4 L.length ++ L.flatMap fun h => n4 h.src ++ E.tableHash h.src h.table)
/-- b meets the listed entry T_{i,l}. -/
def Meets (L : Listed) (x : ℕ × ℕ) (b : Bytes) : Prop := ∃ h ∈ L, h.src = x.1 ∧ E.entry x.1 x.2 b = h.table[x.2]!
def ValidForward (w : Forward) : Prop := E.Signed w.src "forward" (w.list ++ E.itemHash w.item) w.sig
def kd0 (Λ : Bytes) : Bytes := E.G "kd0" (E.π ++ Λ)
/-- k⁰_l. -/
def setSeed (kd0 : Bytes) (L : Listed) (h : Held) (l : ℕ) : Bytes :=
  (E.G "set-seed" (kd0 ++ n4 l ++ (L.filter (·.src ≠ l)).flatMap fun g => n4 g.src ++ h.get (g.src, l))).take 32
/-- The two parts of parties j and i, the lower party's first, if j holds the part of i. -/
def partsOf (σ : Bytes) (s : Parts) (j i : ℕ) : Option Bytes :=
  if i = j then none else (s i).map fun x => if j < i then E.part σ i ++ x.p else x.p ++ E.part σ i
/-- K⁰_{j,i}. -/
def pairKey (kd0 σ : Bytes) (s : Parts) (j i : ℕ) : Option Bytes :=
  (E.partsOf σ s j i).map fun x => (E.G "pair-key" (kd0 ++ x)).take 32

/-! ## Items -/

def pad (k : Bytes) (kind : String) (i j : ℕ) (hk ctx : Bytes) : Flow := E.F k kind (E.π ++ n4 i ++ n4 j ++ hk ++ ctx)
/-- A body from i to j under ek. -/
def encrypt (σ : Bytes) (i j : ℕ) (ek : Bytes) (kind : String) (ctx body : Bytes) : Option Item :=
  let hk := E.keyHash ek
  (E.encaps ek (E.key (E.kappa σ) "coins" (E.π ++ n4 i ++ n4 j ++ hk))).map fun y =>
    ⟨j, hk, y.1, xor body (E.pad y.2 kind i j hk ctx)⟩
def decrypt (seed : Bytes) (x : Item) (kind : String) (i : ℕ) (ctx : Bytes) : Option Bytes :=
  (E.decaps seed x.ct).map fun k => xor x.masked (E.pad k kind i x.dest x.hk ctx)
/-- The item names j and the hash of its present key for i. -/
def Names (σ : Bytes) (j d i : ℕ) (x : Item) : Prop := i ≠ j ∧ x.dest = j ∧ x.hk = E.keyHash (E.kemKey (E.kemSeed σ i d))
/-- The body of a deal, if the item opens at party j. -/
def openDeal (σ : Bytes) (j d : ℕ) (h : Header) (x : Item) : Option Bytes :=
  if E.Names σ j d h.src x ∧ E.ValidHeader h ∧ E.itemHash x ∈ h.hashes then
    E.decrypt (E.kemSeed σ h.src d) x "deal" h.src (E.tableHash h.src h.table) else none
def openForward (σ : Bytes) (j d : ℕ) (L : Listed) (w : Forward) : Option Bytes :=
  if E.Names σ j d w.src w.item ∧ w.list = E.lambda L ∧ E.ValidForward w then
    E.decrypt (E.kemSeed σ w.src d) w.item "forward" w.src (E.lambda L) else none
def TrueDeal (h : Header) (j : ℕ) (body : Bytes) : Prop :=
  body.length = 96 ∧ ∀ x ∈ (others h.src j).zipIdx, E.entry h.src x.1 (block body x.2) = h.table[x.1]!
def TrueForward (L : Listed) (h j : ℕ) (body : Bytes) : Prop :=
  body.length = 32 * (shared L h j).length ∧ ∀ x ∈ (shared L h j).zipIdx, E.Meets L x.1 (block body x.2)

/-- The header and the items for the hellos hs, of each peer the first. -/
def deal (sk σ : Bytes) (i d : ℕ) (hs : List Hello) : Except Abort (Header × List Item) :=
  let t := four fun l => if l = i then zeros 64 else E.entry i l (E.contribution σ l)
  let items := (others i i).filterMap fun j => (hs.find? (·.src = j)).bind fun h =>
    E.encrypt σ i j h.keys[i]! "deal" (E.tableHash i t) ((others i j).flatMap (E.contribution σ) ++ E.part σ j)
  let h : Header := ⟨i, d, t, items.map E.itemHash, []⟩
  (E.sig sk i "deal" (E.dealt h)).map fun s => ({ h with sig := s }, items)
/-- The forward of a holder i of all its bytes to the sender of another party's hello. -/
def forward (sk σ : Bytes) (i : ℕ) (L : Listed) (b : Held) (h : Hello) : Except Abort Forward :=
  match E.encrypt σ i h.src h.keys[i]! "forward" (E.lambda L) ((shared L i h.src).flatMap b.get) with
  | some x => (E.sig sk i "forward" (E.lambda L ++ E.itemHash x)).map fun s => ⟨i, E.lambda L, x, s⟩
  | none => .error .Order

/-! ## Algorithm 24 -/

variable (σ : Bytes) (j d : ℕ) (L : Listed)
/-- Steps 1 and 2. -/
def ownBytes : Held := fun i l =>
  if i = j ∧ l < 4 ∧ l ≠ j ∧ E.Meets L (i, l) (E.contribution σ l) then some (E.contribution σ l) else none
def earlier (h prior : Held) : Held := fun i l =>
  (h i l).or (if (i, l) ∈ needed L j then (prior i l).filter (E.Meets L (i, l) ·) else none)
/-- Step 3. -/
def takeDeal (f : Found) (x : Header × Item) : Found :=
  match E.openDeal σ j d x.1 x.2 with
  | none => f
  | some body =>
    let noted := if body.length = 96 then { f with parts := f.parts.keep x.1.src ⟨x.1.draw, body.drop 64⟩ } else f
    if ¬ Under L x.1 then noted
    else if E.TrueDeal x.1 j body then { noted with held := f.held.putAll ((others x.1.src j).map (x.1.src, ·)) body }
    else { f with complaint := f.complaint.or (some ⟨j, x.1.src, .inl x.1, x.2, E.kemSeed σ x.1.src d⟩) }
/-- Step 4. -/
def takeForward (f : Found) (w : Forward) : Found :=
  match E.openForward σ j d L w with
  | none => f
  | some body =>
    if E.TrueForward L w.src j body then { f with held := f.held.putAll (shared L w.src j) body }
    else { f with complaint := f.complaint.or (some ⟨j, w.src, .inr w.sig, w.item, E.kemSeed σ w.src d⟩) }
def gather (deals : List (Header × Item)) (forwards : List Forward) (prior : List Held) : Found :=
  forwards.foldl (E.takeForward σ j d L) (deals.foldl (E.takeDeal σ j d L)
    ⟨prior.foldl (E.earlier j L) (E.ownBytes σ j L), fun _ => none, none⟩)

/-- The complaint proves the accused false on the list, beside the hello h. A ciphertext that does not open is false. -/
def Proves (h : Hello) (L : Listed) (c : Complaint) : Prop :=
  c.accused < 4 ∧ c.accused ≠ c.src ∧ h.src = c.src ∧ E.ValidHello h ∧ E.kemKey c.seed = h.keys[c.accused]! ∧
  c.item.dest = c.src ∧ c.item.hk = E.keyHash h.keys[c.accused]! ∧ E.ValidList L ∧
  match c.shown with
  | .inl g => g.src = c.accused ∧ Under L g ∧ E.ValidHeader g ∧ E.itemHash c.item ∈ g.hashes ∧
    ∀ b ∈ E.decrypt c.seed c.item "deal" g.src (E.tableHash g.src g.table), ¬ E.TrueDeal g c.src b
  | .inr s => E.ValidForward ⟨c.accused, E.lambda L, c.item, s⟩ ∧
    ∀ b ∈ E.decrypt c.seed c.item "forward" c.accused (E.lambda L), ¬ E.TrueForward L c.accused c.src b

end Setting
end Refine.StatelessKeygen
