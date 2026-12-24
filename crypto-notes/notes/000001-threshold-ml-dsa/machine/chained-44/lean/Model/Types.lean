import Model.Problems
import Model.Layer
import Model.Bridge
import Model.LK.Base
import Model.Share
import Model.Reshare
namespace E2E
open Lean.Grind MM Fields

/-- A place of a run. Id i < 128 is the party of index i + 1, and 128 + i is the new party of index i + 1
(specs/moulin-majority-bytes.md, section 2). -/
abbrev Id := Fin 256
abbrev ptP : Id → FP := placePt
abbrev ptQ : Id → Fq := placePt

/-- An entry: its values modulo P, then its values modulo q. -/
structure Vec where
  p : List FP
  q : List Fq
def Vec.nil : Vec := ⟨[], []⟩
def Vec.Len (v : Vec) (n : Nat × Nat) : Prop := v.p.length = n.1 ∧ v.q.length = n.2

inductive Kind | keygen | batch | reshare
  deriving DecidableEq

/-- The coordinator's own entry. The draw of the audit and the weights V of Tie are ideal and stand beside it. -/
inductive Word
  | none
  | salt (b : Bytes)
  | draw (b : Bytes) (aud : List Nat) (rows : List (List Bool))
  | wrnd (w : List Fq)
  | tie (V : List (List Int))
  /-- the values that open in round 11 of a packed batch -/
  | vals (o : List FP)

/-- The common part of a reply: the Sum, the entries of the List or Echo by sender, and the Word. No round has two fields of
one of these kinds. -/
structure Common where
  sum : Vec
  ents : Id → Vec
  word : Word
  /-- further parts that enter th and that no test of the inner protocol reads: the lists of hashes of the sealed layer -/
  aux : List (List (Fin 64 → Fin 256)) := []
/-- The private part: pieces of the two deals and symbols by sender, and for each sender whether its tag is delivered as a
valid one. In a packed batch, the private part of a Give: the vector for side S, and those for side W
(specs/moulin-majority-bytes.md, section 7.3). -/
structure Priv where
  plain : Id → Vec
  kept : Id → Vec
  sym : Id → Vec
  ok : Id → Bool
  gS : List FP := []
  gW : Vec := .nil
structure Reply where
  com : Common
  prv : Priv
def Common.nil : Common := ⟨.nil, fun _ => .nil, .none, []⟩
def Reply.nil : Reply := ⟨.nil, ⟨fun _ => .nil, fun _ => .nil, fun _ => .nil, fun _ => false, [], .nil⟩⟩

/-- A message without its tags: the entry of the Sum, of the List, Echo or Spread, the pieces of the two deals by receiver,
the Tell entries, audited seeds (as the blocks to which they expand), and the entry of a Give. -/
structure Msg where
  sum : Vec := .nil
  ent : Vec := .nil
  plain : Id → Vec := fun _ => .nil
  kept : Id → Vec := fun _ => .nil
  tell : Vec := .nil
  seeds : List (Nat → Nat → Nat) := []
  give : Vec := .nil
  /-- shares of responses under their keys -/
  encResps : List Bytes := []

/-- Names of echoes and spreads. -/
inductive Tn
  | dealt | gate | locked | coin | rows | omega | Tz | T | stored | load | loaded
  | sign | w | wListed | gv (cs : List (Sig.NP Int)) | acc | held

/-- Labels of streams: point and deal with the deal's name, show pad with its number, the round or field pad, the late pad. -/
abbrev Lab := (Bool × Bool) ⊕ Fin 34
def Lab.point (kept : Bool) : Lab := .inl (false, kept)
def Lab.deal (kept : Bool) : Lab := .inl (true, kept)
def Lab.show (r : Nat) : Lab := .inr ⟨r % 32, by omega⟩
def Lab.round : Lab := .inr 32
def Lab.late : Lab := .inr 33

/-- Value n of the stream under a label for an ordered pair of places, in each modulus. -/
structure Strm where
  p : Lab → Id → Id → Nat → FP
  q : Lab → Id → Id → Nat → Fq
/-- What a party reads: its streams, and its own blocks of 16 bytes for Gauss (pair, coefficient, draw). -/
structure View where
  s : Strm
  blk : Nat → Nat → Nat → Nat

/-- The key of a stream: the true key of the pair (inl), or a key that only one party holds (inr), if the ciphertext that
reached it was not its partner's. Alt numbers these keys, since clones of a party can hold several. -/
abbrev Alt := Fin 4 → FP
abbrev Ix := (Unit ⊕ (Id × Alt)) × Lab × Id × Id × Fin (2 ^ 22)
abbrev Bx := Id × Fin 64 × Fin 2048 × Fin 21
/-- All randomness of honest parties in one run. -/
abbrev Om := (Ix → FP) × (Ix → Fq) × (Bx → Fin (2 ^ 128))
/-- What the reply to round 1 gives a party beside rid. link j: it holds the true pairwise key toward j. known: the streams
toward corrupt parties. key: the stored vector that Admit loaded (read by an old party of a resharing). -/
structure Join where
  link : Id → Bool
  known : Strm
  key : Vec

/-- What the parties of a run hold: kind, K, f, S, and f', the new places N in a resharing. C marks the corrupt places;
only the game reads it, never a party. A batch with a packing factor kap ≠ 0 is packed: S holds its signers W, and N its helpers. -/
structure Par where
  kind : Kind
  K : Nat
  f : Nat
  f' : Nat
  S : List Id
  N : List Id
  C : Id → Bool
  kap : Nat := 0

def rdS {F : Type} [Field F] (t : Ix → F) (k : Unit ⊕ (Id × Alt)) (l : Lab) (a b : Id) (n : Nat) : F :=
  if h : n < 2 ^ 22 then t (k, l, a, b, ⟨n, h⟩) else 0
/-- The stream of the pair (a, b) as party i reads it. -/
def mix {F : Type} [Field F] (C link : Id → Bool) (alt : Id → Alt) (i : Id) (t : Ix → F) (kn : Lab → Id → Id → Nat → F)
    (l : Lab) (a b : Id) (n : Nat) : F :=
  let j := if a = i then b else a
  if a ≠ i ∧ b ≠ i then 0 else if C j then kn l a b n else rdS t (if link j then .inl () else .inr (i, alt j)) l a b n
/-- The number of the key that i holds alone toward an honest j. The adversary names it in a place of known that is else unread. -/
def altOf (kn : Strm) (i j : Id) : Alt := fun t => kn.p .late i j t
def view (C : Id → Bool) (ω : Om) (i : Id) (J : Join) : View where
  s := ⟨mix C J.link (altOf J.known i) i ω.1 J.known.p, mix C J.link (altOf J.known i) i ω.2.1 J.known.q⟩
  blk c n k := if h : c < 64 ∧ n < 2048 ∧ k < 21 then (ω.2.2 (i, ⟨c, h.1⟩, ⟨n, h.2.1⟩, ⟨k, h.2.2⟩)).val else 0
/-- specs/moulin-majority-bytes.md, section 10: a disclosure is the party's seeds, if it is a rounder, and then its run keys: all
blocks, and all streams but the late pads. (Streams of two parties that are no partners are shown too; nothing reads them.) -/
def View.early (v : View) : View :=
  ⟨⟨fun l a b n => if l = .late then 0 else v.s.p l a b n, fun l a b n => if l = .late then 0 else v.s.q l a b n⟩, v.blk⟩

namespace Par
variable (R : Par)
/-- specs/moulin-majority.md, section 1: the dealers are the 2f + 1 parties of S of least index (all of S in a resharing). -/
def D : List Id := if R.kind = .reshare then R.S else R.S.take (2 * R.f + 1)
def places : List Id := R.S ++ R.N
/-- The batch is packed. -/
def pk : Prop := R.kind = .batch ∧ R.kap ≠ 0
instance : Decidable R.pk := by unfold pk; infer_instance
def wd : Nat := R.D.length - R.f
/-- Receivers and degree of the deal plain (false) and kept (true), and the circle of its seeded places
(specs/moulin-majority-bytes.md, sections 4.1 and 9). -/
def recv (kept : Bool) : List Id := if R.kind = .reshare then (if kept then R.N else R.S) else if kept then R.S else R.D
def deg (kept : Bool) : Nat := if R.kind = .reshare ∧ kept then R.f' else R.f
def seeded (kept : Bool) (i : Id) : List Id :=
  circle (if R.kind = .reshare ∧ kept then R.N else R.D) (R.D.idxOf i) (R.deg kept)
def Sends (kept : Bool) (i j : Id) : Prop := i ∈ R.D ∧ j ∈ R.recv kept ∧ j ≠ i ∧ j ∉ R.seeded kept i
instance (kept : Bool) (i j : Id) : Decidable (R.Sends kept i j) := by unfold Sends; infer_instance
def hon (l : List Id) : List Id := l.filter fun i => !R.C i
def cor (l : List Id) : List Id := l.filter R.C
/-- All corrupt parties of the (old) committee, in S or not, and of the new committee. -/
def cOld : List Id := R.cor ((List.finRange 256).filter (·.val < 128))
def cNew : List Id := R.cor ((List.finRange 256).filter (128 ≤ ·.val))

/-- The setting, with at most f (and f') corrupt places. -/
structure Ok : Prop where
  f_pos : 1 ≤ R.f
  f_le : R.f ≤ 63
  S_sorted : R.S.Pairwise (· < ·)
  S_old : ∀ i ∈ R.S, i.val < 128
  S_len : 2 * R.f + 1 ≤ R.S.length
  S_cor : R.cOld.length ≤ R.f
  K_ok : R.kind = .batch → R.K = 32 ∧ R.kap ≠ 0
  N_nil : R.kind ≠ .reshare → ¬ R.pk → R.N = []
  P_ok : R.pk → 2 ≤ R.kap ∧ 2 * (R.f + R.kap - 1) + 1 ≤ R.places.length ∧ R.places.Pairwise (· < ·) ∧ ∀ i ∈ R.N, i.val < 128
  N_ok : R.kind = .reshare → 1 ≤ R.f' ∧ R.N.Pairwise (· < ·) ∧ (∀ i ∈ R.N, 128 ≤ i.val) ∧ 2 * R.f' + 1 ≤ R.N.length ∧
    R.cNew.length ≤ R.f'

section Deal
variable {F : Type} [Field F] (pt : Id → F) (st : Lab → Id → Id → Nat → F)
/-- specs/moulin-majority.md, section 3, Algorithm 1, step 1: the polynomial of dealer i in dealing ι. -/
def dpoly (kept : Bool) (ι : Nat) (i : Id) (x : F) : F := interp pt (R.seeded kept i) (fun j => st (.point kept) i j ι) x
/-- Step 2: it sends p_{i,ι}(j) plus value ι of the stream under the label deal, for a count of cnt values. -/
def piece (kept : Bool) (cnt : Nat) (i j : Id) : List F :=
  if R.Sends kept i j then tab (ndeal cnt R.wd) fun ι => R.dpoly pt st kept ι i (pt j) + st (.deal kept) i j ι else []
/-- Step 3: receiver j sets its share of value number wd ⋅ ι + h to ∑_{i∈𝒟} i^h p_{i,ι}(j), on the pieces del. -/
def share (kept : Bool) (del : Id → List F) (j : Id) (n : Nat) : F :=
  lsum R.D fun i => pt i ^ (n % R.wd) *
    if j = i then R.dpoly pt st kept (n / R.wd) i (pt i)
    else if j ∈ R.seeded kept i then st (.point kept) i j (n / R.wd)
    else (del i).getD (n / R.wd) 0 - st (.deal kept) i j (n / R.wd)
/-- specs/moulin-majority-bytes.md, section 9: its part of value n is i^{n mod wd} p_{i,⌊n/wd⌋}(0). -/
def part (i : Id) (n : Nat) : F := pt i ^ (n % R.wd) * R.dpoly pt st true (n / R.wd) i 0
/-- specs/moulin-majority.md, section 1: L_i is the Lagrange weight at 0 of party i in 𝒟, and 0 outside 𝒟. -/
def wt (i : Id) : F := if i ∈ R.D then lag pt R.D i 0 else 0
end Deal
end Par

/-- Value n of the pad of party i over G under the label l. -/
def padAt {F : Type} [Field F] (st : Lab → Id → Id → Nat → F) (l : Lab) (G : List Id) (i : Id) (n : Nat) : F :=
  pad Fin.val G (fun a b => st l a b n) i
def addPad {F : Type} [Field F] (st : Lab → Id → Id → Nat → F) (l : Lab) (G : List Id) (i : Id) (v : List F) : List F :=
  v.zipIdx.map fun x => x.1 + padAt st l G i x.2

/-- An element of an extension as its coefficients, and element number t of a vector that starts at place o. -/
noncomputable def coords {F E : Type} [Field F] [Field E] (X : Ext F E) (e : E) : List F := tab X.dim (X.coord e)
def eltAt {F E : Type} [Field F] [Field E] (X : Ext F E) (v : Nat → F) (o : Nat) : E := X.ofCoords fun k => v (o + k)
/-- Fit on the places lo, …, hi − 1 of a list over G, and the value at 0. -/
def FitAll {F : Type} [Field F] (pt : Id → F) (d : Nat) (G : List Id) (e : Id → List F) (lo hi : Nat) : Prop :=
  ∀ n, lo ≤ n → n < hi → Cons pt d G fun i => (e i).getD n 0
def valAt {F : Type} [Field F] (pt : Id → F) (G : List Id) (e : Id → List F) (n : Nat) : F :=
  interp pt G (fun i => (e i).getD n 0) 0

end E2E
