import Faest.Spec.Prob
import Faest.Spec.GF
/-!
# Selection signatures (`def:sel` of the paper)

Conditions (i), (ii) and (iv) hold by the types: key generation, presigning and `sel` can call only the other
functions, and the verifier cannot name the string at which it calls the last hash. Condition (iii) is `place_link`.
-/
namespace Selection
open Faest
open Faest.Prog hiding pure bind

/-- A program that draws no coins. -/
def Deterministic {S : Sig} {α : Type} : Prog S α → Prop
  | .pure _ => True
  | .unif .. => False
  | .query _ k => ∀ r, Deterministic (k r)

/-- A vector of field elements as a bit string. -/
def vecBits {m k : Nat} (a : Vector (GF m) k) : Bits := a.toList.flatMap fun x => toBits x.val

/-- The calls of a verifier: the other functions, the hashes `g₁, …, g_d` (numbered from 0), and the last hash, at a
string that the verifier does not choose. -/
inductive VerQ (O : Sig) (d c : Nat) where
  | other (q : O.Q)
  | g (j : Fin d) (x : Bits)
  | last (ι : Bits) (ctr : Fin c)

abbrev VerSig (O : Sig) (d γ c h : Nat) : Sig :=
  ⟨VerQ O d c, fun | .other q => O.R q | .g .. => BitVec γ | .last .. => BitVec h⟩

structure Scheme where
  lam : Nat
  /-- every function but the last hash and the `g_j`: ciphers and other hashes -/
  O : Sig
  PK : Type
  Pub : Type
  Ch : Type
  Signature : Type
  /-- field elements in the key, the hidden value and the table -/
  (r k l : Nat)
  /-- the number of hashes between the hidden value and the last hash, and their output bits -/
  (d γ : Nat)
  /-- the number of counters and the output bits of the last hash -/
  (c h : Nat)
  gen : Prog O (PK × Vector (GF lam) r)
  pre : PK → Vector (GF lam) r → Prog O (Pub × Vector (GF lam) k × Vector (GF lam) l)
  /-- the algorithm `Pre'` of an owner who signs alone -/
  preOwner : PK → Vector (GF lam) r → Prog O (Pub × Vector (GF lam) k × Vector (GF lam) l) := pre
  /-- From `v_j`: the input of `g_{j+1}` if `j < d`, and `ι` if `j = d`. -/
  link : Nat → Pub → Vector (GF lam) k → Bits → Bits
  /-- reads `v_j` back from this string -/
  place : Nat → Bits → Bits
  place_link : ∀ j pub a v, j ≤ d → v.length = (if j = 0 then k * lam else γ) → place j (link j pub a v) = v
  sel : Vector (BitVec h) c → Prog O (Option Ch)
  sel_det : ∀ R, Deterministic (sel R)
  /-- the matrix of `φ_ch`, by rows -/
  rows : Ch → List (Vector (GF lam) l)
  enc : Pub → Vector (GF lam) k → Bits → Vector (BitVec h) c → List (GF lam) → Prog O Signature
  verify : PK → Bits → Signature → Prog (VerSig O d γ c h) Bool

namespace Scheme
variable (S : Scheme) {α : Type}

abbrev K := GF S.lam
abbrev Key := Vector S.K S.r
abbrev Hidden := Vector S.K S.k
abbrev Table := Vector S.K S.l
abbrev Row := Vector (BitVec S.h) S.c
abbrev Presig := S.Pub × S.Hidden × S.Table

def preBy : (owner : Bool) → S.PK → S.Key → Prog S.O S.Presig
  | false => S.pre
  | true => S.preOwner

/-- All functions. -/
inductive Query (S : Scheme) where
  | other (q : S.O.Q)
  | g (j : Fin S.d) (x : Bits)
  | last (ι μ : Bits) (ctr : Fin S.c)

abbrev All : Sig := ⟨Query S, fun | .other q => S.O.R q | .g .. => BitVec S.γ | .last .. => BitVec S.h⟩

def others (p : Prog S.O α) : Prog S.All α := p.lift fun q => ask (S := S.All) (.other q)

/-- `φ_ch(x)`, which is empty if `sel` fails. -/
def phi (ch : Option S.Ch) (x : S.Table) : List S.K :=
  ch.elim [] fun ch => (S.rows ch).map fun row => (List.finRange S.l).foldr (fun j acc => row[j] * x[j] + acc) 0

/-- Follow the listed hashes from the value `v`. -/
def chain (pub : S.Pub) (a : S.Hidden) : List (Fin S.d) → Bits → Prog S.All Bits
  | [], v => pure v
  | j :: js, v => .query (.g j (S.link j pub a v)) fun (w : BitVec S.γ) => chain pub a js (toBits w)

/-- `ι = in(pub, a)` -/
def inp (pub : S.Pub) (a : S.Hidden) : Prog S.All Bits := do
  pure (S.link S.d pub a (← S.chain pub a (List.finRange S.d) (vecBits a)))

def row (ι μ : Bits) : Prog S.All S.Row := do
  let l ← mapList (β := BitVec S.h) (fun ctr => ask (S := S.All) (.last ι μ ctr)) (List.finRange S.c)
  pure (Vector.ofFn fun ctr => l.getD ctr 0)

/-- The row and the challenge of `Fin`. -/
def challenge (pub : S.Pub) (a : S.Hidden) (μ : Bits) : Prog S.All (S.Row × Option S.Ch) := do
  let R ← S.row (← S.inp pub a) μ
  pure (R, ← S.others (S.sel R))

def fin (p : S.Presig) (μ : Bits) : Prog S.All S.Signature := do
  let (R, ch) ← S.challenge p.1 p.2.1 μ
  S.others (S.enc p.1 p.2.1 μ R (S.phi ch p.2.2))

def check (pk : S.PK) (μ : Bits) (σ : S.Signature) : Prog S.All Bool :=
  (S.verify pk μ σ).lift (S := VerSig S.O S.d S.γ S.c S.h) fun
    | .other q => ask (S := S.All) (.other q)
    | .g j x => ask (S := S.All) (.g j x)
    | .last ι ctr => ask (S := S.All) (.last ι μ ctr)

/-! ## Probabilities -/

/-- A choice of the other functions. -/
abbrev Others := (q : S.O.Q) → S.O.R q
/-- A choice of all functions. -/
abbrev Functions := (q : S.All.Q) → S.All.R q

def probWith (F : S.Functions) (p : Prog S.All Bool) : Rat :=
  (p.lift (S := S.All) (S' := Sig.empty) fun q => .pure (F q)).prob

def probOthers (f : S.Others) (p : Prog S.O Bool) : Rat :=
  (p.lift (S := S.O) (S' := Sig.empty) fun q => .pure (f q)).prob

structure Cache (S : Scheme) where
  g : List ((Fin S.d × Bits) × BitVec S.γ) := []
  last : List ((Bits × Bits × Fin S.c) × BitVec S.h) := []

/-- Lazy sampling of the last hash and the `g_j`, over any interface for the other functions. -/
def lazy : (q : S.All.Q) → Cache S → Prog S.O (S.All.R q × Cache S)
  | .other q, s => .query q fun a => pure (a, s)
  | .g j x, s => match s.g.lookup (j, x) with
    | some y => pure (y, s)
    | none => do let y ← bits S.γ; pure (y, { s with g := ((j, x), y) :: s.g })
  | .last ι μ ctr, s => match s.last.lookup (ι, μ, ctr) with
    | some y => pure (y, s)
    | none => do let y ← bits S.h; pure (y, { s with last := ((ι, μ, ctr), y) :: s.last })

/-- The last hash and the `g_j` are independent random oracles, and the other functions are `f`. -/
def probROM (f : S.Others) (p : Prog S.All Bool) : Rat :=
  S.probOthers f do pure (← p.simulate S.lazy {}).1

def Query.isHash {S : Scheme} : Query S → Bool | .other _ => false | _ => true

end Scheme
end Selection
