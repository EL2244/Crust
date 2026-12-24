import Selection.Spec.Laws.Sdith
/-! # SDitH as a selection signature, its simulator, and its tree -/
namespace Selection.Sdith
open Faest Seeds
open Faest.Prog hiding pure bind
variable {P : Params}

/-- `H = Hash_piop` and `d = 0`. The row is one value. -/
abbrev scheme (P : Params) : Scheme where
  lam := 128
  O := O P
  PK := PK
  Pub := Pub P
  Ch := BitVec 32 × Indices P
  Signature := Option (Signature P)
  r := 5
  k := 4
  l := P.entries
  d := 0
  γ := 256
  c := 1
  h := 256
  gen := gen
  pre := pre
  link _ pub _ := link pub
  place _ x := x.drop 816
  place_link _ pub _ v _ _ := place_link pub v
  sel R := sampleChallenge R[0]
  sel_det _ := det_search _ _
  rows ch := rows ch.2
  enc pub a _ R := encode pub a R[0]
  verify pk _ := verify pk

/-- The hidden leaves: those of the challenge, or uniform ones other than 0 if `sel` failed. -/
def index : Option (BitVec 32 × Indices P) → Prog Sig.empty (Indices P)
  | some ch => pure ch.2
  | none => .unif (2 ^ (P.tau * P.kappa) - 2) fun x => pure ⟨.ofNat _ (x + 1), succ_ne_zero P x⟩

/-- `z` if `sel` succeeded -/
def shown (ch : Option (BitVec 32 × Indices P)) (z : List Block) : List K := if ch.isSome then z.map (⟨·⟩) else []

def uniformCom : Prog (O P) Com := do pure (← bits 128, ← bits 128)

def uniformMasked : Prog (O P) (Masked P) := do pure ⟨← vec (word 1144) _, ← word 144, ← word 616⟩

def sim : (scheme P).Simulator := fun pk ch => do
  let i ← coinsOnly (index ch)
  let salt ← bits 128
  let z ← mapList (fun _ => bits 128) i.cover
  let c ← vec uniformCom P.tau
  let y ← uniformMasked
  let free ← vec (word 128) 3
  let (pub, a) ← recompute pk salt i z c y free
  pure (pub, a, shown ch z)

/-- `Pre` with given opened nodes, and given commitments and streams of the hidden leaves. -/
def preWith (pk : PK) (w : Vector K 5) (salt : Block) (o : Opening 128 11) : Prog (O P) (Pub P × Vector K 4) := do
  prove pk w salt (← expand salt o).2

def tree (P : Params) : OneTree (scheme P) 128 128 11 where
  Idx := Indices P
  index := index
  paths := Indices.paths
  T := children
  Λ := leafValues
  signer pk w ch := fun (salt, o) => do
    let (pub, a) ← preWith pk w salt o
    pure (pub, a, shown ch (o.z.map (·.2)))

abbrev Hashes (P : Params) := (t : Tag) → Bits → BitVec (t.len P)

/-- The cipher among the functions, for given hash functions. -/
def cipherIn {P : Params} (H : Hashes P) : CipherIn (O P) 128 128 where
  asks | .enc k p => some (.enc k p) | .dec k c => some (.dec k c) | .hash .. => none
  block | .enc .., y => y | .dec .., x => x | .hash .., _ => 0
  fns E | .enc k p => E.enc k p | .dec k c => E.dec k c | .hash t x => H t x
  block_fns E q c h := by cases q <;> cases h <;> rfl
  fns_congr E E' q h := by cases q <;> first | exact Option.some.inj h | rfl

def Call.isCipher : Call → Bool | .hash .. => false | _ => true

end Selection.Sdith
