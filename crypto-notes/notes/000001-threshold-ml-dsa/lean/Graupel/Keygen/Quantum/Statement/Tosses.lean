import Graupel.Keygen.Quantum.Statement.Tools
import MoulinUnaided.Statement.Tosses
/-! # Tosses by commitments, against calls of G in superposition

The steps, views and late holders are those of MoulinUnaided.Statement.Tosses. In the real form G is a random oracle. The ideal form of that
file reads a commitment from the table of calls, which fails once G is read in superposition. Here the ideal form answers G from
private random functions and a list of written points. The pad of a commitment is a function of its first part, so a commitment has
one value, and no call is read. A late commitment is a uniform string, and its point is written at the opening. At the last late opening, if all late holders
opened on one view that lists their commitments,
a fresh value and fresh matrices are written at the total. The proof of Lemma 3 in proofs/graupel-quantum.md does not write there, and it bounds bad tosses by a count
of coins. Here the write costs a term for adaptive reprogramming.

*Range* (computed, for strings of 64 bytes, 2 ^ 90 classical calls and 2 ^ 66 steps). At 2 ^ 128 calls in 2 ^ 64 layers the square of the
root is 2 ^ (-182.1), where Table 2 of proofs/graupel-quantum.md has 2 ^ (-185.1). The term for a second opening is 2 ^ (-163), since Gains.quantum counts each
classical call as a layer. The sharper rule Quantum.CollideLooks, which is not used here, gives the term Col of that file, 2 ^ (-189). In at most
2 ^ 64 layers this term passes 1 at 2 ^ 209.5 calls in superposition (2 ^ 222.5 in 2 ^ 64 layers by the sharper rule), and the root does so
at 2 ^ 219.1 calls in 2 ^ 64 layers or 2 ^ 231.1 calls in 2 ^ 40 layers. At d = q the bound says nothing from 2 ^ 167.3 calls, and with
classical calls alone from 2 ^ 168.2 calls, where the classical claim still has content. -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses.Lifted
open Common Classical Function Finset
open Graupel.Keygen.Quantum (Acts smallRange)
variable {P : Plan} {Q : Type} {R : Q → Type}

/-! ## The steps, for a reader g of G -/
section
variable (g : (x : Hash P) → Prog Q R x.Ans)
/-- The real commitment to a uniform piece. -/
def vow (s : P.S) (j : P.Id) (z : State P) : Prog Q R ((P.Fp × P.W) × State P) := do
  let x ← sample (unif P.M); let r ← sample (unif P.Rnd); let y ← g (.commit s j r)
  let c := (y.1, y.2 + P.enc x)
  pure (c, { z with vowed := update z.vowed (s, j) (some (c, some r)) })
/-- Tests the openings of the parties in the list, and adds their pieces to m. -/
def total (s : P.S) (k : P.κ) (r : P.Id → P.Rnd) : List P.Id → P.M → Prog Q R (Option P.M)
  | [], m => pure (some m)
  | j :: l, m => do
    let y ← g (.commit s j (r j)); let c := P.list s k j
    if y.1 = c.1 then total s k r l (m + P.enc.symm (c.2 - y.2)) else pure none
/-- The value at the total, and the matrices at a seeded step. -/
def expand (s : P.S) (m : P.M) : Prog Q R (Option (P.V × P.U)) := do
  let v ← g (.toss s m)
  (fun u => some (v, u)) <$> if P.seeded s then g (.crs m) else pure default
end

/-! ## The real form -/
/-- The law of G. -/
def law : (x : Hash P) → PMF x.Ans | .commit .. => unif _ | .toss .. => P.μ | .crs _ => P.ν
/-- The parties call G. Of the state they use the commitments alone. -/
def real : (x : Call P) → State P → Prog (Hash P) (Hash.Ans P) (x.Ans × State P)
  | .G x, z => (·, z) <$> call x
  | .commit s j, z => match z.vowed (s, j) with
    | some c => pure (c.1, z)
    | none => vow call s j z
  | .reveal s j _, z => pure (((z.vowed (s, j)).bind (·.2)).getD default, z)
  | .read s k r, z => do
    let m ← total call s k r ((P.who s).sort (· ≤ ·)) 0
    (·, z) <$> m.elim (pure none) (expand call s)

/-! ## The ideal form -/
variable (P) in
/-- The private functions: first parts of commitments, pads by first parts, values of tosses, and matrices. -/
inductive Cell | print (s : P.S) (j : P.Id) (r : P.Rnd) | pad (s : P.S) (j : P.Id) (f : P.Fp) | toss (s : P.S) (m : P.M) | crs (m : P.M)
abbrev Cell.Ans : Cell P → Type | print .. => P.Fp | pad .. => P.W | toss .. => P.V | crs _ => P.U
def Cell.law : (c : Cell P) → PMF c.Ans | print .. | pad .. => unif _ | toss .. => P.μ | crs _ => P.ν
/-- G. The three tables of the state hold the written points. -/
def look (z : State P) : (x : Hash P) → Prog (Cell P) Cell.Ans x.Ans
  | .commit s j r => (z.com (s, j, r)).elim (.ask (.print s j r) fun f => .ask (.pad s j f) fun y => .ret (f, y)) pure
  | .toss s m => (z.toss (s, m)).elim (call (Cell.toss s m)) pure
  | .crs m => (z.crs m).elim (call (Cell.crs m)) pure
/-- The piece to which the listed commitment of i opens: by the written pad if i is late, and else by the pad of its first part. -/
def piece (z : State P) (s : P.S) (k : P.κ) (i : P.Id) : Prog (Cell P) Cell.Ans P.M := let c := P.list s k i
  (fun y => P.enc.symm (c.2 - y)) <$> if i ∈ P.late s then (·.2) <$> look z (.commit s i (((z.vowed (s, i)).bind (·.2)).getD default))
    else call (Cell.pad s i c.1)
/-- The opening of the late commitment c. If all late holders have now opened on the view k, and k lists their commitments, v is written at the total, and u too at a seeded step. -/
def opening (s : P.S) (j : P.Id) (k : P.κ) (c : P.Fp × P.W) (v : P.V) (u : P.U) (z : State P) : Prog (Cell P) Cell.Ans (P.Rnd × State P) := do
  let r ← sample (unif P.Rnd); let pad ← sample (unif P.W)
  let z := { z with com := update z.com (s, j, r) (some (c.1, pad)), vowed := update z.vowed (s, j) (some (c, some r))
                    opened := update z.opened (s, j) (some k) }
  if ∀ i ∈ P.late s, z.opened (s, i) = some k ∧ (z.vowed (s, i)).map (·.1) = some (P.list s k i) then
    let m := (← ((P.who s).sort (· ≤ ·)).mapM (piece z s k)).sum
    pure (r, { z with toss := update z.toss (s, m) (some v), crs := if P.seeded s then update z.crs m (some u) else z.crs
                      done := update z.done s (some (k, v, if P.seeded s then u else default)) })
  else pure (r, z)
/-- The ideal form. A reader whose openings pass on the view for which a value was written gets this value, whichever openings these are. -/
def ideal : (x : Call P) → State P → Prog (Cell P) Cell.Ans (x.Ans × State P)
  | .G x, z => (·, z) <$> look z x
  | .commit s j, z => match z.vowed (s, j) with
    | some c => pure (c.1, z)
    | none => if j ∉ P.late s then vow (look z) s j z else
      (fun c => (c, { z with vowed := update z.vowed (s, j) (some (c, none)) })) <$> sample (unif _)
  | .reveal s j k, z => match z.vowed (s, j) with
    | some (_, some r) => pure (r, z)
    | some (c, none) => do opening s j k c (← sample P.μ) (← sample P.ν) z
    | none => pure (default, z)
  | .read s k r, z => do
    let some m ← total (look z) s k r ((P.who s).sort (· ≤ ·)) 0 | pure (none, z)
    match z.done s with
    | some (k', v) => if k' = k then pure (some v, z) else (·, z) <$> expand (look z) s m
    | none => (·, z) <$> expand (look z) s m

/-! ## Claims -/
variable (A : Prog (Call P) (Call.Ans P) Prop)
/-- The chances of a program beside the two forms. -/
def realChance : ℝ := (Env.random law).Pr (Prod.fst <$> A.serve real (.init P))
def idealChance : ℝ := (Env.random Cell.law).Pr (Prod.fst <$> A.serve ideal (.init P))
/-- The real form is that of MoulinUnaided.Statement.Tosses, for every program. -/
def Ties : Prop := ∀ (P : Plan) (A : Prog (Call P) (Call.Ans P) Prop),
  realChance A = (wins (host true) (.init P) A).toReal
variable (P) in
/-- The laws of values and of matrices are images of a uniform element of one finite type. G returns such values and no bits, so writing a
value back as streams that sample to it is not modelled. -/
def Flat : Prop := ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (a : Y → P.V) (b : Y → P.U), (unif Y).map a = P.μ ∧ (unif Y).map b = P.ν
variable (P) in
/-- What the adversary gains, with twice the most calls of G that n steps of honest parties make. -/
def gains (q d h n : ℕ) : Gains := .quantum q d (h + 2 * n * (P.N + 2))
variable (P) in
/-- The root terms: hiding, the pad as a function of the first part, and the write at the total. -/
def root (q d h n : ℕ) : ℝ := let v := gains P q d h n
  v.hideX 1 0 (1 / Fintype.card P.Rnd) + smallRange q d (h + 2 * n * (P.N + 2)) (Fintype.card P.Fp) + v.freshX 1 0 n (1 / Fintype.card P.M)
variable (P) in
/-- The added terms: hiding, the write at the total, a second opening, and two equal totals. -/
def extra (q d h n : ℕ) : ℝ := let v := gains P q d h n
  v.hideE 1 0 (1 / Fintype.card P.Rnd) + v.freshE 1 0 n (1 / Fintype.card P.M) +
    v.collide 1 (n * (P.N + 2)) (1 / Fintype.card P.Fp) + n ^ 2 / Fintype.card P.M
/-- **Tosses and seeds.** The program calls G in superposition and makes at most n steps of honest parties. The bound goes one way, from
the real form to the ideal one. -/
def Claim : Prop := ∀ (P : Plan) (A : Prog (Call P) (Call.Ans P) Prop) (q d h n : ℕ), Flat P →
  Acts (· matches .G _) q d h (fun _ : Unit => A) → Law.Calls (fun x => !(x matches .G _)) A n →
  Near (realChance A) (idealChance A) (root P q d h n) (extra P q d h n)
open Graupel.Keygen.Program.Quantum (ByBorn under) in
/-- **Both chances of a shadow are chances by Born's rule.** -/
def Played : Prop := ∀ (P : Plan) (𝒜 : Quantum.Attacker Unit _ (Call.Ans P) Prop) q d h, 𝒜.Caps (· matches .G _) 1 q d h →
  ByBorn law (under (𝒜.tree ()) real (.init P)) 𝒜.start (realChance (𝒜.shadow ())) ∧
  ByBorn Cell.law (under (𝒜.tree ()) ideal (.init P)) 𝒜.start (idealChance (𝒜.shadow ()))
end MoulinUnaided.EngineWire.Tosses.Lifted
