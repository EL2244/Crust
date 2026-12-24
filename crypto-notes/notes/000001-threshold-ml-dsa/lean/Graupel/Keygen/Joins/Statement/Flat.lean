import Graupel.Keygen.Joins.Statement.Staged
import Graupel.Flat.Tamper.Seeds.Statement
/-! # Flat Graupel with no dealer

The claim bounds forgery in the flat form after the protocol of key generation, for one committee and no resharing. A message counts as signed once all
honest signers of one request have answered one attempt in the last round on the same inputs of both pads. Key generation and this form
share the oracles for A and for the halves c1, and the other oracles of the form are further oracles of the later game. A party reads
M_w and M at each step, which gives the values of one read at its store.

The reduction leads to the game of Graupel.Flat.Tamper.Statement.Keygen under one hash, which puts the seed of spread into a table before it
hashes it. So a session has one solver for each problem, where Flat.Tamper.Seeds has one for each value of a coin. The terms on the PRF
and the hash are on F itself. The notions, caps and terms are those of Flat.Tamper.Statement.Claim, the terms and limits of key generation
are those of Own, and Staged lists the limits of all forms, the first stored key and the sum over sessions among them. The evaluator does
not read the seed of the table, and it meets the premise of the ideal key generation, which an evaluator that passes no block meets.

Not covered: the count at a release, which reads the gate key, the value and the bit in the clear, lists of signatures, resharing, the key
file and quantum calls. In the setting of the figures of Signing, at the base circuit's ε, the bound is near 2 ^ (-128.8) for one honest party,
2 ^ (-126.3) for 17 and 2 ^ (-123.6) for 128, up to 2 ^ 128 calls (computed). No theorem gives ε for the flat circuit. -/
noncomputable section
namespace Graupel.Flat.Tamper.Joins
open Classical Finset Function Common Common.Threshold Graupel.Keygen.Joins
open Graupel.Keygen.Whole (View honest)
open Turns.Keys (Stage)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## The later game -/
abbrev Both := Prog (Graupel.Oracle ⊕ Oracle) (Two Graupel.Oracle.Ans Oracle.Ans)
/-- Three oracles are those of key generation. -/
def route : (z : Oracle) → Both z.Ans
  | .inl (.inr (.expandA ρ)) => call (Sum.inl (Graupel.Oracle.expandA ρ))
  | .inl (.inr (.halvesSk s)) => call (Sum.inl (Graupel.Oracle.halvesSk s))
  | .inl (.inr (.halvesOk s)) => call (Sum.inl (Graupel.Oracle.halvesOk s))
  | z => call (Sum.inr z)
/-- The state of a party that has stored p, before it reads the two matrices. -/
def fresh (p : Graupel.Secrets) : State E := ⟨⟨p.id, p.T, p.N, ⟨p.table, 0, 0⟩, p.handle, p.share, p.keys⟩, fun _ => .idle, fun _ => none⟩
/-- The state with both matrices. -/
def loaded (s : State E) : Prog Oracle Oracle.Ans (State E) := do
  let t := s.secrets.table
  let W ← call (Sum.inl (Sum.inr (Fixed.wMatrix (F.name t.toPublished)))); let M ← call (Sum.inl (Sum.inr (Fixed.zMatrix t.seed)))
  pure { s with secrets.table := { t with wMatrix := W, zMatrix := M } }
/-- The state holds the parties that have stored, whether two stored tables differ, and the game of the scheme, with no key in it. The
adversary also wins if two parties store different tables. -/
def signing (D : Type) : Later _ (Two Graupel.Oracle.Ans Oracle.Ans) D (Forgery types) where
  S := (Finset Party × Prop) × Config (scheme F T N)
  Q := (Party × ℕ × (Command types ⊕ Input)) ⊕ Oracle
  R := Two (fun _ => Option (Output × List (Note types))) Oracle.Ans
  isOracle := Sum.isRight
  init := ((∅, False), ⟨⟨⟨View.start.table, 0, 0⟩, C.toList.map .corrupt⟩, fun i => fresh ⟨i, T, N, View.start.table, 0, 0, 0⟩, carrying 0⟩)
  answer
    | .inl (i, run, x), (u, g) => if i ∈ u.1 then Prog.via route do
        let r ← (model F T N).answer (.step i run x) { g with state := update g.state i (← loaded F (g.state i)) }
        pure (r.1, u, r.2)
      else pure (none, u, g)
    | .inr z, s => (·, s) <$> route z
  store y | (u, g) => let p := y.secrets
    ((insert p.id u.1, u.2 ∨ u.1.Nonempty ∧ p.table ≠ g.log.pub.toTable),
      ⟨{ g.log with pub := ⟨p.table, 0, 0⟩ }, update g.state p.id (fresh p), g.shared⟩)
  last a s := (s.1.2 ∨ ·) <$> (unpadded F T N a s.2).via route
/-- **The flat form as a later game.** -/
def later (D : Type) : After D (Forgery types) := (signing F T N C D).over (.beside Oracle.dist)

/-! ## The reduction -/
/-- F, where a table is hashed with the seed of spread. -/
def rehashed : Primitives E := ⟨fun | .table p => F.hash (.table { p with seed := spread p.ρ p.seed }) | x => F.hash x, F.prf⟩
variable {D : Type}
abbrev Moves := Prog (Keygen.Call ideal (rehashed F) T N ⊕ Graupel.Oracle) (Two (Keygen.Reply ideal (rehashed F) T N) Graupel.Oracle.Ans)
def tell (x : Keygen.Call ideal (rehashed F) T N) : Moves F T N (Keygen.Reply ideal (rehashed F) T N x) := call (Sum.inl x)
/-- The answers, for the shown seed s and the seed u of the table. The oracles of signing that this form does not read are private. -/
def relay (s u : Key) : (x : Ideal.Call (later F T N C D)) → Stage × Finset Party → Moves F T N (x.Ans × Stage × Finset Party) :=
  let ora := Seeds.turn s u fun z => tell F T N (.inl (.inl (.oracle z)))
  fun
  | .oracle (.expandA ρ), k => (·, k) <$> ora (.inl (.inr (.expandA ρ)))
  | .oracle (.halvesSk y), k => (·, k) <$> ora (.inl (.inr (.halvesSk y)))
  | .oracle (.halvesOk y), k => (·, k) <$> ora (.inl (.inr (.halvesOk y)))
  | .oracle z, k => (·, k) <$> call (Sum.inr z)
  | .later (.inr z), k => (·, k) <$> ora z
  | .later (.inl (i, run, x)), k => (·, k) <$> if i ∈ k.2 then tell F T N (.inl (.inl (.step i run x))) else pure none
  | .choose h, k => (fun r => (r, if r.isSome then (.changing, k.2) else k)) <$> tell F T N (.inr h)
  | .name d, (.changing, l) => (fun _ => ((), .signing, l)) <$> tell F T N (.inl (.inr d.change))
  | .store i, (.signing, l) => pure ((), .signing, if i ∈ honest N C then insert i l else l)
  | .name _, k | .store _, k => pure ((), k)
variable {F T N C} in
/-- The adversary after the ideal key generation of the flat form. -/
def staged (B : Ideal.Adversary (later F T N C D)) : Keygen.Adversary ideal (rehashed F) T N := fun y => let s := spread y.1.ρ y.1.seed
  aside Graupel.Oracle.dist (Prod.fst <$> (B (IdealKeygen.seeded s y.1.toTable)).serve (relay F T N C s y.1.seed) (.choosing, ∅))

/-! ## The claims -/
/-- **The step to that game**, and the counts of the reduction. -/
def Staged : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (D : Type) (B : Ideal.Adversary (later F T N C D)),
  Seeds.Blind E → Ideal.chance T N C _ B ≤ Keygen.chance ideal (rehashed F) T N C (unpadded _ T N) (staged B) ∧
    ∀ qH M, Ideal.Counted B qH M → Few (onBelow (onBelow Move.isOracle)) (staged B) qH M
/-- The greatest chance that lies under both bounds of Under, so the lesser of the two. -/
def limit (ε : ℝ) (A : Keygen.Adversary ideal (rehashed F) T N) (qH M : ℕ) : ℝ := sSup {p | Under narrow (rehashed F) T N C A p
  (calls qH M) ε (advantage (prf F) ((toPrf ideal (rehashed F) T N C).run A ()) +
    collision F ((toCollision ideal (rehashed F) T N C).run A ()))}
/-- **Unforgeability after all rounds of key generation on real messages.** -/
def Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (ε : ℝ), Seeds.Blind E → 0 ≤ ε →
  Keygen.Correct E ε → ∀ R (J : Graupel.Keygen.Links.Joint (Graupel.Keygen.Program.setup T N C R)) loads,
  Graupel.Keygen.Links.Joins.Own.Within J loads (F := later F T N C J.late.Hist) fun B => limit F T N C ε (staged B)
end Graupel.Flat.Tamper.Joins
