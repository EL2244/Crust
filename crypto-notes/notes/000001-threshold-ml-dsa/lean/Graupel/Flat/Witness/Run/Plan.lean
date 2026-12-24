import Graupel.Flat.Proof.Plan.Smudge
import Graupel.Flat.Witness.LuckSpec
import Graupel.Proof.Top.LiveWitPlain
import Graupel.Witness.RunBase
/-! # Flat Graupel: the values of an honest run, as functions of fixed answers of the oracles -/
noncomputable section
namespace Graupel.Flat.Witness
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (g : (z : Oracle) → z.Ans)

/-! ## Fixed answers -/
/-- The answers to the calls of a party's code. -/
def answers (keys : Party → Key) : (x : Call E) → x.Ans
  | .oracle z => g z
  | .hash x => F.hash x
  | .prf j x => F.prf (keys j) x
def hashAt (y : Bytes) : Out := g (.inl (.inner (.inl (.H y))))
def digestOf (pk : PK) (msg : Bytes) : Bytes := take 64 (hashAt g (take 64 (hashAt g pk.encode) ++ msg))
def offsetOf (A : Mat) (μ : Bytes) (w : Rounded) : Option (Fin 8192 × Pick) :=
  let o (j : Fin 16) : Out := hashAt g (rankedPoints A μ w j); let c (j : Fin 16) := sampleInBall (hashAt g (take 48 (o j)))
  (firstGood c).map fun j => (bestOffset A w j, fun i => o j (i.castLE (by decide)), c j)
def matricesOf (τ : Name) (id c : Seed) (r : Report) (v' : Fin P4) : (Fin 4 → LockMatrix) × LastStream :=
  (fun j => g (.inl (.inner (.inr ⟨(τ, c), lockTag j.castSucc v'⟩))), g (.inl (.inner (.inl (.last id τ.2.position r)))))
/-- The value of pad. -/
def padValue (p : Secrets) (S : Finset Party) (m : Masked) (x : Context) : m.Pad :=
  let v (j : Party) : m.Pad := if j ∈ S.erase p.id then F.prf (p.keys j) (.pad (min p.id j) (max p.id j) m x) else 0
  ∑ j, if p.id < j then v j else -v j

/-! ## Centres -/
theorem sum_silent (E : Party → Graupel.Evaluator) (S : Finset Party) (d m) (x : Party → ZQ) :
    |∑ j ∈ S, Live.added (E j) d m (x j) Live.silent| ≤ #S / 2 :=
  (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ fun j _ => Live.added_le (E j) d m (x j)).trans_eq
    (by rw [nsmul_eq_mul]; ring))

/-! ## The dealer -/
/-- The dealer's draws: the keys, the table, a sharing of 0 and the keys of the PRF. -/
structure Deal where (κ : Keys) (table : Table) (z : Party → RQ) (K : Party × Party → Key)
def Deal.state (D : Deal) : Party → State E := dealt F T N D.table (fun i => ringElement D.κ.ok + D.z i) D.K
abbrev Deal.secrets (D : Deal) (j : Party) : Secrets := (D.state F T N j).secrets
/-- What holds of each output of the dealer. -/
structure Deal.Fair (D : Deal) : Prop where
  (table : D.table.toTable = D.κ.table) (key : D.table.t = Common.image D.table.A D.κ.s) (tested : D.κ.s ∈ testedKey.support)
  (zero : D.z ∈ (zeroShares T).support)

/-! ## The first message of one attempt -/
namespace Scene
variable (s : Scene E) (j : Party)
def pad (m : Masked) : m.Pad := padValue F (s.p j) s.S m (s.context F j m)
def wide : Vec 5 Fq := modq fun i => s.sent F j .w (i.castAdd _)
def body : Rounded := round14 (s.table.A.app (s.wide F j) + s.narrow F j + s.pad F j .w)
/-- The gate key and the value in the clear. -/
def gate : GateKey := gateKey (generate (seedOf s.κ.sk) s.α).1 s.k
def value : Fin P4 := (rejectionTest (generate (seedOf s.κ.sk) s.α).1 s.k s.c s.κ.s s.κ.Γ).1
/-- The signers hold the dealer's secrets, and blocks of the streams that pass. -/
structure Seated (D : Deal) : Prop where
  (fair : D.Fair T) (keys : s.κ = D.κ) (table : s.table = D.table) (secrets : ∀ j ∈ s.S, s.p j = D.secrets F T N j)
  (pos : 0 < T) (many : T ≤ #s.S) (block : ∀ j ∈ s.S, s.block j = E.eval j s.table.toTable s.α)
  (passes : ∀ j ∈ s.S, E.passes (s.block j))
/-- The kept values and W come from step P3. -/
structure Formed : Prop where (wide : ∀ j ∈ s.S, (s.kept j).2 = s.wide F j) (sum : s.W = ∑ j ∈ s.S, s.body F j)
end Scene
end Graupel.Flat.Witness
