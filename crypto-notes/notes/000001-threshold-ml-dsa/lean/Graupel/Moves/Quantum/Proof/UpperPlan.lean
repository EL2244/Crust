import Common.Hops.Statement.Back
import Graupel.Moves.Proof.Plan
import Graupel.Proof.MixedSpec
import Graupel.Moves.Proof.StoreRare
import Graupel.Moves.Quantum.Statement.Claim
/-! # Across resharing, with calls in superposition: the games on the stores, their hops, and the simulation -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady
open Classical Finset Function Common Common.Threshold Real Graupel.Falls Graupel.Proof
open Common (Game Gains Sends)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Z α : Type} {R : Z → Type} (F : Prims E L kem.CT)

/-! ## Stores that hide some names -/
/-- The means in which the names that shut holds read private tables, and all others the public one. -/
def upTo (shut : Label L kem.CT → Prop) (read : (z : Spot L kem.CT) → Prog Z R z.Ans) : Means L kem R :=
  { tabled read with secret := fun v h k x => if shut h then (tabled read).secret v h k x else (tabled read).pub k x }
/-- The names that are hidden after step i: none, hk and dealt keys, coin keys, secrets of capsules, pair keys of runs, stored keys. -/
def Shut (i : ℕ) : Label L CT → Prop
  | .hk _ | .coin _ none | .pair _ none .. => 1 ≤ i | .coin .. => 2 ≤ i | .capsule .. => 3 ≤ i | .link .. => 4 ≤ i | .pair .. => 5 ≤ i
/-- The stores after step i with the ledger. Looks leave no mark. -/
def level (i : ℕ) (fin : Bool → List (Mark L kem.CT) → Prop) : Game (Seat L → kem.EK) (Hatch.Reply (L := L) (kem := kem)) Bool :=
  .on Spot.law ((fun k => (k.1, Vault.first k.1 k.2, [])) <$> closed (rings L kem))
    (fun x (s : Vault L kem × List (Mark L kem.CT)) => match x with
      | .inl x => (fun r => (r.1, r.2, ledger F s.2 s.1 r.2 x r.1)) <$> stores F (upTo (Shut i) call) x s.1
      | .inr z => (·, s) <$> s.1.peek (upTo (Shut i) call) z.1 z.2)
    fun b s => pure (decide (fin b s.2))
section
variable (l : List (Mark L CT)) (e : Mark L CT)
/-- The mark is a read on both capsules. -/
def Mark.Paired : Mark L CT → Prop | .event (.used _ _ (.pair ..) _) | .event (.asked _ (.pair ..)) => True | _ => False
/-- The events that end a comparison: a clash, a rare event, or a classical read at a hidden key off the inputs on capsules. If
blind holds, reads on capsules do not count, so the event does not read the secret of a capsule. -/
def Bad (blind : Bool) : Prop := ¬ (blind ∧ Mark.Paired e) ∧ (Clash l e ∨ Rare l e ∨ Guess l e ∧ ¬ Mark.Paired e)
end
/-- No two records of the ledger have one hash. -/
def Single (l : List (Mark L kem.CT)) : Prop := twins F (records (l.filterMap fun | .event y => some y | _ => none)) = none
/-- The caller wins with no such records, or such an event came with no such records before it. -/
def Won (blind b : Bool) (l : List (Mark L kem.CT)) : Prop := (b ∧ Single F l) ∨ Ever l fun l' e => Bad l' e blind ∧ Single F (e :: l')

/-! ## Callers of the stores -/
abbrev Opener' (L : Line) (kem : Kem) := (Seat L → kem.EK) → Prog (Hatch L kem) Hatch.Reply Bool
abbrev looks : Hatch L kem → Bool := Sum.isRight
/-- The inputs of a call of machine s name the parties at the ends of its key. -/
def Shaped (s : Seat L) : KeyCall L CT → Prop
  | .sign j (.coins i ..) => i = s.2 ∧ j = s.2
  | .sign j (.pad a b ..) | .sign j (.gate a b ..) => (a, b) = (min s.2 j, max s.2 j) ∧ j ≠ s.2
  | .draw me .. | .link _ me .. | .point _ me .. => me.party = s.2
  | .send _ me _ k _ d => me.party = s.2 ∧ k.party = d.2
  | .tag (.held j) t | .test (.held j) t _ => ({t.lo.party, t.hi.party} : Finset Party) = {s.2, j} ∧ j ≠ s.2
  | .tag (.made _ k) t | .test (.made _ k) t _ => ({t.lo.party, t.hi.party} : Finset Party) = {s.2, k.party}
  | .keep .. => True
/-- The order of the classical plan, with calls of this form, for each answer to a call or a look. -/
def Ordered : List (Seat L) → Bool → Prog (Hatch L kem) Hatch.Reply α → Prop
  | _, _, .ret _ => True
  | C, b, .draw _ k => ∀ y, Ordered C b (k y)
  | C, _, .ask (.inl (.key s _ x)) k => s ∉ C ∧ Shaped s x ∧ ∀ y, Ordered C true (k y)
  | C, b, .ask (.inl (.fall s _)) k => s ∉ C ∧ ∀ y, Ordered (s :: C) b (k y)
  | C, b, .ask (.inl (.pick _)) k => ¬ b ∧ ∀ y, Ordered C true (k y)
  | C, b, .ask (.inl (.ask ..)) k | C, b, .ask (.inl (.join ..)) k | C, b, .ask (.inr _) k => ∀ y, Ordered C b (k y)
/-- Marks the pair keys that party i makes with party j, and the shares that party i keeps. -/
def Door.joins (i j : Party) : Door L kem → Bool | .key _ _ (.link _ a b ..) => a.party = i ∧ b.party = j | _ => false
def Door.keeps (i : Party) : Door L kem → Bool | .key s _ (.keep ..) => s.2 = i | _ => false
/-- The order and the counts of the classical calls: m in all. -/
def Tame (B : Opener' L kem) (m : ℕ) (n : L.Place → ℕ) (u : ℕ) : Prop := ∀ i, Ordered [] false (B i) ∧ Law.Calls (!looks ·) (B i) m ∧
  Law.Calls (onBelow Door.sends) (B i) (256 * ∑ r, n r) ∧ (∀ s, Law.Calls (onBelow (Door.toward s)) (B i) (if s.2.val < L.n s.1 then n s.1 else 0)) ∧
  (∀ a b, Law.Calls (onBelow (Door.joins a b)) (B i) (2 * u)) ∧ ∀ j, Law.Calls (onBelow (Door.keeps j)) (B i) u

/-! ## The hops -/
/-- Step i on keys, there and back, where one input may meet b keys. -/
def Step (i : ℕ) (b : Line → ℕ → ℝ) : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (B : Opener' L kem) (v : Gains) m n u,
  Tame B m n u → v.Bounds looks B → v.Back looks B → (∀ μ, 0 ≤ μ → 0 ≤ v.hideX 1 0 μ ∧ 0 ≤ v.hideE 1 0 μ) → let μ := b L u / 2 ^ 256; let blind := decide (i < 3)
  Near ((level F (i - 1) (Won F blind)).chance B) ((level F i (Won F blind)).chance B) (2 * v.hideX 1 0 μ) (2 * v.hideE 1 0 μ + 256 * m * μ)
def Steps : Prop := Step 1 (meets · · 0) ∧ Step 2 (meets · · 1) ∧ Step 4 (meets · · 2) ∧ Step 5 (meets · · 3)
variable (S : Source) (rel : Bool)
/-- The players with their checks. -/
def checked := players F S Tamper.Release.Opens (fun κ => decide (Short κ)) (verdict F rel) false
/-- One statement for all quantum adversaries with their counts. -/
def Each (p : ∀ (S : Source) (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT), QuantumAdversary F S → (q d h M : ℕ) →
    (L.Place → ℕ) → ℕ → Prop) : Prop := ∀ S E L kem F B q d h M n u, Sized L → Capped F B q d h M n u → p S E L kem F B q d h M n u
/-- The step on capsules, there and back. -/
def Walks : Prop := Each fun S _ _ kem F B q d h _ n _ => ∀ (σ : Seeded kem) rel δ γ, kem.Fails δ → kem.Spread γ →
  let N : ℝ := 256 * ∑ r, n r; let A := (checked F S rel).run B.shadow
  8 * (q + (h + 2 ^ 10 * ∑ r, n r)) * (d + 1) < 2 ^ 256 → (∀ b, 0 ≤ finds F σ n b B q d h) ∧
  Near ((level F 2 (Won F true)).chance A) ((level F 3 (Won F false)).chance A)
    (∑ b, 2 * √(d * finds F σ n b B q d h)) (∑ b, finds F σ n b B q d h + 2 * (slots n * δ + N ^ 2 * γ))
/-- With all names hidden, the first such event is a clash or has small chance, whatever the number of looks. -/
def Seldom : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (B : Opener' L kem) δ γ (m : ℕ) n u, Tame B m n u →
  kem.Fails δ → kem.Spread γ → let N : ℝ := 256 * ∑ r, n r
  (level F 5 fun _ l => Ever l fun l' e => (Rare l' e ∨ Bad l' e false ∧ ¬ Clash l' e) ∧ ¬ Ever l' (Bad · · false)).chance B ≤
    slots n * (δ + N * γ) + N ^ 2 * γ + 2 ^ 12 * m / 2 ^ 256 + 2 ^ 9 * m ^ 2 / 2 ^ 512
/-- The players make no clash before a rare event, for each program in the place of the adversary. -/
def Sound : Prop := ∀ S (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (A : Adversary F S) rel, Sized L →
  (level F 5 fun _ l => Ever l fun l' e => Clash l' e ∧ ¬ Ever (e :: l') Rare ∧ Single F (e :: l')).chance ((checked F S rel).run A) = 0
/-- The layer front simulates them. -/
def Mirrors : Prop := ∀ S (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (A : Adversary F S) rel, Sized L →
  (level F 5 fun b l => b ∧ ¬ Ever l Rare ∧ ¬ Ever l Clash).chance ((checked F S rel).run A) ≤
    Gates.real.chance ((Wide.gated L S F.base rel).run ((front F S).run A))
/-- Collisions of the hash, repeated strings and two messages with one μ. -/
def Outer : Prop := ∀ S (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (A : Adversary F S) (v : Gains) M rel, Sized L →
  v.Bounds (isOracle F) A → Sends (isOracle F) A M → forging F S rel A ≤ advCollision F A + 1 / 2 ^ 256 +
    v.collide 1 (2 ^ 15 * (M + 2)) (1 / 2 ^ 512) + (level F 0 fun b l => b ∧ Single F l).chance ((checked F S rel).run A)
/-- The players keep the state at oracle calls, make no look of their own, and keep the order and the counts. -/
def Played : Prop := Each fun S _ _ _ F B _ _ _ M n u => ∀ rel, (checked F S rel).Profile (isOracle F) looks (max · 1) ∧
  (checked F S rel).Own (isOracle F) (onBelow looks) B.shadow 0 ∧ Nonempty (checked F S rel).σ ∧
  Tame ((checked F S rel).run B.shadow) (2 ^ 17 * M) n u
/-- The same for front. -/
def Fronted : Prop := ∀ S (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT), let o := onBelow (onBelow (Wide.Steady.looks (E := E) (L := L)))
  (front F S).Profile (isOracle F) o (max · 1) ∧ Nonempty (front F S).σ ∧ ∀ (A : Adversary F S) M, Sized L → Sends (isOracle F) A M →
    (front F S).Own (isOracle F) (onBelow o) A (2 ^ 17 * M + 3) ∧ Sends o ((front F S).run A) (2 ^ 23 * M) ∧
    ∀ i, Leaves Key.Hinted ((front F S).run A i)
/-- The upper part. -/
def Upper : Prop := Each fun S _ L kem F B q d h M n u => ∀ (σ : Seeded kem) rel δ γ, kem.Fails δ → kem.Spread γ →
  8 * (q + (h + 2 ^ 10 * ∑ r, n r)) * (d + 1) < 2 ^ 256 → M ≤ 2 ^ 200 → 0 ≤ beside F σ n u B q d h ∧ 0 ≤ under F σ n u B δ γ q d h M ∧
  ∃ y, 0 ≤ y ∧ forging F S rel B.shadow ≤ advCollision F B.shadow + 1 / 2 ^ 256 +
      (Mixed.mixed q d h).collide 1 (2 ^ 15 * (M + 2)) (1 / 2 ^ 512) + y ∧
    Near y (Gates.real.chance ((Wide.gated L S F.base rel).run ((front F S).run B.shadow))) (beside F σ n u B q d h) (under F σ n u B δ γ q d h M)
def Joined : Prop := Outer → Played → Steps → Walks → Seldom → Sound → Mirrors → Upper
end Graupel.Reshare.Moves.Steady
