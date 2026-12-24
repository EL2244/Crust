import OracleKit.Derived
/-! Small runs, slots and walks. Definitions, and the lemmas that show the Hadamard transform is unitary. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

/-- A basis state. -/
def ket {W : Type} (w₀ w : W) : ℂ := if w = w₀ then 1 else 0
/-- A step whose entry is not used. -/
def Op.seq {M C : Type} {n T : ℕ} [Fintype M] (o : Op X Y M C n T) (P : Prog X Y M C n T) : Prog X Y M C n T := .step o fun _ => P
infixr:60 " ⨾ " => Op.seq

/-- Runs with one query and one response register. The label is a value that the challenger holds. -/
abbrev One (X Y : Type) [Fintype Y] := Prog X Y Unit (Option Y) 1 1
/-- The label is none, or equals the response register. -/
def agrees (l : Option Y) (w : St Y Unit 1 1) (_ : X → Y) : Prop := ∀ y, l = some y → w.2.2 0 = y
variable (a : X)
def askAt : Op X Y Unit (Option Y) 1 1 := .round fun _ _ => some a
def callAt (P : One X Y) : One X Y := .step (.call a) fun y => .note (some y) ⨾ P
/-- A query at a closed point. -/
def askClosed : One X Y := .close {a} ⨾ callAt a (askAt a ⨾ .stop)
/-- The same after a Release. -/
def askReleased : One X Y := .close {a} ⨾ callAt a (.release {a} ⨾ askAt a ⨾ .stop)
/-- A query before the Close. -/
def askEarly : One X Y := askAt a ⨾ .close {a} ⨾ callAt a .stop
/-- A call without a Close. -/
def noClose : One X Y := callAt a .stop
/-- A query before a coined Close of a uniform point. -/
def askCoined : One X Y := askAt a ⨾ .step (.coin X (@unif X _ ⟨a⟩) ({·}) (1 / Fintype.card X) (by positivity) fun x => by simp [Dist.pr, unif])
  fun x => if x = a then callAt a .stop else .stop
/-- A query at a, compared with the value y. -/
def compare (y : Y) : One X Y := .note (some y) ⨾ askAt a ⨾ .stop

def sgn (a : ZMod 2) : ℂ := if a = 0 then 1 else -1
/-- The Hadamard transform on the memory and the response register, after t is added to the latter. -/
def had (t : ZMod 2) : Matrix (ZMod 2 × (Fin 1 → ZMod 2)) (ZMod 2 × (Fin 1 → ZMod 2)) ℂ :=
  fun u' u => sgn (u'.1 * u.1 + u'.2 0 * (u.2 0 + t)) / 2
theorem two_sum (f : ZMod 2 × (Fin 1 → ZMod 2) → ℂ) :
    ∑ u, f u = f (0, fun _ => 0) + f (0, fun _ => 1) + (f (1, fun _ => 0) + f (1, fun _ => 1)) := by
  have z : ∀ g : ZMod 2 → ℂ, ∑ a, g a = g 0 + g 1 := fun g => Fin.sum_univ_two g
  simp only [Fintype.sum_prod_type, ← (Equiv.funUnique (Fin 1) (ZMod 2)).symm.sum_comp, z]; rfl
theorem z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
theorem had_iso (t : ZMod 2) : (had t)ᴴ * had t = 1 := by
  ext ⟨x, η⟩ ⟨x', η'⟩
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  rw [mul_apply, two_sum, one_apply]
  simp only [conjTranspose_apply, had, Prod.mk.injEq, funext_iff, Fin.forall_fin_one]
  rcases z2 x with a | a <;> rcases z2 x' with b | b <;> rcases z2 (η 0) with c | c <;>
    rcases z2 (η' 0) with d | d <;> rcases z2 t with e | e <;> simp [a, b, c, d, e, sgn, two] <;> norm_num
instance : Inhabited (ZMod 2) := ⟨0⟩
/-- Deutsch's algorithm. -/
def deutsch : Prog (ZMod 2) (ZMod 2) (ZMod 2) Unit 1 1 :=
  .act (fun _ => had 1) (fun _ => by convert had_iso 1) ⨾ .round (fun m _ => some m) ⨾ .act (fun _ => had 0) (fun _ => by convert had_iso 0) ⨾ .stop

/-- Two inputs in one round. The label holds the two answers. -/
def askTwo (a b : X) : Prog X Y Unit (Finset (X × Y)) 2 2 :=
  .round (fun _ => ![some a, some b]) ⨾ .step (.read _ (·.2.2)) fun η => .note {(a, η 0), (b, η 1)} ⨾ .stop

/-- A hash chain of length L from the digest v, among N positions: the input (i, d) sits at position i and names d. -/
def chain {Dg : Type} [Fintype Dg] (dig : Y → Dg) (N L : ℕ) (v : Dg) : Walk (Fin N × Dg) Y Dg where
  dig := dig
  nxt l := if l.length < L then some ((l.head?.map Prod.snd).getD v, univ.filter fun x => x.1 = l.length) else none
/-- The same chain with a class for each height: the input (i, d) links to height i − 1. -/
def ladder {Dg : Type} [Fintype Dg] (dig : Y → Dg) (h : ℕ) : Links (Fin h × Dg) Y Dg h where
  dig := dig
  cls := Prod.fst
  lnk x := if x.1.1 = 0 then ∅ else {(x.2, univ.filter fun y => y.1.1 + 1 = x.1.1)}
  low x l a y b := by
    split_ifs at a
    · exact absurd a (notMem_empty _)
    obtain rfl := mem_singleton.1 a
    exact Fin.lt_def.2 (by have := (mem_filter.1 b).2; omega)
/-- The entry at z lies in J, and every link is filled. -/
def Links.Filled {Dg : Type} {h : ℕ} (k : Links X Y Dg h) (J : Y → Prop) (z : X) (Γ : DB X Y) : Prop :=
  In J (Γ z) ∧ ∀ l ∈ k.met Γ z, ∃ x ∈ l.2, In (k.dig · = l.1) (Γ x)
/-- What an extractor reads below z: the entries that links reach, and no others. -/
def Links.below {Dg : Type} {h : ℕ} (k : Links X Y Dg h) (Γ : DB X Y) (z : X) : DB X Y :=
  fun x => if k.Reach Γ z x ∧ x ≠ z then Γ x else none
/-- The entry at z lies in a set that depends on what is read below z, with its gaps. -/
def Links.Lucky {Dg : Type} {h : ℕ} (k : Links X Y Dg h) (J : X → DB X Y → Y → Prop) (z : X) (Γ : DB X Y) : Prop :=
  In (J z (k.below Γ z)) (Γ z)

end OracleKit
