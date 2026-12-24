import Proof.Keccak.Check
/-! # The semantics of states, names and values; the round as forms -/
namespace PQ.Keccak
open Isa Isa.Sym PQ.Spec PQ.Spec.Keccak

def atomAt (α : Nat → W) (l : List Atom) (k : Nat) : W := (l.getD k (.c 0)).eval α

def Desc.eval (α : Nat → W) (ν : Nat → State) : Desc → State
  | .load l => (List.range 25).map (atomAt α l)
  | .absorb s l => (List.range 25).map fun k => (ν s).getD k 0 ^^^ atomAt α l k
  | .round s rc => Keccak.round (ν s) (rc.eval α)
  | .view s => ν s

def Name.val (α : Nat → W) (ν : Nat → State) : Name → W
  | .atom a => a.eval α
  | .lane s k => (ν s).getD k 0
  | .form s F => ev ((ν s).getD · 0) F

/-- The states are what their descriptions say. -/
def Con (P : Trie Desc) (α : Nat → W) (ν : Nat → State) : Prop := 
  (∀ s, (ν s).length = 25) ∧ ∀ s d, P.get s = some d → ν s = d.eval α ν

def mid (a : State) (k : Nat) : W := (pi (rho (theta a))).getD k 0

def words (P : Trie Desc) (α : Nat → W) (ν : Nat → State) (t k : Nat) : W :=
  match P.get t with
  | some (.load _) => (ν t).getD k 0
  | some (.absorb s l) => if k < 25 then (ν s).getD k 0 else atomAt α l (k - 25)
  | some (.round s rc) =>
    if k < 25 then (ν s).getD k 0 else if k = 25 then rc.eval α
    else mid (ν s) (along (k - 26) 1) &&& mid (ν s) (along (k - 26) 2)
  | some (.view s) => (ν s).getD k 0
  | none => 0

def Sum.val (e : Nat → W) : Sum → W
  | [] => 0#64
  | (m, F) :: r => (m &&& ev e F) ^^^ Sum.val e r

def Aff.val (e : Nat → W) (a : Aff) : W := Sum.val e a.1 ^^^ a.2

def V.Is (P : Trie Desc) (α : Nat → W) (ν : Nat → State) : V → W → Prop
  | .none, _ => True
  | .c x, w => w = x
  | .nm n r d, w => w = (n.val α ν).rotateLeft r ^^^ d
  | .lin s l d, w => w = Aff.val (words P α ν s) (l, d)

def Summary.Holds (S : Summary) (g : List W → List W) : Prop :=
  ∀ α ν x, Con (Trie.ofList S.prog) α ν → (∀ i (v : V), S.ins[i]? = some v → v.Is (Trie.ofList S.prog) α ν (x.getD i 0)) →
    ∀ j (v : V), S.outs[j]? = some v → v.Is (Trie.ofList S.prog) α ν ((g x).getD j 0)

theorem range_getD (f : Nat → W) {n k : Nat} (h : k < n) : ((List.range n).map f).getD k 0 = f k := by
  simp [List.getD_eq_getElem?_getD, h]

theorem build_getD (f : Nat → Nat → W) {k : Nat} (h : k < 25) : (build f).getD k 0 = f (k % 5) (k / 5) := range_getD _ h

theorem lane_build (f : Nat → Nat → W) (x y : Nat) : lane (build f) x y = f (x % 5) (y % 5) := by
  rw [lane, build_getD _ (by omega)]; congr 1 <;> omega

theorem ev_column {e : Nat → W} {a : State} (h : ∀ j, j < 25 → e j = a.getD j 0) {x : Nat} (hx : x < 5) :
    ev e (column x) = lane a x 0 ^^^ lane a x 1 ^^^ lane a x 2 ^^^ lane a x 3 ^^^ lane a x 4 := by
  simp only [column, ev_xor, lane, Nat.mod_eq_of_lt hx]
  rw [ev_unit _ _ (by omega), ev_unit _ _ (by omega), ev_unit _ _ (by omega), ev_unit _ _ (by omega), ev_unit _ _ (by omega),
    h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]
  simp only [rot_zero, BitVec.xor_assoc, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]

theorem ev_moved {e : Nat → W} {a : State} (h : ∀ j, j < 25 → e j = a.getD j 0) {k : Nat} (hk : k < 25) :
    ev e (moved k) = mid a k := by
  have hs : source k < 25 := by unfold source; omega
  rw [mid, pi, build_getD _ hk, rho, lane_build, theta, lane_build, moved, spread, ev_rotF, ev_xor, ev_xor, ev_rotF,
    ev_column h (Nat.mod_lt _ (by decide)), ev_column h (Nat.mod_lt _ (by decide)), ev_unit _ _ (by omega), h _ hs, rot_zero,
    range_getD _ (by omega), range_getD _ (by omega), range_getD _ (by omega)]
  have e1 : source k % 5 = (k % 5 + 3 * (k / 5)) % 5 % 5 := by unfold source; omega
  have e2 : source k = (k % 5 + 3 * (k / 5)) % 5 + 5 * (k % 5 % 5) := by unfold source; omega
  rw [e1, ← e2]; congr 2; simp only [lane, source, Nat.mod_mod]

theorem along_lt {k : Nat} (d : Nat) (hk : k < 25) : along k d < 25 := by unfold along; omega

theorem round_getD (a : State) (rc : W) {k : Nat} (hk : k < 25) :
    (Keccak.round a rc).getD k 0 =
      mid a k ^^^ (mid a (along k 2) ^^^ (mid a (along k 1) &&& mid a (along k 2))) ^^^ (if k = 0 then rc else 0#64) := by
  have key : lane (chi (pi (rho (theta a)))) (k % 5) (k / 5) =
      mid a k ^^^ (mid a (along k 2) ^^^ (mid a (along k 1) &&& mid a (along k 2))) := by
    rw [chi, lane_build]
    simp only [lane, mid, along]
    rw [show k % 5 % 5 % 5 + 5 * (k / 5 % 5 % 5) = k by omega, show k % 5 % 5 = k % 5 by omega, show k / 5 % 5 % 5 = k / 5 by omega]
    congr 1
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    generalize BitVec.getLsbD _ i = p; generalize BitVec.getLsbD _ i = q
    cases p <;> cases q <;> rfl
  rw [Keccak.round, iota, build_getD _ hk]
  by_cases h : k = 0
  · subst h; simp only [Nat.zero_mod, Nat.zero_div] at key ⊢; simp [key]
  · have : ¬ (k % 5 = 0 ∧ k / 5 = 0) := by omega
    rw [if_neg this, if_neg h, key, BitVec.xor_zero]

end PQ.Keccak
