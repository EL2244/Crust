import DefinitionStatements
import QuantumRewinding.SquareChainInstances
/-! A toy Ligero leaf: |K| = 2^128, two rows of 8 wires, 64 columns under a binary Merkle tree, 188 openings
and any hashes.  The wires are v and v², and the constraints say v² + v = x in each of the 8 places. -/
open Finset LoggedPcdResults
noncomputable section
namespace QuantumRewinding.SquareLeaf
open Classical Sig
open SquareChain (K card_K rootless)
set_option synthInstance.maxSize 2048

theorem big : 8 * (7 + 1) ≤ Fintype.card K := by rw [card_K]; norm_num
abbrev sig (A : Type) [Fintype A] : Sig := (ligSig K (Fin 8 → K) K A (Fin 8) Unit 7 2 188).lig (Fin 8) Unit (7 + 1) 2 188
/-- The register holds a record, a statement and a body. -/
abbrev Reg := (sig Unit).Rec × (Fin 8 → K) × (sig Unit).Body
/-- Constraint j adds the two wires in place j; the product is row 0 times row 0. -/
def lin (j : Fin 8) (_ : Fin 2) (s : Fin (7 + 1)) : K := if s = j then 1 else 0
def trp (_ : Unit) : Fin 2 × Fin 2 × Fin 2 := (0, 0, 1)
theorem lin_sum (W : Fin 2 → Fin (7 + 1) → K) (j : Fin 8) : ∑ i, ∑ s, lin j i s * W i s = W 0 j + W 1 j := by
  simp [lin]
def side (b : ℕ) (m : (sig Unit).Str) : K := m.elim (fun x => if b % 2 = 0 then x.1 else x.2) 0
variable (hdg htr : (sig Unit).Str → K) (hnm : (sig Unit).Cont → K)
/-- Hashes, tree, relation and path.  The parts that LigT.spec replaces are left empty. -/
abbrev base : RoundNodeSpec (sig Reg) where
  rounds _ := 3
  node _ := False
  io _ := 1
  b _ _ := 0
  eps _ _ := 0
  slots _ := univ
  depth _ := 7
  hdg := hdg
  htr := htr
  hnm := hnm
  root _ := side 0
  child _ p l := side (p / 2 ^ (7 - l))
  ports _ := ()
  y _ _ _ := 0
  pos _ := ∅
  Nat0 _ _ := default
  Natc _ _ _ _ := default
  Dn _ _ _ := True
  B _ := ∅
  Rel x _ W := ∀ s, W 0 s * W 0 s + W 0 s = x s
  Ext _ := 0
  valid _ _ _ := ∅
  slice _ := nofun
  Om _ := 0
  dep _ := 0
  rc a _ := a.1
  sl _ _ := ()
  ct a _ := .inl a.2.1
  ix _ _ := none
  bd a := a.2.2
  acc _ := True
abbrev types : Unit → LigT (sig Reg) (Fin 8) Unit (7 + 1) 2 188 := fun _ => ligLeaf 188 big lin id trp
abbrev system : RoundNodeSpec (sig Reg) := LigT.spec types (base hdg htr hnm) (fun _ _ R => R.elim id 0) 0

theorem leaf_ok : LigT.Ok types (base hdg htr hnm) (fun _ _ R => R.elim id 0) 0 :=
  ligero_leaf 188 big lin id trp _ (fun _ => id) (fun _ => by norm_num) (fun _ => rfl) fun x W l m s => by
    rw [show W 0 s * W 0 s = W 1 s from m () s, add_comm (W 1 s), ← lin_sum]; exact l s
/-- Node i at height j of the tree over the columns c. -/
def node (c : ℕ → Fin 2 → K) : ℕ → ℕ → (sig Unit).Str
  | 0, i => .inr (.inl (c i))
  | j + 1, i => .inl (htr (node c j (2 * i)), htr (node c j (2 * i + 1)))
theorem node_side (c : ℕ → Fin 2 → K) (j i : ℕ) : htr (node htr c j i) = side i (node htr c (j + 1) (i / 2)) := by
  rcases Nat.mod_two_eq_zero_or_one i with e | e <;> simp only [side, node, Sum.elim_inl, e] <;> congr 2 <;> omega
theorem eps_le (i : ℕ) : LigT.eps (sig Reg) (7 + 1) 2 188 i ≤ 1 / 2 ^ 121 := by
  have c : Fintype.card (sig Reg).K = 2 ^ 128 := card_K
  rcases i with _ | _ | i <;> simp only [LigT.eps, c] <;> norm_num
/-- Definition 1, (L) and (N) hold with round errors at most 2^(−121), some statement has no witness, and under every oracle some path for the statement
v² + v is accepted. -/
theorem leaf_instance : (system hdg htr hnm).Hyp ∧ (∀ i, (system hdg htr hnm).eps () i ≤ 1 / 2 ^ 121) ∧ (∃ x, ∀ W, ¬ (system hdg htr hnm).Rel x () W) ∧
    ∀ (v : Fin 8 → K) G, ∃ a : Reg, a.2.1 = (fun s => v s * v s + v s) ∧ (system hdg htr hnm).acc (a, G) := by
  refine ⟨(ligero_hypotheses (leaf_ok hdg htr hnm)).1, eps_le,
    ⟨fun _ => rootless.choose, fun W r => rootless.choose_spec _ (r 0)⟩, fun v G => ?_⟩
  let W : Fin 2 → Fin (7 + 1) → K := ![v, fun s => v s * v s]
  let c : ℕ → Fin 2 → K := fun i => if h : i < 8 * (7 + 1) then ligCol (D := K) (A := Reg) 188 big lin id trp W ⟨i, h⟩ else 0
  let β : (sig Reg).Body := (fun _ => .inl (htr (node htr c 6 0), 0), (7 : Fin 12), fun p l => node htr c (7 - l.1) (p.1 / 2 ^ (7 - l.1)))
  obtain ⟨ρ, β', n, -, f, k⟩ := ligero_leaf_complete 188 big lin id trp (base hdg htr hnm) id (mem_univ _) rfl
    (x := fun s => v s * v s + v s) (W := W) (fun j => (lin_sum W j).trans (add_comm _ _)) (fun _ _ => rfl) β rfl
    (fun p l (hl : l < 7) => by
      have := p.2
      interval_cases l
      · exact congrArg (fun i => htr (node htr c 6 i)) (show (p : ℕ) / 2 ^ 6 = 0 by omega)
      all_goals exact (node_side htr c _ _).trans (congrArg (fun i => side _ (node htr c _ i)) (Nat.div_div_eq_div_mul _ _ _)))
    (fun p => congrArg (fun z => (Sum.inr (Sum.inl z) : (sig Unit).Str)) ((congrArg c (Nat.div_one _)).trans (dif_pos p.2)))
    (fun _ => hnm (.inl fun s => v s * v s + v s)) G
  refine ⟨(ρ, _, β'), rfl, ⟨⟨id, nofun⟩, fun _ _ => congrFun n _, fun _ _ => f, k, fun j hj j' hj' _ => ?_⟩, trivial⟩
  exact (Nat.le_zero.1 hj).trans (Nat.le_zero.1 hj').symm

end QuantumRewinding.SquareLeaf
