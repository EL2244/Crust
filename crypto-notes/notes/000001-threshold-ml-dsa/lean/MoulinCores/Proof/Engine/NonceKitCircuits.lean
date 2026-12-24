import MoulinCores.Proof.Engine.FromWires
import MoulinCores.Proof.Circuits.Nonce
import MoulinCores.Proof.Circuits.Kit

/-! # The circuits for nonces and kits, as data -/
noncomputable section
namespace MoulinCores.Run
open Common Finset Classical Circuits Circuits.Gates FromWires
open scoped ENNReal

namespace NonceKit
variable {Ω : Type} {W : Set (Ω → Bit)} {n t a : ℕ} (T : Table n t) {π : Ω → Pick a t} {s : Ω → Bit}
/-- The products and the carries of a table. -/
def front (π : Ω → Pick a t) : List (Ω → Bit) := products (fun ω => (π ω).1) ++ (List.range t).map fun i ω => T.carries (π ω) (i + 1)
theorem kept_front (h₁ : ∀ i, Linear W fun ω => (π ω).1 i) (h₂ : ∀ i, Linear W fun ω => (π ω).2 i) (hs : Linear W s) :
    Kept W (front T π) ∧ ∀ i, Gates.Quad (with' W (front T π)) fun ω => T.chosen (π ω) i + s ω := by
  refine ⟨kept_append (kept_products h₁) (kept_below (lin_pad fun i => lin_mono Set.subset_union_left (h₂ i))
    (fun i => lin_any h₁ fun x => bitAt (T.keep (.ofNat _ (number x))) i) t), fun i => ?_⟩
  have o := lin_mono (W' := with' W (front T π)) (Set.union_subset_union_right _ fun _ h => List.mem_append_left _ h)
    (lin_any h₁ fun x => bitAt (T.other (.ofNat _ (number x))) i)
  have c := lin_mono (W' := with' W (front T π)) (Set.union_subset_union_right _ fun _ h => List.mem_append_right _ h)
    (lin_link (f := fun i ω => T.carries (π ω) i) rfl (le_refl t))
  exact quad_add (quad_add (quad_lin o) (quad_mul c (lin_add (lin_mono Set.subset_union_left (h₁ i)) o)))
    (quad_lin (lin_mono Set.subset_union_left hs))

/-- The 65 drawn bits and the sign. -/
def placeBits : (Option (Fin 65) → Bit) ≃ Bit × Pick 5 60 :=
  (Equiv.piOptionEquivProd (β := fun _ => Bit)).trans (.prodCongr (.refl _) (Fin.appendEquiv 5 60).symm)
/-- The names of the 557 drawn bits of a coin. -/
abbrev CoinName := Fin 10 × Fin 4 ⊕ Fin 10 × Fin 47 ⊕ Fin 47
def coinName : CoinName ≃ Fin 557 := Fintype.equivFinOfCardEq (by simp)
def coinBits : (Fin 557 → Bit) ≃ CoinSources where
  toFun b := (fun d => (fun i => b (coinName (.inl (d, i))), fun i => b (coinName (.inr (.inl (d, i))))), fun i => b (coinName (.inr (.inr i))))
  invFun ω m := match coinName.symm m with
    | .inl x => (ω.1 x.1).1 x.2 | .inr (.inl x) => (ω.1 x.1).2 x.2 | .inr (.inr i) => ω.2 i
  left_inv b := funext fun m => by
    obtain ⟨x, rfl⟩ := coinName.surjective m
    rcases x with x | x | x <;> simp only [Equiv.symm_apply_apply]
  right_inv ω := by simp only [Equiv.symm_apply_apply]

variable (k : ℕ) (D : Fin 10 → Table 15 47) (ρ : Ω → CoinSources)
/-- The gates of a coin. -/
def coinGates : List (Ω → Bit) := (List.finRange 10).flatMap (fun d => (D d).gates (fun ω => (ρ ω).1 d) 0) ++
  ((List.range 47).map (fun i ω => topCarries k (ρ ω) (i + 1)) ++ (List.range 11).map fun j ω => coinBit k D (ρ ω) (29 + j))
theorem kept_coin (h₁ : ∀ d i, Linear W fun ω => ((ρ ω).1 d).1 i) (h₂ : ∀ d i, Linear W fun ω => ((ρ ω).1 d).2 i)
    (h₃ : ∀ i, Linear W fun ω => (ρ ω).2 i) :
    Kept W (coinGates k D ρ) ∧ ∀ j, Linear (with' W (coinGates k D ρ)) fun ω => coinBit k D (ρ ω) j := by
  let L₁ : List (Ω → Bit) := (List.finRange 10).flatMap fun d => (D d).gates (fun ω => (ρ ω).1 d) 0
  let L₂ : List (Ω → Bit) := (List.range 47).map fun i ω => topCarries k (ρ ω) (i + 1)
  let L₃ : List (Ω → Bit) := (List.range 11).map fun j ω => coinBit k D (ρ ω) (29 + j)
  have up {W : Set (Ω → Bit)} {l g} (h : Linear W g) : Linear (with' W l) g := lin_mono Set.subset_union_left h
  have k₁ : Kept W L₁ := kept_each fun d => kept_table (D d) (h₁ d) (h₂ d) (lin_const 0)
  have digit (j) : Linear (with' W L₁) fun ω => digitBit D (ρ ω) j := by
    unfold digitBit; split_ifs with h
    · simpa using lin_mem (W := with' W L₁) (.inr (List.mem_flatMap.2 ⟨⟨j / 4, by omega⟩, List.mem_finRange _,
        chosen_mem (D _) (π := fun ω => (ρ ω).1 _) (s := 0) ⟨j % 4, by omega⟩⟩))
    · exact lin_const 0
  have k₂ : Kept (with' W L₁) L₂ := kept_below (u := fun ω => pad (ρ ω).2) (K := fun _ => bitAt (topMasses k 1))
    (lin_pad fun i => up (h₃ i)) (fun _ => lin_const _) 47
  have top : Linear (with' (with' W L₁) L₂) fun ω => topCarries k (ρ ω) 47 := lin_link (f := fun i ω => topCarries k (ρ ω) i) rfl le_rfl
  have k₃ : Kept (with' (with' W L₁) L₂) L₃ := kept_all fun g hg => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
    have := List.mem_range.1 hj
    simp only [coinBit, if_neg (show ¬ 29 + j < 29 by omega), if_pos (show 29 + j < 40 by omega)]
    exact quad_mul (up (digit _)) (lin_add (lin_const 1) top)
  refine ⟨kept_append k₁ (kept_append k₂ k₃), fun j => lin_mono (W := with' (with' (with' W L₁) L₂) L₃) (fun g hg => ?_) ?_⟩
  · show g ∈ with' W (L₁ ++ (L₂ ++ L₃))
    clear_value L₁ L₂ L₃
    simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_append, or_assoc] at hg ⊢
    exact hg
  · by_cases h : 29 ≤ j ∧ j < 40
    · exact lin_mem (.inr (List.mem_map.2 ⟨j - 29, List.mem_range.2 (by omega), by rw [Nat.add_sub_cancel' h.1]⟩))
    · unfold coinBit; split_ifs
      exacts [up (up (digit j)), by omega, up top, lin_const 0]

/-- The input bits of the adders. -/
abbrev Summands := Fin 41 ⊕ Fin 41 → Bit
def left (ω : Summands) : ℕ → Bit := pad fun i => ω (.inl i)
def right (ω : Summands) : ℕ → Bit := pad fun i => ω (.inr i)
def six (e : ZMod (2 ^ 41)) (ω : Summands) (i : Fin 6) : Bit := plus (plus (bitAt e.val) (left ω)) (right ω) (35 + i)
/-- The gates of the two adders, and the products of the top six bits. -/
def addGates : List (ZMod (2 ^ 41) → Summands → Bit) := (List.range 40).map (fun i e ω => carry (bitAt e.val) (left ω) (i + 1)) ++
  ((List.range 40).map (fun i e ω => carry (plus (bitAt e.val) (left ω)) (right ω) (i + 1)) ++
    (List.range 5).flatMap fun c => (powersetCard (c + 2) univ).toList.map fun S e ω => ∏ i ∈ S, six e ω i)
theorem kept_add (e : ZMod (2 ^ 41)) : Kept (inputs _) (addGates.map (· e)) ∧
    ∀ f : (Fin 6 → Bit) → Bit, Linear (with' (inputs _) (addGates.map (· e))) fun ω => f (six e ω) := by
  let L₄ : List (Summands → Bit) := (List.range 40).map fun i ω => carry (bitAt e.val) (left ω) (i + 1)
  let L₅ : List (Summands → Bit) := (List.range 40).map fun i ω => carry (plus (bitAt e.val) (left ω)) (right ω) (i + 1)
  have all : addGates.map (· e) = L₄ ++ (L₅ ++ products (six e)) := by
    simp only [addGates, products, List.map_append, List.map_map, List.map_flatMap, L₄, L₅]; rfl
  have l (j) : Linear (inputs _) (left · j) := lin_pad (W := inputs _) (b := fun (ω : Summands) i => ω (.inl i)) (fun i => lin_mem ⟨.inl i, rfl⟩) j
  have r (j) : Linear (with' (inputs _) L₄) (right · j) :=
    lin_mono Set.subset_union_left (lin_pad (W := inputs _) (b := fun (ω : Summands) i => ω (.inr i)) (fun i => lin_mem ⟨.inr i, rfl⟩) j)
  have mask (j) (hj : j ≤ 40) : Linear (with' (inputs _) L₄) fun ω => plus (bitAt e.val) (left ω) j :=
    lin_plus (u := fun _ => bitAt e.val) (K := left) hj (lin_const _) (l j)
  have s (i : Fin 6) : Linear (with' (with' (inputs _) L₄) L₅) (six e · i) :=
    lin_plus (u := fun ω => plus (bitAt e.val) (left ω)) (K := right) (by omega) (mask _ (by omega)) (r _)
  rw [all]
  refine ⟨kept_append (kept_carry (u := fun _ => bitAt e.val) (K := left) (fun _ _ => lin_const _) fun i _ => l i) (kept_append
    (kept_carry (u := fun ω => plus (bitAt e.val) (left ω)) (K := right) (fun i hi => mask i hi.le) fun i _ => r i) (kept_products s)),
    fun f => lin_mono (fun g hg => ?_) (lin_any s f)⟩
  clear_value L₄ L₅
  generalize products (six e) = L₆ at hg ⊢
  simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_append, or_assoc] at hg ⊢
  exact hg
theorem number_six (e : ZMod (2 ^ 41)) (β E : Fin 41 → Bit) :
    number (six e (Sum.elim β E)) = (e.val + number β + number E) % 2 ^ 41 / 2 ^ 35 := by
  have a : low (plus (plus (bitAt e.val) (pad β)) (pad E)) 41 = (e.val + number β + number E) % 2 ^ 41 := by
    rw [low_plus, low_plus, low_bitAt, ← number_eq, ← number_eq, Nat.mod_add_mod, add_assoc, Nat.mod_add_mod, add_assoc]
  rw [← a, low_add _ 35 6, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (low_lt ..), zero_add, ← number_fun]
  rfl
end NonceKit
open NonceKit

/-- The circuit for one place of a nonce has 65 drawn bits and 86 gates beside its five outputs. -/
theorem nonceCircuit_counted : ∃ c : NonceCircuit, c.Ok ∧ c.drawn = 65 ∧ Fintype.card c.gates.Gate = 86 := by
  obtain ⟨T, hT⟩ := tables.1
  obtain ⟨kept, outs⟩ := kept_front (W := inputs (Option (Fin 65))) T (π := fun b => (placeBits b).2) (s := fun b => b none)
    (fun i => lin_mem ⟨some (Fin.castAdd 60 i), rfl⟩) (fun i => lin_mem ⟨some (Fin.natAdd 5 i), rfl⟩) (lin_mem ⟨none, rfl⟩)
  have same : ((front T fun b => (placeBits b).2).map fun g (_ : Unit) => g).map (· ()) = front T fun b => (placeBits b).2 := by
    rw [List.map_map]; exact List.map_id _
  obtain ⟨c, lay, card, -, quad⟩ := exists_circuit ((front T fun b => (placeBits b).2).map fun g (_ : Unit) => g) fun _ => same.symm ▸ kept
  choose out e using fun i => quad (fun _ b => T.chosen (placeBits b).2 i + b none) fun _ => same.symm ▸ outs i
  refine ⟨⟨65, c, out⟩, ⟨lay, ext_mean fun g => ?_⟩, rfl, card.trans ?_⟩
  · have v (b) : NonceCircuit.value ⟨65, c, out⟩ b = signed (placeBits b).1 (T.pick (placeBits b).2) := by
      simp only [NonceCircuit.value, e]
      rw [number_flip, signed, T.number_chosen (a := 5) rfl]; rfl
    simp only [mean_map, v, entry, mean_bind', mean_pure']
    rw [mean_unif_congr placeBits fun y => g (signed y.1 (T.pick y.2)), mean_unif_prod, mean_comm, ← hT, ← T.mean_pick (a := 5) rfl]
    refine mean_congr _ fun π _ => (mean_unif_congr signEquiv _).symm.trans (mean_congr _ fun b _ => ?_)
    cases b <;> rfl
  · simp only [front, List.length_map, List.length_append, length_products, List.length_range]; decide
theorem nonceCircuit_exists : ∃ c : NonceCircuit, c.Ok := let ⟨c, h, _⟩ := nonceCircuit_counted; ⟨c, h⟩

/-- The circuits of a kit have 557 drawn bits, 678 gates for the coin and 137 for the adders and the cells. -/
theorem kitCircuit_counted {k : ℕ} (hk : Scale k) : ∃ c : KitCircuit, c.Ok k ∧ c.drawn = 557 ∧ Fintype.card c.toss.Gate = 678 ∧
    Fintype.card c.add.Gate = 137 := by
  obtain ⟨D, hD⟩ := tables.2 k hk
  obtain ⟨kept, bits⟩ := kept_coin (W := inputs (Fin 557)) k D coinBits (fun _ _ => lin_mem ⟨_, rfl⟩) (fun _ _ => lin_mem ⟨_, rfl⟩)
    fun _ => lin_mem ⟨_, rfl⟩
  have same : ((coinGates k D coinBits).map fun g (_ : Unit) => g).map (· ()) = coinGates k D coinBits := by
    rw [List.map_map]; exact List.map_id _
  obtain ⟨c, lay, card, lin, -⟩ := exists_circuit ((coinGates k D coinBits).map fun g (_ : Unit) => g) fun _ => same.symm ▸ kept
  choose bit e using fun j : Fin 41 => lin (fun _ b => coinBit k D (coinBits b) j) fun _ => same.symm ▸ bits j
  obtain ⟨c', lay', card', lin', -⟩ := exists_circuit addGates fun e => (kept_add e).1
  choose cell e' using fun i : Fin 64 => lin' (fun e ω => if i.val = number (six e ω) then 1 else 0) fun e =>
    (kept_add e).2 fun x => if i.val = number x then 1 else 0
  refine ⟨⟨557, c, bit, c', cell⟩, ⟨lay, lay', ext_mean fun g => ?_, fun x β E i => by rw [e', number_six]⟩, rfl, card.trans ?_, card'.trans ?_⟩
  · have v (b) : number (KitCircuit.coinBits ⟨557, c, bit, c', cell⟩ b) = low (coinBit k D (coinBits b)) 41 := by
      rw [← number_fun]; exact congrArg number (funext fun j => e j () b)
    simp only [mean_map, v]
    exact (mean_unif_congr coinBits fun ω => g (low (coinBit k D ω) 41)).trans (mean_coin D hk hD g)
  · simp only [coinGates, List.length_map, List.length_append, List.length_flatMap, length_table, List.length_range]; decide
  · simp only [addGates, List.length_map, List.length_append, List.length_flatMap, List.length_range, length_toList, card_powersetCard,
      card_univ, Fintype.card_fin]; decide
theorem kitCircuit_exists : ∀ k, Scale k → ∃ c : KitCircuit, c.Ok k := fun _ hk => let ⟨c, h, _⟩ := kitCircuit_counted hk; ⟨c, h⟩

end MoulinCores.Run
