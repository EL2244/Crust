import LedgerRules.DigestSolvency
/-! The tiered note tree with padded block roots is a flat tree of the close rule, and every laid leaf has a membership path. No hash assumption. -/
set_option linter.deprecated false
namespace Link
open TowerField Leaf
variable (C : CEnv)
/-- Z_l -/
def Zt : Nat → Dg | 0 => ev C.G emptyQ | k+1 => Cell.H C.G "nt" ((Zt k).l ++ (Zt k).l)
/-- a root of height d raised by j levels: KH_nt(root, Z_l) -/
def pad (r : Dg) (d : Nat) : Nat → Dg | 0 => r | j+1 => Cell.H C.G "nt" ((pad r d j).l ++ (Zt C (d + j)).l)
theorem tree_congr {f g} : ∀ k o p, (∀ i < 2 ^ k, f (o + i) = g (p + i)) → tree C k f o = tree C k g p
  | 0, _, _, h => h 0 (by simp)
  | k+1, o, p, h => by
    rw [tree, tree, tree_congr k o p fun i hi => h i (by omega), tree_congr k (o + 2 ^ k) (p + 2 ^ k) fun i hi => by rw [Nat.add_assoc, Nat.add_assoc]; exact h _ (by omega)]
theorem tree_Z {f} : ∀ k o, (∀ i, o ≤ i → f i = ev C.G emptyQ) → tree C k f o = Zt C k
  | 0, o, h => h o (Nat.le_refl _)
  | k+1, o, h => by rw [tree, Zt, tree_Z k o h, tree_Z k _ fun i hi => h i (Nat.le_trans (Nat.le_add_right _ _) hi)]
theorem tree_pad {f d} (h : ∀ i, 2 ^ d ≤ i → f i = ev C.G emptyQ) : ∀ j, tree C (d + j) f 0 = pad C (tree C d f 0) d j
  | 0 => rfl
  | j+1 => by
    have : 2 ^ d ≤ 2 ^ (d + j) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [← Nat.add_assoc, tree, pad, tree_pad h j, tree_Z C (d + j) _ fun i hi => h i (by omega)]
theorem tree_split {f d} : ∀ n o, tree C (d + n) f (2 ^ d * o) = tree C n (fun i => tree C d f (2 ^ d * i)) o
  | 0, _ => rfl
  | n+1, o => by rw [← Nat.add_assoc, tree, tree, tree_split n o, Nat.pow_add, ← Nat.mul_add, tree_split n]
/-- bl i: the leaves of slot i, built at block depth db i <= d; n upper levels (in the cell design, an epoch tier of 12 and a chain tier of 21) -/
theorem padded_root (d n : Nat) (bl : Nat → List Dg) (db : Nat → Nat) (h : ∀ i, db i ≤ d ∧ (bl i).length ≤ 2 ^ db i) :
    ∃ lay : List Dg, lay.length ≤ 2 ^ (d + n) ∧ (∀ x ∈ lay, (∃ i < 2 ^ n, x ∈ bl i) ∨ x = ev C.G emptyQ) ∧ (∀ i < 2 ^ n, ∀ x ∈ bl i, x ∈ lay) ∧
      tree C n (fun i => pad C (tree C (db i) ((bl i).getD · (ev C.G emptyQ)) 0) (db i) (d - db i)) 0 = tree C (d + n) (lay.getD · (ev C.G emptyQ)) 0 := by
  have p : 0 < 2 ^ d := Nat.two_pow_pos d
  have dm : ∀ i j, j < 2 ^ d → (2 ^ d * i + j) / 2 ^ d = i ∧ (2 ^ d * i + j) % 2 ^ d = j := fun i j hj =>
    ⟨by rw [Nat.mul_add_div p, Nat.div_eq_of_lt hj]; rfl, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]⟩
  have lt : ∀ i j, i < 2 ^ n → j < 2 ^ d → 2 ^ d * i + j < 2 ^ (d + n) := fun i j hi hj => by
    have := Nat.mul_le_mul_left (2 ^ d) (show i + 1 ≤ 2 ^ n from hi); rw [Nat.pow_add]; rw [Nat.mul_add] at this; omega
  refine ⟨(List.range (2 ^ (d + n))).map fun x => (bl (x / 2 ^ d)).getD (x % 2 ^ d) (ev C.G emptyQ), by simp, List.forall_mem_map.2 fun x m => ?_, fun i hi x m => ?_, ?_⟩
  · simp only [List.getD]; cases z : (bl (x / 2 ^ d))[x % 2 ^ d]? with
    | none => exact .inr rfl
    | some y => exact .inl ⟨_, Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact List.mem_range.1 m), List.mem_of_getElem? z⟩
  · obtain ⟨j, e⟩ := List.getElem?_of_mem m
    have hj : j < 2 ^ d := by have := (List.getElem?_eq_some_iff.1 e).1; have := h i; have := Nat.pow_le_pow_right (show 0 < 2 by omega) (h i).1; omega
    exact List.mem_map.2 ⟨2 ^ d * i + j, List.mem_range.2 (lt i j hi hj), by rw [(dm i j hj).1, (dm i j hj).2, List.getD, e]; rfl⟩
  · have t := tree_split C (d := d) (f := (((List.range (2 ^ (d + n))).map fun x => (bl (x / 2 ^ d)).getD (x % 2 ^ d) (ev C.G emptyQ)).getD · (ev C.G emptyQ))) n 0
    rw [Nat.mul_zero] at t; rw [t]
    refine tree_congr C n 0 0 fun i hi => ?_
    rw [Nat.zero_add, ← tree_pad C (fun j hj => by rw [List.getD, List.getElem?_eq_none (by have := h i; omega)]; rfl), show db i + (d - db i) = d by have := h i; omega]
    refine tree_congr C d _ _ fun j hj => ?_
    rw [Nat.zero_add]; symm
    rw [List.getD, List.getElem?_map, List.getElem?_range (lt i j hi hj)]
    simp only [Option.map_some, Option.getD_some, (dm i j hj).1, (dm i j hj).2]
theorem node_congr {P x p q} : ∀ k, (∀ j < k, p j = q j) → Cell.node P x p k = Cell.node P x q k
  | 0, _ => rfl
  | k+1, h => by rw [Cell.node, Cell.node, node_congr k fun j hj => h j (by omega), h k (by omega)]
theorem member_exists {g id f} : ∀ k o i, i < 2 ^ k → ∃ p, Cell.Member (C.par g id) k (f (o + i)) p (tree C k f o)
  | 0, o, i, h => ⟨fun _ => (false, Z), by obtain rfl : i = 0 := by omega
                                           rfl⟩
  | k+1, o, i, h => by
    by_cases z : i < 2 ^ k
    · obtain ⟨p, e⟩ := member_exists (g := g) (id := id) (f := f) k o i z
      refine ⟨fun j => if j = k then (false, tree C k f (o + 2 ^ k)) else p j, ?_⟩
      rw [Cell.Member] at e ⊢
      rw [Cell.node, node_congr (q := p) k fun j hj => if_neg (by omega), e, H_par, tree]; simp
    · obtain ⟨p, e⟩ := member_exists (g := g) (id := id) (f := f) k (o + 2 ^ k) (i - 2 ^ k) (by omega)
      refine ⟨fun j => if j = k then (true, tree C k f o) else p j, ?_⟩
      rw [show o + 2 ^ k + (i - 2 ^ k) = o + i by omega] at e
      rw [Cell.Member] at e ⊢
      rw [Cell.node, node_congr (q := p) k fun j hj => if_neg (by omega), e, H_par, tree]; simp
/-- after a close at any depth, every old or new leaf has a membership path under the new root -/
theorem close_member {s m x lay b cl g id} (c : CCore C s (.close m x lay b cl)) : ∀ y ∈ (capply C s (.close m x lay b cl)).leaves,
    ∃ p, Cell.Member (C.par g id) C.depth y p (tree C C.depth (lay.getD · (ev C.G emptyQ)) 0) := fun y h => by
  obtain ⟨-, -, -, -, -, -, c6, -, c8⟩ := c
  obtain ⟨j, e⟩ := List.getElem?_of_mem (c8 y h)
  have := member_exists C (g := g) (id := id) (f := (lay.getD · (ev C.G emptyQ))) C.depth 0 j (by have := (List.getElem?_eq_some_iff.1 e).1; omega)
  simp only [Nat.zero_add, List.getD, e, Option.getD_some] at this ⊢; exact this
end Link
#print axioms Link.padded_root
#print axioms Link.close_member
