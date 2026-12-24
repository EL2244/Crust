import MoulinCores.Statement.Circuits

/-! # The written wires are gates -/
noncomputable section
namespace MoulinCores.Circuits
open Common Finset Function Classical
open scoped Pointwise

namespace Gates
variable {Ω : Type} {W W' : Set (Ω → Bit)} {g h : Ω → Bit}

/-- A sum of products of two wires. -/
def Quad (W : Set (Ω → Bit)) (g : Ω → Bit) : Prop := g ∈ Submodule.span Bit (insert 1 W * insert 1 W)
/-- The wires `W` with those of a list. -/
abbrev with' (W : Set (Ω → Bit)) (l : List (Ω → Bit)) : Set (Ω → Bit) := W ∪ {g | g ∈ l}

theorem lin_mono (s : W ⊆ W') (e : Linear W g) : Linear W' g := Submodule.span_mono (Set.insert_subset_insert s) e
theorem lin_mem (e : g ∈ W) : Linear W g := Submodule.subset_span (.inr e)
theorem lin_const (c : Bit) : Linear W fun _ => c := by
  have : (fun _ : Ω => c) = c • (1 : Ω → Bit) := by funext; simp
  rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl))
theorem lin_add (a : Linear W g) (b : Linear W h) : Linear W fun ω => g ω + h ω := Submodule.add_mem _ a b
theorem lin_scale (a : Linear W g) (c : Bit) : Linear W fun ω => g ω * c := by
  have : (fun ω => g ω * c) = c • g := by funext; simp [mul_comm]
  rw [this]; exact Submodule.smul_mem _ _ a
theorem lin_sum {ι : Type} (s : Finset ι) {f : ι → Ω → Bit} (a : ∀ i ∈ s, Linear W (f i)) : Linear W fun ω => ∑ i ∈ s, f i ω := by
  have : (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i := by funext; simp
  rw [this]; exact Submodule.sum_mem _ a
theorem lin_pad {n : ℕ} {b : Ω → Fin n → Bit} (a : ∀ i, Linear W (b · i)) (i : ℕ) : Linear W fun ω => pad (b ω) i := by
  unfold pad; split_ifs with e
  exacts [a _, lin_const 0]
theorem quad_mono (s : W ⊆ W') (e : Quad W g) : Quad W' g :=
  Submodule.span_mono (Set.mul_subset_mul (Set.insert_subset_insert s) (Set.insert_subset_insert s)) e
theorem quad_mul (a : Linear W g) (b : Linear W h) : Quad W fun ω => g ω * h ω := by
  unfold Quad; rw [← Submodule.span_mul_span]; exact Submodule.mul_mem_mul a b
theorem quad_lin (a : Linear W g) : Quad W g := by simpa using quad_mul a (lin_const 1)
theorem quad_add (a : Quad W g) (b : Quad W h) : Quad W fun ω => g ω + h ω := Submodule.add_mem _ a b

theorem kept_mono : ∀ {l : List (Ω → Bit)} {W W' : Set (Ω → Bit)}, W ⊆ W' → Kept W l → Kept W' l
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, s, e => ⟨quad_mono s e.1, kept_mono (Set.insert_subset_insert s) e.2⟩
theorem kept_append : ∀ {l l' : List (Ω → Bit)} {W : Set (Ω → Bit)}, Kept W l → Kept (with' W l) l' → Kept W (l ++ l')
  | [], _, _, _, e => kept_mono (by simp) e
  | _ :: _, _, _, a, e => ⟨a.1, kept_append a.2 (kept_mono (fun x hx => by
      simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_cons, Set.mem_insert_iff] at hx ⊢; tauto) e)⟩
theorem kept_all : ∀ {l : List (Ω → Bit)} {W : Set (Ω → Bit)}, (∀ g ∈ l, Quad W g) → Kept W l
  | [], _, _ => trivial
  | _ :: _, _, e => ⟨e _ (by simp), kept_all fun g hg => quad_mono (Set.subset_insert ..) (e g (by simp [hg]))⟩
theorem kept_each {ι : Type} {F : ι → List (Ω → Bit)} : ∀ {L : List ι} {W : Set (Ω → Bit)}, (∀ d, Kept W (F d)) → Kept W (L.flatMap F)
  | [], _, _ => trivial
  | d :: _, _, e => by
    rw [List.flatMap_cons]; exact kept_append (e d) (kept_each fun d => kept_mono Set.subset_union_left (e d))
theorem kept_layers {F : ℕ → List (Ω → Bit)} : ∀ n, (∀ c < n, Kept (with' W ((List.range c).flatMap F)) (F c)) →
    Kept W ((List.range n).flatMap F)
  | 0, _ => trivial
  | n + 1, e => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact kept_append (kept_layers n fun c hc => e c (by omega)) (e n (by omega))
theorem kept_chain {f : ℕ → Ω → Bit} : ∀ n, (∀ i < n, Quad (with' W ((List.range i).map f)) (f i)) → Kept W ((List.range n).map f)
  | 0, _ => trivial
  | n + 1, e => by
    rw [List.range_succ, List.map_append]
    exact kept_append (kept_chain n fun c hc => e c (by omega)) ⟨e n (by omega), trivial⟩
/-- A chain that starts at zero is linear once its links are kept. -/
theorem lin_link {f : ℕ → Ω → Bit} (h0 : f 0 = 0) {i n : ℕ} (hi : i ≤ n) : Linear (with' W ((List.range n).map fun i => f (i + 1))) (f i) := by
  cases i with
  | zero => rw [h0]; exact Submodule.zero_mem _
  | succ i => exact lin_mem (.inr (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))

/-! ## Products -/
variable {a : ℕ} {b : Ω → Fin a → Bit}
/-- The products of `c + 2` bits. -/
def layer (b : Ω → Fin a → Bit) (c : ℕ) : List (Ω → Bit) := (powersetCard (c + 2) univ).toList.map fun S ω => ∏ i ∈ S, b ω i
theorem lin_prod (hb : ∀ i, Linear W (b · i)) {n : ℕ} {S : Finset (Fin a)} (hS : #S ≤ n + 1) :
    Linear (with' W ((List.range n).flatMap (layer b))) fun ω => ∏ i ∈ S, b ω i := by
  obtain e | e | ⟨c, e⟩ : #S = 0 ∨ #S = 1 ∨ ∃ c, #S = c + 2 := by
    rcases hc : #S with _ | _ | c
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨c, rfl⟩)]
  · rw [card_eq_zero.1 e]; simpa using lin_const 1
  · obtain ⟨i, rfl⟩ := card_eq_one.1 e
    simpa using lin_mono Set.subset_union_left (hb i)
  · exact lin_mem (.inr (List.mem_flatMap.2 ⟨c, List.mem_range.2 (by omega),
      List.mem_map.2 ⟨S, by simp [mem_powersetCard, e], rfl⟩⟩))
theorem kept_products (hb : ∀ i, Linear W (b · i)) : Kept W (products b) := by
  refine kept_layers (F := layer b) _ fun c _ => kept_all fun g hg => ?_
  obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hg
  have e : #S = c + 2 := by simpa [mem_powersetCard] using hS
  obtain ⟨i, hi⟩ : S.Nonempty := card_pos.1 (by omega)
  simp only [← mul_prod_erase S _ hi]
  exact quad_mul (lin_mono Set.subset_union_left (hb i)) (lin_prod hb (by rw [card_erase_of_mem hi]; omega))
theorem lin_match (hb : ∀ i, Linear W (b · i)) (y : Fin a → Bit) : Linear (with' W (products b)) fun ω => ∏ i, (b ω i + y i) := by
  simp only [prod_add]
  exact lin_sum _ fun S _ => lin_scale (lin_prod hb (n := a - 1) ((card_le_univ S).trans (by simp; omega))) _
theorem prod_match (x y : Fin a → Bit) : ∏ i, (x i + (y i + 1)) = if x = y then 1 else 0 := by
  have one (u v : Bit) : u + (v + 1) = if u = v then 1 else 0 := by revert u v; decide
  simp only [one, prod_boole, mem_univ, forall_true_left, funext_iff]
/-- Each function of the bits is a sum of their products. -/
theorem lin_any (hb : ∀ i, Linear W (b · i)) (f : (Fin a → Bit) → Bit) : Linear (with' W (products b)) fun ω => f (b ω) := by
  have e (x) : f x = ∑ y, (∏ i, (x i + (y i + 1))) * f y := by simp [prod_match]
  simp only [e (b _)]
  exact lin_sum _ fun y _ => lin_scale (lin_match hb fun i => y i + 1) _
theorem length_products (b : Ω → Fin a → Bit) : (products b).length = ((List.range (a - 1)).map fun c => a.choose (c + 2)).sum := by
  simp [products, List.length_flatMap]

/-! ## Carries -/
variable {u K : Ω → ℕ → Bit}
theorem kept_below (hu : ∀ i, Linear W (u · i)) (hK : ∀ i, Linear W (K · i)) (n : ℕ) :
    Kept W ((List.range n).map fun i ω => below (u ω) (K ω) (i + 1)) := by
  refine kept_chain n fun i _ => ?_
  have c := lin_link (W := W) (f := fun i ω => below (u ω) (K ω) i) rfl (le_refl i)
  have k := lin_mono (W' := with' W ((List.range i).map fun i ω => below (u ω) (K ω) (i + 1))) Set.subset_union_left (hK i)
  exact quad_add (quad_lin c) (quad_mul (lin_add (lin_mono Set.subset_union_left (hu i)) k) (lin_add k c))
theorem kept_carry {n : ℕ} (hu : ∀ i < n, Linear W (u · i)) (hK : ∀ i < n, Linear W (K · i)) :
    Kept W ((List.range n).map fun i ω => carry (u ω) (K ω) (i + 1)) := by
  refine kept_chain n fun i hi => ?_
  have c := lin_link (W := W) (f := fun i ω => carry (u ω) (K ω) i) rfl (le_refl i)
  have k := lin_mono (W' := with' W ((List.range i).map fun i ω => carry (u ω) (K ω) (i + 1))) Set.subset_union_left (hK i hi)
  have x := lin_mono (W' := with' W ((List.range i).map fun i ω => carry (u ω) (K ω) (i + 1))) Set.subset_union_left (hu i hi)
  exact quad_add (quad_mul x k) (quad_mul (lin_add x k) c)
theorem lin_plus {n i : ℕ} (hi : i ≤ n) (hu : Linear W (u · i)) (hK : Linear W (K · i)) :
    Linear (with' W ((List.range n).map fun i ω => carry (u ω) (K ω) (i + 1))) fun ω => plus (u ω) (K ω) i :=
  lin_add (lin_mono Set.subset_union_left (lin_add hu hK)) (lin_link (f := fun i ω => carry (u ω) (K ω) i) rfl hi)

/-! ## A table -/
variable {n t : ℕ} (T : Table n t) {π : Ω → Pick a t} {s : Ω → Bit}
theorem kept_table (h₁ : ∀ i, Linear W fun ω => (π ω).1 i) (h₂ : ∀ i, Linear W fun ω => (π ω).2 i) (hs : Linear W s) :
    Kept W (T.gates π s) := by
  unfold Table.gates
  rw [List.append_assoc]
  refine kept_append (kept_products h₁) (kept_append (kept_below
    (lin_pad fun i => lin_mono Set.subset_union_left (h₂ i)) (fun i => lin_any h₁ fun x => bitAt (T.keep (.ofNat _ (number x))) i) t)
    (kept_all fun g hg => ?_))
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
  have o := lin_mono (W' := with' _ ((List.range t).map fun i ω => T.carries (π ω) (i + 1))) Set.subset_union_left
    (lin_any h₁ fun x => bitAt (T.other (.ofNat _ (number x))) i)
  have up {g} (e : Linear W g) := lin_mono (W' := with' (with' W (products fun ω => (π ω).1))
    ((List.range t).map fun i ω => T.carries (π ω) (i + 1))) (Set.subset_union_left.trans Set.subset_union_left) e
  exact quad_add (quad_add (quad_lin o) (quad_mul (lin_link (f := fun i ω => T.carries (π ω) i) rfl le_rfl) (lin_add (up (h₁ i)) o)))
    (quad_lin (up hs))
theorem chosen_mem (i : Fin a) : (fun ω => T.chosen (π ω) i + s ω) ∈ T.gates π s :=
  List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
theorem length_table : (T.gates π s).length = ((List.range (a - 1)).map fun c => a.choose (c + 2)).sum + t + a := by
  simp [Table.gates, length_products, add_assoc]
end Gates
open Gates

theorem nonceGates : NonceGates := fun T =>
  ⟨kept_table T (fun i => lin_mem (.inl (.inl ⟨i, rfl⟩))) (fun i => lin_mem (.inl (.inr ⟨i, rfl⟩))) (lin_mem (.inr rfl)),
    (length_table T).trans (by decide)⟩

theorem kitGates_kept : KitGates := by
  intro k D e S
  let L₁ : List (KitBits → Bit) := (List.finRange 10).flatMap fun d => (D d).gates (fun ω => ω.2.1 d) 0
  let L₂ : List (KitBits → Bit) := (List.range 47).map fun i ω => topCarries k ω.2 (i + 1)
  let L₃ : List (KitBits → Bit) := (List.range 11).map fun j ω => coinBit k D ω.2 (29 + j)
  let L₄ : List (KitBits → Bit) := (List.range 40).map fun i ω => carry (bitAt e) (pad ω.1) (i + 1)
  let L₅ : List (KitBits → Bit) := (List.range 40).map fun i ω => carry (maskBit e ω) (coinBit k D ω.2) (i + 1)
  have all : Circuits.kitGates k D e = L₁ ++ (L₂ ++ (L₃ ++ (L₄ ++ (L₅ ++ products (topSix k D e))))) := by
    simp only [Circuits.kitGates, List.append_assoc, L₁, L₂, L₃, L₄, L₅]
  have up {W : Set (KitBits → Bit)} {l g} (h : Linear W g) : Linear (with' W l) g := lin_mono Set.subset_union_left h
  have k₁ : Kept S L₁ := kept_each fun d => kept_table (D d) (fun i => lin_mem (.inl (.inl (.inr ⟨(d, i), rfl⟩))))
    (fun i => lin_mem (.inl (.inr ⟨(d, i), rfl⟩))) (lin_const 0)
  have digit (j) : Linear (with' S L₁) fun ω => digitBit D ω.2 j := by
    unfold digitBit; split_ifs with h
    · simpa using lin_mem (W := with' S L₁) (.inr (List.mem_flatMap.2 ⟨⟨j / 4, by omega⟩, List.mem_finRange _,
        chosen_mem (D _) (π := fun ω : KitBits => ω.2.1 _) (s := 0) ⟨j % 4, by omega⟩⟩))
    · exact lin_const 0
  have k₂ : Kept (with' S L₁) L₂ := kept_below (u := fun ω : KitBits => pad ω.2.2) (K := fun _ => bitAt (topMasses k 1))
    (lin_pad fun i => up (lin_mem (.inr ⟨i, rfl⟩))) (fun _ => lin_const _) 47
  have top : Linear (with' (with' S L₁) L₂) fun ω => topCarries k ω.2 47 := lin_link (f := fun i (ω : KitBits) => topCarries k ω.2 i) rfl le_rfl
  have k₃ : Kept (with' (with' S L₁) L₂) L₃ := kept_all fun g hg => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
    have := List.mem_range.1 hj
    simp only [coinBit, if_neg (show ¬ 29 + j < 29 by omega), if_pos (show 29 + j < 40 by omega)]
    exact quad_mul (up (digit _)) (lin_add (lin_const 1) top)
  have coin (j) : Linear (with' (with' (with' S L₁) L₂) L₃) fun ω => coinBit k D ω.2 j := by
    by_cases h : 29 ≤ j ∧ j < 40
    · exact lin_mem (.inr (List.mem_map.2 ⟨j - 29, List.mem_range.2 (by omega), by rw [Nat.add_sub_cancel' h.1]⟩))
    · unfold coinBit; split_ifs
      exacts [up (up (digit j)), by omega, up top, lin_const 0]
  have beta (j) : Linear (with' (with' (with' S L₁) L₂) L₃) fun ω => pad ω.1 j :=
    lin_pad (b := fun ω : KitBits => ω.1) (fun i => up (up (up (lin_mem (.inl (.inl (.inl ⟨i, rfl⟩))))))) j
  have k₄ : Kept (with' (with' (with' S L₁) L₂) L₃) L₄ :=
    kept_carry (u := fun _ => bitAt e) (K := fun ω : KitBits => pad ω.1) (fun _ _ => lin_const _) fun i _ => beta i
  have mask (j) (hj : j ≤ 40) : Linear (with' (with' (with' (with' S L₁) L₂) L₃) L₄) fun ω => maskBit e ω j :=
    lin_plus (u := fun _ => bitAt e) (K := fun ω : KitBits => pad ω.1) hj (lin_const _) (beta j)
  have k₅ : Kept (with' (with' (with' (with' S L₁) L₂) L₃) L₄) L₅ :=
    kept_carry (u := maskBit e) (K := fun ω : KitBits => coinBit k D ω.2) (fun i hi => mask i hi.le) fun i _ => up (coin i)
  have six (i : Fin 6) : Linear (with' (with' (with' (with' (with' S L₁) L₂) L₃) L₄) L₅) (topSix k D e · i) :=
    lin_plus (u := maskBit e) (K := fun ω : KitBits => coinBit k D ω.2) (by omega) (mask _ (by omega)) (up (coin _))
  refine ⟨all ▸ kept_append k₁ (kept_append k₂ (kept_append k₃ (kept_append k₄ (kept_append k₅ (kept_products six))))), ?_, fun c => ?_⟩
  · have : L₁.length = 620 := by
      simp only [L₁, List.length_flatMap, length_table]; decide
    rw [all]; simp only [List.length_append, this, L₂, L₃, L₄, L₅, List.length_map, List.length_range, length_products]; decide
  · refine lin_mono (fun g hg => ?_) (lin_any six fun x => ∏ i, (x i + bitAt c i + 1))
    rw [all]
    clear_value L₁ L₂ L₃ L₄ L₅ S
    generalize products (topSix k D e) = L₆ at hg ⊢
    simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_append, or_assoc] at hg ⊢
    exact hg

end MoulinCores.Circuits
