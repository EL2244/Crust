import Mathlib
open Matrix Finset
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace KeylessDetection
section KE
variable {R : Type*} [CommRing R] {K m n t v c w : Type*}
  [Fintype K] [Fintype m] [Fintype n] [Fintype t] [Fintype v] [Fintype c] [Fintype w] [DecidableEq t]
/-- Key equation, one tree step: the matrix for the pair (i, j) is W_i S_j + [i=j] G. -/
theorem ke_step (W : t → Matrix K m R) (S : t → Matrix m n R) (G : Matrix K n R) (x : t → n → R) (i : t) :
    -(W i *ᵥ (∑ j, S j *ᵥ x j)) = G *ᵥ x i - ∑ j, (W i * S j + if i = j then G else 0) *ᵥ x j := by
  have h : ∀ j, (W i * S j + if i = j then G else 0) *ᵥ x j
      = W i *ᵥ (S j *ᵥ x j) + if i = j then G *ᵥ x j else 0 := by
    intro j; rw [add_mulVec, mulVec_mulVec]; split_ifs <;> simp
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, mulVec_sum]
  abel
/-- Key equation, product step: if G U = f G + Z Hf and G U' = g G + Z Hg, then G (U U') = (f g) G + Z (Hf U' + f Hg). -/
theorem ke_mul (G : Matrix K n R) (Z : Matrix K c R) (U U' : Matrix n n R) (Hf Hg : Matrix c n R) (f g : R)
    (hf : G * U = f • G + Z * Hf) (hg : G * U' = g • G + Z * Hg) :
    G * (U * U') = (f * g) • G + Z * (Hf * U' + f • Hg) := by
  rw [← Matrix.mul_assoc, hf, Matrix.add_mul, Matrix.smul_mul, hg, smul_add, smul_smul,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
  abel
/-- T for the path a below the node p: the sum over the steps of S times the product of the later V. -/
def pathSum [DecidableEq v] (S : List Bool → Bool → Matrix c v R) (V : Bool → Matrix v v R) :
    List Bool → List Bool → Matrix c v R
  | _, [] => 0
  | p, b :: a => S p b * (a.map V).prod + pathSum S V (p ++ [b]) a
/-- Key equation, path: one step per level composes along any input. -/
theorem ke_path [DecidableEq v] (GX : List Bool → Matrix K v R) (V : Bool → Matrix v v R) (Z : Matrix K c R)
    (S : List Bool → Bool → Matrix c v R) (a p : List Bool)
    (h : ∀ q b, q.length < p.length + a.length → GX q * V b = GX (q ++ [b]) + Z * S q b) :
    GX p * (a.map V).prod = GX (p ++ a) + Z * pathSum S V p a := by
  induction a generalizing p with
  | nil => simp [pathSum]
  | cons b a ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc, h p b (by simp), Matrix.add_mul,
      ih (p ++ [b]) fun q b k => h q b (by simp at k ⊢; omega), pathSum, Matrix.mul_add, Matrix.mul_assoc]
    simp only [List.append_assoc, List.singleton_append]; abel
/-- Swap with offset δ = r·GM − θ, all noise explicit. -/
theorem swap (GM : Matrix K v R) (P : Matrix v w R) (B : Matrix K n R) (Γ : Matrix n w R)
    (Z : Matrix K c R) (H : Matrix c w R) (hKE : GM * P - B * Γ = Z * H)
    (r : K → R) (e : c → R) (u e' : n → R) (θ : v → R) :
    (r ᵥ* Z + e) ᵥ* H + (r ᵥ* B + u + e') ᵥ* Γ - (r ᵥ* GM - θ) ᵥ* P
      = θ ᵥ* P + u ᵥ* Γ + (e ᵥ* H + e' ᵥ* Γ) := by
  simp only [add_vecMul, sub_vecMul, vecMul_vecMul, ← hKE, vecMul_sub]
  abel
end KE
/-- Embedding: rounded multiples of Q/q against a 0/1 column. -/
theorem embed {ι : Type*} (s : Finset ι) (Q q : ℚ) (hq : q ≠ 0) (τ u γ : ι → ℚ) (a : ℚ) (z : ℤ)
    (hu : ∀ i ∈ s, |u i - Q / q * τ i| ≤ 1 / 2) (hγ : ∀ i ∈ s, γ i = 0 ∨ γ i = 1)
    (h : ∑ i ∈ s, τ i * γ i = a + q * z) :
    |∑ i ∈ s, u i * γ i - Q / q * a - Q * z| ≤ s.card / 2 := by
  have e : ∑ i ∈ s, u i * γ i - Q / q * a - Q * z = ∑ i ∈ s, (u i - Q / q * τ i) * γ i := by
    have : ∑ i ∈ s, (u i - Q / q * τ i) * γ i = ∑ i ∈ s, u i * γ i - Q / q * ∑ i ∈ s, τ i * γ i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, h]; field_simp; ring
  rw [e]
  calc _ ≤ ∑ i ∈ s, |(u i - Q / q * τ i) * γ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, (1 / 2 : ℚ) := Finset.sum_le_sum fun i hi => by
        rcases hγ i hi with h0 | h0 <;> rw [h0]
        · simp
        · simpa using hu i hi
    _ = s.card / 2 := by simp; ring
/-- Offsets: cells wider than 2 E M admit an offset below the width with no value within E of a border. -/
theorem offsets (M E Cw : ℕ) (y : Fin M → ℤ) (h : M * (2 * E) < Cw) :
    ∃ o : ℤ, 0 ≤ o ∧ o < Cw ∧ ∀ i, ∀ e : ℤ, |e| ≤ E → (y i + o + e) / Cw = (y i + o) / Cw := by
  have hC : (0 : ℤ) < Cw := by exact_mod_cast (by omega : 0 < Cw)
  let bad : Finset ℤ := univ.biUnion fun i => (Finset.Ico (-(E : ℤ)) E).image fun k => (k - y i) % Cw
  have hb : bad.card < (Finset.Ico (0 : ℤ) Cw).card := by
    calc bad.card ≤ ∑ _i : Fin M, 2 * E := card_biUnion_le.trans (sum_le_sum fun i _ =>
          card_image_le.trans (by simp; omega))
      _ < _ := by simpa using h
  obtain ⟨o, ho, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hb
  rw [Finset.mem_Ico] at ho
  refine ⟨o, ho.1, ho.2, fun i e he => ?_⟩
  have hr0 := Int.emod_nonneg (y i + o) hC.ne'
  have hr1 := Int.emod_lt_of_pos (y i + o) hC
  have hd := Int.mul_ediv_add_emod (y i + o) Cw
  set r := (y i + o) % Cw
  set q := (y i + o) / Cw
  have key : ∀ k z : ℤ, -(E : ℤ) ≤ k → k < E → k - y i = o + Cw * z → False := fun k z h1 h2 h3 =>
    hn (mem_biUnion.2 ⟨i, mem_univ _, mem_image.2 ⟨k, mem_Ico.2 ⟨h1, h2⟩, by
      rw [h3, Int.add_mul_emod_self_left, Int.emod_eq_of_lt ho.1 ho.2]⟩⟩)
  have lo : (E : ℤ) ≤ r := by
    by_contra c; exact key r (-q) (by omega) (by omega) (by linear_combination hd)
  have hi : r < Cw - E := by
    by_contra c; exact key (r - Cw) (-q - 1) (by omega) (by omega) (by linear_combination hd)
  rw [abs_le] at he
  have : y i + o + e = (r + e) + Cw * q := by linear_combination -hd
  rw [this, Int.add_mul_ediv_left _ _ hC.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
/-- rd keeps the top three bits of a value modulo q0. -/
def rd (q0 : ℕ) (y : ℤ) : ℤ := 8 * (y % q0) / q0
/-- Lemma 5 for one coordinate, with q0 = 8 c. -/
theorem offsets_rd (M E c : ℕ) (y : Fin M → ℤ) (h : M * (2 * E) < c) :
    ∃ o : ℤ, 0 ≤ o ∧ o < c ∧ ∀ i, ∀ e : ℤ, |e| ≤ E → rd (8 * c) (y i + o + e) = rd (8 * c) (y i + o) := by
  obtain ⟨o, h0, h1, k⟩ := offsets M E c y h
  have hc : (0 : ℤ) < c := by exact_mod_cast (by omega : 0 < c)
  have e : ∀ x : ℤ, rd (8 * c) x = x / c % 8 := fun x => by
    rw [rd]; push_cast
    rw [Int.mul_ediv_mul_of_pos _ _ (by norm_num), Int.emod_def x, Int.emod_def (x / c), mul_comm (8 : ℤ) c,
      ← Int.ediv_ediv_of_nonneg hc.le, mul_assoc, sub_eq_add_neg, ← mul_neg, Int.add_mul_ediv_left _ _ hc.ne']
    ring
  exact ⟨o, h0, h1, fun i x hx => by rw [e, e, k i x hx]⟩
example : rd 64 7 = 0 ∧ rd 64 8 = 1 ∧ rd 64 63 = 7 ∧ rd 64 (-1) = 7 := by decide
/-- Walk over a tree. -/
inductive Tr (α : Type) | leaf (a : α) | node (l r : Tr α)
variable {α : Type} (own : α → Bool) (pres : Tr α → Bool)
def first : Tr α → Option α
  | .leaf a => if own a then some a else none
  | .node l r => (first l).orElse fun _ => first r
def walk : Tr α → Option α
  | .leaf a => if own a then some a else none
  | .node l r => if pres l then walk l else if pres r then walk r else none
/-- What the pads give at each node of t: the node is present exactly when the walk from it finds an entry. -/
def Ok : Tr α → Prop
  | .leaf a => pres (.leaf a) = (walk own pres (.leaf a)).isSome
  | .node l r => pres (.node l r) = (walk own pres (.node l r)).isSome ∧ Ok l ∧ Ok r
/-- Lemma 6: the walk ends at the first own entry, and the node is present exactly when it holds one. -/
theorem presence (t : Tr α) (h : Ok own pres t) :
    walk own pres t = first own t ∧ pres t = (first own t).isSome := by
  induction t with
  | leaf a => exact ⟨rfl, h⟩
  | node l r ihl ihr =>
    obtain ⟨a1, a2⟩ := ihl h.2.1
    obtain ⟨b1, b2⟩ := ihr h.2.2
    have e : walk own pres (.node l r) = first own (.node l r) := by
      cases hl : first own l <;> cases hr : first own r <;> simp_all [walk, first]
    exact ⟨e, e ▸ h.1⟩
/-- True labels meet the hypothesis on every tree. -/
theorem true_labels (t : Tr α) : Ok own (fun s => (first own s).isSome) t := by
  have w : ∀ t : Tr α, walk own (fun s => (first own s).isSome) t = first own t := fun t => by
    induction t with
    | leaf a => rfl
    | node l r ihl ihr => cases hl : first own l <;> cases hr : first own r <;> simp_all [walk, first]
  induction t with
  | leaf a => rfl
  | node l r ihl ihr => exact ⟨by rw [w], ihl, ihr⟩
/-- A label planted at a leaf that is not the reader's hides the entry beside it. -/
theorem planted_hides : let t := Tr.node (.leaf false) (.leaf true)
    first id t = some true ∧ walk id (fun _ => true) t = none := ⟨rfl, rfl⟩
/-- Counting: strings of at most r bits. -/
def strs : ℕ → Finset (List Bool)
  | 0 => {[]}
  | r + 1 => insert [] ((strs r).image (true :: ·) ∪ (strs r).image (false :: ·))
theorem mem_strs : ∀ r (l : List Bool), l.length ≤ r → l ∈ strs r
  | 0, l, h => by simp [strs, List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]
  | r + 1, [], _ => by simp [strs]
  | r + 1, b :: l, h => by
    have := mem_strs r l (by simpa using h)
    cases b <;> simp [strs, this]
theorem card_strs : ∀ r, (strs r).card < 2 ^ (r + 1)
  | 0 => by simp [strs]
  | r + 1 => by
    have := card_strs r
    have a := card_insert_le [] ((strs r).image (true :: ·) ∪ (strs r).image (false :: ·))
    have b := card_union_le ((strs r).image (true :: ·)) ((strs r).image (false :: ·))
    have c := card_image_le (s := strs r) (f := (true :: ·))
    have d := card_image_le (s := strs r) (f := (false :: ·))
    rw [strs, pow_succ]; omega
section LowerBound
variable {Slot Pay Ω : Type} [Fintype Slot] [DecidableEq Slot] [DecidableEq Pay] [Fintype Ω] [DecidableEq Ω]
/-- An assignment gives each slot a payload for wallet 0, or none. `restrict φ S` keeps the slots in S. -/
def restrict (φ : Slot → Option Pay) (S : Finset Slot) : Slot → Option Pay := fun j => if j ∈ S then φ j else none
/-- The probability, over uniform randomness, that the download under φ has at most r bits. -/
noncomputable def short (tr : (Slot → Option Pay) → Ω → List Bool) (r : ℕ) (φ : Slot → Option Pay) : ℝ :=
  ((univ.filter fun ω => (tr φ ω).length ≤ r).card : ℝ) / Fintype.card Ω
/-- Counting: pairs with a short download are few, unless the output is wrong. -/
theorem short_count (r : ℕ) (Φ : Finset (Slot → Option Pay)) (tr : (Slot → Option Pay) → Ω → List Bool)
    (dec : Ω → List Bool → Slot → Option Pay) :
    ((Φ ×ˢ (univ : Finset Ω)).filter fun p => (tr p.1 p.2).length ≤ r).card
      ≤ 2 ^ (r + 1) * Fintype.card Ω + ((Φ ×ˢ (univ : Finset Ω)).filter fun p => dec p.2 (tr p.1 p.2) ≠ p.1).card := by
  have good : ((Φ ×ˢ (univ : Finset Ω)).filter
      fun p => dec p.2 (tr p.1 p.2) = p.1 ∧ (tr p.1 p.2).length ≤ r).card ≤ 2 ^ (r + 1) * Fintype.card Ω := by
    calc _ ≤ ((strs r) ×ˢ (univ : Finset Ω)).card := by
          apply card_le_card_of_injOn fun p => (tr p.1 p.2, p.2)
          · intro p hp
            have hp := (mem_filter.1 (mem_coe.1 hp)).2
            simp [mem_strs r _ hp.2]
          · intro p hp q hq e
            have hp := (mem_filter.1 (mem_coe.1 hp)).2
            have hq := (mem_filter.1 (mem_coe.1 hq)).2
            simp only [Prod.mk.injEq] at e
            exact Prod.ext (by rw [← hp.1, ← hq.1, e.1, e.2]) e.2
      _ ≤ _ := by rw [card_product, card_univ]; exact Nat.mul_le_mul_right _ (card_strs r).le
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add_right good _))
  intro p hp
  simp only [mem_union, mem_filter] at hp ⊢
  by_cases h : dec p.2 (tr p.1 p.2) = p.1 <;> simp [h, hp.1, hp.2]
/-- Drift: removing the slots of S one at a time leads to the empty assignment. -/
theorem short_drift (P : (Slot → Option Pay) → ℝ) (ε : ℝ) (φ : Slot → Option Pay)
    (h : ∀ S j, j ∉ S → φ j ≠ none → |P (restrict φ (insert j S)) - P (restrict φ S)| ≤ ε)
    (S : Finset Slot) (hS : ∀ j ∈ S, φ j ≠ none) : P (fun _ => none) ≤ P (restrict φ S) + S.card * ε := by
  induction S using Finset.induction_on with
  | empty => have : restrict φ ∅ = fun _ => none := by funext j; simp [restrict]
             simp [this]
  | insert j S hj ih =>
    have a := ih fun i hi => hS i (mem_insert_of_mem hi)
    have b := (abs_le.1 (h S j hj (hS j (mem_insert_self _ _)))).1
    rw [card_insert_of_notMem hj]; push_cast; linarith
/-- Theorem 10, for finite uniform randomness. -/
theorem download_bound [Nonempty Ω] (r τ : ℕ) (η ε : ℝ) (hε : 0 ≤ ε) (Φ : Finset (Slot → Option Pay)) (hΦ : Φ.Nonempty)
    (tr : (Slot → Option Pay) → Ω → List Bool) (dec : Ω → List Bool → Slot → Option Pay)
    (size : ∀ φ ∈ Φ, (univ.filter fun j => φ j ≠ none).card ≤ τ)
    (error : (((Φ ×ˢ (univ : Finset Ω)).filter fun p => dec p.2 (tr p.1 p.2) ≠ p.1).card : ℝ)
      ≤ η * (Φ.card * Fintype.card Ω))
    (privacy : ∀ φ ∈ Φ, ∀ S j, j ∉ S → φ j ≠ none →
      |short tr r (restrict φ (insert j S)) - short tr r (restrict φ S)| ≤ ε) :
    short tr r (fun _ => none) ≤ 2 ^ (r + 1) / Φ.card + η + τ * ε := by
  have hO : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hF : (0 : ℝ) < Φ.card := by exact_mod_cast hΦ.card_pos
  have one : ∀ φ ∈ Φ, short tr r (fun _ => none) ≤ short tr r φ + τ * ε := by
    intro φ hφ
    have d := short_drift (short tr r) ε φ (privacy φ hφ) (univ.filter fun j => φ j ≠ none) (by simp)
    have e : restrict φ (univ.filter fun j => φ j ≠ none) = φ := by
      funext j; by_cases hj : φ j = none <;> simp [restrict, hj]
    rw [e] at d
    have : ((univ.filter fun j => φ j ≠ none).card : ℝ) * ε ≤ τ * ε :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast size φ hφ) hε
    linarith
  have tot : ∑ φ ∈ Φ, short tr r φ
      = (((Φ ×ˢ (univ : Finset Ω)).filter fun p => (tr p.1 p.2).length ≤ r).card : ℝ) / Fintype.card Ω := by
    unfold short
    rw [← sum_div, card_filter, sum_product]
    push_cast
    simp only [card_filter]; push_cast; rfl
  have cnt : (((Φ ×ˢ (univ : Finset Ω)).filter fun p => (tr p.1 p.2).length ≤ r).card : ℝ)
      ≤ 2 ^ (r + 1) * Fintype.card Ω + η * (Φ.card * Fintype.card Ω) := by
    have := short_count r Φ tr dec
    have : (((Φ ×ˢ (univ : Finset Ω)).filter fun p => (tr p.1 p.2).length ≤ r).card : ℝ)
      ≤ 2 ^ (r + 1) * Fintype.card Ω
        + (((Φ ×ˢ (univ : Finset Ω)).filter fun p => dec p.2 (tr p.1 p.2) ≠ p.1).card : ℝ) := by exact_mod_cast this
    linarith
  have s1 : Φ.card * short tr r (fun _ => none) ≤ ∑ φ ∈ Φ, short tr r φ + Φ.card * (τ * ε) := by
    have := sum_le_sum one
    simpa [sum_add_distrib] using this
  have s2 : ∑ φ ∈ Φ, short tr r φ ≤ 2 ^ (r + 1) + η * Φ.card := by
    rw [tot, div_le_iff₀ hO]; linarith
  rw [← mul_le_mul_iff_right₀ hF]
  have : Φ.card * (2 ^ (r + 1) / Φ.card + η + τ * ε) = (2 ^ (r + 1) + η * Φ.card) + Φ.card * (τ * ε) := by
    field_simp
  linarith
/-- Corollary 11(a): all assignments of N slots, with payloads of l bits, and r + s + 1 at most N log (1 + 2^l). -/
theorem hidden_count [Nonempty Ω] (N l r s : ℕ) (η ε : ℝ) (hε : 0 ≤ ε) (hr : 2 ^ (r + s + 1) ≤ (1 + 2 ^ l) ^ N)
    (tr : (Fin N → Option (Fin l → Bool)) → Ω → List Bool) (dec : Ω → List Bool → Fin N → Option (Fin l → Bool))
    (error : ((univ.filter fun p : (Fin N → Option (Fin l → Bool)) × Ω => dec p.2 (tr p.1 p.2) ≠ p.1).card : ℝ)
      ≤ η * ((1 + 2 ^ l) ^ N * Fintype.card Ω))
    (privacy : ∀ φ S j, j ∉ S → φ j ≠ none →
      |short tr r (restrict φ (insert j S)) - short tr r (restrict φ S)| ≤ ε) :
    short tr r (fun _ => none) ≤ 1 / 2 ^ s + η + N * ε := by
  have b : (2 : ℝ) ^ (r + 1) / (1 + 2 ^ l) ^ N ≤ 1 / 2 ^ s := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add, add_right_comm]; exact_mod_cast hr
  refine le_trans ?_ (add_le_add (add_le_add b le_rfl) le_rfl)
  have c : ((univ : Finset (Fin N → Option (Fin l → Bool))).card : ℝ) = (1 + 2 ^ l) ^ N := by simp [add_comm]
  rw [← c] at error ⊢
  exact download_bound r N η ε hε univ univ_nonempty tr dec
    (fun φ _ => (card_le_univ _).trans_eq (Fintype.card_fin N)) (by simpa using error) fun φ _ => privacy φ
end LowerBound
/-- The hypotheses of `download_bound` hold with η = ε = 0 for a scan, which sends one bit for each slot: all 2^N assignments without payloads. -/
theorem scan_meets (N r : ℕ) :
    let tr : (Fin N → Option Unit) → Unit → List Bool := fun φ _ => List.ofFn fun j => (φ j).isSome
    let dec : Unit → List Bool → Fin N → Option Unit := fun _ l j => if l.getD j false then some () else none
    (∀ φ ω, dec ω (tr φ ω) = φ) ∧ ∀ φ ψ, short tr r φ = short tr r ψ := by
  refine ⟨fun φ ω => ?_, fun φ ψ => by simp [short]⟩
  funext j
  cases h : φ j <;> simp [List.getD, h]
/-- The privacy hypothesis is needed. If the scan sends nothing to an unpaid wallet, it still decodes every
assignment, and one payment moves the probability of a download of no bits from 1 to 0. -/
theorem short_leaks (N : ℕ) (j : Fin N) :
    let tr : (Fin N → Option Unit) → Unit → List Bool := fun φ _ => if φ = fun _ => none then [] else List.ofFn fun j => (φ j).isSome
    let dec : Unit → List Bool → Fin N → Option Unit := fun _ l j => if l.getD j false then some () else none
    (∀ φ ω, dec ω (tr φ ω) = φ) ∧ short tr 0 (restrict (fun _ => some ()) ∅) = 1 ∧
      short tr 0 (restrict (fun _ => some ()) {j}) = 0 := by
  refine ⟨fun φ ω => ?_, ?_, ?_⟩
  · funext i
    by_cases k : φ = fun _ => none
    · simp [k]
    · cases h : φ i <;> simp [k, List.getD, h]
  · have : restrict (fun _ : Fin N => some ()) ∅ = fun _ => none := by funext i; simp [restrict]
    simp [short, this]
  · have : restrict (fun _ : Fin N => some ()) {j} ≠ fun _ => none := fun e => by simpa [restrict] using congrFun e j
    have n : N ≠ 0 := j.pos.ne'
    simp [short, this, n]
#print axioms ke_step
#print axioms ke_mul
#print axioms ke_path
#print axioms swap
#print axioms embed
#print axioms offsets_rd
#print axioms presence
#print axioms true_labels
#print axioms planted_hides
#print axioms download_bound
#print axioms hidden_count
#print axioms scan_meets
#print axioms short_leaks
end KeylessDetection
