import MoulinCores.Proof.Engine.FromWires
import MoulinCores.Proof.Circuits.Bits
import MoulinCores.Proof.Lift.Range

/-! # Circuits for blocks exist -/
noncomputable section
namespace MoulinCores.Run
open Common Finset Classical Circuits Circuits.Gates FromWires
namespace CoreGates
variable {Pub Ω : Type} {W : Set (Ω → Bit)} {n : ℕ}

/-- The wire is a sum of kept gates. -/
def One (W : Set (Ω → Bit)) (g : Pub → Ω → Bit) : Prop :=
  ∃ l : List (Pub → Ω → Bit), ∀ π, Kept W (l.map (· π)) ∧ Linear (with' W (l.map (· π))) (g π)
theorem One.lin {g : Pub → Ω → Bit} (h : ∀ π, Linear W (g π)) : One W g := ⟨[], fun π => ⟨trivial, lin_mono Set.subset_union_left (h π)⟩⟩
theorem common {ι : Type} [Fintype ι] {g : ι → Pub → Ω → Bit} (h : ∀ i, One W (g i)) :
    ∃ l : List (Pub → Ω → Bit), ∀ π, Kept W (l.map (· π)) ∧ ∀ i, Linear (with' W (l.map (· π))) (g i π) := by
  choose l hl using h
  refine ⟨univ.toList.flatMap l, fun π => ⟨?_, fun i => lin_mono (Set.union_subset_union_right _ fun x hx => ?_) (hl i π).2⟩⟩
  · rw [List.map_flatMap]; exact kept_each fun i => (hl i π).1
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact List.mem_map.2 ⟨y, List.mem_flatMap.2 ⟨i, by simp, hy⟩, rfl⟩

/-- The low `n` bits of the number are sums of kept gates. -/
def Bits (W : Set (Ω → Bit)) (n : ℕ) (x : Pub → Ω → ℕ) : Prop := ∀ i < n, One W fun π ω => bitAt (x π ω) i
theorem plus_bitAt (x y i : ℕ) : plus (bitAt x) (bitAt y) i = bitAt (x + y) i := by
  rw [← bitAt_low (plus _ _) (Nat.lt_succ_self i), low_plus, low_bitAt, low_bitAt, ← Nat.add_mod, bitAt_mod _ (Nat.lt_succ_self i)]
theorem Bits.add {x y : Pub → Ω → ℕ} (a : Bits W n x) (b : Bits W n y) : Bits W n fun π ω => x π ω + y π ω := by
  intro i hi
  obtain ⟨l, hl⟩ := common (ι := Fin n ⊕ Fin n) (g := Sum.elim (fun j π ω => bitAt (x π ω) j) fun j π ω => bitAt (y π ω) j)
    fun | .inl j => a j j.2 | .inr j => b j j.2
  refine ⟨l ++ (List.range i).map fun j π ω => carry (bitAt (x π ω)) (bitAt (y π ω)) (j + 1), fun π => ?_⟩
  rw [List.map_append, List.map_map]
  refine ⟨kept_append (hl π).1 (kept_carry (u := fun ω => bitAt (x π ω)) (K := fun ω => bitAt (y π ω))
    (fun j hj => (hl π).2 (.inl ⟨j, hj.trans hi⟩)) fun j hj => (hl π).2 (.inr ⟨j, hj.trans hi⟩)), ?_⟩
  simp only [← plus_bitAt]
  refine lin_mono (fun g hg => ?_) (lin_plus (u := fun ω => bitAt (x π ω)) (K := fun ω => bitAt (y π ω)) (le_refl i)
    ((hl π).2 (.inl ⟨i, hi⟩)) ((hl π).2 (.inr ⟨i, hi⟩)))
  simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_append] at hg ⊢
  tauto
theorem Bits.const (c : Pub → ℕ) : Bits W n fun π _ => c π := fun _ _ => .lin fun _ => lin_const _
theorem bitAt_div (x u i : ℕ) : bitAt (x / 2 ^ u) i = bitAt x (u + i) := by rw [bitAt, bitAt, Nat.div_div_eq_div_mul, pow_add]
theorem Bits.shift {x : Pub → Ω → ℕ} {u : ℕ} (a : Bits W (u + n) x) : Bits W n fun π ω => x π ω / 2 ^ u := fun i hi => by
  simpa only [bitAt_div] using a (u + i) (by omega)
theorem Bits.low {f : Pub → Ω → ℕ → Bit} (h : ∀ π, ∀ i < n, Linear W (f π · i)) : Bits W n fun π ω => low (f π ω) n := fun i hi => by
  simpa only [bitAt_low _ hi] using One.lin fun π => h π i hi
theorem Bits.sum {ι : Type} (s : Finset ι) {x : ι → Pub → Ω → ℕ} (a : ∀ h, Bits W n (x h)) : Bits W n fun π ω => ∑ h ∈ s, x h π ω := by
  induction s using Finset.induction_on with
  | empty => simpa using Bits.const fun _ => 0
  | insert h s hs ih => simpa only [sum_insert hs] using (a h).add ih

/-! ## Words modulo `2^n` -/
/-- The bits of the word are sums of kept gates. -/
def Word' (W : Set (Ω → Bit)) (x : Ω → ZMod (2 ^ n)) : Prop := Bits (Pub := Unit) W n fun _ ω => (x ω).val
theorem Word'.of {x : Ω → ℕ} (a : Bits (Pub := Unit) W n fun _ => x) : Word' W fun ω => (x ω : ZMod (2 ^ n)) := fun i hi => by
  simpa only [ZMod.val_natCast, bitAt_mod _ hi] using a i hi
theorem Word'.add {x y : Ω → ZMod (2 ^ n)} (a : Word' W x) (b : Word' W y) : Word' W fun ω => x ω + y ω := by
  simpa using Word'.of (x := fun ω => (x ω).val + (y ω).val) (Bits.add (x := fun _ ω => (x ω).val) (y := fun _ ω => (y ω).val) a b)
theorem Word'.zero : Word' (n := n) W fun _ => 0 := by simpa using Word'.of (W := W) (n := n) (Bits.const fun _ => 0)
theorem low_flip (x : ℕ → Bit) (n : ℕ) : low (fun i => x i + 1) n + low x n + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : (x n + 1).val + (x n).val = 1 := by generalize x n = b; revert b; decide
    rw [low_succ, low_succ, pow_succ]; nlinarith
theorem Word'.flip {x : Ω → ZMod (2 ^ n)} (a : Word' W x) : Word' W fun ω => -x ω - 1 := by
  have e (ω) : -x ω - 1 = (low (fun i => bitAt (x ω).val i + 1) n : ℕ) := by
    have := congrArg (Nat.cast : ℕ → ZMod (2 ^ n)) (low_flip (bitAt (x ω).val) n)
    rw [low_bitAt, Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_self] at this
    push_cast at this
    rw [ZMod.natCast_zmod_val] at this
    linear_combination -this
  simp only [e]
  refine Word'.of fun i hi => ?_
  obtain ⟨l, hl⟩ := a i hi
  exact ⟨l, fun π => ⟨(hl π).1, by simpa only [bitAt_low _ hi] using lin_add (hl π).2 (lin_const 1)⟩⟩
theorem Word'.times {x : Ω → ZMod (2 ^ n)} (a : Word' W x) (m : ℕ) : Word' W fun ω => (m : ZMod (2 ^ n)) * x ω := by
  induction m with
  | zero => simpa using Word'.zero
  | succ m ih => simpa only [Nat.cast_succ, add_mul, one_mul] using ih.add a
theorem Word'.term {x : Ω → ZMod (2 ^ n)} (a : Word' W x) (f : ℤ) : Word' W fun ω => (f : ZMod (2 ^ n)) * x ω + ((min f 0 : ℤ) : ZMod (2 ^ n)) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg f
  · simpa using a.times m
  · have (ω : Ω) : ((-m : ℤ) : ZMod (2 ^ n)) * x ω + ((min (-m : ℤ) 0 : ℤ) : ZMod (2 ^ n)) = m * (-x ω - 1) := by
      rw [min_eq_left (by omega)]; push_cast; ring
    simpa only [this] using a.flip.times m
theorem Word'.addUp {w : Ω → List (ZMod (2 ^ n))} (h : ∀ i, Word' W fun ω => (w ω).getD i 0) (a : List (ℕ × ℤ)) :
    Word' W fun ω => addUp (w ω) a := by
  induction a with
  | nil => exact Word'.zero
  | cons t rest ih => exact ((h t.1).term t.2).add ih
theorem word_words (inner : List (List (ℕ × ℤ))) : ∀ (w : Ω → List (ZMod (2 ^ n))) (m : ℕ), (∀ ω, (w ω).length = m) →
    (∀ i, Word' W fun ω => (w ω).getD i 0) → ∀ i, Word' W fun ω => (inner.foldl (fun w a => w ++ [addUp w a]) (w ω)).getD i 0 := by
  induction inner with
  | nil => intro w m _ h; exact h
  | cons a rest ih =>
    intro w m hm h
    refine ih (fun ω => w ω ++ [addUp (w ω) a]) (m + 1) (fun ω => by simp [hm]) fun i => ?_
    rcases lt_trichotomy i m with hi | rfl | hi
    · have (ω : Ω) : (w ω ++ [addUp (w ω) a]).getD i 0 = (w ω).getD i 0 := List.getD_append _ _ 0 i (by rw [hm]; exact hi)
      simpa only [this] using h i
    · have (ω : Ω) : (w ω ++ [addUp (w ω) a]).getD i 0 = addUp (w ω) a := by rw [List.getD_append_right _ _ _ _ (hm ω).le]; simp [hm]
      simpa only [this] using Word'.addUp h a
    · have (ω : Ω) : (w ω ++ [addUp (w ω) a]).getD i 0 = 0 := List.getD_eq_default _ _ (by simp [hm]; omega)
      simpa only [this] using Word'.zero
theorem word_line (e : Engine) {x : Ω → Fin e.dealers → ZMod (2 ^ n)} (h : ∀ p, Word' W (x · p)) (l) : Word' W fun ω => e.line (x ω) l := by
  refine Word'.addUp (word_words e.inner (fun ω => List.ofFn (x ω)) e.dealers (fun _ => List.length_ofFn) fun i => ?_) _
  by_cases hi : i < e.dealers
  · simpa [List.getD_eq_getElem?_getD, hi] using h ⟨i, hi⟩
  · have (ω : Ω) : (List.ofFn (x ω)).getD i 0 = 0 := List.getD_eq_default _ _ (by simpa using hi)
    simpa only [this] using Word'.zero

/-! ## The index and the own claims -/
/-- The bits of the index, from the 26 bits of a dealer. -/
def indexBit (b : ℕ) (β : Digit → Bit) (i : ℕ) : Bit :=
  if i < b then pad (fun j => β (.inl j)) (23 - b + i) else if i = b then β (.inl 0) + β (.inl 10) else pad (fun j => β (.inr j)) (i - b - 1)
theorem bit_cast (x : ℕ) {k : ℕ} (hk : k < 4) : bitAt x k = bitAt (x : ZMod 16).val k := by
  rw [ZMod.val_natCast, show 16 = 2 ^ 4 from rfl, bitAt_mod _ hk]
theorem low_index {b : ℕ} (hb : b ≤ 23) (B : Word) : low (indexBit b (spell B)) (b + 4) = index b B := by
  have h0 : B.val / 2 ^ (23 - b) < 2 ^ b := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rw [← pow_add, Nat.add_sub_cancel' hb]; exact B.2)
  have a0 : (upper B).val < 16 := ZMod.val_lt _
  have lt : index b B < 2 ^ (b + 4) := by
    have := Nat.mul_le_mul_left (2 ^ b) (Nat.le_of_lt_succ a0)
    unfold index; rw [pow_add]; omega
  rw [← Nat.mod_eq_of_lt lt, ← low_bitAt]
  refine low_congr fun i hi => ?_
  have up (j) : bitAt (index b B) (b + j) = bitAt (upper B).val j := by
    rw [← bitAt_div, index, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h0, add_zero]
  unfold indexBit
  split_ifs with h1 h2
  · rw [pad, dif_pos (by omega), ← bitAt_mod _ h1, index, Nat.mul_add_mod, Nat.mod_eq_of_lt h0, bitAt_div]; rfl
  · rw [h2, show bitAt (index b B) b = _ from up 0]
    have : ∀ x y : ZMod 16, bitAt x.val 0 + bitAt y.val 0 = bitAt (y - x).val 0 := by decide
    simp only [spell, upper]
    rw [← this, ← bit_cast _ (by norm_num), ← bit_cast _ (by norm_num), bitAt_div]; rfl
  · obtain ⟨j, rfl⟩ : ∃ j, i = b + (j + 1) := ⟨i - b - 1, by omega⟩
    rw [up, pad, dif_pos (by omega)]
    simp only [spell]; congr 1; omega
/-- The claims on `a + lo = hi` modulo 16. Each reads the carry of the step before as a sum of bits. -/
def claim (lo hi a : ℕ → Bit) : Fin 3 → Bit :=
  ![a 1 + lo 1 + hi 1 + (lo 0 + hi 0) * lo 0, a 2 + lo 2 + hi 2 + (a 1 * lo 1 + (a 1 + lo 1) * (a 1 + lo 1 + hi 1)),
    a 3 + lo 3 + hi 3 + (a 2 * lo 2 + (a 2 + lo 2) * (a 2 + lo 2 + hi 2))]
theorem claim_iff : ∀ (x y : ZMod 16) (a : Fin 3 → Bit), (∀ i, claim (bitAt x.val) (bitAt y.val) (fun k => pad a (k - 1)) i = 0) ↔
    ∀ i : Fin 3, a i = bitAt (y - x).val (i + 1) := by decide +kernel
/-- The claims on the 26 bits. -/
def claimOn (β : Digit → Bit) : Fin 3 → Bit :=
  claim (pad fun j => β (.inl j)) (fun k => pad (fun j => β (.inl j)) (10 + k)) fun k => pad (fun j => β (.inr j)) (k - 1)
theorem exists_word {x : ℕ} (h : x < 2 ^ 23) : ∃ B : Word, B.val = x := ⟨⟨x, h⟩, rfl⟩
theorem claimOn_iff (β : Digit → Bit) : (∀ i, claimOn β i = 0) ↔ ∃ B, β = spell B := by
  have key (B : Word) (h : ∀ j, β (.inl j) = bitAt B j) : (∀ i, claimOn β i = 0) ↔ β = spell B := by
    have lo (k) (hk : k < 4) : pad (fun j => β (.inl j)) k = bitAt (B.val : ZMod 16).val k := by
      rw [pad, dif_pos (by omega), h, bit_cast _ hk]
    have hi (k) (hk : k < 4) : pad (fun j => β (.inl j)) (10 + k) = bitAt ((B.val / 2 ^ 10 : ℕ) : ZMod 16).val k := by
      rw [pad, dif_pos (by omega), h, ← bit_cast _ hk, bitAt_div]
    have : claimOn β = claim (bitAt (B.val : ZMod 16).val) (bitAt ((B.val / 2 ^ 10 : ℕ) : ZMod 16).val) fun k => pad (fun j => β (.inr j)) (k - 1) := by
      simp only [claimOn, claim, lo 0 (by norm_num), lo 1 (by norm_num), lo 2 (by norm_num), lo 3 (by norm_num), hi 0 (by norm_num),
        hi 1 (by norm_num), hi 2 (by norm_num), hi 3 (by norm_num)]
    rw [this, claim_iff]
    exact ⟨fun a => funext fun | .inl j => h j | .inr j => a j, fun e j => congrFun e (.inr j)⟩
  obtain ⟨B₀, h₀⟩ := exists_word (number_lt fun j => β (.inl j))
  refine ⟨fun c => ⟨B₀, (key B₀ fun j => by rw [h₀, bitAt_number]).1 c⟩, ?_⟩
  rintro ⟨B, e⟩
  exact (key B fun j => congrFun e (.inl j)).2 e
theorem exists_claims : ∃ φ : Fin 3 → Run.Quad Unit Digit, ∀ i β, (φ i).value () β = claimOn β i := by
  have all (i : Fin 3) := exists_quad (Pub := Unit) (V := Digit) (fun _ v β => β v) (fun _ => True) (fun _ β => claimOn β i) fun _ => by
    have l (k) : Linear ((fun v (β : Digit → Bit) => β v) '' {_v | True}) fun β => pad (fun j => β (.inl j)) k :=
      lin_pad (b := fun (β : Digit → Bit) j => β (.inl j)) (fun j => lin_mem (Set.mem_image_of_mem _ (show (.inl j : Digit) ∈ {_v | True} from trivial))) k
    have r (k) : Linear ((fun v (β : Digit → Bit) => β v) '' {_v | True}) fun β => pad (fun j => β (.inr j)) k :=
      lin_pad (b := fun (β : Digit → Bit) j => β (.inr j)) (fun j => lin_mem (Set.mem_image_of_mem _ (show (.inr j : Digit) ∈ {_v | True} from trivial))) k
    fin_cases i
    · exact quad_add (quad_lin (lin_add (lin_add (r _) (l _)) (l _))) (quad_mul (lin_add (l _) (l _)) (l _))
    all_goals exact quad_add (quad_lin (lin_add (lin_add (r _) (l _)) (l _))) (quad_add (quad_mul (r _) (l _)) (quad_mul (lin_add (r _) (l _)) (lin_add (lin_add (r _) (l _)) (l _))))
  choose φ _ h using all
  exact ⟨φ, fun i β => h i () β⟩

/-! ## The two circuits -/
theorem lin_input {I : Type} (i : I) : Linear (inputs I) fun ω => ω i := lin_mem ⟨i, rfl⟩
/-- The output of the adders on any input bits. -/
def totalOf (e : Engine) (n : ℕ) (ω : Fin e.dealers × Digit → Bit) (l : Fin e.lines) : ℕ :=
  (e.line (fun p => ((low (indexBit e.b fun d => ω (p, d)) n : ℕ) : ZMod (2 ^ n))) l).val
theorem lin_indexBit {D : Type} (b i : ℕ) (p : D) : Linear (inputs (D × Digit)) fun ω => indexBit b (fun d => ω (p, d)) i := by
  by_cases h : i < b
  · simp only [indexBit, if_pos h]
    exact lin_pad (b := fun (ω : D × Digit → Bit) j => ω (p, .inl j)) (fun j => lin_input _) _
  by_cases h' : i = b
  · simp only [indexBit, if_neg h, if_pos h']
    exact lin_add (lin_input _) (lin_input _)
  · simp only [indexBit, if_neg h, if_neg h']
    exact lin_pad (b := fun (ω : D × Digit → Bit) j => ω (p, .inr j)) (fun j => lin_input _) _
theorem Word'.low {f : Ω → ℕ → Bit} (h : ∀ i, Linear W (f · i)) : Word' W fun ω => ((Circuits.low (f ω) n : ℕ) : ZMod (2 ^ n)) :=
  Word'.of (x := fun ω => Circuits.low (f ω) n) (Bits.low (f := fun _ => f) fun _ i _ => h i)
theorem bits_total (e : Engine) (n l) : Bits (Pub := Unit) (inputs (Fin e.dealers × Digit)) n fun _ ω => totalOf e n ω l := by
  have := word_line (n := n) (W := inputs (Fin e.dealers × Digit)) e
    (x := fun ω p => ((low (indexBit e.b fun d => ω (p, d)) n : ℕ) : ZMod (2 ^ n)))
    (fun p => by
      have := Word'.low (n := n) (W := inputs _) (f := fun ω => indexBit e.b fun d => ω (p, d)) fun i => lin_indexBit e.b i p
      exact this) l
  unfold Word' at this
  unfold totalOf
  exact this
theorem totalOf_spell {e : Engine} (hb : e.b ≤ 23) (B : Fin e.dealers → Word) (l) :
    totalOf e (e.b + 4) (fun y => spell (B y.1) y.2) l = e.total B l := by
  have (p : Fin e.dealers) : low (indexBit e.b fun d => spell (B p) d) (e.b + 4) = index e.b (B p) := low_index hb (B p)
  simp only [totalOf, this, Engine.total]
/-- The top with its carry, plus the dithers. -/
def sumOf (u m J : ℕ) (ω : Fin (u + 4) ⊕ Fin m × Fin 4 → Bit) : ℕ :=
  (number (fun i => ω (.inl i)) + J % 2 ^ u) / 2 ^ u + ∑ h, number fun i => ω (.inr (h, i))
theorem bits_sum (u m : ℕ) : Bits (inputs (Fin (u + 4) ⊕ Fin m × Fin 4)) 4 (sumOf u m) := by
  have a : Bits (Pub := ℕ) (inputs (Fin (u + 4) ⊕ Fin m × Fin 4)) (u + 4) fun _ ω => number fun i => ω (.inl i) := by
    simp only [number_eq]
    exact Bits.low fun _ i _ => lin_pad (b := fun (ω : Fin (u + 4) ⊕ Fin m × Fin 4 → Bit) i => ω (.inl i)) (fun j => lin_input _) i
  have b (h : Fin m) : Bits (Pub := ℕ) (inputs (Fin (u + 4) ⊕ Fin m × Fin 4)) 4 fun _ ω => number fun i => ω (.inr (h, i)) := by
    simp only [number_eq]
    exact Bits.low fun _ i _ => lin_pad (b := fun (ω : Fin (u + 4) ⊕ Fin m × Fin 4 → Bit) i => ω (.inr (h, i))) (fun j => lin_input _) i
  exact (a.add (Bits.const (· % 2 ^ u))).shift.add (Bits.sum _ b)
end CoreGates
open CoreGates

theorem coreCircuit_exists (e : Engine) (r r₂ n : ℕ) (ok : e.Ok r r₂) : ∃ c : CoreCircuit e, c.holders = n ∧ c.Ok r r₂ := by
  obtain ⟨h4, hr, -, hb4, hb, hc⟩ := ok.sizes
  obtain ⟨u, rfl⟩ : ∃ u, r₂ = u + 4 := ⟨r₂ - 4, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, e.b = s + u := ⟨e.b - u, by omega⟩
  obtain ⟨φ, hφ⟩ := exists_claims
  obtain ⟨l₁, k₁⟩ := common (ι := Fin e.lines × Fin (u + 4)) (g := fun y _ ω => bitAt (totalOf e (e.b + 4) ω y.1) (s + y.2))
    fun y => bits_total e _ y.1 _ (by have := y.2.2; omega)
  obtain ⟨make, lay₁, -, lin₁, -⟩ := exists_circuit l₁ fun π => (k₁ π).1
  choose keep hkeep using fun y : Fin e.lines × Fin (u + 4) => lin₁ _ fun π => (k₁ π).2 y
  obtain ⟨l₂, k₂⟩ := common (ι := Fin 4) (g := fun i J ω => bitAt (sumOf u n J ω) i) fun i => bits_sum u n i i.2
  obtain ⟨carry, lay₂, -, lin₂, -⟩ := exists_circuit l₂ fun π => (k₂ π).1
  choose top htop using fun i : Fin 4 => lin₂ _ fun π => (k₂ π).2 i
  let c : CoreCircuit e := ⟨u + 4, n, φ, make, fun l i => keep (l, i), carry, top⟩
  refine ⟨c, rfl, ⟨lay₁, lay₂⟩, fun β => (forall_congr' fun i => by rw [← hφ]).trans (claimOn_iff β), fun B l J d hJ => ?_⟩
  have lt : e.total B l / 2 ^ s < 2 ^ (u + 4) := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by
    rw [← pow_add, show u + 4 + s = e.b + 4 by omega]; exact ZMod.val_lt _)
  have kept : number (c.keptBits (fun d => spell (B d)) l) = e.total B l / 2 ^ s := by
    rw [← number_bitAt lt]
    exact congrArg number (funext fun i => by rw [bitAt_div, ← totalOf_spell hb]; exact hkeep (l, i) () _)
  have tops (k) : number (c.topBits J k d) = ((number k + J % 2 ^ u) / 2 ^ u + ∑ h, number (d h)) % 16 :=
    (congrArg number (funext fun i => htop i J _)).trans ((number_fun _).trans (low_bitAt _ 4))
  have a := Lift.digits_add (e.total B l) (J % 2 ^ u) s u
  rw [Nat.mod_mod, Nat.div_eq_of_lt (Nat.mod_lt J (by positivity)), add_zero, pow_add 2 s u, ← Nat.div_div_eq_div_mul (_ + _),
    Nat.add_mul_div_right _ _ (by positivity), ← pow_add, ← hs] at a
  rw [tops, kept, ← a, Engine.arc, Lift.ripple_eq _ _ _ _ zero_le_one, hc, Nat.add_sub_cancel, show e.b + 4 - (u + 4) = s by omega,
    Nat.mul_div_cancel _ (by positivity), Nat.cast_add, ZMod.natCast_mod]
  simp only [Nat.cast_add]
  ring

end MoulinCores.Run
