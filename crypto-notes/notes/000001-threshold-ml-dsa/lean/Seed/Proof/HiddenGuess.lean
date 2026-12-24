import Seed.Proof.HiddenIdeal
/-! # An early call is a guess

The ideal game reads a secret only once it is known, and a second key only once it is open. So each call of H, and each
capsule key in a record of files, meets the one value that makes it early with chance one over the size of K. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Hide
open Classical Finset Common
open scoped ENNReal
variable {F S U V P K Y α : Type} [Field F] {p : Setup F S U V P}

/-- The draws differ only in secrets that σ does not know and in second keys that σ has not opened. -/
structure Alike (σ : p.State K) (z z' : More p K Y) : Prop where
  key : z'.ω.key = z.ω.key
  pad : z'.ω.pad = z.ω.pad
  part : z'.ω.part = z.ω.part
  coef : z'.ω.coef = z.ω.coef
  seed : z'.ω.seed = z.ω.seed
  freshSeed : z'.ω.freshSeed = z.ω.freshSeed
  freshTail : z'.ω.freshTail = z.ω.freshTail
  second : z'.pad = z.pad
  secret : ∀ n, Known σ n → z'.ω.secret n = z.ω.secret n
  shown : ∀ s v j h, Open σ s v j h → z'.key s v j h = z.key s v j h

theorem Alike.mono {σ σ' : p.State K} {z z' : More p K Y} (a : Alike σ' z z') (g : Grows σ σ') : Alike σ z z' :=
  { a with secret := fun n hn => a.secret n (g.known hn), shown := fun s v j h ho => a.shown s v j h (g.open ho) }

theorem Alike.keyAt {σ : p.State K} {z z' : More p K Y} (a : Alike σ z z') (s : S) (v : V) (j h : F) (κ : K) :
    keyAt z' σ s v j h κ = keyAt z σ s v j h κ := by
  unfold Hide.keyAt
  split_ifs with hk
  · simp only [patch, a.secret _ hk, a.shown s v j h (.inl hk), a.key]
  · rw [a.key]

theorem Alike.answer {σ : p.State K} {z z' : More p K Y} (a : Alike σ z z') (real : Bool) (x : p.Call K) :
    answer real z' σ x = answer real z σ x := by
  have r : SameRows (patch z) (patch z') :=
    ⟨fun s v j h => by rw [truePad_patch, truePad_patch, a.second], a.part, a.coef⟩
  have e1 : (patch z').seed = (patch z).seed := a.seed
  have e2 : (patch z').freshSeed = (patch z).freshSeed := a.freshSeed
  have e3 : (patch z').freshTail = (patch z).freshTail := a.freshTail
  cases x with
  | hashKey s v j h κ => exact a.keyAt s v j h κ
  | hashPad s v j h k =>
    simp only [Hide.answer]
    split_ifs with ho
    · simp only [patch, a.shown s v j h ho, a.second, a.pad]
    · rw [a.pad]
  | vote s v j =>
    funext h
    simp only [Hide.answer]
    refine Option.bind_congr fun D _ => Option.bind_congr fun X _ => ?_
    split_ifs with hv
    · congr 1
      unfold Hide.shown
      cases (if h ≠ 0 ∧ h ∈ X.forged then X.capsule j h else none) with
      | none => exact a.shown s v j h (.inr hv.1)
      | some κ => exact a.keyAt s v j h κ
    · rfl
  | secret n =>
    simp only [Hide.answer, reply]
    split_ifs with hn
    · exact congrArg some (a.secret n hn)
    · rfl
  | hashSeed s u y => simp only [Hide.answer, reply, e1]
  | corrupt => rfl
  | erase => rfl
  | inspect s h => simp only [Hide.answer, reply, r.honest, r.coef, r.part]
  | deal s D => simp only [Hide.answer, reply, r.trueFile]
  | fix s X => simp only [Hide.answer, reply, r.coin, r.column, r.dealt, r.check]
  | tail s v => simp only [Hide.answer, reply, r.point]
  | testSeed s u => simp only [Hide.answer, reply, r.point, e1, e2]
  | testTail s v => simp only [Hide.answer, reply, r.point, e3]

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]

theorem Alike.mem {real : Bool} {xs : List (p.Call K)} {A : Finset (More p K Y)} (hA : Tree.Whole (ideal real) xs A)
    {z z' : More p K Y} (hz : z ∈ A) (a : Alike (after xs) z z') : z' ∈ A :=
  hA z hz z' fun x _ hs => (a.mono (grows hs)).answer real x

/-- A place of the draws under whose writes A is closed has a given value on a share one over the size of G of A. -/
theorem card_eq_le {Ω G : Type} [Fintype Ω] [Fintype G] [Nonempty G] (get : Ω → G) (set : Ω → G → Ω)
    (get_set : ∀ ω g, get (set ω g) = g) (set_get : ∀ ω, set ω (get ω) = ω)
    (set_set : ∀ ω g g', set (set ω g) g' = set ω g') (A : Finset Ω) (hA : ∀ ω ∈ A, ∀ g, set ω g ∈ A) (k : G) :
    (#{ω ∈ A | k = get ω} : ℝ≥0∞) ≤ (Fintype.card G : ℝ≥0∞)⁻¹ * #A := by
  have h := Tree.card_meets_le get set get_set set_get set_set A hA (fun _ => {k}) (fun _ _ _ => rfl) 1
    fun _ _ => (card_singleton k).le
  have h0 : (Fintype.card G : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : {ω ∈ A | k = get ω} = {ω ∈ A | get ω ∈ ({k} : Finset G)} := by ext ω; simp [eq_comm]
  rw [e, mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl h0) (.inl (ENNReal.natCast_ne_top _))]
  simpa using h

variable {real : Bool} {xs : List (p.Call K)} {A : Finset (More p K Y)}
theorem key_guess_le (hA : Tree.Whole (ideal real) xs A) {s : S} {v : V} {j h : F} (ho : ¬ Open (after xs) s v j h)
    (k : K) : (#{z ∈ A | k = z.key s v j h} : ℝ≥0∞) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ * #A := by
  refine card_eq_le (fun z : More p K Y => z.key s v j h) (fun z g => ⟨z.ω, fun s' v' j' h' =>
    if (s', v', j', h') = (s, v, j, h) then g else z.key s' v' j' h', z.pad⟩) (fun z g => if_pos rfl) (fun z => ?_)
    (fun z g g' => ?_) A
    (fun z hz g => Alike.mem hA hz ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩) k
  · congr 1
    funext s' v' j' h'
    split_ifs with e
    · cases e; rfl
    · rfl
  · congr 1
    funext s' v' j' h'
    split_ifs with e
    · rfl
    · exact if_neg e
  · intro s' v' j' h' ho'
    exact if_neg fun e => ho (by cases e; exact ho')

theorem secret_guess_le (hA : Tree.Whole (ideal real) xs A) {n : Name F S P} (hn : ¬ Known (after xs) n) (κ : K) :
    (#{z ∈ A | κ = z.ω.secret n} : ℝ≥0∞) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ * #A :=
  card_eq_le (fun z => z.ω.secret n)
    (fun z g => { z with ω := { z.ω with secret := Function.update z.ω.secret n g } })
    (fun z g => by simp) (fun z => by simp) (fun z g g' => by simp) A
    (fun z hz g => Alike.mem hA hz ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun m hm => Function.update_of_ne (fun e : m = n => hn (e ▸ hm)) .., fun _ _ _ _ _ => rfl⟩) κ

theorem fix_guess_le {N : ℕ} (hN : ∀ s, #(p.committee s) ≤ N) (hA : Tree.Whole (ideal real) xs A) (s : S)
    (X : p.Fix K) : (#{z ∈ A | Early z xs (.fix s X)} : ℝ≥0∞) ≤ N ^ 2 * (Fintype.card K : ℝ≥0∞)⁻¹ * #A := by
  let B : F × F → Finset (More p K Y) := fun y => {z ∈ A | ¬ Known (after xs) (p.name s y.1 y.2) ∧
    X.capsule y.1 y.2 = some (z.ω.secret (p.name s y.1 y.2))}
  have sub : {z ∈ A | Early z xs (.fix s X)} ⊆ (p.committee s ×ˢ p.committee s).biUnion B := fun z hz => by
    obtain ⟨hz, -, -, y, hy, h1, h2⟩ := mem_filter.1 hz
    exact mem_biUnion.2 ⟨y, hy, mem_filter.2 ⟨hz, fun a => h1 ((grows (List.suffix_cons _ xs)).known a), h2⟩⟩
  have one : ∀ y, (#(B y) : ℝ≥0∞) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ * #A := fun y => by
    by_cases hk : Known (after xs) (p.name s y.1 y.2)
    · simp [B, hk]
    · cases hc : X.capsule y.1 y.2 with
      | none => simp [B, hc]
      | some κ => simpa [B, hc, hk] using secret_guess_le hA hk κ
  have c : (#(p.committee s ×ˢ p.committee s) : ℝ≥0∞) ≤ N ^ 2 := by
    rw [card_product, sq]; exact_mod_cast Nat.mul_le_mul (hN s) (hN s)
  calc (#{z ∈ A | Early z xs (.fix s X)} : ℝ≥0∞) ≤ ∑ y ∈ p.committee s ×ˢ p.committee s, (#(B y) : ℝ≥0∞) := by
        exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ #(p.committee s ×ˢ p.committee s) * ((Fintype.card K : ℝ≥0∞)⁻¹ * #A) := by
        rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun y _ => one y
    _ ≤ _ := by rw [mul_assoc]; gcongr

/-- The sessions that hold no record of files. -/
def unfixed (xs : List (p.Call K)) : Finset S := {s | (after xs).fix s = none}
theorem unfixed_sub (x : p.Call K) (xs : List (p.Call K)) : unfixed (x :: xs) ⊆ unfixed xs := fun s hs => by
  simp only [unfixed, mem_filter, mem_univ, true_and] at hs ⊢
  by_contra hn
  obtain ⟨X, hX⟩ := Option.ne_none_iff_exists'.1 hn
  simp [(grows (List.suffix_cons x xs)).fix s X hX] at hs

/-- A run of the ideal game holds an early call with chance (n + card S · N²) over the size of K at most. -/
theorem early_le {N : ℕ} (hN : ∀ s, #(p.committee s) ≤ N) (real : Bool) (𝒜 : p.Adversary K Y α) (n : ℕ)
    (hn : 𝒜.Calls (· matches .hashKey .. | .hashPad ..) n) :
    Tree.prob (ideal real) 𝒜 (fun _ z xs => ¬ NoEarly z xs) ≤
      (n + Fintype.card S * N ^ 2) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
  set ε := (Fintype.card K : ℝ≥0∞)⁻¹
  have main := Tree.hits_le (ideal (p := p) (K := K) (Y := Y) real) Early (fun _ _ => False) (fun xs => #(unfixed xs) * (N ^ 2 * ε))
    (· matches .hashKey .. | .hashPad ..) ε (fun xs x A hA => ?_) (fun xs A hA => by simp) 𝒜 n hn
  · refine le_trans (Tree.prob_mono _ _ fun _ z xs hz => ?_) (main.trans ?_)
    · by_contra hc
      exact hz fun x ys hs he => hc (.inr ⟨x, ys, hs, he⟩)
    · have : (#(unfixed ([] : List (p.Call K))) : ℝ≥0∞) ≤ Fintype.card S := by exact_mod_cast card_le_univ _
      rw [add_mul, add_comm, mul_assoc]
      gcongr
  · have le : (#(unfixed (x :: xs)) : ℝ≥0∞) ≤ #(unfixed xs) := by exact_mod_cast card_le_card (unfixed_sub x xs)
    have pay : (#{z ∈ A | Early z xs x} : ℝ≥0∞) ≤ ε * #A → (#{z ∈ A | Early z xs x} : ℝ≥0∞) +
        #(unfixed (x :: xs)) * (N ^ 2 * ε) * #A ≤ (#(unfixed xs) * (N ^ 2 * ε) + (true.toNat : ℝ≥0∞) * ε) * #A :=
      fun h => by
        rw [add_mul, add_comm, Bool.toNat_true, Nat.cast_one, one_mul]
        gcongr
    have free : (∀ z, ¬ Early z xs x) → (#{z ∈ A | Early z xs x} : ℝ≥0∞) +
        #(unfixed (x :: xs)) * (N ^ 2 * ε) * #A ≤ (#(unfixed xs) * (N ^ 2 * ε) + (false.toNat : ℝ≥0∞) * ε) * #A :=
      fun h => by
        rw [filter_false_of_mem fun z _ => h z]
        simp only [card_empty, Nat.cast_zero, zero_add, Bool.toNat_false, zero_mul, add_zero]
        gcongr
    cases x with
    | hashKey s v j h κ =>
      refine pay ?_
      by_cases hk : Known (after (.hashKey s v j h κ :: xs)) (p.name s j h)
      · simp [Early, hk]
      · simpa [Early, hk] using secret_guess_le hA (fun a => hk ((grows (List.suffix_cons _ xs)).known a)) κ
    | hashPad s v j h k =>
      refine pay ?_
      by_cases hk : Open (after (.hashPad s v j h k :: xs)) s v j h
      · simp [Early, hk]
      · simpa [Early, hk] using key_guess_le hA (fun a => hk ((grows (List.suffix_cons _ xs)).open a)) k
    | fix s X =>
      by_cases hc : (after xs).fix s = none ∧ (after (.fix s X :: xs)).fix s = some X
      · have lt : #(unfixed (.fix s X :: xs)) + 1 ≤ #(unfixed xs) := card_lt_card
          ⟨unfixed_sub _ xs, fun a => by simpa [unfixed, hc.2] using a (show s ∈ unfixed xs by simp [unfixed, hc.1])⟩
        have lt' : (#(unfixed (.fix s X :: xs)) : ℝ≥0∞) + 1 ≤ #(unfixed xs) := by exact_mod_cast lt
        calc _ ≤ N ^ 2 * ε * #A + #(unfixed (.fix s X :: xs)) * (N ^ 2 * ε) * #A := by
              gcongr; exact fix_guess_le hN hA s X
          _ = (#(unfixed (.fix s X :: xs)) + 1) * (N ^ 2 * ε) * #A := by ring
          _ ≤ #(unfixed xs) * (N ^ 2 * ε) * #A := by gcongr
          _ ≤ _ := by gcongr; exact le_self_add
      · exact free fun z a => hc ⟨a.1, a.2.1⟩
    | _ => exact free fun _ => not_false
end Seed.Setup.Hide
