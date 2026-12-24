import Glaze.Links.Proof.Stored
import Glaze.Links.Proof.Figures
import Glaze.Lasting.Witness.Columns

/-! # Plays on many links, and controls

One pair is enough. A prover that tests its links in turn makes columns known on some link, and it gains a factor that one
link does not give. The bound on the choice of columns fails if the link is named after the fresh value shows. -/

noncomputable section

namespace Glaze.Links.Witness

open Finset Glaze.Lasting
open scoped Classical

/-! ## Chances -/

theorem chance_all {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (E : ι → α → Prop) :
    chance (fun x : ι → α => ∀ l, E l (x l)) = ∏ l, chance (E l) := by
  unfold chance
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, ← Nat.cast_prod, ← Fintype.card_piFinset]
  congr 3
  ext x
  simp

theorem chance_split {α : Type} [Fintype α] (E E' : α → Prop) :
    chance E = chance (fun x => E x ∧ E' x) + chance fun x => E x ∧ ¬ E' x := by
  simp only [chance_eq, ← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun x _ => by by_cases h : E x <;> by_cases h' : E' x <;> simp [ind, h, h']

theorem chance_sure {α : Type} [Fintype α] [Nonempty α] {E : α → Prop} (h : ∀ x, E x) : chance E = 1 := by
  rw [chance_eq, sum_congr rfl fun x _ => ind_pos (h x), sum_const, card_univ, nsmul_eq_mul, mul_one,
    div_self (by exact_mod_cast Fintype.card_ne_zero)]

theorem chance_compl {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) : chance (fun x => ¬ E x) = 1 - chance E := by
  have := chance_split (fun _ : α => True) E
  simp only [true_and] at this
  rw [chance_sure fun _ => trivial] at this
  linarith

theorem chance_pair {α β : Type} [Fintype α] [Fintype β] (E : α × β → Prop) :
    chance E = (∑ y, chance fun x => E (x, y)) / Fintype.card β := by
  simp only [chance_eq]
  rw [Fintype.sum_prod_type_right, Fintype.card_prod, Nat.cast_mul, ← sum_div, div_div]

theorem chance_mem {α : Type} [Fintype α] (A : Finset α) : chance (· ∈ A) = A.card / Fintype.card α := by
  unfold chance
  congr 3
  ext
  simp

theorem chance_involutive {α : Type} [Fintype α] {e : α → α} (he : Function.Involutive e) (E : α → Prop) :
    chance (fun x => E (e x)) = chance E := by
  simp only [chance_eq]
  rw [he.bijective.sum_comp fun x => ind (E x)]

variable {q n b : ℕ}

/-- The chance that some link passes a test on the sets `A`. -/
theorem chance_some (A : Fin n → Finset (Fin (2 ^ b))) : chance (fun Δ : Digits 1 1 q n b => ∃ p, ∀ c, Δ p c ∈ A c) =
    1 - (1 - ∏ c, ((A c).card / 2 ^ b : ℝ)) ^ q := by
  have e := chance_compl fun Δ : Digits 1 1 q n b => ∀ p, ¬ ∀ c, Δ p c ∈ A c
  have e1 := chance_compl fun x : Fin n → Fin (2 ^ b) => ∀ c, x c ∈ A c
  rw [chance_all fun c x => x ∈ A c] at e1
  rw [chance_all fun _ (x : Fin n → Fin (2 ^ b)) => ¬ ∀ c, x c ∈ A c, e1] at e
  simp only [chance_mem, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin, one_mul, Nat.cast_pow,
    Nat.cast_ofNat] at e
  rw [← e]
  congr 1
  ext Δ
  simp only [not_forall_not]

theorem mem_known {Pair Col Digit : Type} [Fintype Col] {s : State Pair Col Digit} {p : Pair} {c : Col} :
    c ∈ s.known p ↔ (s.fits p c).card = 1 := by simp [State.known]

theorem onPass_ne {Pair Col Digit : Type} (s : State Pair Col Digit) (t : Test Pair Col Digit) {p : Pair} (h : p ≠ t.pair) :
    (onPass s t).fits p = s.fits p := Function.update_of_ne h ..

/-- One set of digits at one column, and all digits at the others. -/
def only (c₀ : Fin n) (X : Finset (Fin (2 ^ b))) (c : Fin n) : Finset (Fin (2 ^ b)) := if c = c₀ then X else univ

theorem mem_only {c₀ : Fin n} {X : Finset (Fin (2 ^ b))} {x : Fin n → Fin (2 ^ b)} : (∀ c, x c ∈ only c₀ X c) ↔ x c₀ ∈ X :=
  ⟨fun h => by simpa [only] using h c₀, fun h c => by by_cases e : c = c₀ <;> simp [only, e, h]⟩

theorem chance_only (c₀ : Fin n) (X : Finset (Fin (2 ^ b))) :
    chance (fun Δ : Digits 1 1 q n b => ∃ p, ∀ c, Δ p c ∈ only c₀ X c) = 1 - (1 - X.card / 2 ^ b : ℝ) ^ q := by
  rw [chance_some, prod_eq_single c₀ (fun c _ e => by simp [only, e]) fun e => absurd (mem_univ _) e, only, if_pos rfl]

theorem card_ne_one {α : Type} {g : Finset α} {x y : α} (h : x ≠ y) (hx : x ∈ g) (hy : y ∈ g) : g.card ≠ 1 :=
  fun e => h (card_le_one.1 e.le x hx y hy)

/-! ## A sweep over the links -/

variable [NeZero q]

/-- The link with a given number. -/
def link (q : ℕ) [NeZero q] (i : ℕ) : Link 1 1 q := (0, 0, Fin.ofNat q i)

theorem link_val (p : Link 1 1 q) : link q p.2.2.val = p :=
  Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) (Fin.ext (Nat.mod_eq_of_lt p.2.2.2)))

theorem val_link {i : ℕ} (h : i < q) : (link q i).2.2.val = i := Nat.mod_eq_of_lt h

/-- Test number `i` names the sets `A` on link number `i`. -/
def sweep (q : ℕ) [NeZero q] (A : Fin n → Finset (Fin (2 ^ b))) (h : List Bool) : Test (Link 1 1 q) (Fin n) (Fin (2 ^ b)) :=
  ⟨link q h.length, A⟩

/-- The verdicts of a sweep. -/
def swept (P : ℕ → Prop) : ℕ → List Bool
  | 0 => []
  | t + 1 => decide (P t) :: swept P t

/-- The number of the last link that passed. -/
def lastPass : List Bool → ℕ
  | [] => 0
  | true :: h => h.length
  | false :: h => lastPass h

theorem length_swept (P : ℕ → Prop) (t : ℕ) : (swept P t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [swept, ih]

theorem swept_spec (P : ℕ → Prop) (t : ℕ) : ((∃ i < t, P i) → true ∈ swept P t) ∧
    (true ∈ swept P t → lastPass (swept P t) < t ∧ P (lastPass (swept P t))) := by
  induction t with
  | zero => simp [swept]
  | succ t ih =>
    by_cases h : P t
    · simp [swept, h, lastPass, length_swept]
    · simp only [swept, h, decide_false, List.mem_cons, Bool.true_eq_false, false_or, lastPass]
      refine ⟨fun ⟨i, hi, e⟩ => ih.1 ⟨i, lt_of_le_of_ne (by omega) fun e' => h (e' ▸ e), e⟩, fun e => ⟨?_, (ih.2 e).2⟩⟩
      exact (ih.2 e).1.trans (Nat.lt_succ_self t)

theorem sweep_state (A : Fin n → Finset (Fin (2 ^ b))) (Δ : Digits 1 1 q n b) {t : ℕ} (ht : t ≤ q) :
    (play (sweep q A) Δ start t).verdicts = swept (fun i => ∀ c, Δ (link q i) c ∈ A c) t ∧
    ∀ p, (p ∈ (play (sweep q A) Δ start t).marked → p.2.2.val < t ∧ ¬ ∀ c, Δ p c ∈ A c) ∧
      ∀ c x, x ∈ (play (sweep q A) Δ start t).fits p c ↔ (p.2.2.val < t ∧ (∀ c, Δ p c ∈ A c) → x ∈ A c) := by
  induction t with
  | zero => exact ⟨rfl, fun p => ⟨False.elim, fun c x => by simp [play, start]⟩⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [play, Function.iterate_succ_apply']
    change (step _ Δ (play (sweep q A) Δ start t)).verdicts = _ ∧ ∀ p, (p ∈ (step _ Δ (play (sweep q A) Δ start t)).marked → _) ∧
      ∀ c x, x ∈ (step _ Δ (play (sweep q A) Δ start t)).fits p c ↔ _
    generalize play (sweep q A) Δ start t = s at h1 h2
    have e : sweep q A s.verdicts = ⟨link q t, A⟩ := by rw [sweep, h1, length_swept]
    have v : (link q t).2.2.val = t := val_link (by omega)
    have same : ∀ p : Link 1 1 q, p ≠ link q t → (p.2.2.val < t + 1 ↔ p.2.2.val < t) := fun p hp =>
      ⟨fun h => lt_of_le_of_ne (by omega) fun e' => hp (by rw [← e', link_val]), fun h => by omega⟩
    have free : (sweep q A s.verdicts).pair ∉ s.marked := fun h => by
      rw [e] at h
      exact absurd ((h2 _).1 h).1 (by rw [v]; omega)
    by_cases pass : ∀ c, Δ (link q t) c ∈ A c
    · rw [step_pass _ free (by rw [e]; exact pass), e]
      refine ⟨by simp [onPass, swept, h1, pass], fun p => ⟨fun h => ⟨((h2 p).1 h).1.trans (Nat.lt_succ_self t), ((h2 p).1 h).2⟩,
        fun c x => ?_⟩⟩
      by_cases hp : p = link q t
      · subst hp
        refine (Lasting.Witness.mem_onPass s ⟨link q t, A⟩ c x).trans ?_
        simp [(h2 _).2, v, pass]
      · rw [same p hp, ← (h2 p).2, onPass_ne s ⟨link q t, A⟩ hp]
    · rw [step_fail _ free (by rw [e]; exact pass), e]
      refine ⟨by simp only [onFail, swept, h1, pass, decide_false], fun p => ⟨fun h => ?_, fun c x => ?_⟩⟩
      · rcases h with rfl | h
        · exact ⟨by rw [v]; omega, pass⟩
        · exact ⟨((h2 p).1 h).1.trans (Nat.lt_succ_self t), ((h2 p).1 h).2⟩
      · refine ((h2 p).2 c x).trans ?_
        by_cases hp : p = link q t
        · subst hp
          simp only [pass, and_false]
        · rw [same p hp]

/-- After a whole sweep a link that passed has not ended, and just the sets of the sweep fit. -/
theorem sweep_passed (A : Fin n → Finset (Fin (2 ^ b))) (Δ : Digits 1 1 q n b) {p : Link 1 1 q} (h : ∀ c, Δ p c ∈ A c) :
    p ∉ (play (sweep q A) Δ start q).marked ∧ (play (sweep q A) Δ start q).fits p = A :=
  ⟨fun e => (((sweep_state A Δ le_rfl).2 p).1 e).2 h, funext fun c => Finset.ext fun x =>
    (((sweep_state A Δ le_rfl).2 p).2 c x).trans ⟨fun e => e ⟨p.2.2.2, h⟩, fun e _ => e⟩⟩

/-- A prover that guesses `g` digits on each link in turn makes them known on some link with chance at least
`1 - (1 - 2^(-g b))^q`, where the bound is `q 2^(-g b)`. -/
theorem many_known_met {q n b g : ℕ} [NeZero q] (hg : g ≤ n) : ∃ σ : List Bool → Test (Link 1 1 q) (Fin n) (Fin (2 ^ b)),
    1 - (1 - 1 / 2 ^ (g * b) : ℝ) ^ q ≤ chance fun Δ : Digits 1 1 q n b =>
      ∃ t p, p ∉ (play σ Δ start t).marked ∧ g ≤ ((play σ Δ start t).known p).card := by
  obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := g) (by simpa using hg)
  let A : Fin n → Finset (Fin (2 ^ b)) := fun c => if c ∈ J then {0} else univ
  refine ⟨sweep q A, le_trans (le_of_eq ?_) (chance_mono' (E := fun Δ => ∃ p, ∀ c, Δ p c ∈ A c) fun Δ ⟨p, h⟩ =>
    ⟨q, p, (sweep_passed A Δ h).1, hJ ▸ card_le_card fun c hc => ?_⟩)⟩
  · rw [chance_some, ← prod_mul_prod_compl J, prod_congr rfl (g := fun _ => (1 / 2 ^ b : ℝ)) fun c hc => by simp [A, hc],
      prod_eq_one (s := Jᶜ) fun c hc => by simp [A, mem_compl.1 hc], prod_const, hJ, mul_one, one_div_pow, ← pow_mul, mul_comm b]
  · rw [mem_known, (sweep_passed A Δ h).2]
    simp [A, hc]

/-! ## The choice of links and columns -/

/-- The event of `ManyClaim`. -/
def Pins {V f q n b : ℕ} {Fresh : Type} (σ : List Bool → Test (Link V f q) (Fin n) (Fin (2 ^ b))) (t₀ : ℕ) (v : List Bool → Fin V)
    (S : List Bool → Finset (Fin f)) (pin : List Bool → Fin f → Fin q) (B : List Bool → (Fin f → Finset (Fin n)) → Fresh → Prop)
    (τ : Fresh → List Bool → Test (Link V f q) (Fin n) (Fin (2 ^ b))) (ω : Digits V f q n b × Fresh) : Prop :=
  let s₀ := play σ ω.1 start t₀
  let h := s₀.verdicts
  ∃ t, let s := play (τ ω.2) ω.1 s₀ t
    (∀ j ∈ S h, (v h, j, pin h j) ∉ s.marked) ∧ B h (fun j => if j ∈ S h then s.known (v h, j, pin h j) else ∅) ω.2

theorem pins_le {V f q n b : ℕ} {Fresh : Type} [Fintype Fresh] {ε : ℝ} {σ : List Bool → Test (Link V f q) (Fin n) (Fin (2 ^ b))} {t₀ : ℕ}
    {v : List Bool → Fin V} {S : List Bool → Finset (Fin f)} {pin : List Bool → Fin f → Fin q}
    {B : List Bool → (Fin f → Finset (Fin n)) → Fresh → Prop} {τ : Fresh → List Bool → Test (Link V f q) (Fin n) (Fin (2 ^ b))}
    (hb : 1 ≤ b) (hB : ∀ h J, chance (B h J) ≤ ε) : chance (Pins σ t₀ v S pin B τ) ≤ phiMany V f q n b * ε :=
  manyClaim V f q n b Fresh ε σ t₀ v S pin B τ hb hB

/-- The event of a family on a fresh bit: the bit says whether the family is empty. -/
def Bit {H : Type} (_ : H) (J : Fin 1 → Finset (Fin n)) (x : Bool) : Prop := J 0 = ∅ ↔ x = false

theorem chance_bit {H : Type} (h : H) (J : Fin 1 → Finset (Fin n)) : chance (Bit h J) ≤ 1 / 2 := by
  rw [chance_eq, Fintype.sum_bool]
  by_cases e : J 0 = ∅ <;> simp [Bit, ind, e]

/-- The play that narrows the column `c₀` to two digits on each link in turn, names the last link that passed, if any, and
guesses one of the two digits if the fresh bit asks for a known column. -/
def Narrows (q : ℕ) [NeZero q] (c₀ : Fin n) (d₀ d₁ : Fin (2 ^ b)) : Digits 1 1 q n b × Bool → Prop :=
  Pins (sweep q (only c₀ {d₀, d₁})) q (fun _ => 0) (fun h => if true ∈ h then univ else ∅) (fun h _ => Fin.ofNat q (lastPass h)) Bit
    fun _ h => ⟨link q (lastPass h), only c₀ {d₀}⟩

theorem narrows_ge (c₀ : Fin n) {d₀ d₁ : Fin (2 ^ b)} (ne : d₀ ≠ d₁) :
    (1 + (1 - (1 - 2 / 2 ^ b : ℝ) ^ q) / 2) * (1 / 2) ≤ chance (Narrows q c₀ d₀ d₁) := by
  let A := only c₀ ({d₀, d₁} : Finset (Fin (2 ^ b)))
  let P := fun (Δ : Digits 1 1 q n b) i => ∀ c, Δ (link q i) c ∈ A c
  let W := fun Δ : Digits 1 1 q n b => true ∈ swept (P Δ) q
  let x := fun Δ : Digits 1 1 q n b => Δ (link q (lastPass (swept (P Δ) q))) c₀
  have view : ∀ Δ : Digits 1 1 q n b, (play (sweep q A) Δ start q).verdicts = swept (P Δ) q := fun Δ => (sweep_state A Δ le_rfl).1
  have passed : ∀ Δ : Digits 1 1 q n b, true ∈ (play (sweep q A) Δ start q).verdicts →
      link q (lastPass (play (sweep q A) Δ start q).verdicts) ∉ (play (sweep q A) Δ start q).marked ∧
      (play (sweep q A) Δ start q).fits (link q (lastPass (play (sweep q A) Δ start q).verdicts)) = A := fun Δ h => by
    rw [view] at h ⊢
    exact sweep_passed A Δ ((swept_spec (P Δ) q).2 h).2
  have no : ∀ Δ, Narrows q c₀ d₀ d₁ (Δ, false) := fun Δ => by
    have hp := passed Δ
    unfold Narrows Pins Bit
    dsimp only
    generalize play (sweep q A) Δ start q = s at hp
    by_cases h : true ∈ s.verdicts
    · refine ⟨0, fun j _ => ?_, iff_of_true ?_ rfl⟩
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        exact (hp h).1
      · rw [if_pos (by simp [h])]
        refine eq_empty_of_forall_notMem fun c hc => ?_
        have := mem_known.1 hc
        change (s.fits (link q (lastPass s.verdicts)) c).card = 1 at this
        rw [(hp h).2] at this
        exact card_ne_one ne (by by_cases e : c = c₀ <;> simp [A, only, e]) (by by_cases e : c = c₀ <;> simp [A, only, e]) this
    · exact ⟨0, by simp [h], by simp [h]⟩
  have yes : ∀ Δ, W Δ ∧ x Δ = d₀ → Narrows q c₀ d₀ d₁ (Δ, true) := fun Δ ⟨h, hx⟩ => by
    have hp := passed Δ
    simp only [W, x, ← view] at h hx
    unfold Narrows Pins Bit
    dsimp only
    generalize play (sweep q A) Δ start q = s at hp h hx
    have e : play (fun h => ⟨link q (lastPass h), only c₀ {d₀}⟩) Δ s 1 = onPass s ⟨link q (lastPass s.verdicts), only c₀ {d₀}⟩ :=
      step_pass (fun h => ⟨link q (lastPass h), only c₀ {d₀}⟩) (hp h).1 (mem_only.2 (mem_singleton.2 hx))
    refine ⟨1, fun j _ => ?_, iff_of_false ?_ (by simp)⟩
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      rw [e]
      exact (hp h).1
    · rw [if_pos (by simp [h]), e]
      refine ne_empty_of_mem (a := c₀) (mem_known.2 (card_eq_one.2 ⟨d₀, Finset.ext fun y => ?_⟩))
      refine (Lasting.Witness.mem_onPass _ ⟨link q _, only c₀ {d₀}⟩ c₀ y).trans ?_
      rw [(hp h).2]
      simp only [A, only, if_true, mem_singleton, mem_insert]
      tauto
  have half : chance W ≤ 2 * chance fun Δ => W Δ ∧ x Δ = d₀ := by
    let e := fun (Δ : Digits 1 1 q n b) p c => Equiv.swap d₀ d₁ (Δ p c)
    have he : Function.Involutive e := fun Δ => funext fun p => funext fun c => Equiv.swap_apply_self _ _ _
    have eP : ∀ Δ, P (e Δ) = P Δ := fun Δ => funext fun i => propext (by
      simp only [P, A, mem_only, e, mem_insert, mem_singleton, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      exact or_comm)
    rw [chance_split W fun Δ => x Δ = d₀, two_mul]
    refine add_le_add_right (le_trans (chance_mono' fun Δ ⟨h, hx⟩ => ?_) (chance_involutive he fun Δ => W Δ ∧ x Δ = d₀).le) _
    have := mem_only.1 ((swept_spec (P Δ) q).2 h).2
    simp only [W, x, eP, e, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    exact ⟨h, mem_singleton.1 ((mem_insert.1 this).resolve_left hx)⟩
  have some : 1 - (1 - 2 / 2 ^ b : ℝ) ^ q ≤ chance W := by
    have := chance_only (q := q) c₀ ({d₀, d₁} : Finset (Fin (2 ^ b)))
    rw [card_pair ne, Nat.cast_ofNat] at this
    rw [← this]
    exact chance_mono' fun Δ ⟨p, h⟩ => (swept_spec (P Δ) q).1 ⟨p.2.2.val, p.2.2.2, by simpa only [P, link_val] using h⟩
  have := chance_mono' yes
  rw [chance_pair, Fintype.sum_bool, chance_sure no, Fintype.card_bool, Nat.cast_ofNat]
  linarith

theorem narrows_le (hb : 1 ≤ b) (c₀ : Fin n) (d₀ d₁ : Fin (2 ^ b)) : chance (Narrows q c₀ d₀ d₁) ≤ phiMany 1 1 q n b * (1 / 2) :=
  pins_le hb chance_bit

theorem miss_two : (1 - 2 / 2 ^ 11 : ℝ) ^ 2 ^ 10 < 2 / 5 := by
  have := (Rat.cast_lt (K := ℝ)).2 (show (1 - 2 / 2 ^ 11 : ℚ) ^ 2 ^ 10 < 2 / 5 by decide +kernel)
  push_cast at this
  exact this

/-- Growth is real. On 31 columns of 11 bits and `2^10` links, with events of chance `ε = 1/2`, the play that narrows one column to
two digits wins with over `1.3 ε`. The factor for one link is under `1.3`, and the bound for `2^10` links holds. -/
theorem growth_real : (∀ (h : List Bool) (J : Fin 1 → Finset (Fin 31)), chance (Bit h J) ≤ 1 / 2) ∧
    1.3 * (1 / 2) < chance (Narrows (n := 31) (b := 11) (2 ^ 10) 0 0 1) ∧ phiMany 1 1 1 31 11 < 1.3 ∧
    chance (Narrows (n := 31) (b := 11) (2 ^ 10) 0 0 1) ≤ phiMany 1 1 (2 ^ 10) 31 11 * (1 / 2) := by
  refine ⟨chance_bit, lt_of_lt_of_le ?_ (narrows_ge 0 (by decide)), ?_, narrows_le (by norm_num) _ _ _⟩
  · have := miss_two
    generalize (1 - 2 / 2 ^ 11 : ℝ) ^ 2 ^ 10 = y at this ⊢
    linarith
  · rw [manyFigures.1]
    norm_num [theta]

/-- The event of `ManyClaim`, if the links are named at the end and not before the fresh value shows. -/
def PinsLate {V f q n b : ℕ} {Fresh : Type} (σ : List Bool → Test (Link V f q) (Fin n) (Fin (2 ^ b))) (t₀ : ℕ) (v : List Bool → Fin V)
    (S : List Bool → Finset (Fin f)) (B : List Bool → (Fin f → Finset (Fin n)) → Fresh → Prop)
    (τ : Fresh → List Bool → Test (Link V f q) (Fin n) (Fin (2 ^ b))) (ω : Digits V f q n b × Fresh) : Prop :=
  let s₀ := play σ ω.1 start t₀
  let h := s₀.verdicts
  ∃ (t : ℕ) (pin : Fin f → Fin q), let s := play (τ ω.2) ω.1 s₀ t
    (∀ j ∈ S h, (v h, j, pin j) ∉ s.marked) ∧ B h (fun j => if j ∈ S h then s.known (v h, j, pin j) else ∅) ω.2

theorem late_ge [NeZero n] {d₀ d₁ : Fin (2 ^ b)} (ne : d₀ ≠ d₁) : 1 - (1 - 1 / 2 ^ b : ℝ) ^ q ≤
    chance (PinsLate (sweep q fun _ => univ) 0 (fun _ => 0) (fun _ => univ) (fun _ J (x : Fin n) => J 0 = {x})
      fun x => sweep q (only x {d₀})) := by
  rw [chance_pair, le_div_iff₀ (by exact_mod_cast Fintype.card_pos), mul_comm, ← nsmul_eq_mul, ← card_univ]
  refine card_nsmul_le_sum _ _ _ fun x _ => ?_
  have := chance_only (q := q) x ({d₀} : Finset (Fin (2 ^ b)))
  rw [card_singleton, Nat.cast_one] at this
  rw [← this]
  refine chance_mono' fun Δ ⟨p, h⟩ => ⟨q, fun _ => p.2.2, ?_⟩
  obtain ⟨h1, h2⟩ := sweep_passed _ Δ h
  have e : ∀ j : Fin 1, ((0, j, p.2.2) : Link 1 1 q) = p := fun j =>
    Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) rfl)
  refine ⟨fun j _ => (e j).symm ▸ h1, (if_pos (mem_univ _)).trans ?_⟩
  change (play (sweep q (only x {d₀})) Δ start q).known (0, 0, p.2.2) = {x}
  ext c
  rw [e, mem_known, h2]
  by_cases hc : c = x
  · simp [only, hc]
  · simp only [only, hc, if_false, mem_singleton, iff_false]
    exact card_ne_one ne (mem_univ _) (mem_univ _)

/-- Control: links that are named late. On 31 columns of 11 bits and `2^20` links let the fresh value be a column, and the event of
a family that it is just this column, with chance `ε = 1/31`. A prover that guesses its digit on each link in turn wins with
over `φ_q ε`. -/
theorem late_pin :
    let B := fun (_ : List Bool) (J : Fin 1 → Finset (Fin 31)) (x : Fin 31) => J 0 = {x}
    (∀ h J, chance (B h J) ≤ 1 / 31) ∧ phiMany 1 1 (2 ^ 20) 31 11 * (1 / 31) <
      chance (PinsLate (b := 11) (sweep (2 ^ 20) fun _ => univ) 0 (fun _ => 0) (fun _ => univ) B fun x => sweep (2 ^ 20) (only x {0})) := by
  intro B
  refine ⟨fun h J => ?_, lt_of_lt_of_le ?_ (late_ge (d₁ := 1) (by decide))⟩
  · rw [chance, Fintype.card_fin]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rw [Nat.cast_le_one]
    refine card_le_one.2 fun x hx y hy => ?_
    simp only [mem_filter, B] at hx hy
    exact singleton_injective (hx.2.symm.trans hy.2)
  · have h1 := (Rat.cast_lt (K := ℝ)).2 (show (1 - 1 / 2 ^ 11 : ℚ) ^ 2 ^ 11 < 2 / 5 by decide +kernel)
    have h2 := (Rat.cast_lt (K := ℝ)).2 (show phiRat 1 1 (2 ^ 20) 31 0 1 < 3 by decide +kernel)
    have h3 : (1 - 1 / 2 ^ 11 : ℝ) ^ 2 ^ 20 ≤ (1 - 1 / 2 ^ 11) ^ 2 ^ 11 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    rw [Rat.cast_ofNat] at h2
    push_cast at h1
    replace h3 := h3.trans_lt h1
    clear h1
    rw [phiMany_eq, phiLost_eq _ _ _ 1 (by decide +kernel)]
    generalize (1 - 1 / 2 ^ 11 : ℝ) ^ 2 ^ 20 = y at h3 ⊢
    generalize (phiRat 1 1 (2 ^ 20) 31 0 1 : ℝ) = z at h2 ⊢
    linarith

/-! ## Links with lost marks -/

/-- The event of `Choice`. -/
def Picks {V f q n b : ℕ} {Fresh : Type} (R : Finset (Fin n) → Finset (Fin n) → Prop) (F : ℕ) (σ : Plan V f q n b) (t₀ : ℕ)
    (v : List (Shown n) → Fin V) (S : List (Shown n) → Finset (Fin f)) (pin : List (Shown n) → Fin f → Fin q)
    (B : List (Shown n) → (Fin f → Finset (Fin n)) → Fresh → Prop) (τ : Fresh → Plan V f q n b) (ω : Digits V f q n b × Fresh) : Prop :=
  let s₀ := Book.play F σ ω.1 Book.start t₀
  let h := s₀.view
  ∃ t J, let s := Book.play F (τ ω.2) ω.1 s₀ t
    (∀ j ∈ S h, s.fails (v h, j, pin h j) ≤ F ∧ R (J j) (s.known (v h, j, pin h j))) ∧ (∀ j ∉ S h, J j = ∅) ∧ B h J ω.2

theorem picks_le {V f q n b F : ℕ} {Fresh : Type} [Fintype Fresh] {ε : ℝ} {σ : Plan V f q n b} {t₀ : ℕ} {v : List (Shown n) → Fin V}
    {S : List (Shown n) → Finset (Fin f)} {pin : List (Shown n) → Fin f → Fin q}
    {B : List (Shown n) → (Fin f → Finset (Fin n)) → Fresh → Prop} {τ : Fresh → Plan V f q n b} (hb : 2 * (2 * F + 1) < 2 ^ b)
    (hB : ∀ h J, chance (B h J) ≤ ε) : chance (Picks (· = ·) F σ t₀ v S pin B τ) ≤ phiLost V f q n b F * ε :=
  lostLinksClaim V f q n b F hb Fresh ε σ t₀ v S pin B τ hB

/-- Early test number `i` names the sets `A` on link number `i`. -/
def sweepEarly (q : ℕ) [NeZero q] (A : Fin n → Finset (Fin (2 ^ b))) : Plan 1 1 q n b := fun h => ⟨link q h.length, False, A, False.elim⟩

/-- The number of the last test that passed. -/
def lastTop : List (Shown n) → ℕ
  | [] => 0
  | r :: h => if r = some ⊤ then h.length else lastTop h

/-- A late guess of the digit `d` at the column `c₀` of the link `p`. -/
def guessAt (p : Link 1 1 q) (c₀ : Fin n) (d : Fin (2 ^ b)) : Probe (Link 1 1 q) (Fin (2 ^ b)) n :=
  ⟨p, True, only c₀ {d}, fun _ c => by by_cases e : c = c₀ <;> simp [only, e]⟩

theorem top_iff {A : Fin n → Finset (Fin (2 ^ b))} {x : Fin n → Fin (2 ^ b)} : firstMiss A x = ⊤ ↔ ∀ c, x c ∈ A c :=
  ⟨fun h c => mem_of_lt_firstMiss (h ▸ WithTop.coe_lt_top c), fun h => firstMiss_eq (fun c _ => h c) fun _ e => absurd e (by simp)⟩

theorem early_state (F : ℕ) (A : Fin n → Finset (Fin (2 ^ b))) (Δ : Digits 1 1 q n b) {t : ℕ} (ht : t ≤ q) :
    let s := Book.play F (sweepEarly q A) Δ Book.start t
    s.view.length = t ∧ s.stored = ∅ ∧ (∀ p, t ≤ p.2.2.val → s.fails p = 0 ∧ ∀ c x, x ∈ s.fits p c) ∧
    (∀ p, p.2.2.val < t → (∀ c, Δ p c ∈ A c) → some ⊤ ∈ s.view) ∧
    (some ⊤ ∈ s.view → lastTop s.view < t ∧ s.fails (link q (lastTop s.view)) = 0 ∧ s.fits (link q (lastTop s.view)) = A) := by
  induction t with
  | zero => exact ⟨rfl, rfl, fun _ _ => ⟨rfl, fun _ _ => mem_univ _⟩, fun _ h => absurd h (Nat.not_lt_zero _), fun h => nomatch h⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by omega)
    rw [Book.play_succ]
    generalize Book.play F (sweepEarly q A) Δ Book.start t = s at h1 h2 h3 h4 h5
    have e : sweepEarly q A s.view = ⟨link q t, False, A, False.elim⟩ := by rw [sweepEarly, h1]
    have v : (link q t).2.2.val = t := val_link (by omega)
    obtain ⟨f0, all⟩ := h3 (link q t) v.ge
    rw [Book.step_taken _ _ (by rw [e]; simp [Book.Refuses, f0, h2]), e]
    generalize hr : firstMiss A (Δ (link q t)) = r
    refine ⟨congrArg (· + 1) h1, (if_neg not_false).trans h2, fun p hp => ?_, fun p hp pass => ?_, fun top => ?_⟩
    · have ne : p ≠ link q t := fun e' => by rw [e', v] at hp; omega
      rw [Book.fails_ne _ _ ne, Book.fits_ne _ _ ne]
      exact h3 p (by omega)
    · by_cases e' : p.2.2.val = t
      · rw [← e', link_val, top_iff.2 pass] at hr
        exact hr ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h4 p (by omega) pass)
    · by_cases e' : r = ⊤
      · subst e'
        have : lastTop (some ⊤ :: s.view) = t := (if_pos rfl).trans h1
        change lastTop (some ⊤ :: s.view) < _ ∧ Book.fails _ (link q (lastTop (some ⊤ :: s.view))) = 0 ∧
          Book.fits _ (link q (lastTop (some ⊤ :: s.view))) = A
        rw [this]
        refine ⟨Nat.lt_succ_self t, (Book.fails_self _ ⊤).trans ((if_pos rfl).trans f0), (Book.fits_self _ ⊤).trans ?_⟩
        exact funext fun c => Finset.ext fun x => by simp [narrow, all c x]
      · have : lastTop (some r :: s.view) = lastTop s.view := if_neg (by simpa using e')
        obtain ⟨k1, k2, k3⟩ := h5 ((List.mem_cons.1 top).resolve_left (by simpa using Ne.symm e'))
        have ne : link q (lastTop s.view) ≠ link q t := fun e'' => by
          have := val_link (q := q) (i := lastTop s.view) (by omega)
          rw [e'', v] at this
          omega
        change lastTop (some r :: s.view) < _ ∧ Book.fails _ (link q (lastTop (some r :: s.view))) = 0 ∧
          Book.fits _ (link q (lastTop (some r :: s.view))) = A
        rw [this, Book.fails_ne _ _ ne, Book.fits_ne _ _ ne]
        exact ⟨by omega, k2, k3⟩

/-- A right guess on a link that has not ended makes the column known. -/
theorem guess_right {q F : ℕ} {s : Book (Link 1 1 q) (Fin (2 ^ b)) n} {Δ : Digits 1 1 q n b} (fit : s.Fits Δ) (p : Link 1 1 q) (c₀ : Fin n) :
    (s.next F (guessAt p c₀ (Δ p c₀)) ⊤).fails p = s.fails p ∧ c₀ ∈ (s.next F (guessAt p c₀ (Δ p c₀)) ⊤).known p := by
  refine ⟨(Book.fails_self _ ⊤).trans (if_pos rfl), mem_filter.2 ⟨mem_univ _, card_eq_one.2 ⟨Δ p c₀, Finset.ext fun y => ?_⟩⟩⟩
  rw [show (s.next F (guessAt p c₀ (Δ p c₀)) ⊤).fits p = _ from Book.fits_self _ ⊤]
  simp only [narrow, WithTop.coe_lt_top, if_true, mem_inter, guessAt, only, mem_singleton, and_iff_right_iff_imp]
  exact fun e => e ▸ fit p c₀

/-- The play that narrows the column `c₀` to two digits by an early test on each link in turn, names the last link that passed,
if any, and guesses both digits in turn by late tests if the fresh bit asks for a known column. -/
def NarrowsLost (q : ℕ) [NeZero q] (F : ℕ) (c₀ : Fin n) (d₀ d₁ : Fin (2 ^ b)) : Digits 1 1 q n b × Bool → Prop :=
  Picks (· = ·) F (sweepEarly q (only c₀ {d₀, d₁})) q (fun _ => 0) (fun h => if some ⊤ ∈ h then univ else ∅)
    (fun h _ => Fin.ofNat q (lastTop h)) Bit fun _ h => guessAt (link q (lastTop h)) c₀ (if h.length ≤ q then d₀ else d₁)

theorem narrowsLost_ge {F : ℕ} (hF : 1 ≤ F) (c₀ : Fin n) {d₀ d₁ : Fin (2 ^ b)} (ne : d₀ ≠ d₁) :
    (1 + (1 - (1 - 2 / 2 ^ b : ℝ) ^ q)) * (1 / 2) ≤ chance (NarrowsLost q F c₀ d₀ d₁) := by
  let A := only c₀ ({d₀, d₁} : Finset (Fin (2 ^ b)))
  have no : ∀ Δ, NarrowsLost q F c₀ d₀ d₁ (Δ, false) := fun Δ => by
    obtain ⟨-, -, -, -, hp⟩ := early_state F A Δ le_rfl
    unfold NarrowsLost Picks Bit
    dsimp only
    generalize Book.play F (sweepEarly q A) Δ Book.start q = s at hp
    refine ⟨0, fun _ => ∅, fun j hj => ?_, fun _ _ => rfl, by simp⟩
    obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain ⟨-, k2, k3⟩ := hp (by_contra fun h => by simp [h] at hj)
    refine ⟨k2.trans_le (Nat.zero_le F), (eq_empty_of_forall_notMem fun c hc => ?_).symm⟩
    have : (s.fits (link q (lastTop s.view)) c).card = 1 := (mem_filter.1 hc).2
    rw [k3] at this
    exact card_ne_one ne (by by_cases e : c = c₀ <;> simp [A, only, e]) (by by_cases e : c = c₀ <;> simp [A, only, e]) this
  have yes : ∀ Δ : Digits 1 1 q n b, (∃ p, ∀ c, Δ p c ∈ A c) → NarrowsLost q F c₀ d₀ d₁ (Δ, true) := fun Δ ⟨p, h⟩ => by
    obtain ⟨len, -, -, h4, hp⟩ := early_state F A Δ le_rfl
    have top := h4 p p.2.2.2 h
    have fit := ((Book.fits_start Δ).play (F := F) (sweepEarly q A) q).1
    unfold NarrowsLost Picks Bit
    dsimp only
    generalize Book.play F (sweepEarly q A) Δ Book.start q = s at len top hp fit
    obtain ⟨-, k2, k3⟩ := hp top
    let τ : Plan 1 1 q n b := fun h => guessAt (link q (lastTop h)) c₀ (if h.length ≤ q then d₀ else d₁)
    suffices win : ∃ t, (Book.play F τ Δ s t).fails (link q (lastTop s.view)) ≤ F ∧
        c₀ ∈ (Book.play F τ Δ s t).known (link q (lastTop s.view)) by
      obtain ⟨t, w1, w2⟩ := win
      refine ⟨t, fun _ => (Book.play F τ Δ s t).known (link q (lastTop s.view)), fun j _ => ?_, fun j hj => absurd (by rw [if_pos top]; exact mem_univ j) hj,
        iff_of_false (ne_empty_of_mem w2) (by simp)⟩
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact ⟨w1, rfl⟩
    generalize hp : link q (lastTop s.view) = p₀ at k2 k3
    have e1 : τ s.view = guessAt p₀ c₀ d₀ := by simp only [τ, hp, len, le_refl, if_true]
    have s1 : Book.play F τ Δ s 1 = s.next F (guessAt p₀ c₀ d₀) (firstMiss (only c₀ {d₀}) (Δ p₀)) :=
      (Book.step_taken τ Δ (by rw [e1]; simp [Book.Refuses, guessAt, k2])).trans (by rw [e1]; rfl)
    by_cases hx : Δ p₀ c₀ = d₀
    · refine ⟨1, ?_⟩
      rw [s1, top_iff.2 (mem_only.2 (mem_singleton.2 hx)), ← hx]
      exact ⟨((guess_right fit p₀ c₀).1.trans k2).trans_le (Nat.zero_le F), (guess_right fit p₀ c₀).2⟩
    have hy : Δ p₀ c₀ = d₁ := by
      have := fit p₀ c₀
      rw [k3] at this
      simpa [A, only, hx] using this
    have miss : firstMiss (only c₀ {d₀}) (Δ p₀) ≠ ⊤ := fun e => hx (mem_singleton.1 (mem_only.1 (top_iff.1 e)))
    have fit1 := fit.next (F := F) (guessAt p₀ c₀ d₀)
    have one : (s.next F (guessAt p₀ c₀ d₀) (firstMiss (only c₀ {d₀}) (Δ p₀))).fails p₀ = 1 :=
      (Book.fails_self _ _).trans ((if_neg miss).trans ((if_pos trivial).trans (congrArg (· + 1) k2)))
    have e2 : τ (s.next F (guessAt p₀ c₀ d₀) (firstMiss (only c₀ {d₀}) (Δ p₀))).view = guessAt p₀ c₀ (Δ p₀ c₀) := by
      simp [τ, Book.next, lastTop, miss, hp, len, hy]
    refine ⟨2, ?_⟩
    rw [Book.play_succ, s1, Book.step_taken τ Δ (by rw [e2]; simp [Book.Refuses, guessAt] at one ⊢; omega), e2,
      show firstMiss (guessAt p₀ c₀ (Δ p₀ c₀)).pass (Δ (guessAt p₀ c₀ (Δ p₀ c₀)).pair) = ⊤ from
        top_iff.2 (mem_only.2 (mem_singleton_self _))]
    exact ⟨((guess_right fit1 p₀ c₀).1.trans one).trans_le hF, (guess_right fit1 p₀ c₀).2⟩
  have some := chance_only (q := q) c₀ ({d₀, d₁} : Finset (Fin (2 ^ b)))
  rw [card_pair ne, Nat.cast_ofNat] at some
  have := chance_mono' yes
  rw [chance_pair, Fintype.sum_bool, chance_sure no, Fintype.card_bool, Nat.cast_ofNat]
  linarith

/-- Growth is real under lost marks too. At `F = 1`, on 31 columns of 11 bits and `2^10` links, with events of chance `ε = 1/2`, the
play wins with over `1.6 ε`. The factor `ψ_1` for one list of digits is under `1.6`, and the bound for `2^10` links holds. -/
theorem growth_lost : (∀ (h : List (Shown 31)) (J : Fin 1 → Finset (Fin 31)), chance (Bit h J) ≤ 1 / 2) ∧
    1.6 * (1 / 2) < chance (NarrowsLost (n := 31) (b := 11) (2 ^ 10) 1 0 0 1) ∧ psi 31 11 1 < 1.6 ∧
    chance (NarrowsLost (n := 31) (b := 11) (2 ^ 10) 1 0 0 1) ≤ phiLost 1 1 (2 ^ 10) 31 11 1 * (1 / 2) := by
  refine ⟨chance_bit, lt_of_lt_of_le ?_ (narrowsLost_ge le_rfl 0 (by decide)), (psi_le_theta (by norm_num)).trans_lt ?_,
    picks_le (by norm_num) chance_bit⟩
  · have := miss_two
    generalize (1 - 2 / 2 ^ 11 : ℝ) ^ 2 ^ 10 = y at this ⊢
    linarith
  · norm_num [thetaLost]

end Glaze.Links.Witness

end
