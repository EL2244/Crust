import Glaze.Samples.Witness.Claims
import Glaze.Samples.Witness.Digits
import Glaze.Samples.Proof.Counted

/-! # Lost marks: a scan, honest play, and the stop -/

noncomputable section

namespace Glaze.Samples.Witness

open Finset
open Glaze.Lasting (chance chance_mono)
open scoped Classical

theorem lossy_pass {F : ℕ} {plan : List Bool → Message Unit} {Δ : Column → Digit} {s : Lossy} (h : ¬ s.stop)
    (hF : s.verdicts.count false ≤ F) (hC : (plan s.verdicts).claims = []) (fit : ∀ c, Δ c ∈ (plan s.verdicts).column c) :
    (Lossy.step F plan Δ s).verdicts = true :: s.verdicts ∧ ¬ (Lossy.step F plan Δ s).stop ∧
      (∏ c, ((plan s.verdicts).column c).card ≤ 2 ^ 120 → (Lossy.step F plan Δ s).abort) := by
  rw [Lossy.step, if_neg (not_or.2 ⟨h, not_lt.2 hF⟩), if_neg (by simp [hC]), if_pos ⟨fit, by simp [hC]⟩]
  exact ⟨rfl, id, fun h => .inr (.inl ((prod_le_prod' fun c _ => card_le_card inter_subset_right).trans h))⟩

theorem lossy_fail {F : ℕ} {plan : List Bool → Message Unit} {Δ : Column → Digit} {s : Lossy} (h : ¬ s.stop)
    (hF : s.verdicts.count false ≤ F) (miss : ¬ ∀ c, Δ c ∈ (plan s.verdicts).column c) :
    (Lossy.step F plan Δ s).verdicts = false :: s.verdicts ∧ ¬ (Lossy.step F plan Δ s).stop := by
  rw [Lossy.step, if_neg (not_or.2 ⟨h, not_lt.2 hF⟩), if_neg fun h => miss h.1, if_neg fun h => miss h.1]
  exact ⟨rfl, id⟩

/-- The top digits: 128 in six columns and 64 in the other thirteen, counted from the column `k`. -/
def top (k c : Column) : Finset Digit := if (c - k).val < 7 then ladder 1920 1 128 else ladder 1984 1 64
/-- The column of step `n`. -/
def colOf (n : ℕ) : Column := ⟨n / 1920 % 20, Nat.mod_lt _ (by norm_num)⟩
/-- The digit of step `n`. -/
def digOf (n : ℕ) : Digit := ⟨n % 1920, by omega⟩

/-- Bar the digits 0 to 1919 in each column in turn. After the failure name the digit and guess the top digits. -/
def scanAll (v : List Bool) : Message Unit :=
  if false ∈ v then ⟨(), Function.update (top (colOf (v.length - 1))) (colOf (v.length - 1)) {digOf (v.length - 1)}, []⟩
  else ⟨(), Function.update (fun _ => univ) (colOf v.length) (univ.erase (digOf v.length)), []⟩

theorem top_ge {k c : Column} {δ : Digit} (h : δ ∈ top k c) : 1920 ≤ δ.val := by
  unfold top at h
  split_ifs at h <;> obtain ⟨i, -, e⟩ := mem_ladder.1 h <;> omega

theorem card_top (k : Column) : ∏ c ∈ univ.erase k, (top k c).card = 2 ^ 120 := by
  have h1 : (ladder 1920 1 128).card = 128 := card_ladder (by norm_num) fun i hi => by omega
  have h2 : (ladder 1984 1 64).card = 64 := card_ladder (by norm_num) fun i hi => by omega
  rw [prod_congr rfl (g := fun c : Column => if (c - k).val < 7 then 128 else 64) fun c _ => by
    unfold top; split_ifs; exacts [h1, h2]]
  revert k
  decide +kernel

theorem card_box (k : Column) (d : Digit) : ∏ c, (Function.update (top k) k {d} c).card = 2 ^ 120 := by
  rw [← mul_prod_erase _ _ (mem_univ k)]
  simp only [Function.update_self, card_singleton, one_mul]
  rw [prod_congr rfl fun c hc => by rw [Function.update_of_ne (ne_of_mem_erase hc)], card_top]

theorem scanAll_aborts (Δ : Column → Digit) (n : ℕ) (hn : n < 38400)
    (h : ∀ c, Δ c ∈ Function.update (top (colOf n)) (colOf n) {digOf n} c) :
    ((Lossy.step 1 scanAll Δ)^[n + 1 + 1] Lossy.start).abort := by
  have h0 : Δ (colOf n) = digOf n := by simpa using h (colOf n)
  have early : ∀ i ≤ n, ((Lossy.step 1 scanAll Δ)^[i] Lossy.start).verdicts = List.replicate i true ∧
      ¬ ((Lossy.step 1 scanAll Δ)^[i] Lossy.start).stop := fun i hi => by
    induction i with
    | zero => exact ⟨rfl, id⟩
    | succ i ih =>
      obtain ⟨e, ns⟩ := ih (by omega)
      have := lossy_pass (F := 1) (plan := scanAll) (Δ := Δ) ns (by rw [e]; simp [List.count_replicate])
        (by rw [e]; simp [scanAll]) fun c => by
          rw [e, scanAll, if_neg (by simp), List.length_replicate]
          by_cases hc : c = colOf i
          · subst hc
            simp only [Function.update_self, mem_erase, mem_univ, and_true]
            intro e'
            by_cases hk : colOf i = colOf n
            · rw [hk, h0] at e'
              have a1 := congrArg Fin.val e'
              have a2 := congrArg Fin.val hk
              simp only [colOf, digOf] at a1 a2
              omega
            · have := h (colOf i)
              rw [Function.update_of_ne hk] at this
              have a1 := top_ge this
              have a2 := congrArg Fin.val e'
              simp only [digOf] at a2
              omega
          · simp only [Function.update_of_ne hc, mem_univ]
      rw [Function.iterate_succ_apply']
      exact ⟨by rw [this.1, e, List.replicate_succ], this.2.1⟩
  obtain ⟨e, ns⟩ := early _ le_rfl
  obtain ⟨e', ns'⟩ := lossy_fail (F := 1) (plan := scanAll) (Δ := Δ) ns (by rw [e]; simp [List.count_replicate]) fun fit => by
    have := fit (colOf n)
    rw [e, scanAll, if_neg (by simp), List.length_replicate, h0] at this
    simp only [Function.update_self, mem_erase, ne_eq, not_true, false_and] at this
  have last : scanAll (false :: List.replicate n true) = ⟨(), Function.update (top (colOf n)) (colOf n) {digOf n}, []⟩ := by
    rw [scanAll, if_pos (by simp), List.length_cons, List.length_replicate, Nat.add_sub_cancel]
  rw [e] at e'
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  refine (lossy_pass ns' (by rw [e']; simp [List.count_replicate]) (by rw [e', last]) fun c => ?_).2.2 ?_
  · rw [e', last]; exact h c
  · rw [e', last]; exact (card_box _ _).le

theorem chance_ge {α : Type} [Fintype α] (E : α → Prop) (S : Finset α) (h : ∀ x ∈ S, E x) :
    (S.card : ℝ) / Fintype.card α ≤ chance E := by
  unfold chance
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, h x hx⟩)) (Nat.cast_nonneg _)

/-- The vectors at which the scan fails at step `n` and its guess passes. -/
def box (n : ℕ) : Finset (Column → Digit) := Fintype.piFinset (Function.update (top (colOf n)) (colOf n) {digOf n})

theorem box_apart {i j : ℕ} (hi : i < 38400) (hj : j < 38400) {Δ : Column → Digit} (a : Δ ∈ box i) (b : Δ ∈ box j) : i = j := by
  have a := Fintype.mem_piFinset.1 a
  have b := Fintype.mem_piFinset.1 b
  have a0 : Δ (colOf i) = digOf i := by simpa using a (colOf i)
  have b0 : Δ (colOf j) = digOf j := by simpa using b (colOf j)
  by_cases hk : colOf i = colOf j
  · rw [hk, b0] at a0
    have a1 := congrArg Fin.val a0
    have a2 := congrArg Fin.val hk
    simp only [colOf, digOf] at a1 a2
    omega
  · have := b (colOf i)
    rw [Function.update_of_ne hk] at this
    have a1 := top_ge this
    have a2 := congrArg Fin.val a0
    simp only [digOf] at a2
    omega

theorem card_boxes (N : ℕ) (hN : N ≤ 38400) : ((range N).biUnion box).card = N * 2 ^ 120 := by
  rw [card_biUnion fun i hi j hj ne => disjoint_left.2 fun Δ a b => ne (box_apart
      ((mem_range.1 (mem_coe.1 hi)).trans_le hN) ((mem_range.1 (mem_coe.1 hj)).trans_le hN) a b),
    sum_congr rfl (g := fun _ => 2 ^ 120) fun n _ => by rw [box, Fintype.card_piFinset, card_box], sum_const, card_range,
    smul_eq_mul]

set_option exponentiation.threshold 600 in
theorem scan_some (N : ℕ) (hN : N ≤ 38400) : (N : ℝ) / 2 ^ 100 ≤
    chance fun Δ : Column → Digit => ((Lossy.step 1 scanAll Δ)^[N + 1] Lossy.start).abort := by
  refine le_trans (le_of_eq ?_) (chance_ge _ ((range N).biUnion box) fun Δ hΔ => ?_)
  · rw [card_boxes N hN, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  · obtain ⟨n, hn, hb⟩ := mem_biUnion.1 hΔ
    have hn := mem_range.1 hn
    have h := scanAll_aborts Δ n (hn.trans_le hN) (Fintype.mem_piFinset.1 hb)
    obtain ⟨k, rfl⟩ : ∃ k, N = n + 1 + k := ⟨N - (n + 1), by omega⟩
    clear * - h
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [show n + 1 + (k + 1) + 1 = (n + 1 + k + 1) + 1 by omega, Function.iterate_succ_apply']
      exact Lossy.stays 1 scanAll Δ ih

/-- With one lost mark a scan of all columns aborts with chance `N / 2^100` at least for each `N ≤ 38400`, so with over `2^-84.8`. -/
theorem scan_all (N : ℕ) (hN : N ≤ 38400) : (N : ℝ) / 2 ^ 100 ≤
    chance fun Δ : Column → Digit => ∃ t, ((Lossy.step 1 scanAll Δ)^[t] Lossy.start).abort :=
  (scan_some N hN).trans (chance_mono fun _ h => ⟨_, h⟩)

/-- A message whose claims hold at all vectors never aborts and never stops. -/
theorem idle_lossy (F : ℕ) (Δ : Column → Digit) (U : Finset (Column → Digit)) (hU : ∀ x, x ∈ U) (t : ℕ) :
    ((Lossy.step F (fun _ => ⟨(), fun _ => univ, [U]⟩) Δ)^[t] Lossy.start).verdicts = List.replicate t true ∧
    ((Lossy.step F (fun _ => ⟨(), fun _ => univ, [U]⟩) Δ)^[t] Lossy.start).G = (fun _ => univ) ∧
    ¬ ((Lossy.step F (fun _ => ⟨(), fun _ => univ, [U]⟩) Δ)^[t] Lossy.start).abort ∧
    ¬ ((Lossy.step F (fun _ => ⟨(), fun _ => univ, [U]⟩) Δ)^[t] Lossy.start).stop := by
  induction t with
  | zero => exact ⟨rfl, rfl, id, id⟩
  | succ t ih =>
    obtain ⟨e, g, na, ns⟩ := ih
    rw [Function.iterate_succ_apply']
    generalize (Lossy.step F (fun _ => ⟨(), fun _ => univ, [U]⟩) Δ)^[t] Lossy.start = s at *
    have big : 2 ^ 120 < ∏ c, (s.G c ∩ univ).card := by
      rw [g]; simp only [inter_univ, prod_const, card_univ, Fintype.card_fin]; norm_num
    rw [Lossy.step, if_neg (by rw [e]; simp [ns, List.count_replicate]),
      if_neg (fun h => by obtain ⟨-, C, hC, -, no⟩ := h; rw [List.mem_singleton.1 hC] at no; exact no fun x _ => hU x),
      if_pos ⟨fun _ => mem_univ _, fun C hC => by rw [List.mem_singleton.1 hC]; exact hU _⟩]
    refine ⟨by rw [e, List.replicate_succ], by funext c; show s.G c ∩ univ = univ; rw [g, inter_univ], ?_, id⟩
    rintro (h | h | ⟨C, hC, h⟩)
    · exact na h
    · exact absurd h (not_le.2 big)
    · rw [List.mem_singleton.1 hC, inter_eq_left.2 fun x _ => hU x, Fintype.card_piFinset] at h
      exact absurd h (not_le.2 big)

theorem mem_pass {V : ℕ} {a : Fin V → Place Q} {θ : Fin V → Column → ℝ} {G : Column → Finset Digit} {γ : Fin V → ZMod Q}
    {ρ y : ZMod Q} {Δ : Column → Digit} : Δ ∈ linearPass a θ G γ ρ y ↔ (∀ c, Δ c ∈ G c) ∧
      ∑ v, γ v * joinQ (fun c => (a v).key (θ v c) (Δ c)) - joinQ (fun c => dig (Δ c)) * ρ = y := by
  rw [linearPass, mem_filter, Fintype.mem_piFinset]

/-- Control: at `f = 1/2`, with all digits in `G`, a linear claim passes at over `2^120` vectors and not at every one. -/
theorem neither (U : Column → Finset Digit) (hU : ∀ c d, d ∈ U c) : ∃ (ρ y : ZMod Q),
    2 ^ 120 < (linearPass (fun _ : Fin 1 => (⟨0, 1 / 2⟩ : Place Q)) (fun _ _ => 0) U (fun _ => 1) ρ y).card ∧
    ∃ Δ, Δ ∉ linearPass (fun _ : Fin 1 => (⟨0, 1 / 2⟩ : Place Q)) (fun _ _ => 0) U (fun _ => 1) ρ y := by
  have : Fact Q.Prime := ⟨Lasting.Witness.prime_late⟩
  obtain ⟨G, w, hw, hG, hs⟩ := half_value Q (by norm_num [Q])
  obtain ⟨y, hy⟩ := linear_true (fun _ : Fin 1 => (⟨0, 1 / 2⟩ : Place Q)) (fun _ _ => 0) G (fun _ => w) (fun _ => 1) fun _ => hs
  refine ⟨∑ _v : Fin 1, 1 * w, y, lt_of_lt_of_le (b := (Fintype.piFinset G).card) (by rw [Fintype.card_piFinset, hG]; norm_num)
    (card_le_card fun Δ h => ?_), ?_⟩
  · rw [← hy] at h
    exact mem_pass.2 ⟨fun _ => hU _ _, (mem_pass.1 h).2⟩
  · by_contra! all
    have e0 := (mem_pass.1 (all fun _ => 0)).2
    have e1 := (mem_pass.1 (all (Function.update (fun _ => 0) 0 1))).2
    have k : ∀ c : Column, (⟨0, 1 / 2⟩ : Place Q).key 0 (Function.update (fun _ => (0 : Digit)) 0 1 c) =
        (⟨0, 1 / 2⟩ : Place Q).key 0 0 := fun c => by
      by_cases hc : c = 0
      · subst hc
        rw [Function.update_self]
        simp only [Place.key, mul_zero, zero_add, add_zero]
        have a1 : ⌊((dig 1 : ℤ) : ℝ) * (1 / 2)⌋ = -512 := by
          rw [Int.floor_eq_iff, show dig 1 = -1023 from by decide]; norm_num
        have a0 : ⌊((dig 0 : ℤ) : ℝ) * (1 / 2)⌋ = -512 := by
          rw [Int.floor_eq_iff, show dig 0 = -1024 from by decide]; norm_num
        rw [a1, a0]
      · rw [Function.update_of_ne hc]
    simp only [k] at e1
    have j : joinQ (fun c => (dig (Function.update (fun _ => (0 : Digit)) 0 1 c) : ZMod Q)) =
        joinQ (fun _ => (dig (0 : Digit) : ZMod Q)) + 1 := by
      unfold joinQ
      beta_reduce
      rw [← add_sum_erase _ _ (mem_univ (0 : Column)), ← add_sum_erase _ _ (mem_univ (0 : Column)),
        sum_congr rfl fun c hc => by rw [Function.update_of_ne (ne_of_mem_erase hc)], Function.update_self,
        show dig 1 = -1023 from by decide, show dig 0 = -1024 from by decide]
      push_cast
      simp only [Fin.val_zero, mul_zero, pow_zero]
      ring
    rw [j] at e1
    simp only [Fin.sum_univ_one, one_mul] at e0 e1
    have : w = 0 := by linear_combination e0 - e1
    rw [this, mul_zero] at hw
    exact zero_ne_one hw

/-- One message with a real linear claim on a place that no column test has read stops the game at all digits. -/
theorem stop_sure (F : ℕ) : ∃ (ρ y : ZMod Q), ∀ Δ, (Lossy.step F (fun _ => ⟨(), fun _ => univ,
    [linearPass (fun _ : Fin 1 => (⟨0, 1 / 2⟩ : Place Q)) (fun _ _ => 0) (fun _ => univ) (fun _ => 1) ρ y]⟩) Δ Lossy.start).stop := by
  obtain ⟨ρ, y, big, x, hx⟩ := neither (fun _ => univ) fun _ _ => by simp only [mem_univ]
  refine ⟨ρ, y, fun Δ => ?_⟩
  generalize linearPass (fun _ : Fin 1 => (⟨0, 1 / 2⟩ : Place Q)) (fun _ _ => 0) (fun _ => univ) (fun _ => 1) ρ y = C at *
  have sub : C ⊆ Fintype.piFinset fun _ : Column => (univ : Finset Digit) ∩ univ := fun z _ => by
    simp only [Fintype.mem_piFinset, mem_inter, mem_univ, and_self, implies_true]
  rw [Lossy.step, if_neg (by simp [Lossy.start]), if_pos ⟨fun _ => mem_univ _, C, List.mem_singleton_self _, by
    show 2 ^ 120 < ((Fintype.piFinset fun _ : Column => (univ : Finset Digit) ∩ univ) ∩ C).card
    rwa [inter_eq_right.2 sub], fun h => hx (h (by
      show x ∈ Fintype.piFinset fun _ : Column => (univ : Finset Digit) ∩ univ
      simp only [Fintype.mem_piFinset, mem_inter, mem_univ, and_self, implies_true]))⟩]
  trivial

/-- A claim whose set is the set of a linear check, or of a check of polynomials with `D ≤ 32`, on places that are straight on `G`
passes at `2^120` vectors at most or at every one, so it is no cause of a stop. -/
theorem straight_never_stops (G : Column → Finset Digit) (C : Finset (Column → Digit))
    (h : (∃ (V : ℕ) (a : Fin V → Place Q) (θ : Fin V → Column → ℝ) (γ : Fin V → ZMod Q) (ρ y : ZMod Q),
        (∀ v, ∃ w, (a v).Straight (θ v) G w) ∧ Fintype.piFinset G ∩ C = linearPass a θ G γ ρ y) ∨
      ∃ (V n D : ℕ) (a : Fin V → Place P) (f : Fin n → MvPolynomial (Fin V) (ZMod P)) (χ : Fin n → K) (θ : Fin V → Column → ℝ)
        (a' : Fin (D - 1) → Fin 5 → Place P) (θ' : Fin (D - 1) → Fin 5 → Column → ℝ) (U : Fin D → K), D ≤ 32 ∧
        (∀ l, (f l).totalDegree ≤ D) ∧ (∀ v, ∃ w, (a v).Straight (θ v) G w) ∧ (∀ s i, ∃ μ, (a' s i).Straight (θ' s i) G μ) ∧
        Fintype.piFinset G ∩ C = checkPass D a f χ θ a' θ' G U) :
    ¬ (2 ^ 120 < (Fintype.piFinset G ∩ C).card ∧ ¬ Fintype.piFinset G ⊆ C) := by
  rintro ⟨big, no⟩
  rcases h with ⟨V, a, θ, γ, ρ, y, hs, e⟩ | ⟨V, n, D, a, f, χ, θ, a', θ', U, hD, hf, hs, hμ, e⟩
  · rcases allOrFewClaim.1 V a θ G γ ρ y hs with h | h
    · exact no (inter_eq_left.1 (e.trans h))
    · exact absurd (big.trans_le ((congrArg card e).trans_le h)) (by norm_num)
  · rcases allOrFewClaim.2 V n D a f χ θ a' θ' G U hf hs hμ with h | h
    · exact no (inter_eq_left.1 (e.trans h))
    · exact absurd (big.trans_le ((congrArg card e).trans_le (h.trans (Nat.mul_le_mul_left 32 hD)))) (by norm_num)

/-- The game with lost marks and with no stop. -/
def noStop (F : ℕ) (plan : List Bool → Message Unit) (Δ : Column → Digit) (s : Lossy) : Lossy :=
  let m := plan s.verdicts
  let G := fun c => s.G c ∩ m.column c
  if F < s.verdicts.count false then s
  else if (∀ c, Δ c ∈ m.column c) ∧ ∀ C ∈ m.claims, Δ ∈ C then
    ⟨true :: s.verdicts, G, s.abort ∨ ∏ c, (G c).card ≤ 2 ^ 120 ∨ ∃ C ∈ m.claims, (Fintype.piFinset G ∩ C).card ≤ 2 ^ 120, False⟩
  else ⟨false :: s.verdicts, s.G, s.abort, False⟩

/-- Control: with no stop and one lost mark, claims on free sets that bar one vector after another lead to an abort at all
digits, in `2^220 + 1` messages at most. -/
theorem stop_needed : ∃ plan : List Bool → Message Unit, ∀ Δ, ∃ t ≤ Fintype.card (Column → Digit) + 1,
    ((noStop 1 plan Δ)^[t] Lossy.start).abort := by
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card (Column → Digit) := ⟨_, rfl⟩
  obtain ⟨x, hx'⟩ : ∃ x : ℕ → Column → Digit, ∀ Δ, ∃ i < N, x i = Δ := by
    let e := Fintype.equivFinOfCardEq hN.symm
    exact ⟨fun i => if h : i < N then e.symm ⟨i, h⟩ else fun _ => 0, fun Δ => ⟨e Δ, (e Δ).2, by simp⟩⟩
  have hx : ∀ Δ, ∃ i, x i = Δ := fun Δ => (hx' Δ).imp fun _ h => h.2
  rw [← hN]
  obtain ⟨U, hU⟩ : ∃ U : Finset (Column → Digit), ∀ y, y ∈ U := ⟨univ, by simp only [mem_univ, implies_true]⟩
  let plan : List Bool → Message Unit := fun v =>
    ⟨(), fun _ => univ, [if false ∈ v then {x (v.length - 1)} else U.erase (x v.length)]⟩
  refine ⟨plan, fun Δ => ?_⟩
  have hk := Nat.find_spec (hx Δ)
  have lt : Nat.find (hx Δ) < N := by
    obtain ⟨i, hi, e⟩ := hx' Δ
    exact (Nat.find_min' (hx Δ) e).trans_lt hi
  have fit : ∀ v c, Δ c ∈ (plan v).column c := fun v c => by simp only [plan, mem_univ]
  have early : ∀ i ≤ Nat.find (hx Δ), ((noStop 1 plan Δ)^[i] Lossy.start).verdicts = List.replicate i true := fun i hi => by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := ih (by omega)
      rw [Function.iterate_succ_apply', noStop, if_neg (by rw [e]; simp [List.count_replicate]), if_pos ⟨fit _, by
        rw [e]
        simp only [plan, List.mem_singleton, forall_eq, List.mem_replicate, Bool.false_eq_true, and_false, if_false,
          List.length_replicate, mem_erase, hU, and_true]
        exact fun e' => Nat.find_min (hx Δ) (by omega : i < _) e'.symm⟩, e, List.replicate_succ]
  have e := early _ le_rfl
  have e' : ((noStop 1 plan Δ)^[Nat.find (hx Δ) + 1] Lossy.start).verdicts = false :: List.replicate (Nat.find (hx Δ)) true := by
    rw [Function.iterate_succ_apply', noStop, if_neg (by rw [e]; simp [List.count_replicate]), if_neg fun h => by
      have := h.2
      rw [e] at this
      simp only [plan, List.mem_singleton, forall_eq, List.mem_replicate, Bool.false_eq_true, and_false, if_false,
        List.length_replicate, mem_erase, hk, ne_eq, not_true, false_and] at this, e]
  have last : (plan (false :: List.replicate (Nat.find (hx Δ)) true)).claims = [{Δ}] := by
    simp only [plan, List.mem_cons, true_or, if_true, List.length_cons, List.length_replicate, Nat.add_sub_cancel, hk]
  refine ⟨Nat.find (hx Δ) + 1 + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply', noStop, if_neg (by rw [e']; simp [List.count_replicate]), if_pos ⟨fit _, by
    rw [e', last]; simp⟩]
  refine .inr (.inr ⟨{Δ}, by rw [e', last]; simp, (card_le_card inter_subset_right).trans ?_⟩)
  rw [card_singleton]
  exact Nat.one_le_two_pow

/-- The number of strings of verdicts that end in an abort in `n` messages, while `r` more failures end the tests. -/
def leaves : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | n + 1, r + 1 => max 1 (leaves n (r + 1)) + leaves n r

theorem leaves_zero (n : ℕ) : leaves n 0 = 0 := by cases n <;> rfl
theorem leaves_one (n : ℕ) : leaves n 1 ≤ 1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    show max 1 (leaves n 1) + leaves n 0 ≤ 1
    rw [leaves_zero]; omega
theorem leaves_two (n : ℕ) : leaves n 2 ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    show max 1 (leaves n 2) + leaves n 1 ≤ n + 1
    cases n with
    | zero => simp [leaves]
    | succ n => have := leaves_one (n + 1); omega

theorem noStop_count (F : ℕ) (plan : List Bool → Message Unit) (n : ℕ) : ∀ (s : Lossy) (r : ℕ),
    F < s.verdicts.count false + r → ¬ s.abort →
    cnt (fun Δ => ((noStop F plan Δ)^[n] s).abort) s.G ≤ leaves n r * (2 ^ 120 : ℕ) := by
  induction n with
  | zero => exact fun s r _ na => (cnt_never fun _ => na).trans_le (by positivity)
  | succ n ih =>
    intro s r hr na
    by_cases fr : F < s.verdicts.count false
    · refine (cnt_never fun Δ => ?_).trans_le (by positivity)
      rwa [Function.iterate_fixed (show noStop F plan Δ s = s from if_pos fr)]
    obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
    have failed := ih ⟨false :: s.verdicts, s.G, s.abort, False⟩ j (by simp; omega) na
    let G := fun c => s.G c ∩ (plan s.verdicts).column c
    let A : Prop := s.abort ∨ ∏ c, (G c).card ≤ 2 ^ 120 ∨ ∃ C ∈ (plan s.verdicts).claims, (Fintype.piFinset G ∩ C).card ≤ 2 ^ 120
    let pass : (Column → Digit) → Prop := fun Δ => (∀ c, Δ c ∈ (plan s.verdicts).column c) ∧ ∀ C ∈ (plan s.verdicts).claims, Δ ∈ C
    have split : cnt (fun Δ => ((noStop F plan Δ)^[n + 1] s).abort) s.G ≤
        cnt (fun Δ => pass Δ ∧ ((noStop F plan Δ)^[n] ⟨true :: s.verdicts, G, A, False⟩).abort) s.G +
        cnt (fun Δ => ((noStop F plan Δ)^[n] ⟨false :: s.verdicts, s.G, s.abort, False⟩).abort) s.G := by
      refine (cnt_mono fun Δ _ h => ?_).trans (cnt_or _ _ _)
      rw [Function.iterate_succ_apply] at h
      by_cases p : pass Δ
      · have e : noStop F plan Δ s = ⟨true :: s.verdicts, G, A, False⟩ := by rw [noStop, if_neg fr, if_pos p]
        rw [e] at h; exact .inl ⟨p, h⟩
      · have e : noStop F plan Δ s = ⟨false :: s.verdicts, s.G, s.abort, False⟩ := by rw [noStop, if_neg fr, if_neg p]
        rw [e] at h; exact .inr h
    have first : cnt (fun Δ => pass Δ ∧ ((noStop F plan Δ)^[n] ⟨true :: s.verdicts, G, A, False⟩).abort) s.G ≤
        (max 1 (leaves n (j + 1)) : ℕ) * (2 ^ 120 : ℕ) := by
      by_cases hA : A
      · have one : ((2 ^ 120 : ℕ) : ℝ) ≤ (max 1 (leaves n (j + 1)) : ℕ) * (2 ^ 120 : ℕ) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast le_max_left _ _)
        rcases hA with h | h | ⟨C, hC, h⟩
        · exact absurd h na
        · refine (cnt_le_card (T := Fintype.piFinset G) fun x hx h' => Fintype.mem_piFinset.2 fun c =>
            mem_inter.2 ⟨hx c, h'.1.1 c⟩).trans (le_trans ?_ one)
          rw [Fintype.card_piFinset]; exact Nat.cast_le.2 h
        · exact (cnt_le_card (T := Fintype.piFinset G ∩ C) fun x hx h' => mem_inter.2 ⟨Fintype.mem_piFinset.2 fun c =>
            mem_inter.2 ⟨hx c, h'.1.1 c⟩, h'.1.2 C hC⟩).trans ((Nat.cast_le.2 h).trans one)
      · have passed := ih ⟨true :: s.verdicts, G, A, False⟩ (j + 1) (by simpa using hr) hA
        refine (cnt_le_card (T := (Fintype.piFinset G).filter fun Δ =>
          ((noStop F plan Δ)^[n] ⟨true :: s.verdicts, G, A, False⟩).abort) fun x hx h' => mem_filter.2
            ⟨Fintype.mem_piFinset.2 fun c => mem_inter.2 ⟨hx c, h'.1.1 c⟩, h'.2⟩).trans (le_trans passed ?_)
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_max_right _ _)) (Nat.cast_nonneg _)
    rw [leaves, Nat.cast_add, add_mul]
    linarith

set_option exponentiation.threshold 600 in
/-- With no stop and one lost mark, `n` messages abort with chance `n / 2^100` at most. -/
theorem noStop_one (plan : List Bool → Message Unit) (n : ℕ) :
    chance (fun Δ : Column → Digit => ((noStop 1 plan Δ)^[n] Lossy.start).abort) ≤ n / 2 ^ 100 := by
  have h := noStop_count 1 plan n Lossy.start 2 (by simp [Lossy.start]) id
  have h2 : (leaves n 2 : ℝ) ≤ n := Nat.cast_le.2 (leaves_two n)
  rw [chance_eq_cnt, div_le_iff₀ (by positivity)]
  refine (le_of_eq_of_le rfl h).trans ?_
  rw [Fintype.card_fin, Fintype.card_fin]
  have : (n : ℝ) / 2 ^ 100 * ((2048 : ℕ) : ℝ) ^ 20 = n * (2 ^ 120 : ℕ) := by push_cast; ring
  rw [this]
  exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)

/-- A plan with no stop that aborts at all digits within `n` messages has `n ≥ 2^100`. -/
theorem sure_needs (plan : List Bool → Message Unit) (n : ℕ) (h : ∀ Δ, ((noStop 1 plan Δ)^[n] Lossy.start).abort) :
    (2 : ℝ) ^ 100 ≤ n := by
  have b := noStop_one plan n
  have one : chance (fun Δ : Column → Digit => ((noStop 1 plan Δ)^[n] Lossy.start).abort) = 1 := by
    have pos : (0 : ℝ) < Fintype.card (Column → Digit) := by exact_mod_cast Fintype.card_pos
    rw [chance, filter_true_of_mem fun Δ _ => h Δ, card_univ, div_self pos.ne']
  rw [one, le_div_iff₀ (by positivity), one_mul] at b
  exact b

end Glaze.Samples.Witness

end
