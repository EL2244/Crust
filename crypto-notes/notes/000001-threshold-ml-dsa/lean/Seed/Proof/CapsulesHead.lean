import Seed.Proof.CapsulesGuess
/-! # The head of a tested row stays uniform in the ideal game with real capsules, and capsules seldom fail -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Caps
open Classical Finset Common Hide
open scoped ENNReal
variable {F S U V P K Y Sd Cn EK DK C α : Type} [Field F] {p : Setup F S U V P} (kem : Kem Sd Cn EK DK C K)

theorem rows_lift (t : Seeds F S P Sd Cn) (z : More p K Y) : SameRows (patch z) (patch (lift kem t z)) :=
  ⟨fun _ _ _ _ => by rw [truePad_patch, truePad_patch]; rfl, rfl, rfl⟩
theorem shift_lift (t : Seeds F S P Sd Cn) (σ : p.State K) (W : S → Finset F) (ζ : Amounts p) (z : More p K Y) :
    shift σ W ζ (lift kem t z) = lift kem t (shift σ W ζ z) := by
  have : coinAt σ (lift kem t z) = coinAt σ z := by funext s; simp only [coinAt, (rows_lift kem t z).coin]
  simp only [shift, rowAmount, amount, unit, this]
  rfl
theorem value_lift (t : Seeds F S P Sd Cn) (σ : p.State K) (z : More p K Y) : value σ (lift kem t z) = value σ z := by
  funext s v; simp only [value, (rows_lift kem t z).point]

theorem mem_trs {t : Seeds F S P Sd Cn} {xs : List (p.RCall K C)} {s : S} {u : U} {y : p.Head}
    (h : Call.hashSeed s u y ∈ trs kem t xs) : RCall.game (.hashSeed s u y) ∈ xs := by
  obtain ⟨x, hx, e⟩ := List.mem_filterMap.1 h
  cases x with
  | game w => cases w <;> cases e; exact hx
  | _ => cases e

/-- Answers that come from the base game carry over. -/
theorem idealR_of_base {t : Seeds F S P Sd Cn} {z z' : More p K Y} {x : p.RCall K C} {ys : List (p.RCall K C)}
    (hsec : z'.ω.secret = z.ω.secret) (base : ∀ y, tr kem t x = some y →
      ideal false (lift kem t z') (trs kem t ys) y = ideal false (lift kem t z) (trs kem t ys) y) :
    idealR (Y := Y) kem (z', t) ys x = idealR kem (z, t) ys x := by
  cases x with
  | game y =>
    cases y with
    | fix => rfl
    | secret n => simp only [idealR]; cases n <;> simp only [fullSec, hsec]
    | _ => exact base _ rfl
  | fix s X => exact base _ rfl
  | _ => rfl

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y]
  [Nonempty Y] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]

/-- The head of P_v(0) on the path xs. -/
def headOf (xs : List (p.RCall K C)) (s : S) (u : U) (zt : Om p K Y Sd Cn) : p.Head :=
  (value (after (trs kem zt.2 xs)) zt.1 s (p.row u)).1

theorem head_guessR (h0 : ∀ s, 0 ∉ p.committee s) {xs : List (p.RCall K C)} {A : Finset (Om p K Y Sd Cn)}
    (hA : Tree.Whole (idealR kem) xs A) {s : S} {u : U} (ht : (s, u) ∈ (rafter xs).1.seedTests) (y : p.Head) :
    (#{zt ∈ A | y = headOf kem xs s u zt} : ℝ≥0∞) ≤ (Fintype.card p.Head : ℝ≥0∞)⁻¹ * #A := by
  have ht' : ∀ t : Seeds F S P Sd Cn, (s, u) ∈ (after (trs kem t xs)).seedTests := fun t => by
    rw [(after_trs kem t xs).1]; exact ht
  let mv (zt : Om p K Y Sd Cn) (d : p.Head) : Om p K Y Sd Cn :=
    (shift (after (trs kem zt.2 xs)) (after (trs kem zt.2 xs)).exposed (headAt s (p.row u) d) zt.1, zt.2)
  have get : ∀ zt d, headOf kem xs s u (mv zt d) = headOf kem xs s u zt + d := fun zt d => by
    simp only [headOf, mv]
    rw [(fit_head h0 (ht' zt.2) d).value zt.1 ((inv _).seeds _ (ht' zt.2))]; simp [headAt]
  refine le_of_eq_of_le (by congr) <| card_eq_le (headOf kem xs s u) (fun zt g => mv zt (g - headOf kem xs s u zt)) (fun zt g => by rw [get]; simp)
    (fun zt => ?_) (fun zt g g' => ?_) A (fun zt hz g => hA zt hz _ fun x ys hs => ?_) y
  · have : headAt s (p.row u) (0 : p.Head) = 0 := by funext s' v'; unfold headAt; split_ifs <;> rfl
    simp only [mv, sub_self, this, shift_zero]
  · rw [get]
    simp only [mv, shift_shift]
    congr 2
    funext s' v'
    simp only [headAt, Pi.add_apply]
    split_ifs <;> simp
  · refine idealR_of_base kem (t := zt.2) (z := zt.1) rfl fun w hw => ?_
    have hsuf : w :: trs kem zt.2 ys <:+ trs kem zt.2 xs := by
      have := trs_suffix kem zt.2 hs; rwa [trs, List.filterMap_cons_some hw] at this
    rw [← shift_lift]
    exact ideal_head _ h0 (ht' zt.2) _ hsuf

theorem head_leR (h0 : ∀ s, 0 ∉ p.committee s) (𝒜 : p.RAdversary K Y Sd Cn EK C α) (m : ℕ)
    (hm : 𝒜.Calls (· matches .game (.hashSeed ..)) m) :
    Tree.prob (idealR kem) 𝒜 (fun _ zt xs => ¬ NoHead (lift kem zt.2 zt.1) (trs kem zt.2 xs)) ≤
      m * (Fintype.card p.Head : ℝ≥0∞)⁻¹ := by
  set ε := (Fintype.card p.Head : ℝ≥0∞)⁻¹
  let mark : p.RCall K C → Bool := (· matches .game (.hashSeed ..))
  have main := Tree.hits_le (idealR (p := p) (Y := Y) (C := C) kem) (fun _ _ _ => False)
    (fun zt xs => ¬ NoHead (lift kem zt.2 zt.1) (trs kem zt.2 xs)) (fun xs => xs.countP mark * ε) mark ε
    (fun xs x A hA => ?_) (fun xs A hA => ?_) 𝒜 m hm
  · exact le_trans (Tree.prob_mono _ _ fun _ z xs hz => .inl hz) (main.trans (by simp))
  · rw [List.countP_cons]
    cases mark x <;> simp [add_mul]
  · have all : ∀ ws : List (p.RCall K C), (#{zt ∈ A | ∃ s u y, .game (.hashSeed s u y) ∈ ws ∧
        (s, u) ∈ (rafter xs).1.seedTests ∧ y = headOf kem xs s u zt} : ℝ≥0∞) ≤ ws.countP mark * ε * #A := fun ws => by
      induction ws with
      | nil => simp
      | cons x ws ih =>
        by_cases hx : ∃ s u y, x = .game (.hashSeed s u y)
        · obtain ⟨s, u, y, rfl⟩ := hx
          have one : (#{zt ∈ A | (s, u) ∈ (rafter xs).1.seedTests ∧ y = headOf kem xs s u zt} : ℝ≥0∞) ≤ ε * #A := by
            by_cases ht : (s, u) ∈ (rafter xs).1.seedTests
            · refine le_of_eq_of_le ?_ (head_guessR kem h0 hA ht y)
              congr 2; ext; simp [ht]
            · simp [ht]
          refine le_trans ?_ ((add_le_add one ih).trans_eq (by simp [mark, add_mul, add_comm]))
          rw [← Nat.cast_add, Nat.cast_le]
          refine (card_le_card fun z hz => ?_).trans (card_union_le _ _)
          obtain ⟨hz, s', u', y', hm, hn⟩ := mem_filter.1 hz
          rcases List.mem_cons.1 hm with e | hm
          · cases e; exact mem_union_left _ (mem_filter.2 ⟨hz, hn⟩)
          · exact mem_union_right _ (mem_filter.2 ⟨hz, s', u', y', hm, hn⟩)
        · refine le_trans (Nat.cast_le.2 (card_le_card fun z hz => ?_)) (ih.trans ?_)
          · obtain ⟨hz, s, u, y, hm, hn⟩ := mem_filter.1 hz
            exact mem_filter.2 ⟨hz, s, u, y, (List.mem_cons.1 hm).resolve_left fun e => hx ⟨s, u, y, e.symm⟩, hn⟩
          · gcongr
            rw [List.countP_cons]; omega
    refine le_trans (Nat.cast_le.2 (card_le_card fun z hz => ?_)) (all xs)
    simp only [mem_filter, NoHead, not_forall, not_not] at hz
    obtain ⟨hz, s, u, y, h1, h2, h3⟩ := hz
    rw [value_lift] at h3
    rw [(after_trs kem z.2 xs).1] at h2
    exact mem_filter.2 ⟨hz, s, u, y, mem_trs kem h1, h2, h3⟩

/-- An event on one part of the draws has its share there. -/
theorem share_part {Ω A B : Type} [Fintype Ω] [Fintype A] [Nonempty Ω] (e : Ω ≃ A × B) (E : A → Prop) :
    (#{ω | E (e ω).1} : ℝ≥0∞) / Fintype.card Ω = ENNReal.ofReal (share E) := by
  have : Nonempty A := ⟨(e (Classical.arbitrary Ω)).1⟩
  have h := Tree.prob_comp (Q := Empty) (R := fun _ => Unit) e (fun _ _ _ => ()) (.ret ()) fun _ a _ => E a
  rw [Tree.prob_draws _ _ fun ω => E (e ω).1, Tree.prob_draws _ _ E] at h
  rw [share, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]
  convert h

/-- The key seed of one party and the coins of one capsule, apart from all other seeds and coins. -/
def pick (a : P) (c : S × F × F) :
    Seeds F S P Sd Cn ≃ (Sd × Cn) × (({b // b ≠ a} → Sd) × ({d // d ≠ c} → Cn)) where
  toFun t := ((t.1 a, t.2 c.1 c.2.1 c.2.2), fun b => t.1 b, fun d => t.2 d.1.1 d.1.2.1 d.1.2.2)
  invFun y := (fun b => if h : b = a then y.1.1 else y.2.1 ⟨b, h⟩,
    fun s j k => if h : (s, j, k) = c then y.1.2 else y.2.2 ⟨(s, j, k), h⟩)
  left_inv t := by
    refine Prod.ext (funext fun b => ?_) (funext fun s => funext fun j => funext fun k => ?_)
    · dsimp only; split_ifs with h
      · rw [h]
      · rfl
    · dsimp only; split_ifs with h
      · rw [← h]
      · rfl
  right_inv y := by
    refine Prod.ext (Prod.ext (dif_pos rfl) (dif_pos rfl)) (Prod.ext (funext fun b => dif_neg b.2)
      (funext fun d => dif_neg d.2))

/-- One capsule fails with the KEM's chance of failure. -/
theorem fail_le (rep : Tree.Rep (Om p K Y Sd Cn) (p.RCall K C) (RCall.Reply Y Sd Cn EK)) (𝒜 : p.RAdversary K Y Sd Cn EK C α)
    (c : S × F × F) : Tree.prob rep 𝒜 (fun _ zt _ => dec kem zt.2 (p.party c.1 c.2.1) (cap p kem zt.2 c.1 c.2.1 c.2.2).1 ≠
      (cap p kem zt.2 c.1 c.2.1 c.2.2).2) = ENNReal.ofReal kem.fails := by
  rw [Tree.prob_draws]
  exact share_part ((Equiv.prodComm _ _).trans (((pick (p.party c.1 c.2.1) c).prodCongr (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _))) fun d : Sd × Cn =>
      kem.decaps (kem.keygen d.1).2 (kem.encaps (kem.keygen d.1).1 d.2).1 ≠ (kem.encaps (kem.keygen d.1).1 d.2).2
end Seed.Setup.Caps
