import Seed.Proof.CapsulesFollow
/-! # Guesses in the ideal game with real capsules

A call of H(pad; ·) at a second key that is not open, or of H(key; ·) at a secret that is neither known nor a capsule's
inside the committee, meets a uniform value that the answers so far do not read. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Caps
open Classical Finset Common Hide
open scoped ENNReal
variable {F S U V P K Y Sd Cn EK DK C : Type} [Field F] {p : Setup F S U V P} (kem : Kem Sd Cn EK DK C K)

theorem known_lower (t : Seeds F S P Sd Cn) (σ : p.RState K C) (n : Name F S P) :
    Known (lower kem t σ) n ↔ Known σ.1 n := by cases n <;> rfl

/-- Changes of the draws that the base game does not see along the path give no change of the answers. -/
theorem idealR_alike {t : Seeds F S P Sd Cn} {z z' : More p K Y} {xs : List (p.RCall K C)}
    (h : Alike (after (trs kem t xs)) (lift kem t z) (lift kem t z'))
    (hown : ∀ a, a ∈ (rafter xs).1.corrupt → z'.ω.secret (.own a) = z.ω.secret (.own a))
    {x : p.RCall K C} {ys : List (p.RCall K C)} (hs : x :: ys <:+ xs) :
    idealR (Y := Y) kem (z', t) ys x = idealR kem (z, t) ys x := by
  have g := (rafter_keeps hs).1
  have base : ∀ y, tr kem t x = some y → ideal false (lift kem t z') (trs kem t ys) y =
      ideal false (lift kem t z) (trs kem t ys) y := fun y hy => by
    have hsuf : y :: trs kem t ys <:+ trs kem t xs := by
      have := trs_suffix kem t hs; rwa [trs, List.filterMap_cons_some hy] at this
    exact (h.mono (grows hsuf)).answer false y
  cases x with
  | game y =>
    cases y with
    | fix => rfl
    | secret n =>
      simp only [idealR]
      split_ifs with hk
      · congr 1
        cases n with
        | own a => exact hown a (g.corrupt hk)
        | capsule => rfl
      · rfl
    | _ => exact base _ rfl
  | fix s X => exact base _ rfl
  | _ => rfl

/-- The guesses: H(pad; ·) at a second key that is not open, H(key; ·) at a secret not known and not a capsule's
inside the committee. -/
def GuessR (zt : Om p K Y Sd Cn) (ys : List (p.RCall K C)) : p.RCall K C → Prop
  | .game (.hashKey s v j h κ) => ¬ Known (rafter (.game (.hashKey s v j h κ) :: ys)).1 (p.name s j h) ∧
      ¬ Inside p s j h ∧ κ = zt.1.ω.secret (p.name s j h)
  | .game (.hashPad s v j h k) => ¬ Open (lower kem zt.2 (rafter (.game (.hashPad s v j h k) :: ys))) s v j h ∧
      k = zt.1.key s v j h
  | _ => False

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y]
  [Nonempty Y] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]

theorem key_guessR {xs : List (p.RCall K C)} {A : Finset (Om p K Y Sd Cn)} (hA : Tree.Whole (idealR kem) xs A)
    {t : Seeds F S P Sd Cn} {s : S} {v : V} {j h : F} (ho : ¬ Open (lower kem t (rafter xs)) s v j h) (k : K) :
    (#{zt ∈ A | zt.2 = t ∧ k = zt.1.key s v j h} : ℝ≥0∞) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ * #{zt ∈ A | zt.2 = t} := by
  have ho' : ¬ Open (after (trs kem t xs)) s v j h := by rwa [(after_trs kem t xs).1]
  let B := {zt ∈ A | zt.2 = t}
  have e : {zt ∈ A | zt.2 = t ∧ k = zt.1.key s v j h} = {zt ∈ B | k = zt.1.key s v j h} := by
    ext; simp [B, and_assoc]
  rw [e]
  let setK (zt : Om p K Y Sd Cn) (g : K) : Om p K Y Sd Cn :=
    (⟨zt.1.ω, fun s' v' j' h' => if (s', v', j', h') = (s, v, j, h) then g else zt.1.key s' v' j' h', zt.1.pad⟩, zt.2)
  refine card_eq_le (fun zt : Om p K Y Sd Cn => zt.1.key s v j h) setK (fun zt g => if_pos rfl)
    (fun zt => ?_) (fun zt g g' => ?_) B (fun zt hz g => ?_) k
  · obtain ⟨⟨ω, key, pad⟩, t'⟩ := zt
    refine Prod.ext (congrArg (fun k => (⟨ω, k, pad⟩ : More p K Y)) (funext fun s' => funext fun v' => funext fun j' =>
      funext fun h' => ?_)) rfl
    show (if (s', v', j', h') = (s, v, j, h) then key s v j h else key s' v' j' h') = key s' v' j' h'
    split_ifs with e
    · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl, rfl⟩ := e; rfl
    · rfl
  · obtain ⟨⟨ω, key, pad⟩, t'⟩ := zt
    refine Prod.ext (congrArg (fun k => (⟨ω, k, pad⟩ : More p K Y)) (funext fun s' => funext fun v' => funext fun j' =>
      funext fun h' => ?_)) rfl
    show (if (s', v', j', h') = (s, v, j, h) then g' else (if (s', v', j', h') = (s, v, j, h) then g else key s' v' j' h')) =
      (if (s', v', j', h') = (s, v, j, h) then g' else key s' v' j' h')
    split_ifs <;> rfl
  · obtain ⟨hzA, hzt⟩ := mem_filter.1 hz
    refine mem_filter.2 ⟨hA zt hzA _ fun x ys hs => ?_, hzt⟩
    obtain ⟨z, t'⟩ := zt
    simp only at hzt; subst hzt
    exact idealR_alike kem (t := t') (z := z) (z' := (setK (z, t') g).1)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun s' v' j' h' hop =>
        show (if (s', v', j', h') = (s, v, j, h) then g else z.key s' v' j' h') = _ from
          if_neg fun e => ho' (by simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl, rfl⟩ := e; exact hop)⟩
      (fun _ _ => rfl) hs

theorem secret_guessR {xs : List (p.RCall K C)} {A : Finset (Om p K Y Sd Cn)} (hA : Tree.Whole (idealR kem) xs A)
    {t : Seeds F S P Sd Cn} {n : Name F S P} (hn : ¬ Known (rafter xs).1 n)
    (κ : K) :
    (#{zt ∈ A | zt.2 = t ∧ κ = zt.1.ω.secret n} : ℝ≥0∞) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ * #{zt ∈ A | zt.2 = t} := by
  let B := {zt ∈ A | zt.2 = t}
  have e : {zt ∈ A | zt.2 = t ∧ κ = zt.1.ω.secret n} = {zt ∈ B | κ = zt.1.ω.secret n} := by
    ext; simp [B, and_assoc]
  rw [e]
  have hn' : ¬ Known (after (trs kem t xs)) n := by rw [(after_trs kem t xs).1, known_lower]; exact hn
  refine card_eq_le (fun zt : Om p K Y Sd Cn => zt.1.ω.secret n)
    (fun zt g => ({ zt.1 with ω := { zt.1.ω with secret := Function.update zt.1.ω.secret n g } }, zt.2))
    (fun zt g => by simp) (fun zt => by simp) (fun zt g g' => by simp) B (fun zt hz g => ?_) κ
  obtain ⟨hzA, hzt⟩ := mem_filter.1 hz
  refine mem_filter.2 ⟨hA zt hzA _ fun x ys hs => ?_, hzt⟩
  obtain ⟨z, t'⟩ := zt
  simp only at hzt; subst hzt
  refine idealR_alike kem (t := t') (z := z)
    (z' := { z with ω := { z.ω with secret := Function.update z.ω.secret n g } })
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun m hm => ?_, fun _ _ _ _ _ => rfl⟩ (fun a ha => ?_) hs
  · have hmn : m ≠ n := fun e => hn' (e ▸ hm)
    cases m with
    | own a => exact Function.update_of_ne hmn ..
    | capsule s j h =>
      show liftSec kem t' _ (.capsule s j h) = liftSec kem t' _ (.capsule s j h)
      simp only [liftSec]
      split_ifs
      · rfl
      · exact Function.update_of_ne hmn ..
  · have : Name.own a ≠ n := fun e => hn (e ▸ ha)
    exact Function.update_of_ne this ..

/-- A run of the ideal game with real capsules holds a guess with chance n over the size of K at most. -/
theorem guess_le {α} (𝒜 : p.RAdversary K Y Sd Cn EK C α) (n : ℕ)
    (hn : 𝒜.Calls (· matches .game (.hashKey ..) | .game (.hashPad ..)) n) :
    Tree.prob (idealR kem) 𝒜 (fun _ zt xs => ∃ x ys, x :: ys <:+ xs ∧ GuessR kem zt ys x) ≤
      n * (Fintype.card K : ℝ≥0∞)⁻¹ := by
  set ε := (Fintype.card K : ℝ≥0∞)⁻¹
  have main := Tree.hits_le (idealR (p := p) (Y := Y) (C := C) kem) (fun zt ys x => GuessR kem zt ys x)
    (fun _ _ => False) (fun _ => 0) (· matches .game (.hashKey ..) | .game (.hashPad ..)) ε (fun xs x A hA => ?_)
    (fun _ _ _ => by simp) 𝒜 n hn
  · refine le_trans (Tree.prob_mono _ _ fun _ zt xs h => .inr h) (main.trans (by simp))
  · simp only [zero_mul, add_zero, zero_add]
    -- split by the seeds
    have split : ∀ (E : Om p K Y Sd Cn → Prop), (#{zt ∈ A | E zt} : ℝ≥0∞) =
        ∑ t : Seeds F S P Sd Cn, #{zt ∈ A | zt.2 = t ∧ E zt} := fun E => by
      congr 1
      rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun t _ => ?_
      rw [filter_filter]
      congr 1; ext zt; simp [and_comm]
    have one : ∀ t, (#{zt ∈ A | zt.2 = t ∧ GuessR kem zt xs x} : ℝ≥0∞) ≤
        ((· matches .game (.hashKey ..) | .game (.hashPad ..)) x).toNat * ε * #{zt ∈ A | zt.2 = t} := fun t => by
      cases x with
      | game y =>
        cases y with
        | hashKey s v j h κ =>
          show _ ≤ ((1 : ℕ) : ℝ≥0∞) * ε * _
          rw [Nat.cast_one, one_mul]
          by_cases hc : ¬ Known (rafter (.game (.hashKey s v j h κ) :: xs)).1 (p.name s j h) ∧ ¬ Inside p s j h
          · have hn : ¬ Known (rafter xs).1 (p.name s j h) := fun a =>
              hc.1 ((rafter_keeps (List.suffix_cons _ xs)).1.known a)
            refine le_trans (Nat.cast_le.2 (card_le_card fun zt hz => ?_)) (secret_guessR kem hA hn κ)
            obtain ⟨h1, h2, h3⟩ := mem_filter.1 hz
            exact mem_filter.2 ⟨h1, h2, h3.2.2⟩
          · rw [show {zt ∈ A | zt.2 = t ∧ GuessR kem zt xs (.game (.hashKey s v j h κ))} = ∅ from
              filter_eq_empty_iff.2 (by rintro ⟨z, t'⟩ _ ⟨rfl, h⟩; exact hc ⟨h.1, h.2.1⟩)]
            simp
        | hashPad s v j h k =>
          show _ ≤ ((1 : ℕ) : ℝ≥0∞) * ε * _
          rw [Nat.cast_one, one_mul]
          by_cases hc : ¬ Open (lower kem t (rafter (.game (.hashPad s v j h k) :: xs))) s v j h
          · have ho : ¬ Open (lower kem t (rafter xs)) s v j h := fun a => by
              have g := (rafter_keeps (List.suffix_cons (.game (.hashPad s v j h k)) xs)).1
              refine hc (a.imp (fun b => ?_) (g.votes ·))
              rw [known_lower] at b ⊢; exact g.known b
            refine le_trans (Nat.cast_le.2 (card_le_card fun zt hz => ?_)) (key_guessR kem hA ho k)
            obtain ⟨h1, h2, h3⟩ := mem_filter.1 hz
            exact mem_filter.2 ⟨h1, h2, h3.2⟩
          · rw [show {zt ∈ A | zt.2 = t ∧ GuessR kem zt xs (.game (.hashPad s v j h k))} = ∅ from
              filter_eq_empty_iff.2 (by rintro ⟨z, t'⟩ _ ⟨rfl, h⟩; exact hc h.1)]
            simp
        | _ => simp [GuessR]
      | _ => simp [GuessR]
    have tot : (#A : ℝ≥0∞) = ∑ t, (#{zt ∈ A | zt.2 = t} : ℝ≥0∞) := by
      rw [← Nat.cast_sum]; congr 1; exact card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    rw [split, tot, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => one t
end Seed.Setup.Caps
