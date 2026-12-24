import KeyMoves.Proof.SizesDesign
import KeyMoves.Proof.Picks
import MoulinTables.Proof.Honest.Point

/-! # The premise on the rule of the signer can be met -/
noncomputable section
namespace KeyMoves.Witness
open Finset Function Common Classical
open MoulinTables (Profile Row)

/-- **Each design has a rule that fits it,** with Moulin's ranking. On a set-up of degree `d` all members prepare, `2d + 1` of them sign, and the panels
have `⌈3d/2⌉` and `2d + 1` members. -/
def RuleExists : Prop := ∀ (T : Sorts) (D : Design T), ∃ ρ : Rule T, ρ.Ok D ∧ ρ.rank = Moulin.ranked ∧ ∀ K kind L,
  let p := ρ.profile K kind L; let d := (D.forest K kind L).degree
  p.T = 2 * d + 1 ∧ p.T₁ = (3 * d + 1) / 2 ∧ p.T₂ = 2 * d + 1 ∧ ∀ j, j ∈ p.preparers ↔ j.val + 1 ∈ L
/-- **The premises of `UnforgeableMoved` hold together, on whole set-ups at 4 to 25 lines.** In each epoch and for `N = 3f + 1`, a committee has `f` lines in
`C_K`. On each set `L` of `2f + 1` or more lines its working keys have a crew of their own, with all sets of `f` lines as seeds and the lines of `C_K` in `L`
as corrupt parties. For `f = 8` this is 17 of 25 with panels of 12 and 17, and for `f = 1` it is 3 of 4 with panels of 2 and 3. -/
def WholeCrews : Prop := ∃ (T : Sorts) (D : Design T) (C : Picks T) (ρ : Rule T), D.Ok (1 / 2 ^ 242) (1 / 2 ^ 251) (1 / 2 ^ 252) ∧ C.Ok D ∧ ρ.Ok D ∧
  D.Serves false 25 ∧ ∀ epoch, ∀ f ∈ Icc 1 8, ∃ K : Com T, K.epoch = epoch ∧ K.N = 3 * f + 1 ∧ K.Admissible D ∧ #(K.bad D) = f ∧
    ∀ L ⊆ K.all, 2 * f + 1 ≤ #L → ∀ su kid, let c := ρ.crew D C ⟨K, .whole, L, su, kid⟩
      (c.p.N, c.p.f, c.p.T, c.p.T₁, c.p.T₂, c.p.seeds + 1) = (3 * f + 1, f, 2 * f + 1, (3 * f + 1) / 2, 2 * f + 1, (3 * f + 1).choose f) ∧
        #c.p.preparers = #L ∧ #c.C = #(K.bad D ∩ L) ∧ #c.C' = f

/-- The parties whose lines lie in `S`. -/
def parties (N : ℕ) (S : Finset ℕ) : Finset (Fin N) := univ.filter fun j => j.val + 1 ∈ S
theorem card_parties {N : ℕ} {S : Finset ℕ} (h : S ⊆ Icc 1 N) : #(parties N S) = #S :=
  card_bij (fun j _ => j.val + 1) (fun _ hj => (mem_filter.1 hj).2) (fun _ _ _ _ e => Fin.ext (Nat.succ_injective e)) fun j hj => by
    have := mem_Icc.1 (h hj)
    exact ⟨⟨j - 1, by omega⟩, mem_filter.2 ⟨mem_univ _, by rwa [Nat.sub_add_cancel this.1]⟩, Nat.sub_add_cancel this.1⟩
/-- The panels are the least lines of `L`, and the widths are the least ones. -/
def profile (N d n : ℕ) (L : Finset ℕ) : Profile where
  N := N
  f := d
  T := 2 * d + 1
  T₁ := (3 * d + 1) / 2
  T₂ := 2 * d + 1
  seeds := n - 1
  preparers := parties N L
  wide _ _ := parties N (least ((3 * d + 1) / 2) L)
  narrow _ _ := parties N (least (2 * d + 1) L)
  dev := (√((Row.three.smooth₁ + 32 * 1183 ^ 2) / ((3 * d + 1) / 2 - d : ℕ)), √((Row.three.smooth₂ + 1200 ^ 2) / (2 * d + 1 - d : ℕ)))
  rank := Moulin.ranked
theorem profile_ok {N d n : ℕ} {L : Finset ℕ} (hd : 1 ≤ d) (hN : N ≤ 3 * d + 1) (h25 : N ≤ 25) (sub : L ⊆ Icc 1 N) (hL : 2 * d + 1 ≤ #L)
    (hn : n ≤ N.choose d) : (profile N d n L).Ok := by
  have s1 : 0 ≤ Row.three.smooth₁ := by unfold Row.smooth₁; positivity
  have s2 : 0 ≤ Row.three.smooth₂ := by unfold Row.smooth₂; positivity
  have w {x : ℝ} {m : ℕ} (hx : 0 ≤ x) (hm : 0 < m) : x ≤ m * √(x / m) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  have seeds : n ≤ 5200300 := hn.trans (((Nat.choose_le_choose d h25).trans (Nat.choose_le_middle d 25)).trans (by decide +kernel))
  have up : #L ≤ N := by simpa using card_le_card sub
  have panel {m : ℕ} (hm : m ≤ #L) : #(parties N (least m L)) = m := (card_parties ((least_subset ..).trans sub)).trans (card_least hm)
  refine ⟨?_, ?_, fun _ => ⟨fun _ => panel ?_, fun _ => panel hL⟩, ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, w (by positivity) ?_, w (by positivity) ?_⟩,
    MoulinTables.Honest.ranked_injective⟩ <;> (try simp only [profile, card_parties sub]) <;> omega
/-- The rule reads degree and family from the forest. -/
def rule {T : Sorts} (D : Design T) : Rule T :=
  ⟨fun K kind L => profile K.N (D.forest K kind L).degree #(D.forest K kind L).family L, Moulin.ranked, ⟨profile 4 1 4 (Icc 1 4), ∅, ∅⟩⟩
theorem rule_ok {T : Sorts} (D : Design T) : (rule D).Ok D := by
  refine ⟨⟨profile_ok le_rfl le_rfl (by norm_num) Subset.rfl (by simp) (by norm_num), rfl, Subset.rfl, Nat.zero_le _⟩, fun K kind L ok sub fits ne => ?_⟩
  obtain ⟨eN, h25⟩ := ok.2.2.2.2.2 (by by_contra n; exact ne (fits.1.1 (by simpa using n)))
  have f1 := ok.threshold_eq.2
  generalize e : D.forest K kind L = y at fits
  have key : K.f ≤ y.degree ∧ 2 * y.degree + 1 ≤ #L ∧ y.family ⊆ powersetCard y.degree K.all ∧ y.family.Nonempty := by
    cases kind
    · obtain ⟨a, b, c⟩ := fits.2.1 rfl
      exact ⟨b.ge, by omega, by rw [a, b], a ▸ powersetCard_nonempty.2 (by rw [K.card_all]; omega)⟩
    · obtain ⟨a, b, c, d⟩ := fits.2.2.1 rfl
      obtain ⟨X, hX⟩ := powersetCard_nonempty.2 (show K.f ≤ #L by omega)
      exact ⟨a, d, fun U hU => mem_powersetCard.2 (b U hU), (c X hX).imp fun _ h => h.1⟩
    · exact absurd rfl ne
  have size := card_le_card key.2.2.1
  rw [card_powersetCard, K.card_all] at size
  simp only [rule, e]
  exact ⟨profile_ok (by omega) (by omega) h25 sub key.2.1 size, rfl, rfl, rfl, Nat.sub_add_cancel (card_pos.2 key.2.2.2), fun _ h => (mem_filter.1 h).2,
    fun _ => ⟨fun _ _ h => least_subset _ _ (mem_filter.1 h).2, fun _ _ h => least_subset _ _ (mem_filter.1 h).2⟩⟩

theorem ruleExists : RuleExists := fun _ D => ⟨rule D, rule_ok D, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, fun _ => mem_filter.trans (and_iff_right (mem_univ _))⟩⟩
theorem wholeCrews : WholeCrews := by
  obtain ⟨c, D, -, -, ok, serves, -⟩ := designExists false 17 (by simp) 5 260 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num [q]) Unit
  obtain ⟨C, hC⟩ := picksExist _ D
  refine ⟨_, D, C, rule D, ok, hC, rule_ok D, serves, fun epoch f hf => ?_⟩
  obtain ⟨σ, lists⟩ := serves.lists
  have := mem_Icc.1 hf
  obtain ⟨K, -, a, b, e, adm, bad, -⟩ := lists epoch (3 * f + 1) (by omega) (by omega) (by simp; omega)
  obtain rfl : f = K.f := by omega
  refine ⟨K, a, b, adm, bad, fun L sub hL su kid => ?_⟩
  have fits : (D.forest K .whole L).Fits D L K .whole := (serves.first K L adm.1 sub (by omega)).1
  obtain ⟨e₁, e₂, -⟩ := fits.2.1 rfl
  obtain ⟨-, p₂, p₃⟩ := hC.plus K adm
  rw [Rule.crew, if_pos ⟨adm, sub, fits, nofun⟩]
  refine ⟨?_, card_parties sub, card_parties (inter_subset_right.trans sub), (card_parties p₂).trans p₃⟩
  simp only [rule, profile, e₂, e₁, card_powersetCard, K.card_all, b, Nat.sub_add_cancel (Nat.choose_pos (show K.f ≤ 3 * K.f + 1 by omega))]

end KeyMoves.Witness
