import SeedEngine.Proof.Game.Tape
import SeedEngine.Proof.Moduli
/-! The chance that a new expansion of a coin is lucky. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile}

variable (G) in
/-- The bound for the first coin and for the second. -/
def luckOf : Bool → ℝ≥0∞
  | false => ∑ m, 1 / ((G.modulus m).p : ℝ≥0∞) ^ (G.modulus m).sums
  | true => (univ.sup fun m => (G.modulus m).bound : ℕ) / G.star

theorem luck_sum : luckOf G false + luckOf G true = .ofReal G.perLink := by
  have hs : (0 : ℝ) < G.star := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  rw [perLink, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos hs, ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine congrArg₂ _ (sum_congr rfl fun m _ => ?_) rfl
  have hp : (0 : ℝ) < (G.modulus m).p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  rw [ENNReal.ofReal_div_of_pos (pow_pos hp _), ENNReal.ofReal_pow hp.le, ENNReal.ofReal_natCast, ENNReal.ofReal_one]

theorem eps_small (ok : G.Ok) {P : G.Program} (hP : P.Shape X) (W : G.World) (v : G.Seen) {j : G.H} (hj : j ∈ P.dealers)
    (t : G.Sums) : |eps P W v j t| < (univ.sup fun m => (G.modulus m).bound : ℕ) := by
  have lt := (ok.sizes t.1).under _ (shape_le_most hP hj v t fun l i => P.leafBit j none W v (.num l i) ≠ 0) _
    (ZMod.val_lt (P.reply v (.note j t) : G.Res t.1)) _ (number_le _ fun i => P.leafBit j none W v (.nu t i) ≠ 0) _
    (number_bits_lt fun i => P.leafBit j none W v (.quot t i) ≠ 0)
  refine lt_of_lt_of_le (b := ((G.modulus t.1).bound : ℤ)) ?_ ?_
  · unfold eps
    split_ifs
    exacts [lt, abs_zero.trans_lt ((abs_nonneg _).trans_lt lt)]
  exact_mod_cast le_sup (f := fun m => (G.modulus m).bound) (mem_univ t.1)

/-- Uniform weights cancel a false tie in all sums of its modulus with small chance. -/
theorem first_coins (ok : G.Ok) (gap : G.PerTie) (c : (t : G.Sums) → G.Res t.1) (h : gap ≠ 0) :
    mean (unif ((t : G.Sums) → G.Tie t.1 → G.Res t.1)) (fun lam => ind (∀ t, ∑ ι, lam t ι * gap ⟨t.1, ι⟩ + c t = 0)) ≤
      luckOf G false := by
  obtain ⟨⟨m, ι⟩, hι⟩ := Function.ne_iff.1 h
  have : Fact (G.modulus m).p.Prime := ⟨(ok.sizes m).prime⟩
  let φ : ((t : G.Sums) → G.Tie t.1 → G.Res t.1) →+ (Fin (G.modulus m).sums → G.Tie m → G.Res m) :=
    ⟨⟨fun lam t => lam ⟨m, t⟩, rfl⟩, fun _ _ => rfl⟩
  have hφ : Surjective φ := fun w =>
    ⟨fun t => update (β := fun m => Fin (G.modulus m).sums → G.Tie m → G.Res m) 0 m w t.1 t.2, by
      funext t
      simp [φ]⟩
  refine (mean_ind_mono _ (E' := fun lam => ∀ t, ∑ ι, φ lam t ι * gap ⟨m, ι⟩ + c ⟨m, t⟩ = 0) fun lam _ k t => k ⟨m, t⟩).trans ?_
  rw [link_mean_onto φ hφ fun w => ind (∀ t, ∑ ι, w t ι * gap ⟨m, ι⟩ + c ⟨m, t⟩ = 0)]
  have ne : (fun ι : G.Tie m => (gap ⟨m, ι⟩ : G.Res m)) ≠ 0 := fun e => hι (congrFun e ι)
  refine (first_coin (q := (G.modulus m).p) _ (fun t : Fin (G.modulus m).sums => (c ⟨m, t⟩ : G.Res m)) ne).le.trans ?_
  exact single_le_sum (f := fun m => 1 / ((G.modulus m).p : ℝ≥0∞) ^ (G.modulus m).sums) (fun _ _ => zero_le) (mem_univ m)

theorem mass_first {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] {E : A × B → Prop} {E' : A → Prop} {ε : ℝ≥0∞}
    (h : ∀ o, E o → E' o.1) (b : mean (unif A) (fun a => ind (E' a)) ≤ ε) : mean (unif (A × B)) (fun o => ind (E o)) ≤ ε := by
  refine (mean_ind_mono _ fun o _ => h o).trans ?_
  rw [mean_unif_prod]
  simpa only [mean_const] using b

theorem mass_second {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] {E : A × B → Prop} {E' : B → Prop} {ε : ℝ≥0∞}
    (h : ∀ o, E o → E' o.2) (b : mean (unif B) (fun a => ind (E' a)) ≤ ε) : mean (unif (A × B)) (fun o => ind (E o)) ≤ ε := by
  refine (mean_ind_mono _ fun o _ => h o).trans ?_
  rw [mean_unif_prod]
  simpa only [mean_const] using b

theorem mass_none {A : Type} (p : PMF A) {E : A → Prop} {ε : ℝ≥0∞} (h : ∀ o, ¬ E o) : mean p (fun o => ind (E o)) ≤ ε :=
  mean_le _ fun o _ => (ind_neg (h o)).le.trans zero_le

theorem lucky_mass (ok : G.Ok) {P : G.Program} (hP : P.Shape X) (W : G.World) (v : G.Seen) (b : Bool) :
    mean (unif G.Expansion) (fun o => ind (Lucky P W v o b)) ≤ luckOf G b := by
  cases b with
  | false =>
    by_cases h : P.gap W.toHand (P.replies v) = 0
    · exact mass_none _ fun o i => i.1 h
    · exact mass_first (fun o i => i.2)
        (first_coins ok _ (fun t => ∑ j ∈ P.dealing t.1, (Program.nu j t none W - (numN P W v j t : G.Res t.1))) h)
  | true =>
    by_cases h : ∃ j ∈ P.dealers, eps P W v j ≠ 0 ∧ ∀ l ∈ P.dealers, l < j → eps P W v l = 0
    · obtain ⟨j, hj, e, m⟩ := h
      refine mass_second (fun o ⟨l, hl, e', m', i⟩ => ?_) (second_coin (n := G.star) (eps P W v j) e (eps_small ok hP W v hj))
      rcases lt_trichotomy l j with c | c | c
      exacts [absurd (m l hl c) e', c ▸ i, absurd (m' j hj c) e]
    · exact mass_none _ fun o ⟨l, hl, e', m', _⟩ => h ⟨l, hl, e', m'⟩

end SeedEngine.Proof.Game
