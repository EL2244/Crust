import Glaze.Finer.Game.Proof.Generated.PlantWritesPlanted
import Glaze.Finer.Game.Proof.Generated.PlantWritesFill
-- A copy of `Glaze.Game.Proof.Generated.PlantWritesCoin` for cells of 11 bits and more signers.
/-! # Writing a deal into the oracles: the call that opens a coin -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Writing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ} {σ : Type} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ Q q : ℕ}
  {μ : Deals' Γ R} {ν : Noises Γ R} {m : Mach Γ R} {v : Entries Γ.ρ} {i : Party Γ.ρ}

theorem rare {α β : Type} [Fintype α] [Nonempty α] (big : 2 ^ 256 ≤ Fintype.card α) {S : Set β} (h : S.encard ≤ Q) {f : α → β} (inj : Injective f) :
    mean (Common.unif α) (fun a => ind (f a ∈ S)) ≤ Q / 2 ^ 256 := by
  refine (mean_unif_set (f ⁻¹' S) Q ((Set.encard_le_encard_of_injOn (f := f) (t := S) (fun _ k => k) inj.injOn).trans h)).trans ?_
  gcongr; exact_mod_cast big
theorem card_seed : 2 ^ 256 ≤ Fintype.card B32 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
theorem card_digest : 2 ^ 256 ≤ Fintype.card Dig := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
theorem clean_of {T : Tab (Ora₅.Ans (ρ := Γ.ρ))} {coins rho salt} (a : T (.salt v coins) = none) (b : .inr (.inl rho) ∉ names T)
    (c : .inr (.inr salt) ∉ names T) : Clean T v coins rho salt :=
  ⟨a, by_contra fun k => b ⟨_, k, rfl⟩, fun _ _ => by_contra fun k => c ⟨_, k, rfl⟩, fun _ _ => by_contra fun k => c ⟨_, k, rfl⟩,
    fun _ _ _ => by_contra fun k => c ⟨_, k, rfl⟩⟩
theorem mean_drawing (g : Drawn Γ.ρ → ℝ≥0∞) : mean (drawing (deal Γ.ρ)) g = mean (Common.unif Rho) fun rho => mean (Common.unif Mat) fun A =>
    mean (deal Γ.ρ) fun d => mean (Common.unif (PairKeys Γ.ρ)) fun K => g ((rho, A), d, K) := by
  simp only [drawing, mean_bind', mean_pure']
  exact mean_unif_prod _
/-- The view gets its number. -/
theorem numbered {β : Type} {F F'} (N : Next (β := β) C R₀ Q q F F') (H : Host Γ σ) (h : σ) (b : β) (I : Inv C R₀ Q (q + 3) μ ν m) (d : Due C m v) :
    F ((b, counted m v ⟨m.count, d.2.2⟩), h) ≤
      both C μ ν (fun X => mean (lawWith H (numbering C 4 X v (strip m)) h) fun r => F' X ((b, r.1), r.2)) +
      (left R₀ Q (counted m v ⟨m.count, d.2.2⟩) + (Q / 2 ^ 256 + Q / 2 ^ 256) + ind (.inl (v, coinsOf m v) ∈ names m.table)) := by
  by_cases free : m.table (.salt v (coinsOf m v)) = none; swap
  · rw [ind_pos ⟨_, free, rfl⟩]; exact (N.one _).trans (le_add_self.trans le_add_self)
  set r : Fin R := ⟨m.count, d.2.2⟩ with hr
  let G (salt : Dig) (x : Drawn Γ.ρ) (κ : Finset (Party Γ.ρ) → B32) := mean μ fun y => mean ν fun ψ => F' (build C (upd y r x) ψ)
    ((b, { counted (strip m) v r with table := fun z => planted C m v x salt κ (.ora z) }.halt (¬ Clean m.table v (coinsOf m v) x.1.1 salt)), h)
  have right : both C μ ν (fun X => mean (lawWith H (numbering C 4 X v (strip m)) h) fun r => F' X ((b, r.1), r.2)) =
      mean (Common.unif Dig) fun salt => mean (drawing (deal Γ.ρ)) fun x => mean (Common.unif _) (G salt x) := by
    rw [both, I.deals r le_rfl, mean_comm (Common.unif Dig)]
    refine congrArg _ (funext fun x => ?_)
    change mean μ (fun y => mean ν fun ψ => mean (lawWith H (numbering C 4 (build C (upd y r x) ψ) v (strip m)) h) fun r' =>
      F' (build C (upd y r x) ψ) ((b, r'.1), r'.2)) = _
    simp only [numbering_four C (m := strip m) d, mean_lawWith_sample_seq, mean_lawWith_pure, G]
    simp only [mean_comm ν (Common.unif _), mean_comm μ (Common.unif _)]
    refine congrArg _ (funext fun salt => congrArg _ (funext fun κ => congrArg _ (funext fun y => congrArg _ (funext fun ψ => ?_))))
    have e : plant C (strip m).toLab v (early C (build C (upd y r x) ψ r).1) salt κ = fun z => planted C m v x salt κ (.ora z) :=
      funext fun z => (plant_eq C m v _ ψ r salt κ z).trans (by rw [upd_self])
    have e' : (build C (upd y r x) ψ r).1.1.1 = x.1.1 := by simp only [build, upd_self]
    exact congrArg₂ (fun T rho => F' _ ((b, { counted (strip m) v r with table := T }.halt (¬ Clean m.table v (coinsOf m v) rho salt)), h)) e e'
  have size : (names m.table).encard ≤ Q := le_self_add.trans I.size
  calc F ((b, counted m v r), h) = mean (Common.unif (Dig × Rho)) fun y =>
        F ((b, put (counted m v r) (update (cells m) (.ora (.salt v (coinsOf m v))) (some y))), h) :=
        N.fills b (counted m v r) h (.ora (.salt v (coinsOf m v))) (cells m) trivial free
    _ ≤ mean (Common.unif Dig) fun salt => mean (Common.unif Rho) fun rho => ((mean (Common.unif Mat) fun A => mean (deal Γ.ρ) fun d =>
          mean (Common.unif (PairKeys Γ.ρ)) fun K => mean (Common.unif _) (G salt ((rho, A), d, K))) + left R₀ Q (counted m v r)) +
          (ind (.inr (.inl rho) ∈ names m.table) + ind (.inr (.inr salt) ∈ names m.table)) := by
        rw [mean_unif_prod]
        refine mean_mono _ fun salt _ => mean_mono _ fun rho _ => ?_
        by_cases a : .inr (.inl rho) ∈ names m.table
        · rw [ind_pos a]; exact (N.one _).trans (le_self_add.trans le_add_self)
        by_cases a' : .inr (.inr salt) ∈ names m.table
        · rw [ind_pos a']; exact (N.one _).trans (le_add_self.trans le_add_self)
        have clean := clean_of free a a'
        refine le_trans (le_of_eq_of_le (fill_law (C := C) (N.fills b (counted m v r) h) m v salt rho clean (I.good.apart v d.2.1)) ?_) le_self_add
        simp only [← mean_add_const]
        refine mean_mono _ fun A _ => mean_mono _ fun x hx => mean_mono _ fun K _ => mean_mono _ fun κ _ => ?_
        refine (N.le _ _ h _ _ (planted_inv (x := ((rho, A), x, K)) (κ := κ) I d clean hx)).trans (le_of_eq (congrArg₂ _ ?_ rfl))
        simp only [both, mean_map, G, halt_of _ (not_not.2 clean)]; rfl
    _ ≤ _ := by
        simp only [mean_add, mean_const, right, mean_drawing, add_assoc]
        gcongr
        · exact rare card_seed size fun _ _ e => by simpa using e
        · exact (rare card_digest size fun _ _ e => by simpa using e).trans le_self_add
theorem step_coin (i run v) : Step test C n Qr R₀ (.act i run (.coin v)) := by
  intro R σ H X₀ Q q F F' m h μ ν N I a
  have three : 3 ≤ cost (.act i run (.coin v)) := by
    have : 2 ^ 2 ≤ 2 ^ (Γ.ρ.N + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [cost]; omega
  have I' (c) := tossed_inv (I.mono (q' := q + 3) (by omega)) a c
  have low (k) (hk : 2 ≤ k) (X) (m : Mach Γ R) (a : m.Allows C n Qr R₀ (.act i run (.coin v))) (φ) :
      mean (lawWith H (machine test C n Qr R₀ k X (.act i run (.coin v)) m) h) φ = mean (Common.unif B32) fun c =>
        mean (lawWith H (numbering C k X v (tossed m i run v c)) h) fun r => φ ((c, r.1), r.2) := by
    rw [machine_of test a, answer_coin test C hk]
    simp only [mean_lawWith_map, mean_lawWith_sample_seq]; rfl
  have e (c) : tossed (strip m) i run v c = strip (tossed m i run v c) := rfl
  simp only [low 3 (by norm_num) X₀ m a, low 4 (by norm_num) _ _ ((allows_strip m _).2 a), e, both, mean_comm ν (Common.unif _),
    mean_comm μ (Common.unif _)]
  by_cases d : (∀ l ∉ C, l ≠ i → m.opened v l ≠ none) ∧ m.number v = none ∧ m.count < R
  · have d' (c) : Due C (tossed m i run v c) v := due_iff.2 d
    have lt : m.count < R₀ := (I' 0).good.count_lt (d' 0) a.1
    simp only [numbering_three C (d' _), mean_lawWith_pure]
    refine (mean_mono _ fun c _ => numbered N H h c (I' c) (d' c)).trans ?_
    simp only [mean_add, mean_const, both]
    gcongr ?_ + ?_
    · exact le_rfl
    have names' (c) : names (tossed m i run v c).table = names m.table := names_congr fun z l => tossed_table run c l
    have := rare card_seed (le_self_add.trans I.size) (f := fun c => .inl (v, coinsOf (tossed m i run v c) v)) fun c c' e => by
      have := congrFun (Prod.mk.inj (Sum.inl.inj e)).2 i
      rwa [coinsOf_tossed, coinsOf_tossed] at this
    simp only [names']
    calc _ ≤ (R₀ - (m.count + 1) : ℕ) * (3 * Q / 2 ^ 256 : ℝ≥0∞) + (Q / 2 ^ 256 + Q / 2 ^ 256) + Q / 2 ^ 256 := add_le_add (add_le_add (mean_le _ fun _ _ => le_rfl) le_rfl) this
      _ = left R₀ Q m := by
        rw [left, show R₀ - m.count = R₀ - (m.count + 1) + 1 by omega, Nat.cast_add_one]
        simp only [div_eq_mul_inv]; ring
  · have d' (c) : ¬ Due C (tossed m i run v c) v := mt due_iff.1 d
    have d₄ (c) : ¬ Due C (strip (tossed m i run v c)) v := d' c
    simp only [numbering_not C (d' _), numbering_not C (d₄ _), mean_lawWith_pure]
    rw [← mean_add_const]
    exact mean_mono _ fun c _ => N.le c _ h μ ν ((I' c).mono (Nat.le_add_right ..))

end Glaze.Game.Generated.Plant.Writing
