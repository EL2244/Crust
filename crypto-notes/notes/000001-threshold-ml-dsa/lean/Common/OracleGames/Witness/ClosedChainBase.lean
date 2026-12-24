import Common.OracleGames.Witness.ClosedChain
import Common.OracleGames.Proof.RelayTop
import Common.Prog
import Common.Oracle
/-! # The runs of the relay of Common.OracleGames.Witness.ClosedChain, and lower bounds on means -/
noncomputable section
namespace Common.HashChain.Closed.Wit
open Classical Function Finset
open scoped ENNReal
variable {X Y T : Type} [Fintype Y] [Nonempty Y] {Γ : Game Unit X Y T} {pass : X → Bool} {y₀ : Y}

/-- The entries D with one more. -/
def add (x : X) (y : Y) (D : Finset (X × Y)) : Finset (X × Y) := insert (x, y) D
omit [Fintype Y] [Nonempty Y] in
theorem mem_add {x : X} {y : Y} {D : Finset (X × Y)} {e} : e ∈ add x y D ↔ e = (x, y) ∨ e ∈ D := mem_insert
variable (Γ pass y₀) in
/-- The program that chance runs, from the entries D. -/
def prog (p : Prog (Ask X) (fun _ => Y) Unit) (D : Finset (X × Y)) : Prog X (fun _ => Y) Bool :=
  (((fun _ => ()) <$> (relay pass y₀).go p () fun _ => none).serve answer D).bind fun r => .ret (decide (Γ.Wins () r.2))
omit [Fintype Y] [Nonempty Y] in
theorem prog_send (x : X) (f D) : prog Γ pass y₀ (.ask (.send x) f) D = .ask x fun y => prog Γ pass y₀ (f y) (add x y D) := by
  have e (y : Y) : Count.noted (.look x) y D = add x y D := by simp [Count.noted, Probe.point, add]
  exact congrArg (Prog.ask x) (funext fun y => congrArg (prog Γ pass y₀ (f y)) (e y))
omit [Fintype Y] [Nonempty Y] in
theorem prog_marked {x : X} (h : pass x) (f D) :
    prog Γ pass y₀ (.ask (.marked x) f) D = .ask x fun y => prog Γ pass y₀ (f y) D := by
  have e : (relay pass y₀).answer (.marked x) () = .ask (.inl (.ask x)) fun y => .ret (y, ()) := if_pos h
  exact congrArg (fun t => (((fun _ => ()) <$> (down (relay pass y₀).ν t fun _ => none).bind fun r =>
    (relay pass y₀).go (f r.1.1) r.1.2 r.2).serve answer D).bind fun r => .ret (decide (Γ.Wins () r.2))) e
theorem won_gt (hω : Γ.ω = .pure ()) {p} {c : ℝ≥0∞} {e : ℝ} (he : e < c.toReal)
    (h : c ≤ lazy (fun _ => unif Y) (prog Γ pass y₀ p ∅) (fun _ => none) true) : e < won Γ (relay pass y₀) p := by
  refine he.trans_le (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (h.trans_eq ?_))
  rw [hω, Relay.run_eq]
  exact (congrArg (fun q : PMF Bool => q true) (PMF.pure_bind () fun _ => lazy _ (prog Γ pass y₀ p ∅) fun _ => none)).symm
theorem ret_wins {D U} (h : Γ.Wins () D) : 1 ≤ lazy (fun _ => unif Y) (prog Γ pass y₀ (.ret ()) D) U true :=
  ((PMF.pure_apply ..).trans (if_pos (decide_eq_true h).symm)).ge
theorem mean_ge {β : Type} (μ : PMF β) {F : β → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ b, c ≤ F b) : c ≤ ∑' b, μ b * F b :=
  le_of_eq_of_le (by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]) (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (h b) _)
/-- A mean of values that are at least 1 where P holds and at least c elsewhere. -/
theorem mean_split {β : Type} (μ : PMF β) (P : β → Prop) {F : β → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ b, P b → 1 ≤ F b)
    (h' : ∀ b, ¬ P b → c ≤ F b) : μ.toOuterMeasure {b | P b} + μ.toOuterMeasure {b | ¬ P b} * c ≤ ∑' b, μ b * F b := by
  rw [← mean_ite, ← mean_ite, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun b => ?_
  rw [mul_assoc, ← mul_add]
  refine mul_le_mul_right ?_ _
  by_cases hb : P b
  · simpa [hb] using h b hb
  · simpa [hb] using h' b hb
/-- A call whose answers each leave a chance of c at least, at a point that is drawn or not. -/
theorem ask_ge {x : X} {f : Y → Prog X (fun _ => Y) Bool} {U : X → Option Y} {c : ℝ≥0∞}
    (h : ∀ y, c ≤ lazy (fun _ => unif Y) (f y) U true ∧ c ≤ lazy (fun _ => unif Y) (f y) (update U x (some y)) true) :
    c ≤ lazy (fun _ => unif Y) (.ask x f) U true := by
  cases e : U x with
  | some y => rw [lazy_some _ e]; exact (h y).1
  | none => rw [lazy_none _ e, PMF.bind_apply]; exact mean_ge _ fun y => (h y).2
/-- A last look at a new point wins with the share of the values that meet P. -/
theorem last_ge {x : X} {D U} (hx : U x = none) (P : Y → Prop) (h : ∀ y, P y → Γ.Wins () (add x y D)) :
    (unif Y).toOuterMeasure {y | P y} ≤
      lazy (fun _ => unif Y) (prog Γ pass y₀ (.ask (.send x) fun _ => .ret ()) D) U true := by
  rw [prog_send, lazy_none _ hx, PMF.bind_apply]
  exact le_self_add.trans (mean_split _ P (c := 0) (fun y hy => ret_wins (h y hy)) fun _ _ => zero_le)
theorem share (s : Finset Y) {P : Y → Prop} (h : ∀ y, y ∈ s ↔ P y) :
    (unif Y).toOuterMeasure {y | P y} = #s / Fintype.card Y := by
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_of_finset' (p := {y | P y}) s h]
theorem share_le (s : Finset Y) {A : Set Y} (h : ∀ y ∈ A, y ∈ s) (n d : ℕ) (hd : 0 < d) (hn : #s ≤ n)
    (e : n * d = Fintype.card Y) {γ : ℝ} (hγ : γ = 1 / d) : (unif Y).toOuterMeasure A ≤ .ofReal γ := by
  subst hγ
  refine (MeasureTheory.measure_mono (t := {y | y ∈ s}) h).trans ((share s fun _ => .rfl).trans_le ?_)
  have pos : n ≠ 0 := fun h => by simp [h] at e; exact Fintype.card_ne_zero e.symm
  rw [← e, one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hd), ENNReal.ofReal_natCast, Nat.cast_mul]
  refine (ENNReal.div_le_div_right (Nat.cast_le.2 hn) _).trans_eq ?_
  rw [div_eq_mul_inv, ENNReal.mul_inv (.inl (by exact_mod_cast pos)) (.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast pos) (ENNReal.natCast_ne_top _), one_mul]
omit [Fintype Y] [Nonempty Y] in
theorem points {a : Probe X → Bool} (ha : ∀ x, pass x → a (.ask x)) :
    Law.Pointwise o (Sum.elim a fun _ => true) 1 (relay pass y₀).answer := by
  rintro (x | _ | x) s h
  · by_cases hx : pass x
    · exact ⟨.ask (.inl (.ask x)) .ret, ⟨ha x hx, one_pos, fun _ => trivial⟩, if_pos hx⟩
    · exact ⟨.ret y₀, trivial, if_neg hx⟩
  · exact ⟨.ret y₀, trivial, rfl⟩
  · cases h
omit [Fintype Y] [Nonempty Y] in
theorem fit_iff {a : Probe X → Bool} (ha : ∀ x, pass x → a (.ask x)) {p n m} : Fit Γ (relay pass y₀) p a n m ↔
    (relay pass y₀).Mine o (fun _ => true) p () (fun _ => none) n ∧
      (relay pass y₀).Mine o (fun c => (Γ.part () c.point).isSome) p () (fun _ => none) m := by
  refine ⟨fun h => ⟨(Relay.mine_iff _).1 h.1.2, (Relay.mine_iff _).1 h.2.1.2⟩, fun h =>
    ⟨⟨points ha, (Relay.mine_iff _).2 h.1⟩, ⟨points ha, (Relay.mine_iff _).2 h.2⟩, ?_⟩⟩
  rintro (x | _ | x) s h h'
  exacts [absurd rfl h', trivial, nomatch h]
omit [Fintype Y] [Nonempty Y] in
theorem mine_send {c : Probe X → Bool} {x f w n n'} (hc : (c (.look x)).toNat ≤ w) (l : w + n' ≤ n)
    (h : ∀ u m, n' ≤ m → (relay pass y₀).Mine o c (f u) () (fun _ => none) m) :
    (relay pass y₀).Mine o c (.ask (.send x) f : Prog (Ask X) (fun _ => Y) Unit) () (fun _ => none) n :=
  ⟨by simp [o]; omega, fun u => h u _ (by simp [o]; omega)⟩
omit [Fintype Y] [Nonempty Y] in
theorem ruled (counted : Counted) {p : Prog (Ask X) (fun _ => Y) Unit} {q : ℕ} (h : Law.Calls (fun x => o x && k x) p q)
    (ν n m : ℕ) {γ ε : ℝ} (h0 : 0 ≤ γ) (h1 : 0 ≤ ε) : Resists o k p ν n m γ ε (value q ν n m γ ε) :=
  counted _ _ _ o k p q ν n m γ ε h h0 h1
end Common.HashChain.Closed.Wit
