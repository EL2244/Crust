import RimeCapped.Witness.TwiceCalls
/-! # All oracles in one table, and chains of new points -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row
open scoped ENNReal
variable {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type}

/-! ## One table for two families -/
def joined (T : Tab V) (U : Tab V') : Tab (Two V V') | .inl z => T z | .inr z => U z
theorem lazy_aside (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (p : Prog (Z ⊕ Z') (Two V V') α) (T : Tab V) (U : Tab V') :
    lazy ν (Prod.fst <$> p.serve (keeps ν') U) T = lazy (V := Two V V') (fun | .inl z => ν z | .inr z => ν' z) p (joined T U) := by
  induction p generalizing T U with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b T U)
  | ask z k ih =>
    rcases z with z | z
    · have e (v) : joined (update T z (some v)) U = @update _ _ (fun a b => propDecidable (a = b)) (joined T U) (.inl z) (some v) := funext fun
        | .inl y => by by_cases c : y = z; · subst c; simp [joined]
                       · simp [joined, c]
        | .inr y => by simp [joined]
      show lazy ν (.ask z fun v => Prod.fst <$> (k v).serve (keeps ν') U) T = _
      rcases h : T z with _ | v <;> simp only [lazy, joined, h, ih, e]
    · have e (v) : joined T (update U z (some v)) = @update _ _ (fun a b => propDecidable (a = b)) (joined T U) (.inr z) (some v) := funext fun
        | .inl y => by simp [joined]
        | .inr y => by by_cases c : y = z; · subst c; simp [joined]
                       · simp [joined, c]
      rcases h : U z with _ | v <;> simp only [Prog.serve, keeps, lazy, joined, h, ← e, ← ih] <;> rfl

/-! ## A value at a new point, and at the point that it names -/
variable {ν : (z : Z) → PMF (V z)} {N : ℕ} {ε γ : ℝ≥0∞}
variable (ν N) in
/-- If the table lacks z, each run within N points in all ends in a table that meets Hit with a chance of at most ε. -/
def Rare (z : Z) (Hit : Tab V → Prop) (ε : ℝ≥0∞) : Prop := ∀ (α : Type) (p : Prog Z V α) n T, p.Calls (fun _ => true) n → Tab.size T + n ≤ N →
  T z = none → mean (lawWith (ro ν) p T) (fun r => ind (Hit r.2)) ≤ ε
theorem rare_of {z : Z} {Hit : V z → Tab V → Prop} (h : ∀ (α : Type) (p : V z → Prog Z V α) n T, (∀ v, (p v).Calls (fun _ => true) n) →
    Tab.size T + 1 + n ≤ N → mean (ν z) (fun v => mean (lawWith (ro ν) (p v) (update T z (some v))) fun r => ind (Hit v r.2)) ≤ ε) :
    Rare ν N z (fun T => ∃ v, T z = some v ∧ Hit v T) ε := by
  intro α p n T hp hN hz
  induction p generalizing n T with
  | ret a => simp [lawWith, hz, ind]
  | draw l k ih => rw [lawWith, mean_bind]; exact mean_le _ fun b _ => ih b n T (hp b) hN hz
  | ask y k ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hp.1).symm⟩
    have hN : Tab.size T + 1 + n ≤ N := by rwa [add_assoc, add_comm 1, ← Nat.cast_add_one]
    rw [lawWith, mean_bind]
    by_cases c : y = z
    · subst c
      rw [ro_none ν hz, mean_map]
      refine (mean_mono _ fun v _ => mean_ind_mono _ fun r m ⟨w, e, k⟩ => ?_).trans (h α k n T hp.2 hN)
      rwa [Option.some.inj (((can_of_ro m).1.1 y v (update_self y (some v) T)).symm.trans e)]
    · refine mean_le _ fun r m => ih r.1 n r.2 (hp.2 _) ((add_le_add_left (ro_size ν m) _).trans hN) ?_
      rw [(mem_ro ν m).1, update_of_ne (Ne.symm c), hz]
theorem rare_value {z : Z} {W : V z → Prop} (h : mean (ν z) (fun v => ind (W v)) ≤ ε) : Rare ν N z (fun T => ∃ v, T z = some v ∧ W v) ε :=
  rare_of fun _ _ _ _ _ _ => by simpa only [mean_const] using h
/-- A point that is drawn with small masses is new, but for a chance of N γ. -/
theorem mean_new (l : PMF β) (g : β → Z) (hg : ∀ y, mean l (fun v => ind (g v = y)) ≤ γ) {T : Tab V} (hT : Tab.size T ≤ N) {φ : β → ℝ≥0∞}
    (h1 : ∀ v, φ v ≤ 1) (h : ∀ v, T (g v) = none → φ v ≤ ε) : mean l φ ≤ ε + N * γ := by
  refine (mean_le_add_bad l (g' := fun _ => ε) (B := fun v => g v ∈ Tab.dom T) h1 fun v _ k => h v (not_not.1 k)).trans ?_
  rw [mean_const, ← mean_map (g := fun y => ind (y ∈ Tab.dom T))]
  exact add_le_add_right (mean_ind_mem_le _ (fun y => by rw [← mean_ind_eq, mean_map]; exact hg y) _ _ hT) _
theorem rare_step {z : Z} (g : V z → Z) (hg : ∀ y, mean (ν z) (fun v => ind (g v = y)) ≤ γ) {Hit : V z → Tab V → Prop}
    (h : ∀ v, Rare ν N (g v) (Hit v) ε) (ne : ∀ v, g v ≠ z) : Rare ν N z (fun T => ∃ v, T z = some v ∧ Hit v T) (ε + N * γ) :=
  rare_of fun α p n T hp hN => mean_new _ g hg (T := T) (le_self_add.trans (le_self_add.trans hN)) (fun _ => mean_ind_le_one _ _) fun v e =>
    h v α _ n _ (hp v) ((add_le_add_left (Tab.size_update_le ..) _).trans hN) (by rw [update_of_ne (ne v), e])

/-! ## The oracles of the game -/
variable {ρ : Row} {D : Draws ρ}
abbrev Point (ρ : Row) := Bytes ⊕ Cell ρ ⊕ Dig
abbrev Ans (D : Draws ρ) : Point ρ → Type := Two (fun _ => Out) (Two (Cell.Ans D) fun _ => Dig)
variable (D) in
def laws : (z : Point ρ) → PMF (Ans D z) | .inl _ => unif Out | .inr (.inl c) => c.law D | .inr (.inr _) => unif Dig
abbrev cell (c : Cell ρ) : Point ρ := .inr (.inl c)
/-- The chance that p gives a true value, from the table T of all oracles. -/
def from' (p : Code D Prop) (T : Tab (Ans D)) : ℝ≥0∞ := mean (lawWith (ro (laws D)) p T) fun r => ind r.1
theorem pr_onH (p : Code D Prop) : Pr (onH p) = (from' p fun _ => none).toReal := by
  rw [Pr, law_eq_lazy, onH, aside, lazy_aside, lazy_eq_lawWith, ← mean_ind_true, mean_map]
  congr 3
  · congr 2; funext z; rcases z with _ | _ | _ <;> rfl
  · funext z; rcases z with _ | _ <;> rfl
theorem from_bind (p : Code D α) (f : α → Code D Prop) (T) :
    from' (p >>= f) T = mean (lawWith (ro (laws D)) p T) fun r => from' (f r.1) r.2 := mean_lawWith_seq ..
theorem from_le_one (p : Code D Prop) (T) : from' p T ≤ 1 := mean_ind_le_one _ _
/-- Answers that extend a table. -/
def Ora.over (T : Tab (Ans D)) : Ora D :=
  ⟨fun y => (T (.inl y)).getD 0, .univ, fun c => (T (cell c)).getD (c.law D).support_nonempty.some, fun _ _ => True⟩
theorem Can.over {T : Tab (Ans D)} {p : Code D α} {a} (c : Can (fun z v => T z = some v) p a) : Can (Ora.over T).rel p a :=
  c.mono fun
    | .inl y, v, k => ⟨by show v = (T (.inl y)).getD 0; rw [k]; rfl, trivial⟩
    | .inr (.inl c), v, k => by show v = (T (cell c)).getD _; rw [k]; rfl
    | .inr (.inr _), _, _ => trivial
/-- A true value needs P, on all answers that agree with the table. -/
theorem from_le_ind {p : Code D Prop} {T} {P : Prop} (h : ∀ O : Ora D, (∀ c v, T (cell c) = some v → O.C c = v) → Can O.rel p True → P) :
    from' p T ≤ ind P := mean_le _ fun r m => ind_mono fun t => h (.over r.2)
  (fun c v e => by show (r.2 (cell c)).getD _ = v; rw [(can_of_ro m).1.1 _ _ e]; rfl) (eq_true t ▸ (can_of_ro m).2.over)
variable {i : Fin ρ.T} {𝒜 : (Rho × Mat) × List ρ.Samples → Lead D α} {E : α → State ρ → Pair → Prop} {δ : ℝ}
theorem odds_le (h0 : 0 ≤ δ) (h : ∀ a x l, from' ((𝒜 (a, l)).serve (answer D i a x) start >>= fun r => pure (E r.1 r.2 x)) (fun _ => none) ≤ .ofReal δ) :
    odds D (answer D i) 𝒜 (fun v => pure (E v.out v.state v.x)) ≤ δ := by
  rw [odds_eq, pr_onH]
  refine ENNReal.toReal_le_of_le_ofReal h0 ?_
  rw [watch, from', mean_lawWith_sample_seq]
  refine mean_le _ fun a _ => ?_
  rw [mean_lawWith_sample_seq]
  refine mean_le _ fun o _ => ?_
  rcases o with _ | ⟨x, l⟩
  · simp [ind]
  have := serve_abs (abs := Prod.fst) (h := logged (answer D i a x)) (h' := answer D i a x) (fun m u => by simp [logged]) (𝒜 (a, l)) (start, [])
  have k := h a x l
  rw [← this, bind_map_left] at k
  exact k

/-! ## Commit reads new points -/
theorem mean_dig (f : Dig → β) (inj : Injective f) (y) : mean (unif Dig) (fun v => ind (f v = y)) ≤ 1 / 2 ^ 512 := by
  have := mean_unif_set {v | f v = y} 1 (Set.encard_le_one_iff.2 fun _ _ a b => inj (a.trans b.symm))
  rwa [card_Dig, Nat.cast_one] at this
theorem mean_seed (f : Seed → β) (inj : Injective f) (y) : mean (unif Seed) (fun v => ind (f v = y)) ≤ 1 / 2 ^ 384 := by
  have := mean_unif_set {v | f v = y} 1 (Set.encard_le_one_iff.2 fun _ _ a b => inj (a.trans b.symm))
  rwa [card_Seed, Nat.cast_one] at this
/-- The token of a Commit, with a property of the table at its end. -/
theorem commit_le {A gid} {Hit : Dig → Tab (Ans D) → Prop} {g : Dig → Point ρ} (inj : Injective g) (ne : ∀ l v, g v ≠ .inr (.inr l))
    (h : ∀ tk, Rare (laws D) N (g tk) (Hit tk) ε) {T} (hT : Tab.size T + (ρ.K + 5 : ℕ) ≤ N) {φ : Option _ × Tab (Ans D) → ℝ≥0∞} (h1 : ∀ r, φ r ≤ 1)
    (k : ∀ r, Grows (laws D) T r.2 → φ r ≠ 0 → ∃ b u, r.1 = some (b, u) ∧ ((∀ j, ∃ v, r.2 (cell (.draw u.tk 0 j)) = some v ∧ D.nonce A v = some (u.y j)) →
      r.2 (cell (.seeds u.tk)) = some (u.sd, u.sd') → (∃ p, r.2 (cell (.low gid i u.sd)) = some (u.cm, p)) →
      (∃ p, r.2 (cell (.high gid i u.sd')) = some (u.cm', p)) → Hit u.tk r.2)) :
    mean (lawWith (ro (laws D)) (commit D i A gid).run T) φ ≤ ε + N * (1 / 2 ^ 512) + N * (1 / 2 ^ 512) + N * (1 / 2 ^ 384) := by
  have dig {f : Dig → Point ρ} (inj : Injective f) (y) : mean (unif Dig) (fun v => ind (f v = y)) ≤ 1 / 2 ^ 512 := by
    exact mean_dig f inj y
  have chain (fresh) := rare_step (ν := laws D) (z := cell (.token gid i fresh)) (fun l => .inr (.inr l)) (dig fun _ _ e => by cases e; rfl)
    (fun l => rare_step (ν := laws D) (z := .inr (.inr l)) g (dig inj) h (ne l)) nofun
  let rest (fresh : Seed) : Step D _ := do
    let tk ← Code.own D (← Code.ask D (.token gid i fresh))
    let y ← need (every (← (each _ fun j => D.nonce A <$> Code.ask D (.draw tk 0 j) : Code D _)))
    let (sd, sd') ← Code.ask D (.seeds tk)
    let (cm, p) ← Code.ask D (.low gid i sd); let (cm', p') ← Code.ask D (.high gid i sd')
    let p ← need p; let p' ← need p'
    pure ((cm, cm', fun j => index (image A (y j)) + pad (p j) (p' j).1), (⟨tk, sd, sd', cm, cm', fun j => (p' j).2, y⟩ : Committed ρ))
  rw [show (commit D i A gid).run = sample (unif Seed) >>= fun f => (rest f).run from rfl, mean_lawWith_sample_seq]
  refine mean_new _ (fun f => cell (.token gid i f)) (fun y => ?_) (le_self_add.trans hT) (fun _ => mean_le_one _ h1) fun f e => ?_
  · exact mean_seed _ (fun _ _ e => by cases e; rfl) y
  have one (z) : (call z : Code D _).Calls (fun _ => true) 1 := .call_one _
  refine (mean_mono _ fun r m => ?_).trans (chain f _ (rest f).run _ T (.mono (calls_lbind (one _) fun _ => calls_lbind (one _) fun _ =>
    calls_lbind (.each fun _ => (one _).map) fun _ => calls_ozero (calls_need _) fun _ => calls_lbind (one _) fun _ => calls_lbind (one _) fun _ =>
      calls_lbind (b := 0) (one _) fun _ => calls_ozero (calls_need _) fun _ => calls_ozero (calls_need _) fun _ => trivial) (by omega)) hT e)
  by_cases z : φ r = 0
  · exact z.trans_le zero_le
  obtain ⟨b, u, e₁, k⟩ := k r (can_of_ro m).1 z
  have c := (can_of_ro m).2
  rw [e₁] at c
  simp only [rest, ↓ can_lbind, can_obind, can_need, can_opure, reduceCtorEq, and_false, false_or, Code.ask, Code.own, can_call, can_each, can_map,
    Option.some.injEq, Prod.mk.injEq] at c
  obtain ⟨l, c₁, tk, c₂, w, c₃, y, c₄, sd, c₅, lo, c₆, hi, c₇, p, -, p', -, -, rfl⟩ := c
  refine (h1 r).trans (ind_pos ⟨l, c₁, tk, c₂, k (fun j => ?_) c₅ ⟨_, c₆⟩ ⟨_, c₇⟩⟩).ge
  obtain ⟨v, a, b⟩ := c₃ j
  exact ⟨v, a, b ▸ congrFun (every_eq_some.1 c₄.symm) j⟩
end RimeCapped.Wit
