import Ml87.Glaze.Centred.Proof.Plants.Fine
-- A copy of `Glaze.Centred.Proof.Plants.SeedsTable` at the constants of ML-DSA-87.
/-! # Hidden seeds: the tables of the levels 3 and 4 -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Seeding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {ρ : Row} {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α β : Type}

/-- The seeds of sets around the corrupt parties, by the first digest of the dealer's run. -/
abbrev Ω (ρ : Row) := Dig × PieceSet ρ → B32
abbrev Tb (π : Primitives) (Γ : Setting) (R₀ : ℕ) := Tab (Low.Ans (π := π) (Γ := Γ) (R₀ := R₀))
def conc (ω : Ω ρ) (n : Name ρ) : SeedList ρ := fun U => (n.2.2.2 U).elim (n.2.2.1 U) fun cm => some (ω (cm, U))
abbrev spot (π : Primitives) (ω : Ω ρ) (n : Name ρ) : Ora₅ π ρ := .root n.1 n.2.1 (conc ω n)
variable (ω : Ω Γ.ρ)
/-- The table of level 3. -/
def lift (T : Tb π Γ R₀) : Tb π Γ R₀
  | .pub (.root sid G s) => (T (.pub (.root sid G s))).or ((anyOf fun n => spot π ω n = .root sid G s ∧ T (.root n) ≠ none).bind fun n => T (.root n))
  | .root _ => none
  | y => T y
/-- A name meets a public point or another name. -/
def Bad (T : Tb π Γ R₀) : Prop := ∃ n, T (.root n) ≠ none ∧ (T (.pub (spot π ω n)) ≠ none ∨ ∃ n' ≠ n, T (.root n') ≠ none ∧ spot π ω n' = spot π ω n)
def tr : (y : Low π Γ R₀) → OnLow π Γ R₀ y.Ans | .root n => low (.pub (spot π ω n)) | y => low y
def Plain : Low π Γ R₀ → Prop | .root _ | .pub (.root ..) => False | _ => True
variable {ω} {T T' : Tb π Γ R₀}
theorem lift_plain {y} (h : Plain y) : lift ω T y = T y := by
  rcases y with y | _ | _ | _
  · cases y <;> first | rfl | cases h
  all_goals first | rfl | cases h
theorem tr_plain {y : Low π Γ R₀} (h : ∀ n, y ≠ .root n) : tr ω y = low y := by cases y <;> first | rfl | exact absurd rfl (h _)
/-- Tables that agree at roots. -/
theorem lift_root (h : ∀ y, ¬ Plain y → T y = T' y) {y} (p : ¬ Plain y) : lift ω T y = lift ω T' y := by
  have e (n) : T (.root n) = T' (.root n) := h _ id
  rcases y with y | _ | _ | _
  · cases y <;> first | exact absurd trivial p | simp only [lift, e, h _ p]
  all_goals first | exact absurd trivial p | rfl
theorem Bad.mono (h : ∀ y, ¬ Plain y → T y ≠ none → T' y ≠ none) : Bad ω T → Bad ω T' := fun ⟨n, a, b⟩ =>
  ⟨n, h _ id a, b.imp (h _ id) fun ⟨n', c, d, e⟩ => ⟨n', c, h _ id d, e⟩⟩
theorem ne_none_update {y y' : Low π Γ R₀} {v} (h : T y' ≠ none) : update T y (some v) y' ≠ none := by
  by_cases e : y' = y
  · subst e; simp
  · rwa [update_of_ne e]
theorem lift_name (g : ¬ Bad ω T) {n v} (h : T (.root n) = some v) : lift ω T (.pub (spot π ω n)) = some v := by
  have a : T (.root n) ≠ none := by simp [h]
  have b : T (.pub (spot π ω n)) = none := by_contra fun c => g ⟨n, a, .inl c⟩
  simp only [lift, b, Option.none_or]
  rw [Keys.anyOf_eq (a := n) ⟨rfl, a⟩ fun n' c => by_contra fun d => g ⟨n, a, .inr ⟨n', d, c.2, c.1⟩⟩]
  exact h
theorem lift_none {sid G s} (h : T (.pub (.root sid G s)) = none) (f : ∀ n, spot π ω n = .root sid G s → T (.root n) = none) :
    lift ω T (.pub (.root sid G s)) = none := by
  simp only [lift, h, Option.none_or]
  rw [Keys.anyOf_none.2 fun n c => c.2 (f n c.1)]; rfl
theorem lift_update_plain {y v} (h : Plain y) : lift ω (update T y v) = update (lift ω T) y v := funext fun y' => by
  by_cases e : y' = y
  · subst e; rw [lift_plain h, update_self, update_self]
  · rw [update_of_ne e]
    by_cases p : Plain y'
    · rw [lift_plain p, lift_plain p, update_of_ne e]
    · exact lift_root (fun x q => update_of_ne (fun c : x = y => q (c ▸ h)) ..) p
theorem lift_update_pub {sid G s v} : lift ω (update T (.pub (.root sid G s)) (some v)) = update (lift ω T) (.pub (.root sid G s)) (some v) := funext fun y' => by
  by_cases e : y' = .pub (.root sid G s)
  · subst e; simp [lift]
  · rw [update_of_ne e]
    by_cases p : Plain y'
    · rw [lift_plain p, lift_plain p, update_of_ne e]
    · rcases y' with y | _ | _ | _
      · cases y <;> first | exact absurd trivial p | skip
        simp only [lift, update_of_ne e, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
      all_goals first | exact absurd trivial p | rfl
theorem lift_update_name {n v} (h : T (.root n) = none) (g : ¬ Bad ω (update T (.root n) (some v))) :
    lift ω (update T (.root n) (some v)) = update (lift ω T) (.pub (spot π ω n)) (some v) := funext fun y' => by
  by_cases e : y' = .pub (spot π ω n)
  · subst e; rw [update_self]; exact lift_name g (update_self ..)
  · rw [update_of_ne e]
    by_cases p : Plain y'
    · rw [lift_plain p, lift_plain p, update_of_ne fun c => by subst c; exact p]
    · rcases y' with y | _ | _ | _
      · cases y <;> first | exact absurd trivial p | skip
        next sid G s =>
        have o (n') (c : spot π ω n' = .root sid G s) : update T (.root n) (some v) (.root n') = T (.root n') :=
          update_of_ne (fun d => e (by cases d; rw [c])) ..
        have q : (fun n' => spot π ω n' = .root sid G s ∧ update T (.root n) (some v) (.root n') ≠ none) =
            fun n' => spot π ω n' = .root sid G s ∧ T (.root n') ≠ none := funext fun n' => propext (and_congr_right fun c => by rw [o n' c])
        simp only [lift, q, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
        refine congrArg _ ?_
        rcases a : anyOf fun n' => spot π ω n' = .root sid G s ∧ ¬ T (.root n') = none with _ | n'
        · rfl
        · exact o n' (Keys.anyOf_spec a).1
      all_goals first | exact absurd trivial p | rfl
/-- The value at level 3, or 0 after a hit. -/
def cut (ω : Ω Γ.ρ) (T : Tb π Γ R₀) (e : ℝ≥0∞) : ℝ≥0∞ := if Bad ω T then 0 else e
theorem cut_le {e e'} (h : ¬ Bad ω T → ¬ Bad ω T' ∧ e ≤ e') : cut ω T e ≤ cut ω T' e' := by
  unfold cut; split
  · exact zero_le
  · next g => rw [if_neg (h g).1]; exact (h g).2
theorem mean_cut (l : PMF β) (f : β → ℝ≥0∞) : mean l (fun b => cut ω T (f b)) = cut ω T (mean l f) := by
  unfold cut; split
  · exact mean_const ..
  · rfl
theorem one_read (y : Low π Γ R₀) (G : y.Ans × Tb π Γ R₀ → ℝ≥0∞) :
    mean (ro Low.law y T) (fun r => cut ω r.2 (G (r.1, lift ω r.2))) ≤ cut ω T (mean (lawWith (ro Low.law) (tr ω y) (lift ω T)) G) := by
  have old {y v} (g : ¬ Bad ω (update T y (some v))) : ¬ Bad ω T := fun b => g (b.mono fun _ _ => ne_none_update)
  have fresh {y' : Low π Γ R₀} {l : PMF y'.Ans} {G' : y'.Ans × Tb π Γ R₀ → ℝ≥0∞} {f : y'.Ans → Tb π Γ R₀} (law : y'.law = l)
      (h : ∀ v, ¬ Bad ω (f v) → ¬ Bad ω T ∧ lift ω T y' = none ∧ lift ω (f v) = update (lift ω T) y' (some v)) :
      mean l (fun v => cut ω (f v) (G' (v, lift ω (f v)))) ≤ cut ω T (mean (ro Low.law y' (lift ω T)) G') := by
    by_cases a : ∃ v, ¬ Bad ω (f v)
    · obtain ⟨v, a⟩ := a
      rw [ro_none _ (h v a).2.1, mean_map, law, ← mean_cut]
      exact mean_mono _ fun v _ => cut_le fun g => ⟨(h v g).1, by rw [(h v g).2.2]⟩
    · exact (mean_le _ fun v _ => (if_pos (not_not.1 fun c => a ⟨v, c⟩)).le).trans zero_le
  by_cases p : Plain y
  · rw [tr_plain (by rintro n rfl; exact p), low, lawWith_call]
    rcases e : T y with _ | v
    · rw [ro_none _ e, mean_map]
      exact fresh rfl fun v g => ⟨old g, (lift_plain p).trans e, lift_update_plain p⟩
    · rw [ro_some _ e, ro_some _ ((lift_plain p).trans e), mean_pure, mean_pure]
  · rcases y with y | _ | n | _
    · cases y <;> first | exact absurd trivial p | skip
      next sid H s =>
      rw [tr_plain (by simp), low, lawWith_call]
      rcases e : T (.pub (.root sid H s)) with _ | v
      · rw [ro_none _ e, mean_map]
        refine fresh rfl fun v g => ⟨old g, lift_none e fun n c => by_contra fun d => g ⟨n, ne_none_update d, .inl ?_⟩, lift_update_pub⟩
        rw [c]; simp
      · rw [ro_some _ e, ro_some (v := v) _ (by simp [lift, e]), mean_pure, mean_pure]
    · exact absurd trivial p
    · rw [tr, low, lawWith_call]
      rcases e : T (.root n) with _ | v
      · rw [ro_none _ e, mean_map]
        refine fresh (y' := .pub (spot π ω n)) rfl fun v g => ⟨old g, lift_none ?_ fun n' c => by_contra fun d => ?_, lift_update_name e g⟩
        · exact by_contra fun d => g ⟨n, by simp, .inl (ne_none_update d)⟩
        · exact g ⟨n, by simp, .inr ⟨n', fun x => d (x ▸ e), ne_none_update d, c⟩⟩
      · rw [ro_some _ e, mean_pure]
        exact cut_le fun g => ⟨g, by rw [ro_some _ (lift_name g e), mean_pure]⟩
    · exact absurd trivial p
/-- **A program on the table of level 4 is its translation on the table of level 3, short of a hit.** -/
theorem reads_le (p : OnLow π Γ R₀ α) (G : α × Tb π Γ R₀ → ℝ≥0∞) :
    mean (lawWith (ro Low.law) p T) (fun r => cut ω r.2 (G (r.1, lift ω r.2))) ≤ cut ω T (mean (lawWith (ro Low.law) (p.via (tr ω)) (lift ω T)) G) := by
  induction p generalizing T with
  | ret a => exact (mean_pure ..).trans_le (cut_le fun g => ⟨g, (Eq.ge (mean_pure ..))⟩)
  | draw l k ih =>
    rw [Prog.via, lawWith, lawWith, mean_bind, mean_bind, ← mean_cut]
    exact mean_mono _ fun b _ => ih b
  | ask y k ih =>
    rw [Prog.via, lawWith, mean_bind, lawWith_bind, mean_bind]
    exact (mean_mono _ fun r _ => ih r.1).trans (one_read y fun r => mean (lawWith _ ((k r.1).via (tr ω)) r.2) G)

/-! ## The chance of a hit -/
theorem card_B32 : (Fintype.card B32 : ℝ≥0∞) = 2 ^ 256 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 ^ 32 = 2 ^ 256 by norm_num, Nat.cast_pow, Nat.cast_ofNat]
theorem guess_at (c : Dig × PieceSet ρ) (f : Ω ρ → B32) (hf : ∀ ω v, f (update ω c v) = f ω) :
    mean (Common.unif (Ω ρ)) (fun ω => ind (ω c = f ω)) ≤ (2 ^ 256)⁻¹ := by
  rw [← mean_unif_congr (Equiv.funSplitAt c B32).symm, mean_unif_prod, mean_comm]
  refine mean_le _ fun g _ => ?_
  have e (v) : f ((Equiv.funSplitAt c B32).symm (v, g)) = f ((Equiv.funSplitAt c B32).symm (0, g)) := by
    rw [← hf ((Equiv.funSplitAt c B32).symm (0, g)) v]; refine congrArg f (funext fun x => ?_)
    by_cases a : x = c
    · subst a; simp
    · simp [a]
  simp only [e, Equiv.funSplitAt_symm_apply, dite_true]
  rw [mean_ind_eq, unif_apply, card_B32]
/-- The name holds a seed only where it holds no digest. -/
def Formed (n : Name ρ) : Prop := n.Hidden ∧ ∀ U, n.2.2.2 U ≠ none → n.2.2.1 U = none
theorem hit_point {n : Name ρ} (h : Formed n) (s : SeedList ρ) : mean (Common.unif (Ω ρ)) (fun ω => ind (conc ω n = s)) ≤ (2 ^ 256)⁻¹ := by
  obtain ⟨U, a⟩ := h.1
  obtain ⟨cm, a⟩ := Option.ne_none_iff_exists'.1 a
  refine le_trans (mean_mono _ fun ω _ => ind_mono fun e => ?_) (guess_at (cm, U) (fun _ => (s U).getD 0) fun _ _ => rfl)
  simp [← e, conc, a]
theorem hit_name {n n' : Name ρ} (h : Formed n) (h' : Formed n') (a : n'.1 = n.1) (b : n'.2.1 = n.2.1) (ne : n' ≠ n) :
    mean (Common.unif (Ω ρ)) (fun ω => ind (conc ω n' = conc ω n)) ≤ (2 ^ 256)⁻¹ := by
  have one {n n' : Name ρ} {U cm} (x : n.2.2.2 U = some cm) (y : n'.2.2.2 U ≠ some cm) :
      mean (Common.unif (Ω ρ)) (fun ω => ind (conc ω n' = conc ω n)) ≤ (2 ^ 256)⁻¹ := by
    refine le_trans (mean_mono _ fun ω _ => ind_mono fun e => ?_) (guess_at (cm, U) (fun ω => (conc ω n' U).getD 0) fun ω v => ?_)
    · show _ = (conc ω n' U).getD 0
      rw [e]; simp [conc, x]
    · unfold conc
      rcases c : n'.2.2.2 U with _ | cm'
      · rfl
      · simp only [Option.elim_some]; rw [update_of_ne fun d => y (by rw [c, (Prod.mk.inj d).1])]
  by_cases o : n'.2.2.2 = n.2.2.2
  · refine (mean_le _ fun ω _ => (ind_neg fun e => ne (Prod.ext a (Prod.ext b (Prod.ext (funext fun U => ?_) o)))).le).trans zero_le
    rcases c : n.2.2.2 U with _ | cm
    · simpa [conc, o, c] using congrFun e U
    · rw [h.2 U (by simp [c]), h'.2 U (by simp [o, c])]
  · obtain ⟨U, c⟩ := ne_iff.1 o
    rcases d : n.2.2.2 U with _ | cm
    · obtain ⟨cm, x⟩ := Option.ne_none_iff_exists'.1 (d ▸ c)
      simpa only [eq_comm] using one (n := n') (n' := n) x (by simp [d])
    · exact one d (d ▸ c)
theorem mean_exists_le {X ι : Type} (p : PMF X) (s : Set ι) (E : ι → X → Prop) {ε : ℝ≥0∞} {k : ℕ} (h : ∀ i ∈ s, mean p (fun a => ind (E i a)) ≤ ε)
    (few : s.encard ≤ k) : mean p (fun a => ind (∃ i ∈ s, E i a)) ≤ k * ε := by
  lift s to Finset ι using Set.finite_of_encard_le_coe few
  refine (mean_ind_exists_le s p E).trans ((sum_le_card_nsmul _ _ ε h).trans ?_)
  rw [nsmul_eq_mul]; gcongr; simpa using few
/-- The names in the table at a name of a run and a group. -/
def names (T : Tb π Γ R₀) (sid : Dig) (G : Finset (Party Γ.ρ)) : Set (Name Γ.ρ) := {n | T (.root n) ≠ none ∧ n.1 = sid ∧ n.2.1 = G}
theorem bad_le {Q : ℕ} (size : T.size ≤ Q) (form : ∀ n, T (.root n) ≠ none → Formed n) (two : ∀ sid G, (names T sid G).encard ≤ (2 : ℕ)) :
    mean (Common.unif (Ω Γ.ρ)) (fun ω => ind (Bad ω T)) ≤ Q * ((2 : ℕ) * (2 ^ 256)⁻¹) := by
  let E : Low π Γ R₀ → Ω Γ.ρ → Prop := fun
    | .pub (.root sid G s), ω => ∃ n ∈ names T sid G, conc ω n = s
    | .root n, ω => ∃ n' ∈ names T n.1 n.2.1 \ {n}, conc ω n' = conc ω n
    | _, _ => False
  refine le_trans (mean_mono _ fun ω _ => ind_mono ?_) (mean_exists_le _ T.dom E (fun y hy => ?_) size)
  · rintro ⟨n, a, b | ⟨n', c, d, e⟩⟩
    · exact ⟨_, b, n, ⟨a, rfl, rfl⟩, rfl⟩
    · injection e with e₁ e₂ e₃
      exact ⟨_, a, n', ⟨⟨d, e₁, e₂⟩, c⟩, e₃⟩
  · have zero : mean (Common.unif (Ω Γ.ρ)) (fun _ => ind False) ≤ (2 : ℕ) * (2 ^ 256)⁻¹ := mean_le _ fun _ _ => (ind_neg id).trans_le zero_le
    rcases y with y | _ | n | _
    · cases y with
      | root sid G s => exact mean_exists_le _ _ _ (fun n hn => hit_point (form n hn.1) s) (two sid G)
      | _ => exact zero
    · exact zero
    · exact mean_exists_le _ _ _ (fun n' hn => hit_name (form n hy) (form n' hn.1.1) hn.1.2.1 hn.1.2.2 hn.2)
        ((Set.encard_le_encard Set.diff_subset).trans (two ..))
    · exact zero

end Glaze.Game.Generated.Plants.Seeding
