import Ml87.Glaze.Joined.Proof.Argument.Steps
-- A copy of `Glaze.Joined.Proof.Argument.RareWork` at the constants of ML-DSA-87.
/-! # The work of an honest proof rarely gives the positions of an earlier call -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Argument (Tied Costs Leads Single anyOf_spec anyOf_none anyOf_some anyOf_eq bind_same walk_stays lawWith_each_still ind_exists_le mean_union ro_keeps mean_seed mean_some mean_given)
variable {Γ : Setting} {α β : Type} {κ : Kind}

/-! ## Tables of challenges -/
/-- Each entry holds at most 21 positions. -/
def Small (T : Table₃ Γ) : Prop := ∀ z w, T z = some w → Few z w
theorem few_law {z : Ora₃ Γ} {w : z.Ans} (h : w ∈ z.law.support) : Few z w := by
  cases z <;> first | trivial | exact (finish_card h).le
theorem Small.put {T : Table₃ Γ} (hT : Small T) {z : Ora₃ Γ} {v : z.Ans} (h : Few z v) : Small (update T z (some v)) := fun y w e =>
  (update_cases e).elim (hT y w) fun e => by cases e; exact h
theorem Small.gains {P} {T T' : Table₃ Γ} (hT : Small T) (h : Gains P T T') : Small T' := fun y w e => (h.2 y w e).elim (hT y w) fun l => few_law l.2
theorem Small.ro {T : Table₃ Γ} (hT : Small T) {z : Ora₃ Γ} {r} (hr : r ∈ (ro Ora₃.law z T).support) : Small r.2 :=
  fun y w e => ((ro_step hr).2.1 y w e).elim (hT y w) fun l => few_law l.2
theorem Small.run {T : Table₃ Γ} (hT : Small T) (p : Code₃ Γ α) : ∀ r ∈ (lawWith (Common.ro Ora₃.law) p T).support, Small r.2 :=
  lawWith_inv (h := Common.ro Ora₃.law) (Inv := Small) (fun _ _ h _ hr => h.ro hr) p hT
/-- The inputs of the last challenge. -/
abbrev Last (Γ : Setting) := Σ κ : Kind, Start Γ κ × Quotients × ℕ × Values κ × ℕ
abbrev Last.point (y : Last Γ) : Ora₃ Γ := .finish y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2
abbrev Last.name (y : Last Γ) : Kind × Name Γ := (y.1, y.2.1.name)
theorem matrix_calls (T : Table₃ Γ) (κ b d) (y : Last Γ) : (T.matrix κ b d).Calls (· = y.point) 0 := by
  unfold Table₃.matrix
  rcases T.behind κ b d with _ | x
  · exact .pure _ _
  · exact .map (.call_zero (by simp) _)
theorem extract_calls (T : Table₃ Γ) (id l K x) (y : Last Γ) : (T.extract id l K x).Calls (· = y.point) 0 := by
  refine .bind_le (a := x.nodes.length * 0) (b := 0) (.each fun b => ?_) (fun _ => (matrix_calls ..).bind (b := 0) fun _ => .pure _ 0) (by simp)
  unfold Table₃.sheet
  generalize anyOf _ = o
  rcases o with _ | x
  · exact .pure _ _
  · exact .map (matrix_calls ..)

/-! ## The work -/
variable (t : Start Γ κ) (q : Quotients) (n₀ : ℕ)
/-- On new inputs each try gives a fixed set of positions with chance `2⁻²²⁸` at most. -/
theorem grind_hits (hP : Places) (v : Values κ) (G : Finset (Fin 16384)) (tries n : ℕ) {T : Table₃ Γ} (hT : ∀ m, n ≤ m → T (.finish κ t q n₀ v m) = none) :
    mean (lawWith (ro Ora₃.law) (grind (fun m => ora₃ (.finish κ t q n₀ v m)) tries n) T) (fun r => ind (G = r.1.2)) ≤ (tries + 1 : ℕ) * 2⁻¹ ^ 228 := by
  induction tries generalizing n T with
  | zero =>
    rw [grind, mean_lawWith_map, ora₃, lawWith_call, ro_none _ (hT n le_rfl), mean_map, zero_add, Nat.cast_one, one_mul]
    exact (mean_ind_mono _ fun _ _ h => h.symm).trans (((hP κ).2.2 Γ t q n₀ v n).2 G)
  | succ k ih =>
    rw [grind, ora₃, mean_lawWith_call_seq, ro_none _ (hT n le_rfl), mean_map, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _ : ℝ≥0∞)]
    refine (mean_mono _ (g' := fun w => ind (w.2 = G) + (k + 1 : ℕ) * 2⁻¹ ^ 228) fun w _ => ?_).trans ?_
    · by_cases e : w.1 = 0
      · rw [if_pos e]
        exact (mean_pure ..).le.trans ((ind_mono fun h => h.symm).trans le_self_add)
      · rw [if_neg e]
        refine (ih _ fun m hm => ?_).trans le_add_self
        exact (update_of_ne (by simp; omega) ..).trans (hT m (by omega))
    · rw [mean_add_const]; exact add_le_add_left (((hP κ).2.2 Γ t q n₀ v n).2 G) _
theorem card_more : (Fintype.card (Fin 5 → Fin κ.layers → Fin 21 → Score) : ℝ≥0∞)⁻¹ ≤ 2⁻¹ ^ 203 := by
  have : 2 ^ 203 ≤ Fintype.card (Fin 5 → Fin κ.layers → Fin 21 → Score) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul]
    exact (Nat.pow_le_pow_right two_pos (by cases κ <;> norm_num)).trans (Nat.pow_le_pow_left Fintype.one_lt_card _)
  rw [← ENNReal.inv_pow, ENNReal.inv_le_inv]; exact_mod_cast this
variable (γ : Fin 5 → Mix κ)
theorem labour_keeps {T : Table₃ Γ} {r} (m : r ∈ (lawWith (ro Ora₃.law) (labour t γ) T).support) {y : Last Γ} (h : y.name ≠ (κ, t.name)) (o : r.2 y.point ≠ none) :
    T y.point ≠ none := by
  obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 o
  rcases (labour_adds m).1.2 _ w e with e | ⟨⟨_, _, e⟩ | ⟨_, _, _, _, e⟩, -⟩
  · simp [e]
  · cases e
  · obtain ⟨κ', t', _⟩ := y; cases e; exact absurd rfl h
theorem labour_few {T : Table₃ Γ} (hT : Small T) {r} (m : r ∈ (lawWith (ro Ora₃.law) (labour t γ) T).support) : #r.1.2.2.2.2 ≤ 21 := by
  obtain ⟨h, q, n, v, n', w, e, same⟩ := labour_adds m
  exact same ▸ hT.gains h _ w e
/-- Each earlier call under the name of the proof adds `2⁻²⁰²` at most to the chance of a clash. -/
theorem labour_clash (hP : Places) (s : Lab Γ) : mean (lawWith (ro Ora₃.law) (labour t γ) s.chal) (fun r => ind (s.Clash κ t.name r.1.2.2.2.2)) ≤
    2⁻¹ ^ 202 * ∑' y : Last Γ, ind (s.chal y.point ≠ none ∧ y.name = (κ, t.name)) := by
  set N := ∑' y : Last Γ, ind (s.chal y.point ≠ none ∧ y.name = (κ, t.name))
  have tries : ((2 ^ 24 + 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 228 ≤ 2⁻¹ ^ 203 := by
    rw [show 228 = 25 + 203 from rfl, pow_add, ← mul_assoc]
    refine mul_le_of_le_one_left' ?_
    rw [← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.div_le_iff (by simp) (by simp), one_mul]
    exact_mod_cast (by norm_num : 2 ^ 24 + 1 ≤ 2 ^ 25)
  unfold labour
  generalize 2 ^ 24 = k at tries ⊢
  refine (mean_lawWith_sample_seq ..).le.trans (mean_le _ fun q _ => ?_)
  rw [lawWith_seq, mean_bind]
  refine mean_le _ fun e he => ?_
  have keep := (grind_adds (P := fun y => ∃ n, y = .points κ t q n) (Got := fun _ _ => True) (fun n T x h => by
    rw [ora₃, lawWith_call] at h; exact ⟨⟨(ro_step h).1, fun y w e => ((ro_step h).2.1 y w e).imp_right (And.imp_left fun e => ⟨_, e⟩)⟩, trivial⟩) he).1.2
  let Old (more : Fin 5 → Fin κ.layers → Fin 21 → Score) (y : Last Γ) : Prop := ∃ q n v n', y = ⟨κ, t, q, n, (v, more), n'⟩
  refine (mean_lawWith_sample_seq ..).le.trans ((mean_mono _ (g' := fun u =>
    ind (∃ y : Last Γ, (s.chal y.point ≠ none ∧ y.name = (κ, t.name)) ∧ Old u.2 y) + 2⁻¹ ^ 203 * N) fun u _ => ?_).trans ?_)
  · by_cases old : ∃ y : Last Γ, (s.chal y.point ≠ none ∧ y.name = (κ, t.name)) ∧ Old u.2 y
    · rw [ind_pos old]; exact (mean_ind_le_one ..).trans le_self_add
    refine le_trans ?_ le_add_self
    rw [mean_lawWith_map]
    refine (mean_ind_mono _ (E' := fun r => ∃ y : Last Γ, (s.chal y.point ≠ none ∧ y.name = (κ, t.name)) ∧ ∃ w ∈ s.chal y.point, w.2 = r.1.2)
      fun r _ h => ?_).trans (mean_union _ _ _ fun y hy => ?_)
    · obtain ⟨t', q', n, v', n', w, hw, e, e'⟩ := h
      exact ⟨⟨κ, t', q', n, v', n'⟩, ⟨by simp [Option.mem_def.1 hw], by rw [← e]⟩, w, hw, e'⟩
    · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hy.1
      refine (mean_ind_mono _ fun r _ ⟨w', h, e⟩ => Option.some.inj (h.symm.trans hw) ▸ e).trans ((grind_hits t q _ hP _ w.2 _ 0 fun m _ => by_contra fun h => ?_).trans tries)
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h
      rcases keep _ x hx with o | ⟨⟨_, o⟩, -⟩
      · exact old ⟨⟨κ, t, q, _, (_, u.2), m⟩, ⟨fun z => (nomatch o.symm.trans z), rfl⟩, _, _, _, _, rfl⟩
      · cases o
  · rw [mean_add_const, show (2⁻¹ ^ 202 : ℝ≥0∞) = 2⁻¹ ^ 203 + 2⁻¹ ^ 203 by
      rw [← two_mul, pow_succ' _ 202, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul], add_mul]
    refine add_le_add_left (mean_union _ _ _ fun y _ => ?_) _
    rw [mean_unif_prod]
    refine mean_le _ fun a _ => ?_
    by_cases some : ∃ more, Old more y
    · obtain ⟨more, _, _, _, _, rfl⟩ := some
      refine (mean_ind_mono _ (E' := fun b => b = more) fun b _ ⟨_, _, _, _, h⟩ => by cases h; rfl).trans ((mean_ind_eq ..).le.trans ((unif_apply _).le.trans card_more))
    · exact mean_le _ fun b _ => (ind_neg fun h => some ⟨b, h⟩).le.trans zero_le

/-- A new digest falls in a given set of strings with chance `2⁻³⁸⁴` for each string. -/
theorem mean_key {z : Ora₃ Γ} (h : IsDigest z) (S : Finset Seed) : mean z.law (fun v => ind (key z v ∈ S)) ≤ #S * 2⁻¹ ^ 384 := by
  cases z with
  | leaf | fork | digest | entries | tree | node => exact mean_seed S
  | _ => exact h.elim

end Glaze.Game.Joined.Argument
