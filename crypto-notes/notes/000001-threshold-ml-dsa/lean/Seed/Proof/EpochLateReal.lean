import Seed.Proof.EpochLateRealStep
import Seed.Proof.EpochLateRealLeaf
/-! # A view named late costs the number of keyed views, exactly -/
noncomputable section
namespace Seed.Go
open Classical Common Finset
open scoped ENNReal
variable {Q α St ι : Type} {R : Q → Type} {h : (x : Q) → St → R x × St}
theorem go_add (g g' : α → St → ℝ≥0∞) (p : Prog Q R α) (s) :
    go h (fun a s => g a s + g' a s) p s = go h g p s + go h g' p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => simp only [go, ih, mul_add, ENNReal.tsum_add]
  | ask x k ih => exact ih _ _
theorem go_sum (T : Finset ι) (g : ι → α → St → ℝ≥0∞) (p : Prog Q R α) (s) :
    go h (fun a s => ∑ i ∈ T, g i a s) p s = ∑ i ∈ T, go h (g i) p s := by
  induction T using Finset.induction_on with
  | empty => exact go_zero (I := fun _ => True) (fun _ _ _ => trivial) (fun _ _ _ => rfl) p s trivial
  | insert i T hi ih => simp only [sum_insert hi, go_add, ih]
/-- The chance of an event, as a real number. -/
def odd (h : (x : Q) → St → R x × St) (p : Prog Q R α) (s : St) (E : α → St → Prop) : ℝ :=
  (go h (fun a s => ind (E a s)) p s).toReal
variable {p : Prog Q R α} {s : St}
theorem odd_top (E : α → St → Prop) : go h (fun a s => ind (E a s)) p s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (go_ind_le E p s)
theorem odd_sum (T : Finset ι) (E : ι → α → St → Prop) (T' : Finset ι) (E' : ι → α → St → Prop)
    (e : ∀ a s, ∑ i ∈ T, ind (E i a s) = ∑ i ∈ T', ind (E' i a s)) :
    ∑ i ∈ T, odd h p s (E i) = ∑ i ∈ T', odd h p s (E' i) := by
  unfold odd
  rw [← ENNReal.toReal_sum fun _ _ => odd_top _, ← ENNReal.toReal_sum fun _ _ => odd_top _, ← go_sum, ← go_sum]
  simp only [e]
theorem odd_true : odd h p s (fun _ _ => True) = 1 := by
  exact congrArg ENNReal.toReal
    (go_one (I := fun _ => True) (fun _ _ _ => trivial) (fun _ _ _ => if_pos trivial) p s trivial)
theorem mean_toReal {T : Type} [Fintype T] {g : T → ℝ≥0∞} (e : ∀ t, g t ≠ ⊤) :
    (mean T g).toReal = (∑ t, (g t).toReal) / Fintype.card T := by
  rw [mean, ENNReal.toReal_div, ENNReal.toReal_sum fun t _ => e t, ENNReal.toReal_natCast]
end Seed.Go

namespace Seed.EpochReal.Naming
open World
open Classical Finset Common Seed.Keys Seed.KeysSim Seed.Go
open scoped ENNReal
variable {w : World} (leaf : w.Root → w.R → Option Timelock.Ek) (y : w.Seeds × w.KeysDraws) (𝒜 : w.LateAdversary)

abbrev lateOdd := odd (HL leaf y) 𝒜 (((none, false), none), [], {})
abbrev guessOdd (g : w.R) := odd (HR leaf y g) 𝒜 ((none, false, false), (none, false), [], {})
/-- The runs that name g have one law in both games. -/
theorem guess_eq (hr : w.row.Injective) (g : w.R) (F : Bool → Prop) :
    guessOdd leaf y 𝒜 g (fun b u => (u.1.2.1 ∧ ¬ u.1.2.2) ∧ F b) =
      lateOdd leaf y 𝒜 fun b v => v.1.2 = some (some g) ∧ F b := by
  refine congrArg ENNReal.toReal (go_dead (Rel := Rel y g) (D := fun u => u.1.2.2 = true) (D' := Dead y g) guess_dead
    late_dead (fun _ _ d => if_neg fun c => c.1.2 d) (fun _ _ d => if_neg fun c => d.1 c.1) (fun b u v r => ?_)
    (rel_step hr) 𝒜 ⟨rfl, rfl, rfl, ∅, ∅, .before, ⟨∅, rfl, rfl, ⟨rfl, rfl, .inl rfl, by simp, fun _ => rfl,
      fun _ c => absurd c (notMem_empty _)⟩, (fun _ c => by cases c), by simp, rfl⟩, by simp, nofun⟩)
  obtain ⟨⟨_, _, _⟩, _⟩ := u
  obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := v
  obtain ⟨e, -, -, _, _, s, -⟩ := r
  dsimp only at e s ⊢
  cases s <;> simp [e]
/-- The draws with the other bit. -/
def flip : w.Seeds × w.KeysDraws ≃ w.Seeds × w.KeysDraws :=
  Function.Involutive.toPerm (fun y => (y.1, y.2.1, y.2.2.1, !y.2.2.2.1, y.2.2.2.2)) fun y => by simp
theorem flip_host (x : w.Inner) (hx : NoChal x) (σ) : lateHost leaf y x σ = lateHost leaf (flip y) x σ := by
  obtain ⟨xs, ⟨n, K, H⟩⟩ := σ
  rcases x with _ | _ | x | x | _ | _
  case begin => cases n <;> rfl
  case keys => cases n <;> cases x <;> rfl
  case «seal» =>
    have : ∀ A ek, sealTo y.2.2 A ek H x = sealTo (flip y).2.2 A ek H x := fun A ek => by
      cases x <;> first | exact hx.elim | cases ek <;> rfl
    simp only [lateHost, leafHost, this]
  all_goals rfl
/-- The runs that name no view do not read the bit. -/
theorem flip_eq (F : Bool → Prop) : lateOdd leaf y 𝒜 (fun b v => v.1.2.join = none ∧ F b) =
    lateOdd leaf (flip y) 𝒜 fun b v => v.1.2.join = none ∧ F b := by
  have k : ∀ y x (v : Named w), v.1.2.join ≠ none → (HL leaf y x v).2.1.2.join ≠ none := fun y x v c =>
    ((late_keeps (lateHost leaf y) x v.1 v.2).1 (.inl fun d => c (by rw [d]; rfl))).symm ▸ c
  refine congrArg ENNReal.toReal (go_dead (Rel := fun v v' => v = v' ∧ v.1.2.join = none) (k _) (k _)
    (fun _ _ d => if_neg fun c => d c.1) (fun _ _ d => if_neg fun c => d c.1) (fun _ _ _ r => by rw [r.1])
    (fun x v _ r => ?_) 𝒜 ⟨rfl, rfl⟩)
  obtain ⟨rfl, r⟩ := r
  have := exec_rel (h := lateHost leaf y) (h' := lateHost leaf (flip y)) (Rel := Eq)
    (fun x s _ o e => e ▸ by rw [flip_host leaf y x o]; exact ⟨rfl, rfl⟩)
    (only_late (fun _ => id) x v.1 fun c => absurd r c) (s := v.2) rfl
  have e : HL leaf y x v = HL leaf (flip y) x v := by simp only [atop, this.1, this.2]
  rw [← e]
  exact (_root_.em _).symm.imp (fun c => ⟨c, c⟩) fun c => ⟨rfl, rfl, c⟩
theorem late_split (F : Bool → Prop) : lateOdd leaf y 𝒜 (fun b _ => F b) =
    lateOdd leaf y 𝒜 (fun b v => v.1.2.join = none ∧ F b) +
      ∑ g, lateOdd leaf y 𝒜 fun b v => v.1.2 = some (some g) ∧ F b := by
  have := odd_sum (h := HL leaf y) (p := 𝒜) (s := (((none, false), none), [], {})) {none} (fun _ b _ => F b) univ
    (fun o b v => v.1.2.join = o ∧ F b) fun b v => by
      rw [sum_singleton]
      refine Eq.trans ?_ (sum_eq_single v.1.2.join (fun _ _ c => if_neg fun d => c d.1.symm) (by simp)).symm
      simp
  rw [sum_singleton, Fintype.sum_option] at this
  refine this.trans (congrArg _ (sum_congr rfl fun g _ => congrArg _ (funext₂ fun b v => ?_)))
  rcases v.1.2 with _ | _ | _ <;> simp
def wins (e : w.R × Bool) : ℝ :=
  guessOdd leaf y 𝒜 e.1 fun b u => (if u.1.2.1 ∧ ¬ u.1.2.2 then b else e.2) = y.2.2.2.1
theorem wins_pair (hr : w.row.Injective) (g : w.R) : wins leaf y 𝒜 (g, true) + wins leaf y 𝒜 (g, false) +
    lateOdd leaf y 𝒜 (fun _ v => v.1.2 = some (some g) ∧ True) =
      2 * lateOdd leaf y 𝒜 (fun b v => v.1.2 = some (some g) ∧ b = y.2.2.2.1) + 1 := by
  rw [← guess_eq leaf y 𝒜 hr g fun _ => True, ← guess_eq leaf y 𝒜 hr g (· = y.2.2.2.1)]
  have := odd_sum (h := HR leaf y g) (p := 𝒜) (s := ((none, false, false), (none, false), [], {}))
    (univ : Finset (Fin 3))
    ![fun b u => (if u.1.2.1 ∧ ¬ u.1.2.2 then b else true) = y.2.2.2.1,
      fun b u => (if u.1.2.1 ∧ ¬ u.1.2.2 then b else false) = y.2.2.2.1, fun _ u => (u.1.2.1 ∧ ¬ u.1.2.2) ∧ True] univ
    ![fun b u => (u.1.2.1 ∧ ¬ u.1.2.2) ∧ b = y.2.2.2.1, fun b u => (u.1.2.1 ∧ ¬ u.1.2.2) ∧ b = y.2.2.2.1,
      fun _ _ => True] fun b u => by
      by_cases c : u.1.2.1 ∧ ¬ u.1.2.2
      · simp only [Fin.sum_univ_three, Matrix.cons_val, c]
        simp
      · cases y.2.2.2.1 <;> simp only [Fin.sum_univ_three, Matrix.cons_val, c, if_false, false_and] <;> simp
  simp only [Fin.sum_univ_three, Matrix.cons_val, odd_true] at this
  rw [two_mul]
  exact this
theorem lateWin_eq : lateWin leaf 𝒜 =
    (∑ y, lateOdd leaf y 𝒜 fun b _ => b = y.2.2.2.1) / Fintype.card (w.Seeds × w.KeysDraws) := by
  rw [lateWin, chance_mean, mean_toReal fun _ => odd_top _]
  refine congrArg (· / _) (sum_congr rfl fun y _ => congrArg _ ?_)
  exact go_over _ (fun x s => only_late (ok := fun _ => True) (fun _ _ => trivial) x s fun _ _ => trivial) _ _ _ _
variable [Nonempty w.R]
theorem leafWin_eq : leafWin leaf (toEarly 𝒜) =
    (∑ y, (∑ e, wins leaf y 𝒜 e) / (2 * Fintype.card w.R)) / Fintype.card (w.Seeds × w.KeysDraws) := by
  rw [leafWin, chance_mean, mean_toReal fun _ => odd_top _]
  refine congrArg (· / _) (sum_congr rfl fun y _ => ?_)
  have e1 : go (leafHost leaf y) (fun (a : Bool × Bool) _ => ind (a.1 = y.2.2.2.1)) (inner (toEarly 𝒜)) ([], {}) =
      go (HE leaf y) (fun a _ => ind (a = y.2.2.2.1)) (toEarly 𝒜) ((none, false), [], {}) :=
    (go_bind _ _ _ _).trans (go_over _ only_front _ _ _ _)
  have e2 : ∀ e : w.R × Bool, go (HE leaf y) (fun a _ => ind (a = y.2.2.2.1)) (𝒜.serve (guessHost e.1)
      (none, false, false) >>= fun o => pure (if o.2.2.1 ∧ ¬ o.2.2.2 then o.1 else e.2)) ((none, false), [], {}) =
      go (HR leaf y e.1) (fun b u => ind ((if u.1.2.1 ∧ ¬ u.1.2.2 then b else e.2) = y.2.2.2.1)) 𝒜 _ :=
    fun e => (go_bind _ _ _ _).trans (go_over _ only_guess _ _ _ _)
  refine (congrArg _ e1).trans ?_
  refine (congrArg _ (tsum_congr fun e => congrArg (unif (w.R × Bool) e * ·) (e2 e))).trans ?_
  simp only [tsum_fintype, unif, PMF.uniformOfFintype_apply, ← mul_sum]
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun _ _ => odd_top _, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.card_prod, Fintype.card_bool, div_eq_inv_mul, Nat.cast_mul, mul_comm (2 : ℝ), Nat.cast_ofNat]
  rfl
variable (w) in
theorem _root_.Seed.EpochReal.World.lateClaim : w.LateClaim := fun hr leaf 𝒜 => by
  have h1 : ∀ y, ∑ e, wins leaf y 𝒜 e = 2 * lateOdd leaf y 𝒜 (fun b _ => b = y.2.2.2.1) + Fintype.card w.R - 1 +
      (lateOdd leaf y 𝒜 (fun b v => v.1.2.join = none ∧ b = !y.2.2.2.1) -
        lateOdd leaf y 𝒜 fun b v => v.1.2.join = none ∧ b = y.2.2.2.1) := fun y => by
    have a1 := late_split leaf y 𝒜 (· = y.2.2.2.1)
    have a2 := late_split leaf y 𝒜 fun _ => True
    have a3 := odd_sum (h := HL leaf y) (p := 𝒜) (s := (((none, false), none), [], {})) {true}
      (fun _ _ v => v.1.2.join = none ∧ True) univ (fun c b v => v.1.2.join = none ∧ b = c) fun b v => by
        cases b <;> simp
    have a4 := sum_congr rfl fun g (_ : g ∈ univ) => wins_pair leaf y 𝒜 hr g
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one] at a4
    rw [sum_singleton, Fintype.sum_bool] at a3
    rw [lateOdd, odd_true] at a2
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, sum_add_distrib]
    cases hb : y.2.2.2.1 <;> simp only [hb, Bool.not_true, Bool.not_false, lateOdd] at a1 a2 a3 a4 ⊢ <;> linarith
  have h2 : ∑ y, lateOdd leaf y 𝒜 (fun b v => v.1.2.join = none ∧ b = !y.2.2.2.1) =
      ∑ y, lateOdd leaf y 𝒜 fun b v => v.1.2.join = none ∧ b = y.2.2.2.1 := by
    rw [← Equiv.sum_comp flip fun y => lateOdd leaf y 𝒜 fun b v => v.1.2.join = none ∧ b = y.2.2.2.1]
    exact sum_congr rfl fun y _ => flip_eq leaf y 𝒜 (· = !y.2.2.2.1)
  have p1 : (Fintype.card w.R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have p2 : (Fintype.card (w.Seeds × w.KeysDraws) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [lateWin_eq, leafWin_eq]
  simp only [h1, ← sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum, h2, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring
theorem gather_calls {Q β : Type} {A : Q → Type} {o : Q → Bool} {k : Zp → Prog Q A β} {m : ℕ}
    (e : ∀ j, (k j).Calls o m) (T : Finset Zp) (d : β) : (gather T d k).Calls o (#T * m) := by
  refine Prog.Calls.map ?_
  rw [← length_toList]
  induction T.toList with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    exact .bind_le (e a).map (fun _ => .bind_le ih (fun _ => .pure _ 0) le_rfl) (by simp [add_mul, add_comm])
theorem early_calls {o : w.Call → Bool} {o' : w.Late → Bool} {k n : ℕ} {𝒜 : w.LateAdversary}
    (e : ∀ g x s, (guessHost g x s).Calls o (k * (o' x).toNat)) (h : 𝒜.Calls o' n) : (toEarly 𝒜).Calls o (k * n) :=
  .sample_bind fun _ => .bind_le (Prog.Calls.serve (e _) h _) (fun _ => .pure _ 0) le_rfl
theorem serve_two {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (o' : Q' → Bool) (p : Q → Bool) (N : ℕ) (e : ∀ x s, (h x s).Calls o' (2 + N * (p x).toNat)) (t : Prog Q R α) :
    ∀ q n s, t.Calls (fun _ => true) q → t.Calls p n → (t.serve h s).Calls o' (2 * q + N * n) := by
  induction t with
  | ret a => intros; trivial
  | draw d k ih => exact fun q n s a b c => ih c q n s (a c) (b c)
  | ask x k ih =>
    intro q n s a b
    refine Prog.Calls.bind_le (e x s) (fun r => ih r.1 _ _ r.2 (a.2 _) (b.2 _)) ?_
    have a1 : 1 ≤ q := a.1
    have b1 := b.1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le b1
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le a1
    simp only [Bool.toNat_true, Nat.add_sub_cancel_left]
    nlinarith
variable (w) in
theorem _root_.Seed.EpochReal.World.lateJoined : w.LateJoined := fun leaf hr hl hk 𝒜 => by
  refine ⟨?_, fun q s hq hs => .sample_bind fun g => .bind_le (serve_two _ _ _ _ (fun x t => ?_) 𝒜 q s _ hq hs)
    (fun _ => .pure _ 0) le_rfl, fun o n h1 h2 h3 h => one_mul n ▸ early_calls
    (fun g x s => ?_) h⟩
  · rw [lateClaim w hr, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans (by
      rw [add_comm]; exact add_le_add le_rfl (leafClaim w leaf hl hk _))) (Nat.cast_nonneg _)
  · have one : ∀ x : w.Call, (early x).Calls (fun _ => true) 1 := fun x => .call_one x
    have le : ∀ {k}, 1 ≤ 2 + k := by omega
    rcases x with (x | ⟨r, u⟩ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _)) | a | u
    · exact .ite (.pure _ _) ((one _).map.mono le)
    · simp only [guessHost]
      split_ifs with c
      · trivial
      · exact .bind_le (gather_calls (fun _ => (one _).map) _ _) (fun _ => .ite (.pure _ 1) (one _).map)
          (by rw [not_not.1 (not_or.1 (not_or.1 c).2).1]; simp; try omega)
    rotate_right 2
    · exact .bind_le (one _) (fun _ => (one _).map) (by simp)
    · trivial
    all_goals first | exact (one _).map.mono le | exact .ite ((one _).map.mono le) (.pure _ _)
  · rw [one_mul]
    rcases x with (x | ⟨r, u⟩ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _)) | a | u
    · exact .ite (.pure _ _) (Prog.Calls.call _).map
    · exact .ite (.pure _ _) (.bind_le (gather_calls (fun _ => (Prog.Calls.call_zero (h2 _ _) 0).map) _ _)
        (fun _ => .ite (.pure _ 0) (Prog.Calls.call_zero (h1 _ _) 0).map) (by simp))
    rotate_right 2
    · exact .bind_le (.call_zero (h3 a).1 0) (fun _ => (Prog.Calls.call_zero (h3 a).2 0).map) (by simp)
    · trivial
    all_goals first | exact (Prog.Calls.call _).map | exact .ite (Prog.Calls.call _).map (.pure _ _)
end Seed.EpochReal.Naming
