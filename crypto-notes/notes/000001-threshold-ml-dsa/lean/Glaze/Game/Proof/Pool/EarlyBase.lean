import Glaze.Game.Proof.Pool.Late
import Glaze.Game.Proof.Pool.Tossed
/-! # A potential for early tosses

With late secrets, the input of a toss is read early only if a secret falls on a value that a toss query tried, if a commitment meets
a point that was asked before its secret was drawn, or if a list that all honest members hold gets its last preimage late. -/
noncomputable section
namespace Glaze.Game.Hybrid.Late
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (C : Finset (Party Γ.ρ))

/-- What the argument reads of a seat. Steps after the second count as the second. -/
structure Shape (Γ : Setting) where (set : Finset (Party Γ.ρ)) (lines : Party Γ.ρ → Line) (cm : Dig) (step : ℕ)
structure Shapes (Γ : Setting) where (seats : Party Γ.ρ → B32 → Option (Shape Γ)) (lists : B32 → Option (Party Γ.ρ → Line))
/-- A query of a toss of the pool `h.1` holds the secret `a` at the place of the party `h.2`. -/
def Tried (t : TossSt Γ) (h : B32 × Party Γ.ρ) (a : B32) : Prop :=
  ∃ tr l r cm, t.table (.toss tr h.1 l) ≠ none ∧ l h.2 = some (r, cm, a)
/-- The commitment `v` has a public preimage. -/
def Met (s : SecSt Γ) (h : B32 × Party Γ.ρ) (v : Dig) : Prop := ∃ a, s.seen ((0, h), 0, a) = some v
def guess (s : SecSt Γ) (t : TossSt Γ) : ℝ≥0∞ :=
  ∑' h, ind (s.names (0, h) = none) * mean (Common.unif B32) fun a => ind (Tried t h a)
def meet (s : SecSt Γ) : ℝ≥0∞ := ∑' h, ind (s.made (0, h) = none) * mean (Common.unif Dig) fun v => ind (Met s h v)
/-- A commitment has a preimage before its secret is drawn. -/
def Pre (s : SecSt Γ) : Prop := ∃ h x v, s.names (0, h) = none ∧ s.made (0, h) = some (x, v) ∧ Met s h v
/-- All honest members hold the list `L`, and no toss is set. -/
def Due (w : Shapes Γ) (id : B32) (S : Finset (Party Γ.ρ)) (L : Party Γ.ρ → Line) : Prop :=
  w.lists id = none ∧ ∀ l ∈ S \ C, ∃ p ∈ w.seats l id, 2 ≤ p.step ∧ onSet S p.lines = onSet S L
/-- A list can be opened though its toss is not set. -/
def Opened (w : Shapes Γ) (s : SecSt Γ) : Prop :=
  ∃ i id p, w.seats i id = some p ∧ Due C w id p.set p.lines ∧ ∀ l ∈ p.set, Met s (id, l) (p.lines l).2.1
def Lost (w : Shapes Γ) (s : SecSt Γ) (t : TossSt Γ) : Prop := t.early ∨ Pre s ∨ Opened C w s
def risk (w : Shapes Γ) (s : SecSt Γ) (t : TossSt Γ) : ℝ≥0∞ := ind (Lost C w s t) + (guess s t + meet s)
/-- The price of one call. -/
def price (Γ : Setting) : ℝ≥0∞ := Γ.ρ.N * (2 ^ 256)⁻¹
/-- All commitments to secrets of tosses in the table are public. -/
def Shows (s : SecSt Γ) : Prop := ∀ h x a, s.table ((0, h), x, a) = s.seen ((0, h), x, a)
/-- The two states agree on the secrets of tosses. -/
def Kept (s s' : SecSt Γ) : Prop := (∀ h, s'.names (0, h) = s.names (0, h)) ∧ (∀ h, s'.made (0, h) = s.made (0, h))

theorem tsum_drop {ι : Type} [DecidableEq ι] (f : ι → ℝ≥0∞) (i : ι) : ∑' j, f j = f i + ∑' j, if j = i then 0 else f j := by
  convert ENNReal.tsum_eq_add_tsum_ite (f := f) i
variable {s s' : SecSt Γ} {t t' : TossSt Γ} {w : Shapes Γ}
theorem guess_toss {id l} (e : ∀ tr' id' l', t'.table (.toss tr' id' l') ≠ none → t.table (.toss tr' id' l') ≠ none ∨ id' = id ∧ l' = l) :
    guess s t' ≤ guess s t + price Γ := by
  have : price Γ = ∑' h : B32 × Party Γ.ρ, if h.1 = id then (2 ^ 256)⁻¹ else 0 := by
    rw [ENNReal.tsum_prod', tsum_eq_single id fun b hb => by simp [hb]]; simp [price]
  rw [this, guess, guess, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun h => ?_
  calc _ ≤ ind (s.names (0, h) = none) * (mean (Common.unif B32) (fun a => ind (Tried t h a)) +
        mean (Common.unif B32) fun a => ind (h.1 = id ∧ a = (l h.2).elim 0 (·.2.2))) := by
        gcongr
        refine (mean_ind_mono _ fun a _ ⟨tr', l', r, cm, e₁, e₂⟩ => ?_).trans (mean_ind_or_le ..)
        rcases e _ _ _ e₁ with d | ⟨d, d'⟩
        exacts [.inl ⟨_, _, _, _, d, e₂⟩, .inr ⟨d, by simp [← d', e₂]⟩]
    _ ≤ _ := by
        rw [mul_add]; gcongr
        refine (mul_le_of_le_one_left' (ind_le_one _)).trans ?_
        split_ifs with c
        · simp only [c, true_and, mean_eq_B32, le_refl]
        · simp [c]
theorem guess_fixed {id tr l size off tag} : guess s (t.fixed id tr l size off tag) ≤ guess s t + price Γ :=
  guess_toss (id := id) (l := l) fun tr' id' l' e => by
    by_contra n
    have : Ora₂.toss tr' id' l' ≠ .toss tr id l := by rintro ⟨⟩; exact n (.inr ⟨rfl, rfl⟩)
    exact n (.inl (by simpa only [TossSt.fixed, update_of_ne this] using e))
theorem guess_same (e : ∀ tr id l, t'.table (.toss tr id l) = t.table (.toss tr id l)) : guess s t' = guess s t := by
  simp only [guess, Tried, e]
theorem risk_same (k : Kept s s') (e : ∀ h a, s'.seen ((0, h), 0, a) = s.seen ((0, h), 0, a)) : risk C w s' t = risk C w s t := by
  simp only [risk, Lost, Pre, Opened, guess, meet, Met, k.1, k.2, e]
theorem toss_rise (x : TossOp Γ) (n : tests 100 (.inr (.inr x)) < 100) {r} (hr : r ∈ (tossHost true x t).support) :
    risk C w s r.2 ≤ risk C w s t + tests 100 (.inr (.inr x)) * price Γ := by
  obtain ⟨z, v, rfl, e⟩ | ⟨seed, l, n, id, w, rfl, o, e⟩ | ⟨id, tr, l, size, off, tag, rfl, o, e⟩ | ⟨u, e⟩ := toss_cases hr <;> rw [e]
  · by_cases c : ∃ tr id l, z = .toss tr id l
    · obtain ⟨tr, id, l, rfl⟩ := c
      simp only [tests, Nat.cast_one, one_mul, risk]
      rw [add_assoc, add_right_comm]
      refine add_le_add le_rfl (add_le_add_left (guess_toss (id := id) (l := l) fun tr' id' l' e => ?_) _)
      by_cases d : Ora₂.toss tr' id' l' = .toss tr id l
      · cases d; exact .inr ⟨rfl, rfl⟩
      · exact .inl (by simpa only [update_of_ne d] using e)
    · refine le_trans (le_of_eq ?_) le_self_add
      unfold risk; rw [guess_same fun tr id l => update_of_ne (fun d => c ⟨_, _, _, d.symm⟩) ..]; rfl
  · exact le_self_add
  · exact absurd n (lt_irrefl _)
  · exact le_self_add
theorem one_dig (v : Dig) : mean (Common.unif Dig) (fun b => ind (b = v)) = (2 ^ 512)⁻¹ := by rw [mean_ind_eq, unif_apply, card_Dig]
theorem met_update {z : Point Γ} {v u : Dig} {T h} (m : Met { s with table := T, seen := update s.seen z (some v) } h u) :
    Met s h u ∨ z.1 = (0, h) ∧ v = u := by
  obtain ⟨a, e⟩ := m
  by_cases c : (((0, h), 0, a) : Point Γ) = z
  · subst c; exact .inr ⟨rfl, by simpa using e⟩
  · exact .inl ⟨a, by simpa only [update_of_ne c] using e⟩
theorem small (i : Party Γ.ρ) : (1 + Γ.ρ.N) * (2 ^ 512 : ℝ≥0∞)⁻¹ + (2 ^ 512)⁻¹ ≤ price Γ := by
  have one : (1 : ℝ≥0∞) ≤ Γ.ρ.N := by exact_mod_cast i.pos
  have : (2 ^ 256 : ℝ≥0∞)⁻¹ = 2 ^ 256 * (2 ^ 512)⁻¹ := by
    rw [show 512 = 256 + 256 from rfl, pow_add, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  rw [price, this, ← mul_assoc, ← add_one_mul]
  gcongr
  calc (1 : ℝ≥0∞) + Γ.ρ.N + 1 ≤ Γ.ρ.N + Γ.ρ.N + Γ.ρ.N := by gcongr
    _ = Γ.ρ.N * 3 := by ring
    _ ≤ _ := by gcongr; norm_num
theorem ask_rise (J : Shows s) (z : Point Γ) :
    mean (secHost (.ask z) s) (fun r => risk C w r.2 t) ≤ risk C w s t + price Γ := by
  obtain ⟨⟨k, h⟩, x, a⟩ := z
  simp only [secHost, mean_map]
  by_cases k0 : k = 0
  swap
  · refine (mean_le _ fun r _ => le_of_eq ?_).trans le_self_add
    refine risk_same C ⟨fun _ => rfl, fun _ => rfl⟩ fun h' a' => ?_
    exact update_of_ne (by rintro ⟨⟩; exact k0 rfl) ..
  subst k0
  rcases e : s.table ((0, h), x, a) with _ | v
  swap
  · rw [ro_some _ e, mean_pure, ← e, J, update_eq_self]; exact le_self_add
  rw [ro_new _ e, mean_map]
  let T (v : Dig) : SecSt Γ := { s with table := update s.table ((0, h), x, a) (some v), seen := update s.seen ((0, h), x, a) (some v) }
  have lost (v) (b : Lost C w (T v) t) : Lost C w s t ∨ v = (s.made (0, h)).elim 0 (·.2) ∨
      ∃ i ∈ (univ : Finset (Party Γ.ρ)), v = (w.seats i h.1).elim 0 fun p => (p.lines h.2).2.1 := by
    rcases b with b | ⟨g, y, u, b₁, b₂, b₃⟩ | ⟨i, id, p, b₁, b₂, b₃⟩
    · exact .inl (.inl b)
    · rcases met_update b₃ with m | ⟨⟨⟩, rfl⟩
      exacts [.inl (.inr (.inl ⟨_, _, _, b₁, b₂, m⟩)), .inr (.inl (by rw [show s.made _ = _ from b₂]; rfl))]
    · by_cases c : ∀ l ∈ p.set, Met s (id, l) (p.lines l).2.1
      · exact .inl (.inr (.inr ⟨i, id, p, b₁, b₂, c⟩))
      · obtain ⟨l, c⟩ := not_forall.1 c
        obtain ⟨hl, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨⟩, rfl⟩ := (met_update (b₃ l hl)).resolve_left c
        exact .inr (.inr ⟨i, mem_univ _, by simp [b₁]⟩)
  have more (v) : meet (T v) ≤ meet s + (2 ^ 512)⁻¹ := by
    rw [← tsum_ite_eq h (fun _ => (2 ^ 512 : ℝ≥0∞)⁻¹), meet, meet, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun g => ?_
    calc _ ≤ ind (s.made (0, g) = none) * (mean (Common.unif Dig) (fun u => ind (Met s g u)) +
          mean (Common.unif Dig) fun u => ind (g = h ∧ u = v)) := by
          gcongr
          refine (mean_ind_mono _ fun u _ m => (met_update m).imp_right ?_).trans (mean_ind_or_le ..)
          rintro ⟨⟨⟩, rfl⟩; exact ⟨rfl, rfl⟩
      _ ≤ _ := by
          rw [mul_add]; gcongr
          refine (mul_le_of_le_one_left' (ind_le_one _)).trans ?_
          split_ifs with c
          · simp only [c, true_and, one_dig, le_refl]
          · simp [c]
  calc _ ≤ mean (Common.unif Dig) fun v => ind (Lost C w (T v) t) + (guess s t + (meet s + (2 ^ 512)⁻¹)) :=
        mean_mono _ fun v _ => add_le_add_right (add_le_add_right (more v) _) _
    _ ≤ ind (Lost C w s t) + (1 + Γ.ρ.N) * (2 ^ 512)⁻¹ + (guess s t + (meet s + (2 ^ 512)⁻¹)) := by
        rw [mean_add_const]; gcongr
        refine (mean_ind_mono _ fun v _ => lost v).trans ((mean_ind_or_le ..).trans ?_)
        rw [mean_const, add_mul, one_mul]; gcongr
        refine (mean_ind_or_le ..).trans (add_le_add (one_dig _).le ((mean_ind_exists_le ..).trans ?_))
        simp only [one_dig, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]
    _ = risk C w s t + ((1 + Γ.ρ.N) * (2 ^ 512)⁻¹ + (2 ^ 512)⁻¹) := by unfold risk; ring
    _ ≤ _ := add_le_add_right (small h.2) _
/-- A call on a name of another kind leaves the secrets of tosses alone. -/
def Apart (s s' : SecSt Γ) : Prop :=
  Kept s s' ∧ ∀ h x a, s'.seen ((0, h), x, a) = s.seen ((0, h), x, a) ∧ s'.table ((0, h), x, a) = s.table ((0, h), x, a)
theorem Apart.trans {s'' : SecSt Γ} (a : Apart s s') (b : Apart s' s'') : Apart s s'' :=
  ⟨⟨fun h => (b.1.1 h).trans (a.1.1 h), fun h => (b.1.2 h).trans (a.1.2 h)⟩,
    fun h x y => ⟨(b.2 h x y).1.trans (a.2 h x y).1, (b.2 h x y).2.trans (a.2 h x y).2⟩⟩
section
variable {g : Name Γ} (k : g.1 ≠ 0)
include k
theorem name_ne (h : B32 × Party Γ.ρ) : ((0, h) : Name Γ) ≠ g := by rintro rfl; exact k rfl
theorem point_ne (h : B32 × Party Γ.ρ) (x y : Ext × B32) : (((0, h), x) : Point Γ) ≠ (g, y) := by rintro ⟨⟩; exact k rfl
theorem draw_apart (m : s' ∈ (s.draw g).support) : Apart s s' := by
  unfold SecSt.draw at m; split_ifs at m
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    refine ⟨⟨fun h => update_of_ne (name_ne k h) .., fun _ => rfl⟩, fun h x y => ⟨rfl, ?_⟩⟩
    unfold SecSt.named; cases s.made g
    exacts [rfl, update_of_ne (point_ne k h _ _) ..]
  · rw [(PMF.mem_support_pure_iff ..).1 m]; exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
theorem make_apart {x r} (m : r ∈ (lateHost (.make g x) s).support) : Apart s r.2 := by
  rw [lateHost] at m; split_ifs at m
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ⟨⟨fun _ => rfl, fun h => update_of_ne (name_ne k h) ..⟩, fun h x y => ⟨rfl, rfl⟩⟩
  · obtain ⟨s', m', m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨a, ha, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    refine (draw_apart k m').trans ⟨⟨fun h => ?_, fun h => update_of_ne (name_ne k h) ..⟩, fun h x y => ⟨rfl, ?_⟩⟩
    · exact (congrFun (mem_ro _ ha).1 _).trans (@update_of_ne _ _ (_) _ _ (name_ne k h) _ _)
    · exact (congrFun (mem_ro _ hb).1 _).trans (@update_of_ne _ _ (_) _ _ (point_ne k h _ _) _ _)
theorem show_apart {r} (m : r ∈ (lateHost (.show g) s).support) : Apart s r.2 := by
  obtain ⟨s', m', m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  refine (draw_apart k m').trans ⟨⟨fun h => ?_, fun h => rfl⟩, fun h x y => ⟨?_, rfl⟩⟩
  · exact (congrFun (mem_ro _ ha).1 _).trans (@update_of_ne _ _ (_) _ _ (name_ne k h) _ _)
  · dsimp only; cases s'.made g
    exacts [rfl, update_of_ne (point_ne k h _ _) ..]
end
theorem sec_cases {x : SecOp Γ} (n : tests 100 (.inr (.inl x)) < 100) :
    (∃ z, x = .ask z) ∨ ∀ r ∈ (lateHost x s).support, Apart s r.2 := by
  cases x with
  | ask z => exact .inl ⟨z, rfl⟩
  | make h x => exact .inr fun r => make_apart fun c => by simp [tests, c] at n
  | «show» h => exact .inr fun r => show_apart fun c => by simp [tests, c] at n
  | seen => exact .inr fun r m => by rw [(PMF.mem_support_pure_iff ..).1 m]; exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
theorem sec_keeps {x : SecOp Γ} (n : tests 100 (.inr (.inl x)) < 100) (J : Shows s) {r} (m : r ∈ (lateHost x s).support) :
    Shows r.2 ∧ Kept s r.2 := by
  rcases sec_cases (s := s) n with ⟨z, rfl⟩ | a
  · obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    refine ⟨fun h x a => (congrFun (mem_ro _ hb).1 _).trans ?_, fun _ => rfl, fun _ => rfl⟩
    by_cases c : (((0, h), x, a) : Point Γ) = z
    · subst c; simp
    · simp [c, J h x a]
  · exact ⟨fun h x y => by rw [((a r m).2 h x y).1, ((a r m).2 h x y).2, J], (a r m).1⟩
theorem sec_rise {x : SecOp Γ} (n : tests 100 (.inr (.inl x)) < 100) (J : Shows s) :
    mean (lateHost x s) (fun r => risk C w r.2 t) ≤ risk C w s t + tests 100 (.inr (.inl x)) * price Γ := by
  rcases sec_cases (s := s) n with ⟨z, rfl⟩ | a
  · simpa only [tests, Nat.cast_one, one_mul, late_ask] using ask_rise C J z
  · exact (mean_le _ fun r m => (risk_same C (a r m).1 fun h y => ((a r m).2 h 0 y).1).le).trans le_self_add

end Glaze.Game.Hybrid.Late
