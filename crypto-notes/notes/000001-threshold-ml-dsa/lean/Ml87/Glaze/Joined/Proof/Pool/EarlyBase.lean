import Ml87.Glaze.Centred.Game.Proof.Pool.EarlyBase
import Ml87.Glaze.Joined.Proof.Pool.LateHop
import Ml87.Glaze.Joined.Proof.Pool.Tossed
-- A copy of `Glaze.Joined.Proof.Pool.EarlyBase` at the constants of ML-DSA-87.
/-! # A potential for early tosses -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Lazy
open Common hiding Vec
open Common.Threshold Function Classical
open Glaze.Game.Hybrid (Paid Ends odds)
open Glaze.Game.Hybrid.Late (ro_new mean_eq_B32 one_dig)
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (C : Finset (Party Γ.ρ))

/-- What the argument reads of a seat. Steps after the second count as the second. -/
structure Outline (Γ : Setting) where (set : Finset (Party Γ.ρ)) (lines : Party Γ.ρ → Listed) (cm : Dig) (step : ℕ)
structure Outlines (Γ : Setting) where (seats : Party Γ.ρ → Sid → Option (Outline Γ)) (lists : Sid → Option (Party Γ.ρ → Listed))
/-- A query of a toss of the pool holds the secret `a` at the place of the party. -/
def Tried (t : TossSt Γ) (h : Name Γ) (a : B32) : Prop := ∃ tr sn L sd, t.table (.toss tr sn h.1 L sd) ≠ none ∧ sd h.2 = some a
/-- The commitment `v` has a public preimage. -/
def Met (s : SecSt Γ) (h : Name Γ) (v : Dig) : Prop := ∃ a, s.seen (h, a) = some v
def guess (s : SecSt Γ) (t : TossSt Γ) : ℝ≥0∞ := ∑' h, ind (s.names h = none) * mean (Common.unif B32) fun a => ind (Tried t h a)
def meet (s : SecSt Γ) : ℝ≥0∞ := ∑' h, ind (s.made h = none) * mean (Common.unif Dig) fun v => ind (Met s h v)
/-- A commitment has a preimage before its secret is drawn. -/
def Pre (s : SecSt Γ) : Prop := ∃ h v, s.names h = none ∧ s.made h = some v ∧ Met s h v
/-- All honest members hold the list `L`, and no toss is set. -/
def Due (w : Outlines Γ) (id : Sid) (S : Finset (Party Γ.ρ)) (L : Party Γ.ρ → Listed) : Prop :=
  w.lists id = none ∧ ∀ l ∈ S \ C, ∃ p ∈ w.seats l id, 2 ≤ p.step ∧ onSet S p.lines = onSet S L
/-- A list can be opened though its toss is not set. -/
def Opened (w : Outlines Γ) (s : SecSt Γ) : Prop :=
  ∃ i id p, w.seats i id = some p ∧ Due C w id p.set p.lines ∧ ∀ l ∈ p.set, Met s (id, l) (p.lines l).commit
def Lost (w : Outlines Γ) (s : SecSt Γ) (t : TossSt Γ) : Prop := t.early ∨ Pre s ∨ Opened C w s
def risk (w : Outlines Γ) (s : SecSt Γ) (t : TossSt Γ) : ℝ≥0∞ := ind (Lost C w s t) + (guess s t + meet s)
/-- The price of one call. -/
def fare (Γ : Setting) : ℝ≥0∞ := Γ.ρ.N * (2 ^ 256)⁻¹
/-- All commitments in the table are public. -/
def Shows (s : SecSt Γ) : Prop := s.table = s.seen
/-- The two states agree on the secrets. -/
def Kept (s s' : SecSt Γ) : Prop := s'.names = s.names ∧ s'.made = s.made

variable {s s' : SecSt Γ} {t t' : TossSt Γ} {w : Outlines Γ}
theorem guess_toss {id sd} (e : ∀ tr' sn' id' L' sd', t'.table (.toss tr' sn' id' L' sd') ≠ none →
    t.table (.toss tr' sn' id' L' sd') ≠ none ∨ id' = id ∧ sd' = sd) : guess s t' ≤ guess s t + fare Γ := by
  have : fare Γ = ∑' h : Name Γ, if h.1 = id then (2 ^ 256)⁻¹ else 0 := by
    rw [ENNReal.tsum_prod', tsum_eq_single id fun b hb => by simp [hb]]; simp [fare]
  rw [this, guess, guess, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun h => ?_
  calc _ ≤ ind (s.names h = none) * (mean (Common.unif B32) (fun a => ind (Tried t h a)) +
        mean (Common.unif B32) fun a => ind (h.1 = id ∧ a = (sd h.2).getD 0)) := by
        gcongr
        refine (mean_ind_mono _ fun a _ ⟨tr', sn', L', sd', e₁, e₂⟩ => ?_).trans (mean_ind_or_le ..)
        rcases e _ _ _ _ _ e₁ with d | ⟨d, d'⟩
        exacts [.inl ⟨_, _, _, _, d, e₂⟩, .inr ⟨d, by simp [← d', e₂]⟩]
    _ ≤ _ := by
        rw [mul_add]; gcongr
        refine (mul_le_of_le_one_left' (ind_le_one _)).trans ?_
        split_ifs with c
        · simp only [c, true_and, mean_eq_B32, le_refl]
        · simp [c]
theorem guess_fixed {id tr B L sd off y} : guess s (t.fixed id tr B L sd off y) ≤ guess s t + fare Γ :=
  guess_toss (id := id) (sd := sd) fun tr' sn' id' L' sd' e => by
    by_contra n
    have : Ora₂.toss tr' sn' id' L' sd' ≠ .toss tr B.sn id L sd := by rintro ⟨⟩; exact n (.inr ⟨rfl, rfl⟩)
    have link : Ora₂.toss tr' sn' id' L' sd' ≠ .link y.1 := by rintro ⟨⟩
    exact n (.inl (by simpa only [TossSt.fixed, update_of_ne this, update_of_ne link] using e))
theorem guess_same (e : ∀ tr sn id L sd, t'.table (.toss tr sn id L sd) = t.table (.toss tr sn id L sd)) : guess s t' = guess s t := by
  simp only [guess, Tried, e]
theorem toss_rise (x : TossOp Γ) (n : tests 1000 (.inr (.inr x)) < 1000) {r} (hr : r ∈ (tossHost true x t).support) :
    risk C w s r.2 ≤ risk C w s t + tests 1000 (.inr (.inr x)) * fare Γ := by
  obtain ⟨z, v, rfl, -, e⟩ | ⟨seed, id, b, w, -, o, e⟩ | ⟨id, tr, B, L, sd, off, y, rfl, o, e⟩ | e := toss_cases hr <;> rw [e]
  · by_cases c : ∃ tr sn id L sd, z = .toss tr sn id L sd
    · obtain ⟨tr, sn, id, L, sd, rfl⟩ := c
      simp only [tests, Nat.cast_one, one_mul, risk]
      rw [add_assoc, add_right_comm]
      refine add_le_add le_rfl (add_le_add_left (guess_toss (id := id) (sd := sd) fun tr' sn' id' L' sd' e => ?_) _)
      by_cases d : Ora₂.toss tr' sn' id' L' sd' = .toss tr sn id L sd
      · cases d; exact .inr ⟨rfl, rfl⟩
      · exact .inl (by simpa only [update_of_ne d] using e)
    · refine le_trans (le_of_eq ?_) le_self_add
      unfold risk; rw [guess_same fun tr sn id L sd => update_of_ne (fun d => c ⟨_, _, _, _, _, d.symm⟩) ..]; rfl
  · exact le_self_add
  · exact absurd n (lt_irrefl _)
  · exact le_self_add
theorem met_update {z : Point Γ} {v u : Dig} {T h} (m : Met { s with table := T, seen := update s.seen z (some v) } h u) :
    Met s h u ∨ z.1 = h ∧ v = u := by
  obtain ⟨a, e⟩ := m
  by_cases c : ((h, a) : Point Γ) = z
  · subst c; exact .inr ⟨rfl, by simpa using e⟩
  · exact .inl ⟨a, by simpa only [update_of_ne c] using e⟩
theorem small (i : Party Γ.ρ) : (1 + Γ.ρ.N) * (2 ^ 512 : ℝ≥0∞)⁻¹ + (2 ^ 512)⁻¹ ≤ fare Γ := by
  have one : (1 : ℝ≥0∞) ≤ Γ.ρ.N := by exact_mod_cast i.pos
  have : (2 ^ 256 : ℝ≥0∞)⁻¹ = 2 ^ 256 * (2 ^ 512)⁻¹ := by
    rw [show 512 = 256 + 256 from rfl, pow_add, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  rw [fare, this, ← mul_assoc, ← add_one_mul]
  gcongr
  calc (1 : ℝ≥0∞) + Γ.ρ.N + 1 ≤ Γ.ρ.N + Γ.ρ.N + Γ.ρ.N := by gcongr
    _ = Γ.ρ.N * 3 := by ring
    _ ≤ _ := by gcongr; norm_num
theorem ask_rise (J : Shows s) (z : Point Γ) :
    mean (plainHost (.ask z) s) (fun r => risk C w r.2 t) ≤ risk C w s t + fare Γ := by
  obtain ⟨h, a⟩ := z
  simp only [plainHost, mean_map]
  rcases e : s.table (h, a) with _ | v
  swap
  · rw [ro_some _ e, mean_pure, ← e, congrFun J, update_eq_self]; exact le_self_add
  rw [ro_new _ e, mean_map]
  let T (v : Dig) : SecSt Γ := { s with table := update s.table (h, a) (some v), seen := update s.seen (h, a) (some v) }
  have lost (v) (b : Lost C w (T v) t) : Lost C w s t ∨ v = (s.made h).getD 0 ∨
      ∃ i ∈ (univ : Finset (Party Γ.ρ)), v = (w.seats i h.1).elim 0 fun p => (p.lines h.2).commit := by
    rcases b with b | ⟨g, u, b₁, b₂, b₃⟩ | ⟨i, id, p, b₁, b₂, b₃⟩
    · exact .inl (.inl b)
    · rcases met_update b₃ with m | ⟨rfl, rfl⟩
      exacts [.inl (.inr (.inl ⟨_, _, b₁, b₂, m⟩)), .inr (.inl (by rw [show s.made _ = _ from b₂]; rfl))]
    · by_cases c : ∀ l ∈ p.set, Met s (id, l) (p.lines l).commit
      · exact .inl (.inr (.inr ⟨i, id, p, b₁, b₂, c⟩))
      · obtain ⟨l, c⟩ := not_forall.1 c
        obtain ⟨hl, c⟩ := Classical.not_imp.1 c
        obtain ⟨rfl, rfl⟩ := (met_update (b₃ l hl)).resolve_left c
        exact .inr (.inr ⟨i, mem_univ _, by simp [b₁]⟩)
  have more (v) : meet (T v) ≤ meet s + (2 ^ 512)⁻¹ := by
    rw [← tsum_ite_eq h (fun _ => (2 ^ 512 : ℝ≥0∞)⁻¹), meet, meet, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun g => ?_
    calc _ ≤ ind (s.made g = none) * (mean (Common.unif Dig) (fun u => ind (Met s g u)) +
          mean (Common.unif Dig) fun u => ind (g = h ∧ u = v)) := by
          gcongr
          refine (mean_ind_mono _ fun u _ m => (met_update m).imp_right ?_).trans (mean_ind_or_le ..)
          rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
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
theorem sec_cases {x : SecOp Γ} (n : tests 1000 (.inr (.inl x)) < 1000) : (∃ z, x = .ask z) ∨ ∀ r ∈ (lateHost x s).support, r.2 = s := by
  cases x with
  | ask z => exact .inl ⟨z, rfl⟩
  | make h => exact absurd n (lt_irrefl _)
  | «show» h => exact absurd n (lt_irrefl _)
  | _ => exact .inr fun r m => by rw [(PMF.mem_support_pure_iff ..).1 m]
theorem sec_keeps {x : SecOp Γ} (n : tests 1000 (.inr (.inl x)) < 1000) (J : Shows s) {r} (m : r ∈ (lateHost x s).support) :
    Shows r.2 ∧ Kept s r.2 := by
  rcases sec_cases (s := s) n with ⟨z, rfl⟩ | a
  · obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    refine ⟨(mem_ro _ hb).1.trans ?_, rfl, rfl⟩
    rw [J]; congr!
  · rw [a r m]; exact ⟨J, rfl, rfl⟩
theorem sec_rise {x : SecOp Γ} (n : tests 1000 (.inr (.inl x)) < 1000) (J : Shows s) :
    mean (lateHost x s) (fun r => risk C w r.2 t) ≤ risk C w s t + tests 1000 (.inr (.inl x)) * fare Γ := by
  rcases sec_cases (s := s) n with ⟨z, rfl⟩ | a
  · simpa only [tests, Nat.cast_one, one_mul, late_ask] using ask_rise C J z
  · exact mean_le _ fun r m => le_trans (by rw [a r m]) le_self_add

end Glaze.Game.Joined.Hybrid.Lazy
