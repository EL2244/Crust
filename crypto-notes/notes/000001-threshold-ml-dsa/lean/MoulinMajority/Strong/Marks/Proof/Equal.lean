import MoulinMajority.Strong.Proof.Wrap
import Common.Ladder.Proof.Convolve
import Common.Tools.GaussTail
/-! # Two written points seldom have one mark -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong.Marks
open Classical Function Shared.Games MoulinMajority.Reduction
open Moulin.Proof.Box (Ora Caps KeyState Attempts Attempt Output Finds Stage verdict)
open Moulin.Proof.Chain (Cover one)
open Moulin.Proof.Chain.Dither (rd pickOf pickAt)
open Shared.Gauss.Core (muOf highOf support_fixed avg_map avg_bind')
open Common.Hop (val val_ask val_draw val_ret val_le_rel avg_le_avg chance_on comp_on fixed_bind fixed_map fixed_pure)
open scoped ENNReal
open IdealSigner (Call)
open Common.Hop (play)
attribute [local irreducible] pickOffset least Moulin.Proof.moved first Cover.put
set_option exponentiation.threshold 500
variable (C : Caps)

/-- Two points hold values with equal first 48 bytes. -/
def Equal (S : Cover) : Prop := ∃ x y o o', x ≠ y ∧ S x = some o ∧ S y = some o' ∧ take 48 o = take 48 o'
def seen (S : Cover) : Set Bytes := {c | ∃ x o, S x = some o ∧ take 48 o = c}
theorem writes {y : Fin 16 → Bytes} {o : Fin 16 → Out} (L : List (Fin 16)) (S : Cover) (x : Bytes) :
    let T := L.foldl (fun T j => update T (y j) (some (o j))) S
    (T x = S x ∧ ∀ j ∈ L, y j ≠ x) ∨ ∃ j, y j = x ∧ T x = some (o j) := by
  induction L generalizing S with
  | nil => exact .inl ⟨rfl, nofun⟩
  | cons j L ih =>
    rcases ih (update S (y j) (some (o j))) with ⟨a, b⟩ | h
    · by_cases e : y j = x
      · exact .inr ⟨j, e, a.trans (e ▸ update_self ..)⟩
      · exact .inl ⟨a.trans (update_of_ne (Ne.symm e) ..), List.forall_mem_cons.2 ⟨e, b⟩⟩
    · exact .inr h
theorem put_cases (S : Cover) (y o x) : (S.put y o x = S x ∧ ∀ j, y j ≠ x) ∨ ∃ j, y j = x ∧ S.put y o x = some (o j) :=
  by unfold Cover.put; exact (writes (List.finRange 16) S x).imp_left fun h => ⟨h.1, fun j => h.2 j (List.mem_finRange j)⟩
theorem put_hit (S : Cover) (y o j) : S.put y o (y j) ≠ none := by
  rcases put_cases S y o (y j) with ⟨-, p⟩ | ⟨j', -, p⟩
  exacts [(p j rfl).elim, p ▸ nofun]
/-- A new value meets an old mark, or two new values meet. -/
def Meets (S : Cover) (o : Fin 16 → Out) : Prop := ∃ j, take 48 (o j) ∈ seen S ∨ ∃ j' ≠ j, take 48 (o j) = take 48 (o j')
theorem equal_put {S : Cover} {y o} (h : Equal (S.put y o)) : Equal S ∨ Meets S o := by
  obtain ⟨a, b, u, u', ne, ha, hb, e⟩ := h
  rcases put_cases S y o a with ⟨p, -⟩ | ⟨j, rfl, p⟩ <;> rcases put_cases S y o b with ⟨q, -⟩ | ⟨j', rfl, q⟩
  · exact .inl ⟨a, b, u, u', ne, p ▸ ha, q ▸ hb, e⟩
  · cases q.symm.trans hb; exact .inr ⟨j', .inl ⟨a, u, p ▸ ha, e⟩⟩
  · cases p.symm.trans ha; exact .inr ⟨j, .inl ⟨b, u', q ▸ hb, e.symm⟩⟩
  · cases p.symm.trans ha; cases q.symm.trans hb; exact .inr ⟨j, .inr ⟨j', fun c => ne (c ▸ rfl), e⟩⟩
theorem seen_put (S : Cover) (y o) : (seen (S.put y o)).encard ≤ (seen S).encard + 16 := by
  refine (Set.encard_le_encard (t := seen S ∪ Set.range fun j => take 48 (o j)) ?_).trans
    ((Set.encard_union_le ..).trans (add_le_add le_rfl ?_))
  · rintro _ ⟨x, u, h, rfl⟩
    rcases put_cases S y o x with ⟨p, -⟩ | ⟨j, -, p⟩
    exacts [.inl ⟨x, u, p ▸ h, rfl⟩, .inr ⟨j, by cases p.symm.trans h; rfl⟩]
  · rw [← Set.image_univ]; exact (Set.encard_image_le ..).trans (by simp)
theorem one_rare {m : ℕ} (X : Set Bytes) (n : ℕ) (h : X.encard ≤ n) (j : Fin m) :
    mean (each m fun _ => unif Out) (fun o => ind (take 48 (o j) ∈ X ∪ (fun j' => take 48 (o j')) '' {j}ᶜ)) ≤ ((n + m : ℕ) : ℝ≥0∞) / 2 ^ 384 := by
  rw [mean_each_update _ j, mean_comm]
  refine mean_le _ fun o _ => le_of_eq_of_le (congrArg _ (funext fun a => ind_congr ?_))
    (mean_take_set 48 (by omega) (X ∪ (fun j' => take 48 (o j')) '' {j}ᶜ) (n + m) ?_)
  · rw [update_self, Set.image_congr (s := {j}ᶜ) (g := fun j' => take 48 (o j')) fun j' e => by rw [update_of_ne e]]
  · refine (Set.encard_union_le ..).trans ?_
    push_cast
    exact add_le_add h ((Set.encard_image_le ..).trans ((Set.encard_le_encard (Set.subset_univ _)).trans (by simp)))
theorem all_rare {m : ℕ} (X : Set Bytes) (n : ℕ) (h : X.encard ≤ n) : mean (each m fun _ => unif Out)
    (fun o => ind (∃ j, take 48 (o j) ∈ X ∨ ∃ j' ≠ j, take 48 (o j) = take 48 (o j'))) ≤ m * (((n + m : ℕ) : ℝ≥0∞) / 2 ^ 384) := by
  refine (mean_ind_mono _ (E' := fun o => ∃ j ∈ Finset.univ, take 48 (o j) ∈ X ∪ (fun j' => take 48 (o j')) '' {j}ᶜ)
    fun o _ ⟨j, e⟩ => ⟨j, Finset.mem_univ j, e.imp_right fun ⟨j', a, b⟩ => ⟨j', a, b.symm⟩⟩).trans ((mean_ind_exists_le ..).trans ?_)
  exact le_of_le_of_eq (Finset.sum_le_card_nsmul _ _ _ fun j _ => one_rare X n h j) (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
theorem meets_rare (S : Cover) (n : ℕ) (h : (seen S).encard ≤ n) :
    mean (unif (Fin 16 → Out)) (fun o => ind (Meets S o)) ≤ 16 * ((n + 16 : ℕ) / 2 ^ 384) := by
  rw [← Ladder.each_unif]; exact all_rare (seen S) n h

/-- Two released points with one mark. -/
def twoMarks (σ : Chain.State × Book) : P Bool := (fun l => decide (∃ a ∈ l, ∃ b ∈ l, a.1 ≠ b.1 ∧ a.2 = b.2)) <$>
  σ.2.released.mapM fun x => (fun o => (x, take 48 o)) <$> Chain.read σ.1.set x
theorem fixed_twoMarks (g σ) : fixed g (twoMarks σ) =
    .pure (decide (∃ a ∈ σ.2.released, ∃ b ∈ σ.2.released, a ≠ b ∧ take 48 (rd g σ.1.set a) = take 48 (rd g σ.1.set b))) := by
  rw [twoMarks, fixed_map, fixed_mapM (f' := fun x => (x, take 48 (rd g σ.1.set x))) fun x => by
    rw [fixed_map, Chain.Dither.fixed_read, PMF.pure_map], PMF.pure_map]
  simp
def clashing : Game Mat Reduction.Ask.Reply Many := .on (fun _ : Bytes => unif Out)
  ((fun y => (y.1, y.2, Book.empty)) <$> KeyOnly.start) (bookHost C) fun _ σ => twoMarks σ
structure Written (σ : Chain.State × Book) : Prop where
  released : ∀ x ∈ σ.2.released, σ.1.set x ≠ none
  opened : ∀ a, ∀ x ∈ σ.2.opened a, σ.1.set x ≠ none
  few : (seen σ.1.set).encard ≤ (16 * σ.1.tries.mus.length : ℕ)
  cap : σ.1.tries.mus.length ≤ C.opens
def rare : ℝ≥0∞ := 16 * ((16 * C.opens + 16 : ℕ) / 2 ^ 384)
def owed (s : Chain.State) : ℝ≥0∞ := ind (Equal s.set) + (C.opens - s.tries.mus.length : ℕ) * rare C
theorem owed_step (g : Bytes → Out) (x) (σ) (h : Written C σ) {F : x.Reply × Chain.State × Book → ℝ≥0∞}
    (hF : ∀ r, Written C r.2 → F r ≤ owed C r.2.1) : avg (fixed g (bookHost C x σ)) F ≤ owed C σ.1 := by
  obtain ⟨s, B⟩ := σ
  have same {r} {s' : Chain.State} {B' : Book} (a : s'.set = s.set) (b : s'.tries.mus = s.tries.mus) (c : B'.opened = B.opened)
      (d : ∀ x ∈ B'.released, s.set x ≠ none) : F (r, s', B') ≤ owed C s :=
    (hF _ ⟨a ▸ d, by rw [a, c]; exact h.opened, by rw [a, b]; exact h.few, by rw [b]; exact h.cap⟩).trans_eq (by simp only [owed, a, b])
  rw [bookHost, fixed_map, avg_map]
  rcases x with y | ⟨cls, rho⟩ | u
  · simp only [reply, fixed_map, Chain.Dither.fixed_read, PMF.pure_map, avg_pure]; exact same rfl rfl rfl h.released
  · simp only [reply, fixed_pure, avg_pure]; split_ifs <;> exact same rfl rfl rfl h.released
  simp only [reply]
  split
  swap; · rw [fixed_pure, avg_pure]; cases u <;> exact same rfl rfl rfl h.released
  rename_i cls rho _
  rw [fixed_map, avg_map]
  cases u with
  | block no a =>
    simp only [simulate]; split_ifs
    · rw [fixed_map, avg_map]; exact mean_le _ fun _ _ => same rfl rfl rfl h.released
    · rw [fixed_pure, avg_pure]; exact same rfl rfl rfl h.released
  | test no i c =>
    simp only [simulate]; split
    · rw [fixed_map, avg_map]; exact mean_le _ fun _ _ => same rfl rfl rfl h.released
    · rw [fixed_pure, avg_pure]; exact same rfl rfl rfl h.released
  | release no i =>
    simp only [simulate]; split
    swap; · rw [fixed_pure, avg_pure]; exact same rfl rfl rfl h.released
    split_ifs
    swap; · rw [fixed_pure, avg_pure]; exact same rfl rfl rfl h.released
    rw [fixed_map, avg_map]
    refine mean_le _ fun b _ => ?_
    cases b
    · exact same rfl rfl rfl h.released
    · exact same rfl rfl rfl fun x hx => (List.mem_append.1 hx).elim (fun e => h.opened _ x (Option.mem_toList.1 e)) (h.released x)
  | commit no i m W =>
    simp only [simulate]; split
    swap; · rw [fixed_pure, avg_pure]; exact same rfl rfl rfl h.released
    rename_i hg
    split_ifs with c
    swap; · rw [fixed_pure, avg_pure]; exact same rfl rfl rfl h.released
    simp only [fixed_bind, Chain.Dither.fixed_digest, Chain.Dither.fixed_balls, PMF.pure_bind, fixed_pure, avg_bind', OneKey.fixed_sample', avg_pure]
    have keep (y o x) (e : s.set x ≠ none) : Cover.put s.set y o x ≠ none := by
      rcases put_cases s.set y o x with ⟨p, -⟩ | ⟨j, -, p⟩ <;> rw [p]; exacts [e, nofun]
    refine (mean_mono _ (g' := fun o => ind (Equal s.set) + (C.opens - (s.tries.mus.length + 1) : ℕ) * rare C + ind (Meets s.set o))
      fun o _ => mean_le _ fun Z _ => mean_le _ fun w _ => (hF _ ⟨fun x hx => keep _ _ x (h.released x hx), fun a x hx => ?_, ?_, ?_⟩).trans ?_).trans ?_
    · simp only [Book.note, get_put hg (no, i), if_true, Option.map_some] at hx
      by_cases e : a = (no, i)
      · subst e
        rw [update_self] at hx
        revert hx
        cases first fun j => sampleInBall (rd g s.set (take 48 (o j))) with
        | none => nofun
        | some j =>
          rintro ⟨⟩
          exact put_hit s.set (points cls.row (s.pk rho).A (Chain.Dither.muOf g (s.pk rho) m s.set) (enc' 14 (w + W))) o j
      · rw [update_of_ne e] at hx; exact keep _ _ x (h.opened a x hx)
    · refine (seen_put ..).trans ((add_le_add h.few le_rfl).trans_eq ?_)
      simp only [List.length_cons]; push_cast; ring
    · exact c
    · rw [add_right_comm]
      exact add_le_add ((ind_mono equal_put).trans (ind_or_le _ _)) le_rfl
    · rw [mean_add, mean_const, owed, add_assoc, show C.opens - s.tries.mus.length = C.opens - (s.tries.mus.length + 1) + 1 by omega,
        Nat.cast_add_one, add_mul, one_mul]
      exact add_le_add le_rfl (add_le_add le_rfl (meets_rare _ _ (h.few.trans (Nat.cast_le.2 (Nat.mul_le_mul_left 16 h.cap)))))
theorem clashing_le (ho : C.opens ≤ 2 ^ 64) (B : Inner) : (clashing C).chance B ≤ 1 / 2 ^ 246 := by
  rw [clashing, chance_on]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ((Hop.lazy_le _ _ (pure false) (pure false) 0 (C.opens * rare C) fun g => ?_).trans_eq
    (by rw [zero_mul, zero_add, show (pure false : P Bool) = .ret false from rfl, lazy_ret, PMF.pure_apply_of_ne false true (by decide), zero_add])) ?_)
  · refine le_add_left ?_
    rw [play, fixed_bind, Hop.bind_true]
    refine mean_le _ fun y hy => ?_
    have y0 : y.2.1.set = (fun _ => none) ∧ y.2.1.tries.mus = [] ∧ y.2.2 = .empty := by
      simp only [KeyOnly.start, fixed_map, fixed_bind, OneKey.fixed_sample', fixed_pure, PMF.mem_support_map_iff, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hy
      obtain ⟨_, ⟨A, -, s, -, rfl⟩, rfl⟩ := hy
      exact ⟨rfl, rfl, rfl⟩
    refine (Hop.fixed_run g (bookHost C) (fun _ σ => twoMarks σ) (B y.1) y.2).trans_le (le_trans (b := owed C y.2.1) ?_ (le_of_eq ?_))
    · have w : Written C y.2 := ⟨by rw [y0.2.2]; nofun, by rw [y0.2.2]; nofun, by simp [y0.1, seen], by simp [y0.2.1]⟩
      generalize y.2 = σ at w; generalize B y.1 = p
      induction p generalizing σ with
      | ret a =>
        rw [val_ret, fixed_twoMarks]
        refine pure_le fun e => le_add_right (ind_pos ?_).ge
        obtain ⟨a, ha, b, hb, ne, e⟩ := of_decide_eq_true e
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (w.released a ha)
        obtain ⟨u', hu'⟩ := Option.ne_none_iff_exists'.1 (w.released b hb)
        exact ⟨a, b, u, u', ne, hu, hu', by simpa only [rd, hu, hu', Option.getD_some] using e⟩
      | draw q k ih => rw [val_draw]; exact mean_le _ fun b _ => ih b σ w
      | ask x k ih => rw [val_ask]; exact owed_step C g x σ w fun r hr => ih r.1 r.2 hr
    · rw [owed, y0.1, y0.2.1, ind_neg (by rintro ⟨_, _, _, _, -, h, -⟩; cases h), zero_add]; rfl
  · have a : (C.opens : ℝ≥0∞) ≤ 2 ^ 64 := by exact_mod_cast ho
    have b : ((16 * C.opens + 16 : ℕ) : ℝ≥0∞) ≤ 2 ^ 69 := by exact_mod_cast (by omega)
    refine (mul_le_mul' a (mul_le_mul_right (ENNReal.div_le_div_right b _) 16)).trans ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      ← mul_div_assoc, ← mul_div_assoc, ENNReal.div_le_iff_le_mul (.inl (by positivity)) (.inl (by finiteness)),
      show (384 : ℕ) = 246 + 138 by norm_num, pow_add, one_div, ← mul_assoc (2 ^ 246 : ℝ≥0∞)⁻¹,
      ENNReal.inv_mul_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]
    norm_num
end MoulinMajority.Strong.Marks
