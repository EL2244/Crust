import Block.Lists.Proof.Base
import Common.Hops.Proof.LawSim
/-! # From the game to the game that loses after a marked vow -/
noncomputable section
namespace BlockLists
open Common Moulin Classical Function BlockSigner
open IdealSigner (Oracle Output Fresh)
open Common.Hop (val play fixed_bind fixed_map fixed_pure val_le_rel chance_on lazy_le)
open Moulin.Proof.OneKey (fixed_play)
open scoped ENNReal
variable (F : Form) (D : KeySet) (R : Rule) (C : Caps) {σ τ : Type}

abbrev Table := (z : Oracle ⊕ Cell) → Two Oracle.Answer (fun _ => Signs) z
theorem lazy_add {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool} {d : ℝ≥0∞}
    (h : ∀ g, fixed g p true ≤ fixed g p' true + d) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true + d := by
  simpa [lazy_pure] using lazy_le ν p p' (pure false) 1 d fun g => (h g).trans (by rw [one_mul]; exact add_le_add le_self_add le_rfl)
theorem not_bad {x : Call} (h : x.isVow = false) (r τ) : ¬ Bad x r τ := by
  cases x <;> first | exact id | cases h
variable {D C} in
/-- Related sides below give related tosses. -/
theorem top_rel {b : Back σ} {b' : Back τ} (Rel : σ → τ → Prop)
    (step : ∀ y s t F F', Rel s t → (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → mean (b y s) F ≤ mean (b' y t) F')
    (x u s t m m') (r : Rel s t) (F F') (e : ℝ≥0∞) (H : ∀ y u' s' t', Rel s' t' → F (y, (u', s'), m ∨ Bad x y u) ≤ F' (y, (u', t'), m' ∨ Bad x y u) + e) :
    mean (top D C b x ((u, s), m)) F ≤ mean (top D C b' x ((u, t), m')) F' + e := by
  rw [top, top, mean_map, mean_map, ← mean_add_const]
  exact val_le_rel (fin := fun (a : x.Reply × Toss) s => F (a.1, (a.2, s), m ∨ Bad x a.1 u)) (fin' := fun (a : x.Reply × Toss) t => F' (a.1, (a.2, t), m' ∨ Bad x a.1 u) + e)
    Rel (fun a s t r => H _ _ _ _ r) step _ s t r
variable (g : Table)
def Agrees (W : Written) : Prop := ∀ x, ∀ p ∈ W x, p = g (.inr x)
theorem peek_agrees {W} (h : Agrees g W) (x) : fixed g (peek W x) = .pure (g (.inr x)) := by
  unfold peek
  rcases e : W x with _ | p
  · rfl
  · exact congrArg PMF.pure (h x p e)
theorem fill_agrees (l : List Cell) : ∀ {W}, Agrees g W → ∃ W', Agrees g W' ∧ (∀ x, W' x = none ↔ W x = none ∧ x ∉ l) ∧
    fixed g (fill false l W) = .pure W' := by
  induction l with
  | nil => exact fun h => ⟨_, h, by simp, rfl⟩
  | cons x l ih =>
    intro W h
    rw [fill]; split_ifs with c c'
    · cases c'
    · obtain ⟨W', a, b, e⟩ := ih (W := update W x (some (g (.inr x)))) fun y p hp => by
        by_cases d : y = x
        · subst d; rw [update_self] at hp; exact (Option.some.inj hp).symm
        · rw [update_of_ne d] at hp; exact h y p hp
      refine ⟨W', a, fun y => ?_, e⟩
      rw [b]; by_cases d : y = x
      · subst d; simp
      · simp [update_of_ne d, d]
    · obtain ⟨W', a, b, e⟩ := ih h
      refine ⟨W', a, fun y => ?_, e⟩
      rw [b]; by_cases d : y = x
      · subst d; simp [c]
      · simp [d]
theorem real_mid (y : Ask) (u : Whole) (z : Whole × Written) (F F') (r : u = z.1 ∧ Agrees g z.2)
    (H : ∀ a u' z', u' = z'.1 ∧ Agrees g z'.2 → F (a, u') ≤ F' (a, z')) :
    mean (fixed g (real D R C y u)) F ≤ mean (fixed g (mid D C R false y z)) F' := by
  obtain ⟨u, W⟩ := z
  obtain ⟨rfl, h⟩ := r
  cases y <;> simp only [real, mid, fixed_map, fixed_bind, peek_agrees g h, mean_map, mean_bind, mean_pure, fixed_pure]
  · exact mean_mono _ fun a _ => H _ _ (_, W) ⟨rfl, h⟩
  · exact (mean_pure ..).trans_le (H _ _ (_, W) ⟨rfl, h⟩)
  · obtain ⟨W', a, -, e⟩ := fill_agrees g ‹_› h
    rw [e, mean_pure]; exact H _ _ (_, W') ⟨rfl, a⟩
  · exact (mean_pure ..).trans_le (mean_mono _ fun a _ => H _ _ (_, W) ⟨rfl, h⟩)
theorem fixed_key {β : Type} {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (f : Pair → β) (φ) :
    avg (fixed g (f <$> sample Stock.key : Prog Z V β)) φ = mean Stock.key fun s => φ (f s) := by
  rw [fixed_map, Hop.avg_eq_mean, mean_map]; exact congrArg (mean · _) (PMF.bind_pure _)
theorem mid_val (w new) (A : Adversary) : fixed g (play midStart (marked D C (mid D C R w)) (midLast F new) A) true =
    mean Stock.key fun s => val (top D C fun y z => fixed g (mid D C R w y z)) (fun o z => fixed g (midLast F new o z) true) (A ())
      ((.empty, (s, .empty, .empty), fun _ => none), False) := by
  rw [fixed_play, midStart, fixed_key]; simp only [fixed_marked]
theorem midLast_lost (new o) {z : (Toss × Whole × Written) × Prop} (h : z.2) : fixed g (midLast F new o z) true = 0 := by
  rw [midLast, fixed_map, PMF.apply_eq_zero_iff]
  intro c; obtain ⟨b, -, e⟩ := (PMF.mem_support_map_iff ..).1 c; simp [h] at e
theorem midLast_live (new o) {z : (Toss × Whole × Written) × Prop} (h : ¬ z.2) :
    fixed g (midLast F new o z) = fixed (fun z => g (.inl z)) (judged F new o z.1.2.1) := by
  rw [midLast, fixed_map, fixed_lift]; simp only [h, not_false_eq_true, decide_true, Bool.and_true]; exact PMF.map_id _
theorem marked_le (new) (A : Adversary) (v : ℕ) (hv : Law.Calls Call.isVow (A ()) v) :
    (game F D R C new).chance A ≤ (midGame D C F R false new).chance A + (v * ε).toReal := by
  rw [game, midGame, chance_on, chance_on]
  refine toReal_le_add (PMF.apply_ne_top _ _) (by unfold ε; finiteness) ?_
  refine lazy_add _ fun g => ?_
  rw [mid_val, fixed_play, fixed_key, ← mean_add_const]
  refine mean_mono _ fun s _ => (le_of_eq (val_plain ..)).trans ?_
  refine val_count (c := Call.isVow) (fun k z z' e => z.1.1 = z'.1.1 ∧ (z.1.2 = z'.1.2.1 ∧ Agrees g z'.1.2.2) ∧ ¬ z'.2 ∧ e = k * ε)
    (fun _ => False) (fun _ _ => PMF.coe_le_one _ _) (fun _ _ => False.elim) (fun _ _ => False.elim) ?_ ?_ _ v _ _ _ hv
    ⟨rfl, ⟨rfl, nofun⟩, id, rfl⟩
  · rintro o k ⟨⟨u, s⟩, m⟩ ⟨⟨u', t⟩, m'⟩ e ⟨-, ⟨r, -⟩, l, -⟩
    obtain rfl : s = t.1 := r
    rw [midLast_live F g new o l]; refine le_add_right (le_of_eq ?_)
    exact congrArg (· true) (fixed_lift g _)
  rintro x k ⟨⟨u, s⟩, m⟩ ⟨⟨u', t⟩, m'⟩ e Φ Φ' one - ⟨rfl, r, l, rfl⟩ H
  dsimp only at r l
  rcases hx : x.isVow with _ | _
  swap
  · obtain ⟨sid, κ, j, rfl⟩ : ∃ sid κ j, x = .vow sid κ j := by cases x <;> first | exact ⟨_, _, _, rfl⟩ | cases hx
    erw [top_vow, top_vow]
    have up : (k : ℝ≥0∞) * ε + ε = ((k + 1 : ℕ) : ℝ≥0∞) * ε := by push_cast; ring
    split_ifs
    · refine (mean_le_add_bad _ (g' := fun c => Φ' (some c, (u.vow sid j κ c, t), m' ∨ Bad (.vow sid κ j) (some c) u) + k * ε) (B := fun c => Bad (.vow sid κ j) (some c) u) (fun _ => one _)
        fun c _ b => H _ _ _ _ ⟨rfl, r, fun d => Or.elim d l b, rfl⟩).trans ?_
      rw [mean_add_const, add_assoc]
      exact add_le_add le_rfl ((add_le_add le_rfl (bad_rare ..)).trans_eq up)
    · exact (H _ _ _ _ ⟨rfl, r, l, rfl⟩).trans (add_le_add le_rfl (le_self_add.trans_eq up))
  · exact top_rel (fun s (t : Whole × Written) => s = t.1 ∧ Agrees g t.2) (real_mid D R C g) x u s t m m' r _ _ _ fun y u' s' t' r' =>
      H _ _ _ _ ⟨rfl, r', fun d => d.elim l (not_bad hx _ _), rfl⟩
end BlockLists
