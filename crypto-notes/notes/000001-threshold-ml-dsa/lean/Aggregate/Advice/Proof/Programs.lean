import Aggregate.Advice.Proof.Core
import Common.Tools.Law
/-! Programs on a fixed table: a private oracle is a second table, and a run that names no string of another round reads
its own block alone. -/
noncomputable section
namespace Aggregate.Advice.Proof
open Classical Common Finset Function
open scoped ENNReal
variable {C S A α Ω : Type} {V : C → Type}

/-! ## Runs that avoid a set of cells -/
/-- The chance of a win on the table. -/
def win (O : Table V) (p : Prog C V Prop) : ℝ≥0∞ := mean (fixed O p) ind
/-- The chance of a win with no call at a cell of `B`. -/
def safe (B : C → Prop) (O : Table V) : Prog C V Prop → ℝ≥0∞
  | .ret a => ind a
  | .draw μ k => mean μ fun b => safe B O (k b)
  | .ask c k => if B c then 0 else safe B O (k (O c))
theorem win_ret (O : Table V) (a : Prop) : win O (.ret a) = ind a := mean_pure _ _
theorem win_draw {β : Type} (O : Table V) (μ : PMF β) (k) : win O (.draw μ k) = mean μ fun b => win O (k b) :=
  mean_bind _ _ _
theorem win_ask (O : Table V) (c : C) (k) : win O (.ask c k) = win O (k (O c)) := rfl
theorem win_le_one (O : Table V) (p) : win O p ≤ 1 := mean_le_one _ ind_le_one
theorem safe_le_win (B : C → Prop) (O : Table V) (p) : safe B O p ≤ win O p := by
  induction p with
  | ret a => exact (win_ret O a).ge
  | draw μ k ih => rw [win_draw]; exact mean_mono _ fun b _ => ih b
  | ask c k ih => rw [safe, win_ask]; split_ifs; exacts [zero_le, ih _]
theorem safe_mix {B D : C → Prop} (h : ∀ c, D c → B c) (O O' : Table V) (p) : safe B (mix D O O') p = safe B O p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => simp only [safe, ih]
  | ask c k ih =>
    simp only [safe, ih]
    split_ifs with hb
    · rfl
    · rw [mix, if_neg fun hd => hb (h c hd)]

/-- A run meets a set of strings that is drawn apart from it with chance at most `δ`, whether it wins or not. -/
theorem win_le_safe {names : C → Finset S} {n : ℕ} (μ : PMF Ω) (X : Ω → Set S) {δ : ℝ≥0∞}
    (hδ : ∀ N : Finset S, #N ≤ n → mean μ (fun ω => ind (∃ s ∈ N, s ∈ X ω)) ≤ δ) (O : Table V) (p : Prog C V Prop)
    (seen : Finset S) (hp : Names names n p seen) :
    win O p ≤ mean μ (fun ω => ind (¬ ∃ s ∈ seen, s ∈ X ω) * safe (fun c => ∃ s ∈ names c, s ∈ X ω) O p) + δ * win O p := by
  induction p generalizing seen with
  | ret a =>
    simp only [win_ret, safe, mean_mul_const, ← add_mul]
    refine le_mul_of_one_le_left zero_le ?_
    rw [← mean_ind_add_not μ fun ω => ∃ s ∈ seen, s ∈ X ω, add_comm]
    exact add_le_add_right (hδ seen hp) _
  | draw ν k ih =>
    simp only [win_draw, safe, ← mean_mul]
    rw [mean_comm, ← mean_add]
    exact mean_mono _ fun b _ => ih b seen (hp b)
  | ask c k ih =>
    rw [win_ask]
    refine (ih _ _ (hp (O c))).trans (add_le_add_left (mean_mono _ fun ω _ => ?_) _)
    by_cases h : ∃ s ∈ seen ∪ names c, s ∈ X ω
    · rw [ind_neg (not_not.2 h), zero_mul]; exact zero_le
    · rw [safe, if_neg fun ⟨s, h1, h2⟩ => h ⟨s, mem_union_right _ h1, h2⟩]
      exact mul_le_mul_left (ind_mono fun _ ⟨s, h1, h2⟩ => h ⟨s, mem_union_left _ h1, h2⟩) _

/-! ## A private oracle is a second table -/
variable [Fintype C] [∀ c, Fintype (V c)] [∀ c, Nonempty (V c)]
theorem mean_update (c : C) (g : Table V → ℝ≥0∞) :
    mean (unif (Table V)) g = mean (unif (V c)) fun v => mean (unif (Table V)) fun O => g (update O c v) := by
  let e : Equiv.Perm (V c × Table V) :=
    ⟨fun z => (z.2 c, update z.2 c z.1), fun z => (z.2 c, update z.2 c z.1), fun z => by simp, fun z => by simp⟩
  have h := mean_unif_equiv e fun z => g z.2
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm
omit [Fintype C] [∀ c, Fintype (V c)] [∀ c, Nonempty (V c)] in
theorem fixed_bind (O : Table V) {β : Type} (p : Prog C V α) (k : α → Prog C V β) :
    fixed O (p.bind k) = (fixed O p).bind fun a => fixed O (k a) := by
  induction p with
  | ret a => simp only [Prog.bind, fixed, PMF.pure_bind]
  | draw μ k ih => simp only [Prog.bind, fixed, ih, PMF.bind_bind]
  | ask c k ih => exact ih _
/-- The route of a call. -/
abbrev route (D : C → Prop) (c : C) : Prog (C ⊕ C) (Two V V) (V c) := if D c then call (Sum.inr c) else call (Sum.inl c)
theorem served (D : C → Prop) (O : Table V) (p : Prog C V α) (φ : α → ℝ≥0∞) (T : Tab V) :
    mean (fixed O ((p.via (route D)).serve (keeps fun c => unif (V c)) T)) (fun r => φ r.1) =
      mean (unif (Table V)) fun O' => mean (fixed (mix D O fun c => (T c).getD (O' c)) p) φ := by
  induction p generalizing T with
  | ret a => simp [Prog.via, Prog.serve, fixed]
  | draw μ k ih =>
    simp only [Prog.via, Prog.serve, fixed, mean_bind, ih]
    exact mean_comm _ _ _
  | ask c k ih =>
    by_cases h : D c
    · have e : (Prog.ask c k).via (route D) = .ask (Sum.inr c) fun v => (k v).via (route D) := by
        simp only [Prog.via, route, if_pos h]; rfl
      rw [e]
      cases hT : T c with
      | some v =>
        simp only [Prog.serve, keeps, hT, fixed, mix, if_pos h, Option.getD_some]
        exact ih v T
      | none =>
        have : mean (fixed O ((Prog.ask (R := Two V V) (Sum.inr c) fun v => (k v).via (route D)).serve
            (keeps fun c => unif (V c)) T)) (fun r => φ r.1) = mean (unif (V c)) fun v =>
              mean (fixed O (((k v).via (route D)).serve (keeps fun c => unif (V c)) (update T c (some v)))) fun r => φ r.1 := by
          simp only [Prog.serve, keeps, hT]
          exact mean_bind _ _ _
        rw [this, mean_update c]
        refine congrArg _ (funext fun v => (ih v _).trans (congrArg _ (funext fun O' => ?_)))
        have : (fun x => (update T c (some v) x).getD (O' x)) = fun x => (T x).getD (update O' c v x) := by
          funext x; by_cases hx : x = c
          · subst hx; simp [hT]
          · simp [hx]
        simp only [fixed, this, mix, if_pos h, hT, Option.getD_none, update_self]
    · have e : (Prog.ask c k).via (route D) = .ask (Sum.inl c) fun v => (k v).via (route D) := by
        simp only [Prog.via, route, if_neg h]; rfl
      rw [e]
      simp only [fixed, mix, if_neg h]
      exact ih (O c) T
theorem win_redraw (D : C → Prop) (O : Table V) (p : Prog C V Prop) :
    win O (redraw D p) = mean (unif (Table V)) fun O' => win (mix D O O') p := by
  have := served D O p ind fun _ => none
  simp only [Option.getD_none] at this
  rw [win, redraw, aside, Law.map_eq, fixed_bind, mean_bind]
  simp only [fixed, mean_pure]
  exact this

/-! ## Counts -/
omit [Fintype C] [∀ c, Fintype (V c)] [∀ c, Nonempty (V c)] in
theorem calls_iff (o : C → Bool) (p : Prog C V α) (q : ℕ) : p.Calls o q ↔ Weighs (fun c => (o c).toNat) p q := by
  induction p generalizing q with
  | ret a => rfl
  | draw μ f ih => exact forall_congr' fun b => ih b q
  | ask c f ih => exact and_congr_right fun _ => forall_congr' fun v => ih v _
omit [Fintype C] [∀ c, Fintype (V c)] [∀ c, Nonempty (V c)] in
theorem weighs_mono {w : C → ℕ} (p : Prog C V α) {q q' : ℕ} (hp : Weighs w p q) (h : q ≤ q') : Weighs w p q' := by
  induction p generalizing q q' with
  | ret a => trivial
  | draw μ f ih => exact fun b => ih b (hp b) h
  | ask c f ih => exact ⟨hp.1.trans h, fun v => ih v (hp.2 v) (by omega)⟩
omit [Fintype C] [∀ c, Fintype (V c)] [∀ c, Nonempty (V c)] in
theorem names_of_weighs {names : C → Finset S} {w : C → ℕ} {k : ℕ} (h : ∀ c, #(names c) ≤ k * w c)
    (p : Prog C V α) (q n : ℕ) (seen : Finset S) (hp : Weighs w p q) (hn : #seen + k * q ≤ n) : Names names n p seen := by
  induction p generalizing q seen with
  | ret a => exact le_self_add.trans hn
  | draw μ f ih => exact fun b => ih b q seen (hp b) hn
  | ask c f ih =>
    refine fun v => ih v _ _ (hp.2 v) (le_trans ?_ hn)
    have h1 := card_union_le seen (names c)
    have h2 : k * w c + k * (q - w c) = k * q := by rw [← Nat.mul_add, Nat.add_sub_cancel' hp.1]
    have := h c
    omega
omit [Fintype C] [∀ c, Fintype (V c)] [∀ c, Nonempty (V c)] in
theorem names_mono {names : C → Finset S} {n : ℕ} (p : Prog C V α) {s s' : Finset S} (h : s ⊆ s')
    (hp : Names names n p s') : Names names n p s := by
  induction p generalizing s s' with
  | ret a => exact (card_le_card h).trans hp
  | draw μ f ih => exact fun b => ih b h (hp b)
  | ask c f ih => exact fun v => ih v (union_subset_union_left h) (hp v)
omit [Fintype C] in
theorem names_served {names : C → Finset S} {n : ℕ} (D : C → Prop) (p : Prog C V α) (seen : Finset S) (T : Tab V)
    (hp : Names names n p seen) :
    Names names n (Prod.fst <$> (p.via (route D)).serve (keeps fun c => unif (V c)) T) seen := by
  induction p generalizing seen T with
  | ret a => exact hp
  | draw μ f ih => exact fun b => ih b seen T (hp b)
  | ask c k ih =>
    by_cases h : D c
    · have e : (Prog.ask c k).via (route D) = .ask (Sum.inr c) fun v => (k v).via (route D) := by
        simp only [Prog.via, route, if_pos h]; rfl
      rw [e]
      cases hT : T c with
      | some v =>
        simp only [Prog.serve, keeps, hT]
        exact ih v seen T (names_mono _ subset_union_left (hp v))
      | none =>
        simp only [Prog.serve, keeps, hT]
        exact fun v => ih v seen _ (names_mono _ subset_union_left (hp v))
    · have e : (Prog.ask c k).via (route D) = .ask (Sum.inl c) fun v => (k v).via (route D) := by
        simp only [Prog.via, route, if_neg h]; rfl
      rw [e]
      exact fun v => ih v _ T (hp v)
omit [Fintype C] in
theorem weighs_served {w : C → ℕ} (D : C → Prop) (p : Prog C V α) (q : ℕ) (T : Tab V) (hp : Weighs w p q) :
    Weighs w (Prod.fst <$> (p.via (route D)).serve (keeps fun c => unif (V c)) T) q := by
  induction p generalizing q T with
  | ret a => trivial
  | draw μ f ih => exact fun b => ih b q T (hp b)
  | ask c k ih =>
    by_cases h : D c
    · have e : (Prog.ask c k).via (route D) = .ask (Sum.inr c) fun v => (k v).via (route D) := by
        simp only [Prog.via, route, if_pos h]; rfl
      rw [e]
      cases hT : T c with
      | some v =>
        simp only [Prog.serve, keeps, hT]
        exact ih v q T (weighs_mono _ (hp.2 v) (by omega))
      | none =>
        simp only [Prog.serve, keeps, hT]
        exact fun v => ih v q _ (weighs_mono _ (hp.2 v) (by omega))
    · have e : (Prog.ask c k).via (route D) = .ask (Sum.inl c) fun v => (k v).via (route D) := by
        simp only [Prog.via, route, if_neg h]; rfl
      rw [e]
      exact ⟨hp.1, fun v => ih v _ T (hp.2 v)⟩
omit [Fintype C] in
theorem counts (p : Prog C V α) (w : C → ℕ) (names : C → Finset S) : Counts p w names :=
  ⟨fun o q => calls_iff o p q, fun _ q h hp => names_of_weighs h p q _ ∅ hp (by simp),
    fun D q hp => weighs_served D p q _ hp, fun D _ hp => names_served D p ∅ _ hp⟩

theorem lazy_eq (p : Prog C V α) (φ : α → ℝ≥0∞) (T : Tab V) : mean (lazy (fun c => unif (V c)) p T) φ =
    mean (unif (Table V)) fun O => mean (fixed (fun c => (T c).getD (O c)) p) φ := by
  induction p generalizing T with
  | ret a => simp [lazy, fixed]
  | draw μ k ih => simp only [lazy, fixed, mean_bind, ih]; exact mean_comm _ _ _
  | ask c k ih =>
    rw [lazy]
    cases hT : T c with
    | some v => simp only [fixed, hT, Option.getD_some, ih]
    | none =>
      simp only [mean_bind, ih]
      rw [mean_update c]
      refine congrArg _ (funext fun v => congrArg _ (funext fun O => ?_))
      have : (fun x => (update T c (some v) x).getD (O x)) = fun x => (T x).getD (update O c v x) := by
        funext x; by_cases hx : x = c
        · subst hx; simp [hT]
        · simp [hx]
      simp only [fixed, this, hT, Option.getD_none, update_self]

omit [Fintype C] [∀ c, Fintype (V c)] [∀ c, Nonempty (V c)] in
theorem fixed_beside (D : C → Prop) (O O' : Table V) (p : Prog C V α) :
    fixed O' (p.via fun c => if D c then call c else pure (O c)) = fixed (mix D O O') p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => simp only [Prog.via, fixed, ih]
  | ask c k ih =>
    by_cases h : D c
    · simp only [Prog.via, if_pos h, fixed, mix]; exact ih _
    · simp only [Prog.via, if_neg h, fixed, mix]; exact ih _
end Aggregate.Advice.Proof
