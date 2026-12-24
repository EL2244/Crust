import MoulinTables.Proof.Three
import MoulinCores.Proof.Hash.Mid

/-! # The table of shifts: early calls, the guess of a coin, and attempts under a fixed hash -/
noncomputable section
namespace MoulinTables.Ruled
open Common Common.KeyOnly Function Classical
open MoulinCores (Chal)
open scoped ENNReal
variable {p : Profile} {Q α σ : Type} {R : Q → Type} (g : Bytes → Out)

/-- A host beside the function `g`. -/
def withHash (h : (x : Q) → σ → PMF (R x × σ)) : (x : Bytes ⊕ Q) → σ → PMF (Two (fun _ => Out) R x × σ)
  | .inl x, s => .pure (g x, s)
  | .inr x, s => h x s

abbrev Point (p : Profile) := Toss × Listing p × ℕ
abbrev Shifts' (p : Profile) := Point p → Option Plus
/-- The value at a point: that of the table, or a fresh one. -/
def look (T : Shifts' p) (z : Point p) : PMF Plus := (T z).elim (unif Plus) .pure
theorem lookUp_eq (T : Shifts' p) (z : Point p) : lookUp T z = (look T z).map fun y => (y, update T z (some y)) := by
  unfold lookUp look
  cases e : T z with
  | none => rw [Option.elim_none, Option.elim_none, PMF.monad_map_eq_map]; congr!
  | some y => rw [Option.elim_some, Option.elim_some, PMF.pure_map, ← e, update_eq_self]; rfl
theorem look_mem {T : Shifts' p} {z y} (h : y ∈ (look T z).support) : ∀ y' ∈ T z, y = y' := fun y' e => by
  rw [look, show T z = some y' from e] at h; exact (PMF.mem_support_pure_iff ..).1 h

/-- Each call of the host leaves the table alone, or looks up one point. -/
def Reads (h : (x : Q) → σ × Shifts' p → PMF (R x × σ × Shifts' p)) : Prop := ∀ x s,
  (∃ f : PMF (R x × σ), ∀ T, h x (s, T) = f.map fun r => (r.1, r.2, T)) ∨
  ∃ (z : Point p) (f : Plus → R x × σ), ∀ T, h x (s, T) = (look T z).map fun y => ((f y).1, (f y).2, update T z (some y))
/-- A point may be looked up early. -/
theorem early_one {h : (x : Q) → σ × Shifts' p → PMF (R x × σ × Shifts' p)} (hh : Reads h) (φ : α → ℝ≥0∞) (z : Point p) (c : Prog Q R α) (s : σ)
    (T : Shifts' p) : mean (lawWith h c (s, T)) (φ ·.1) = mean (look T z) fun y => mean (lawWith h c (s, update T z (some y))) (φ ·.1) := by
  induction c generalizing s T with
  | ret a => simp only [lawWith, mean_pure, mean_const]
  | draw q k ih => simp only [lawWith, mean_bind]; rw [mean_comm (look T z)]; exact mean_congr _ fun b _ => ih b s T
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rcases hh x s with ⟨f, e⟩ | ⟨z', f, e⟩
    · simp only [e, mean_map]; rw [mean_comm (look T z)]; exact mean_congr _ fun r _ => ih r.1 r.2 T
    · simp only [e, mean_map]
      by_cases n : z' = z
      · subst n
        refine mean_congr _ fun y _ => ?_
        simp only [look, update_self, Option.elim_some, mean_pure, update_idem]
      · have e1 (y) : look (update T z (some y)) z' = look T z' := by simp only [look, update_of_ne n]
        have e2 (y) : look (update T z' (some y)) z = look T z := by simp only [look, update_of_ne (Ne.symm n)]
        simp only [e1]
        rw [mean_comm (look T z)]
        refine mean_congr _ fun y _ => ?_
        rw [ih, e2]
        exact mean_congr _ fun y' _ => by rw [update_comm n]

variable (k : Public)
/-- The shifts and picks at the positions of a list, from position `i` on. -/
def fill (T : Shifts' p) (κ : Toss) (l : Listing p) : List Position → ℕ → PMF Drawn
  | [], _ => .pure []
  | x :: rest, i => (look T (κ, l, i)).bind fun y => (fill T κ l rest (i + 1)).map ((y, pickAt (p := p) g k l.msg x.commit y) :: ·)
/-- The table with these shifts. -/
def laidOn (T : Shifts' p) (κ : Toss) (l : Listing p) (i : ℕ) (o : Drawn) : Shifts' p := fun z =>
  if z.1 = κ ∧ z.2.1 = l ∧ i ≤ z.2.2 then (o[z.2.2 - i]?.map (·.1)).or (T z) else T z
theorem fill_congr {T T' : Shifts' p} {κ l} (xs : List Position) (i : ℕ) (e : ∀ j, i ≤ j → T (κ, l, j) = T' (κ, l, j)) :
    fill g k T κ l xs i = fill g k T' κ l xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => rw [fill, fill, look, look, e i le_rfl, ih (i + 1) fun j h => e j (by omega)]
theorem early_all {h : (x : Q) → σ × Shifts' p → PMF (R x × σ × Shifts' p)} (hh : Reads h) (φ : α → ℝ≥0∞) (κ l) (c : Prog Q R α) (s : σ)
    (xs : List Position) (i : ℕ) (T : Shifts' p) :
    mean (lawWith h c (s, T)) (φ ·.1) = mean (fill g k T κ l xs i) fun o => mean (lawWith h c (s, laidOn T κ l i o)) (φ ·.1) := by
  induction xs generalizing i T with
  | nil =>
    have : laidOn T κ l i [] = T := funext fun z => by simp [laidOn]
    rw [fill, mean_pure, this]
  | cons x xs ih =>
    rw [fill, mean_bind, early_one hh φ (κ, l, i)]
    refine mean_congr _ fun y _ => ?_
    rw [mean_map, ih (i + 1), fill_congr g k xs (i + 1) (T' := T) fun j h => update_of_ne (by simp; omega) ..]
    refine mean_congr _ fun o _ => ?_
    congr 3
    funext ⟨κ', l', j⟩
    simp only [laidOn, update_apply, Prod.mk.injEq]
    by_cases e : κ' = κ ∧ l' = l
    · obtain ⟨rfl, rfl⟩ := e
      rcases lt_trichotomy j i with e | rfl | e
      · simp [show ¬ i + 1 ≤ j by omega, show ¬ i ≤ j by omega, e.ne]
      · simp
      · obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - (i + 1), by omega⟩
        simp [show i + 1 + d - i = d + 1 by omega, show i ≤ i + 1 + d by omega, e.ne']
    · simp [← and_assoc, e]
theorem fill_mem {T : Shifts' p} {κ l} (xs : List Position) (i : ℕ) : ∀ o ∈ (fill g k T κ l xs i).support, o.length = xs.length ∧
    ∀ j x d, xs[j]? = some x → o[j]? = some d → d.2 = pickAt (p := p) g k l.msg x.commit d.1 ∧ ∀ y' ∈ T (κ, l, i + j), d.1 = y' := by
  induction xs generalizing i with
  | nil => intro o ho; rw [(PMF.mem_support_pure_iff ..).1 ho]; exact ⟨rfl, fun _ _ _ e => nomatch e⟩
  | cons x xs ih =>
    intro o ho
    obtain ⟨y, hy, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    obtain ⟨a, b⟩ := ih _ o' ho'
    refine ⟨by simp [a], fun j x' d e e' => ?_⟩
    cases j with
    | zero => cases e; cases e'; exact ⟨rfl, look_mem hy⟩
    | succ j => simpa only [add_assoc, add_comm 1 j] using b j x' d e e'

/-! ## The guess of a coin -/
/-- The calls at lists that are not yet complete. -/
def pending (done : Name → Prop) (asked : List (Point p)) : ℕ := asked.countP fun z => ¬ done z.2.1.coin
theorem guess_le (T : Shifts' p) (asked : List (Point p)) (l : Listing p) {done done' : Name → Prop} (now : ¬ done l.coin)
    (after : ∀ n, done n ∨ n = l.coin → done' n) (inv : ∀ κ i, T (κ, l, i) ≠ none → (κ, l, i) ∈ asked) :
    mean (unif Toss) (fun κ => ind (∃ i, T (κ, l, i) ≠ none)) + pending done' asked / 2 ^ 512 ≤ (pending done asked : ℝ≥0∞) / 2 ^ 512 := by
  let mine := asked.filter fun z => z.2.1 = l
  have a : mean (unif Toss) (fun κ => ind (∃ i, T (κ, l, i) ≠ none)) ≤ (mine.length : ℝ≥0∞) / 2 ^ 512 := by
    have c : (Fintype.card Toss : ℝ≥0∞) = 2 ^ 512 := by
      rw [show Fintype.card Toss = 256 ^ 64 by simp, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
    rw [← c]
    refine le_trans (mean_ind_mono _ ?_) (mean_unif_set {κ | κ ∈ mine.map (·.1)} _ ?_)
    · rintro κ - ⟨i, e⟩
      exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨inv κ i e, by simp⟩, rfl⟩
    · rw [← List.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast (List.toFinset_card_le _).trans (List.length_map ..).le
  have b : mine.length + pending done' asked ≤ pending done asked := by
    simp only [mine, pending, ← List.countP_eq_length_filter]
    clear a inv mine
    induction asked with
    | nil => simp
    | cons z asked ih =>
      simp only [List.countP_cons, decide_eq_true_eq]
      by_cases e : z.2.1 = l
      · rw [if_pos e, if_neg (not_not.2 (after _ (.inr (by rw [e])))), if_pos (e ▸ now)]; omega
      · rw [if_neg e]
        by_cases d : done z.2.1.coin
        · rw [if_neg (not_not.2 d), if_neg (not_not.2 (after _ (.inl d)))]; omega
        · rw [if_pos d]; split_ifs <;> omega
  refine (add_le_add_left a _).trans ?_
  rw [← ENNReal.add_div, ← Nat.cast_add]
  gcongr

/-! ## Attempts under a fixed hash -/
theorem fixed_open (C : Caps) (hm : C.m = 16) {T : Shifts' p} {κ l} (xs : List Position) (i : ℕ) (log : List Bytes)
    (fresh : ∀ j, T (κ, l, j) = none) (room : log.length + xs.length ≤ C.Q) :
    fixed (V := fun _ => Out) g ((openSteps k.1.2 l xs).serve (answerAll C k.pk) log) =
      (fill g k T κ l xs i).map fun o => (some o, List.replicate xs.length l.msg ++ log) := by
  induction xs generalizing i log with
  | nil => rw [fill, PMF.pure_map]; rfl
  | cons x xs ih =>
    have each' (n : ℕ) (f : Fin n → Seed) (log : List Bytes) : fixed (V := fun _ => Out) g ((each n fun j => sampleInBall <$>
        call (R := KeyOnly.Ask.Ans) (KeyOnly.Ask.ball (S := Plus) (f j))).serve (answerAll C k.pk) log) =
        .pure (fun j => sampleInBall (g (List.ofFn (f j))), log) := by
      induction n with
      | zero => exact congrArg PMF.pure (Prod.ext (funext fun j => j.elim0) rfl)
      | succ n ih =>
        simp only [each_succ, serve_seq, serve_map, serve_call, answerAll, fixed_bind, fixed_map, fixed_call, PMF.pure_map, PMF.pure_bind, ih,
          serve_pure, fixed_pure]
        refine congrArg PMF.pure (Prod.ext (funext fun j => ?_) rfl)
        cases j using Fin.cases
        · simp only [Fin.cons_zero]
        · simp only [Fin.cons_succ]
    have reads (mu : Bytes) (ws : List High) : fixed (V := fun _ => Out) g (ws.mapM fun w => (w, ·) <$> (call (mu ++ w1Encode w) : P Out)) =
        .pure (ws.map fun w => (w, g (mu ++ w1Encode w))) := by
      induction ws with
      | nil => rfl
      | cons w ws ih => simp only [List.mapM_cons, fixed_bind, fixed_map, fixed_call, PMF.pure_map, PMF.pure_bind, ih, fixed_pure, List.map_cons]
    rw [List.length_cons] at room
    rw [openSteps, fill, look, fresh, Option.elim_none, PMF.map_bind]
    simp only [serve_seq, serve_call, answerAll, if_pos (show log.length < C.Q by omega), fixed_bind, hm,
      fixed_digest (g := g) (h := call) (f := g) (fun _ => rfl), fixed_sample, PMF.pure_bind, PMF.monad_map_eq_map, PMF.bind_map, PMF.bind_bind,
      reads, fixed_pure, comp_def]
    refine congrArg _ (funext fun y => ?_)
    simp only [serve_seq, fixed_bind, each', PMF.pure_bind, serve_map, fixed_map]
    rw [ih (i + 1) (l.msg :: log) (by rw [List.length_cons]; omega), PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun o => Prod.ext (congrArg (fun c => some ((y, firstAdmitted c) :: o)) (funext fun j => ?_)) ?_)
    · rw [MoulinCores.Hash.ofFn_seed, List.take_of_length_le (List.length_ofFn ..).le, List.map_ofFn, List.getElem?_ofFn, dif_pos j.2]
      simp only [Option.map_some, Option.getD_some, comp_def, muOf, Fin.eta]
    · simp [List.replicate_succ']

end MoulinTables.Ruled
