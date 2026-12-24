import Resets.Statement.Padded
import Resets.Proof.Middle
/-! # A pad under a sum of hidden tags

A program asks for pads and calls the hash that gives them. Under the true rule a pad is the hash at the sum of the
tags. Under the ideal rule it is a value of its own, which the hash shows only once all hidden tags were given. -/
noncomputable section
namespace Resets
open Classical Function Common Common.Threshold Finset Keyed
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {τ : Types} {O α β σ : Type} {RO : O → Type} {P : Sessions τ O RO} {U : Headers τ} {K T : Type}
  [AddCommGroup P.Out] [AddCommGroup T] [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Fintype P.Out]
  (C : Finset τ.Id) (key : Slot τ → K)

abbrev Calls' (P : Sessions τ O RO) (U : Headers τ) (K T : Type) [Fintype T] [Nonempty T] (C : Finset τ.Id) :=
  Call K (P.Node U) (P.val T) (Hid C) (Fintype.card T : ℝ≥0∞)⁻¹
inductive Cover (P : Sessions τ O RO) (U : Headers τ) (T : Type)
  | pad (i : τ.Id) (n : P.Node U) | ask (i : τ.Id) (n : P.Node U) (k : T)
/-- The calls of the game: oracles, keyed calls and pads. -/
abbrev Top (P : Sessions τ O RO) (U : Headers τ) (K T : Type) [Fintype T] [Nonempty T] (C : Finset τ.Id) :=
  Prog ((O ⊕ Calls' P U K T C) ⊕ Cover P U T) (Two (Two RO Call.Ans) fun _ => P.Out)
abbrev Cells (P : Sessions τ O RO) (U : Headers τ) (T : Type) := Tab fun _ : τ.Id × P.Node U × Option T => P.Out
abbrev cell (z : τ.Id × P.Node U × Option T) (X : Cells P U T) : PMF (P.Out × Cells P U T) := ro (fun _ => unif P.Out) z X
abbrev Tb (P : Sessions τ O RO) (U : Headers τ) (K T : Type) := Table K (P.Node U) (P.Val T)
/-- Reads the tags for party `i` from the table and adds them. `at t` is the place of a hidden key. -/
def total (ky : Slot τ → Option K) (i : τ.Id) (n : P.Node U) : List τ.Id → Tb P U K T → PMF (T × Tb P U K T)
  | [], t => .pure (0, t)
  | j :: l, t => (rd (P.val T) ((j, some i), if Hid C (j, some i) then ky (j, some i) else some (key (j, some i)), n) t).bind
      fun a => (total ky i n l a.2).map fun b => (a.1 + b.1, b.2)
variable (h : (x : O) → σ → PMF (RO x × σ))
def Full (i : τ.Id) (n : P.Node U) (t : Tb P U K T) : Prop := ∀ j ∈ others i n, j ∉ C → t ((j, some i), none, n) ≠ none
/-- Three rules. At 0 a pad is the hash at the sum of the tags. At 1 it has a cell of its own, which the hash shows at
that sum. At 2 the hash shows it only if all hidden tags were given, and a pad reads no tag. -/
def top (ky : Slot τ → Option K) (rule : Fin 3) : (x : (O ⊕ Calls' P U K T C) ⊕ Cover P U T) → Tb P U K T × Cells P U T × σ →
    PMF (Two (Two RO Call.Ans) (fun _ => P.Out) x × Tb P U K T × Cells P U T × σ)
  | .inl x, u => (host h ky false x (u.1, u.2.2)).map fun r => (r.1, r.2.1, u.2.1, r.2.2)
  | .inr (.pad i n), u => if rule = 2 then (cell (i, n, none) u.2.1).map fun r => (r.1, u.1, r.2, u.2.2) else
      (total C key ky i n (others i n) u.1).bind fun a =>
        (cell (i, n, if rule = 0 ∨ i ∈ C then some a.1 else none) u.2.1).map fun r => (r.1, a.2, r.2, u.2.2)
  | .inr (.ask i n k), u => if rule = 0 ∨ i ∈ C ∨ rule = 2 ∧ ¬ Full C i n u.1 then
      (cell (i, n, some k) u.2.1).map fun r => (r.1, u.1, r.2, u.2.2) else
      (total C key ky i n (others i n) u.1).bind fun a =>
        (cell (i, n, if k = a.1 then none else some k) u.2.1).map fun r => (r.1, a.2, r.2, u.2.2)
def val (ky : Slot τ → Option K) (rule : Fin 3) (p : Top P U K T C Prop) (u : Tb P U K T × Cells P U T × σ) : ℝ≥0∞ :=
  mean (lawWith (top C key h ky rule) p u) fun r => ind r.1
variable {C key h}
theorem val_le_one {ky rule p u} : val (P := P) (U := U) (T := T) C key h ky rule p u ≤ 1 := mean_le_one _ fun _ => ind_le_one _

theorem upd_any {A : Type} {B : A → Type} {d d' : DecidableEq A} (f : (a : A) → B a) (a : A) (v : B a) :
    @update A B d f a v = @update A B d' f a v := by rw [Subsingleton.elim d d']

/-! ## Reads of the table may come early -/
theorem rd_early {z y} {t : Tb P U K T} (c : t z = none) (G : P.Val T y.1 → Tb P U K T → ℝ≥0∞)
    (hG : ∀ a t, t z = none → mean (P.val T z.1) (fun v => G a (update t z (some v))) = G a t) :
    mean (P.val T z.1) (fun v => mean (rd (P.val T) y (update t z (some v))) fun r => G r.1 r.2) =
      mean (rd (P.val T) y t) fun r => G r.1 r.2 := by
  have none' : ∀ {y} {t : Tb P U K T}, t y = none → rd (P.val T) y t = (P.val T y.1).map fun v => (v, update t y (some v)) :=
    fun e => (ro_none _ e).trans (congrArg (PMF.map · _) (funext fun _ => congrArg _ (upd_any ..)))
  by_cases d : y = z
  · subst d
    simp only [none' c, mean_map]
    exact mean_congr _ fun v _ => by rw [rd, ro_some _ (update_self ..), mean_pure]
  rcases e : t y with _ | w
  · have : ∀ v, update t z (some v) y = none := fun v => (update_of_ne d ..).trans e
    simp only [none' e, none' (this _), mean_map]
    rw [mean_comm]
    refine mean_congr _ fun w _ => ?_
    simp only [update_comm (Ne.symm d)]
    exact hG w _ ((update_of_ne (Ne.symm d) ..).trans c)
  · have : ∀ v, update t z (some v) y = some w := fun v => (update_of_ne d ..).trans e
    simp only [rd, ro_some _ e, ro_some _ (this _), mean_pure]
    exact hG w t c
theorem total_early {z ky i n} (l) {t : Tb P U K T} (c : t z = none) (G : T → Tb P U K T → ℝ≥0∞)
    (hG : ∀ a t, t z = none → mean (P.val T z.1) (fun v => G a (update t z (some v))) = G a t) :
    mean (P.val T z.1) (fun v => mean (total C key ky i n l (update t z (some v))) fun r => G r.1 r.2) =
      mean (total C key ky i n l t) fun r => G r.1 r.2 := by
  induction l generalizing t G with
  | nil => simp only [total, mean_pure]; exact hG 0 t c
  | cons j l ih =>
    simp only [total, mean_bind, mean_map]
    exact rd_early c (fun a t => mean (total C key ky i n l t) fun r => G (a + r.1) r.2) fun a t c =>
      ih c (fun b => G (a + b)) fun b => hG (a + b)
theorem val_early {ky} {rule : Fin 3} (hr : rule ≠ 2) (z) (p : Top P U K T C Prop) (t : Tb P U K T) (u) (c : t z = none) :
    mean (P.val T z.1) (fun v => val C key h ky rule p (update t z (some v), u)) = val C key h ky rule p (t, u) := by
  unfold val
  induction p generalizing t u with
  | ret a => simp [lawWith]
  | draw l k ih => simp only [lawWith, mean_bind]; rw [mean_comm]; exact mean_congr _ fun b _ => ih b t u c
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rcases x with (o | ⟨s, k', n⟩ | ⟨s, hs, n⟩ | ⟨s, hs, n, a⟩) | ⟨i, n⟩ | ⟨i, n, k'⟩ <;>
      simp only [top, host, mean_map, cond_false, hr, if_false, false_and, or_false]
    · rw [mean_comm]; exact mean_congr _ fun r _ => ih r.1 t _ c
    · exact rd_early (y := (s, some k', n)) c (fun v t => mean (lawWith (top C key h ky rule) (k v) (t, u)) fun r => ind r.1)
        fun a t => ih a t u
    · exact rd_early (y := (s, ky s, n)) c (fun v t => mean (lawWith (top C key h ky rule) (k v) (t, u)) fun r => ind r.1)
        fun a t => ih a t u
    · exact rd_early (y := (s, ky s, n)) c (fun v t => mean (lawWith (top C key h ky rule) (k (v = a)) (t, u)) fun r => ind r.1)
        fun a t => ih _ t u
    · simp only [mean_bind, mean_map]
      exact total_early _ c (fun a t => mean (cell (i, n, if rule = 0 ∨ i ∈ C then some a else none) u.1) fun r =>
        mean (lawWith (top C key h ky rule) (k r.1) (t, r.2, u.2)) fun r => ind r.1) fun a t c => by
          rw [mean_comm]; exact mean_congr _ fun r _ => ih r.1 t _ c
    · split_ifs
      · simp only [mean_map]; rw [mean_comm]; exact mean_congr _ fun r _ => ih r.1 t _ c
      · simp only [mean_bind, mean_map]
        exact total_early _ c (fun a t => mean (cell (i, n, if k' = a then none else some k') u.1) fun r =>
          mean (lawWith (top C key h ky rule) (k r.1) (t, r.2, u.2)) fun r => ind r.1) fun a t c => by
            rw [mean_comm]; exact mean_congr _ fun r _ => ih r.1 t _ c
theorem total_drop {ky i n} (l) (t : Tb P U K T) (G : Tb P U K T → ℝ≥0∞)
    (hG : ∀ z t, t z = none → mean (P.val T z.1) (fun v => G (update t z (some v))) = G t) :
    mean (total C key ky i n l t) (fun r => G r.2) = G t := by
  induction l generalizing t with
  | nil => simp [total]
  | cons j l ih =>
    simp only [total, mean_bind, mean_map, ih]
    generalize (if Hid C (j, some i) then ky (j, some i) else some (key (j, some i))) = k
    rcases c : t ((j, some i), k, n) with _ | v
    · rw [rd, ro_none _ c, mean_map]
      rw [← hG _ t c]; exact mean_congr _ fun v _ => by dsimp only; exact congrArg G (upd_any ..)
    · rw [rd, ro_some _ c, mean_pure]

/-! ## Rule 0 and rule 1 agree -/
def Grows (t t' : Tb P U K T) : Prop := ∀ z v, t z = some v → t' z = some v
theorem rd_grows {z} {t : Tb P U K T} {r} (hr : r ∈ (rd (P.val T) z t).support) : Grows t r.2 ∧ r.2 z = some r.1 := by
  obtain ⟨e1, e2⟩ := mem_ro _ hr
  refine ⟨fun y v c => ?_, by rw [e1]; simp⟩
  rw [e1]; by_cases d : y = z
  · subst d; simp [e2 v c]
  · exact (@update_of_ne _ _ (_) _ _ d _ _).trans c
variable (C key) in
/-- All tags are in the table, and this is their sum. -/
def Sums (i : τ.Id) (n : P.Node U) (t : Tb P U K T) : List τ.Id → T → Prop
  | [], k => k = 0
  | j :: l, k => ∃ a b, t ((j, some i), if Hid C (j, some i) then none else some (key (j, some i)), n) = some a ∧
      Sums i n t l b ∧ k = a + b
theorem Sums.mono {i n} {t t' : Tb P U K T} (g : Grows t t') {l k} (s : Sums C key i n t l k) : Sums C key i n t' l k := by
  induction l generalizing k with
  | nil => exact s
  | cons j l ih => obtain ⟨a, b, h1, h2, h3⟩ := s; exact ⟨a, b, g _ _ h1, ih h2, h3⟩
theorem Sums.unique {i n} {t : Tb P U K T} {l k k'} (s : Sums C key i n t l k) (s' : Sums C key i n t l k') : k = k' := by
  induction l generalizing k k' with
  | nil => exact s.trans s'.symm
  | cons j l ih =>
    obtain ⟨a, b, h1, h2, rfl⟩ := s
    obtain ⟨a', b', h1', h2', rfl⟩ := s'
    rw [Option.some.inj (h1.symm.trans h1'), ih h2 h2']
theorem Sums.law {i n} {t : Tb P U K T} {l k} (s : Sums C key i n t l k) :
    total C key (fun _ => none) i n l t = .pure (k, t) := by
  induction l generalizing k with
  | nil => rw [show k = 0 from s]; rfl
  | cons j l ih => obtain ⟨a, b, h1, h2, rfl⟩ := s; simp only [total, rd, ro_some _ h1, PMF.pure_bind, ih h2, PMF.pure_map]
theorem total_sums {i n} (l) (t : Tb P U K T) : ∀ r ∈ (total C key (fun _ => none) i n l t).support,
    Grows t r.2 ∧ Sums C key i n r.2 l r.1 := by
  induction l generalizing t with
  | nil => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨fun _ _ c => c, rfl⟩
  | cons j l ih =>
    intro r hr
    simp only [total, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
    obtain ⟨a, ha, b, hb, rfl⟩ := hr
    obtain ⟨g1, g2⟩ := rd_grows ha
    obtain ⟨g3, g4⟩ := ih _ b hb
    exact ⟨fun z v c => g3 _ _ (g1 z v c), a.1, b.1, g3 _ _ g2, g4, rfl⟩
variable (C key) in
def Moved (t : Tb P U K T) (X X' : Cells P U T) : Prop := ∀ i n k,
  (i ∈ C → X (i, n, some k) = X' (i, n, some k)) ∧ (i ∉ C →
    (∀ k', Sums C key i n t (others i n) k' → X (i, n, some k) = X' (i, n, if k = k' then none else some k)) ∧
    ((¬ ∃ k', Sums C key i n t (others i n) k') → X (i, n, some k) = none ∧ X' (i, n, some k) = none ∧ X' (i, n, none) = none))
theorem Moved.mono {t t' : Tb P U K T} (g : Grows t t') {X X'} (m : Moved C key t X X') : Moved C key t' X X' := by
  refine fun i n k => ⟨(m i n k).1, fun c => ⟨fun k' s => ?_, fun s => ((m i n k).2 c).2 fun ⟨k', y⟩ => s ⟨k', y.mono g⟩⟩⟩
  by_cases d : ∃ k', Sums C key i n t (others i n) k'
  · obtain ⟨k'', y⟩ := d
    rw [s.unique (y.mono g)]; exact ((m i n k).2 c).1 k'' y
  · obtain ⟨a1, a2, a3⟩ := ((m i n k).2 c).2 d
    rw [a1]; by_cases e : k = k'
    · rw [if_pos e, a3]
    · rw [if_neg e, a2]
theorem cell_moved {t : Tb P U K T} {X X'} (m : Moved C key t X X') {i n k} {o : Option T}
    (e : i ∈ C ∧ o = some k ∨ i ∉ C ∧ ∃ k', Sums C key i n t (others i n) k' ∧ o = if k = k' then none else some k) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Moved C key t r.2 r'.2) 1 0 (cell (i, n, some k) X) (cell (i, n, o) X') := by
  have e1 : X (i, n, some k) = X' (i, n, o) := by
    rcases e with ⟨c, rfl⟩ | ⟨c, k', s, rfl⟩
    exacts [(m i n k).1 c, ((m i n k).2 c).1 k' s]
  rcases c : X' (i, n, o) with _ | v
  swap
  · rw [cell, cell, ro_some _ (e1.trans c), ro_some _ c]; exact Coupled.pure ⟨rfl, m⟩
  rw [cell, cell, ro_none _ (e1.trans c), ro_none _ c]
  refine coupled_maps _ _ _ fun v _ => ⟨rfl, fun i₁ n₁ k₁ => ?_⟩
  have ne : ∀ {Y : Cells P U T} {a b : τ.Id × P.Node U × Option T} {d}, a ≠ b → @update _ _ d Y b (some v) a = Y a :=
    fun y => update_of_ne y ..
  dsimp only
  by_cases d : (i₁, n₁) = (i, n)
  swap
  · have d' : ∀ a b : Option T, ((i₁, n₁, a) : τ.Id × P.Node U × Option T) ≠ (i, n, b) := fun a b y => d (by cases y; rfl)
    simp only [ne (d' _ _)]; exact m i₁ n₁ k₁
  cases d
  clear c
  rcases e with ⟨c, rfl⟩ | ⟨c, k', s, rfl⟩
  · refine ⟨fun _ => ?_, fun y => (y c).elim⟩
    by_cases d : k₁ = k
    · subst d; simp
    · rw [ne (by simp [d]), ne (by simp [d])]; exact (m i n k₁).1 c
  · refine ⟨fun y => (c y).elim, fun _ => ⟨fun k'' s' => ?_, fun y => (y ⟨k', s⟩).elim⟩⟩
    obtain rfl := s.unique s'
    by_cases d : k₁ = k
    · subst d; simp
    · rw [ne (by simp [d]), ne (by split_ifs <;> simp_all)]; exact ((m i n k₁).2 c).1 _ s
theorem host_grows {x : O ⊕ Calls' P U K T C} {ky t s r} (hr : r ∈ (host h ky false x (t, s)).support) : Grows t r.2.1 := by
  rcases x with o | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;> obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exacts [fun _ _ c => c, (rd_grows ha).1, (rd_grows ha).1, (rd_grows ha).1]
theorem val_ask {ky rule} (x) (k : _ → Top P U K T C Prop) (u) : val C key h ky rule (.ask x k) u =
    mean (top C key h ky rule x u) fun r => val C key h ky rule (k r.1) r.2 := mean_bind ..
theorem zero_le_one (p : Top P U K T C Prop) {t X X' s} (m : Moved C key t X X') :
    val C key h (fun _ => none) 0 p (t, X, s) ≤ val C key h (fun _ => none) 1 p (t, X', s) := by
  induction p generalizing t X X' s with
  | ret a => simp [val, lawWith]
  | draw l k ih => simp only [val, lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b m
  | ask x k ih =>
    have cells : ∀ {t i n k₀ o}, Moved C key t X X' → (i ∈ C ∧ o = some k₀ ∨ i ∉ C ∧ ∃ k', Sums C key i n t (others i n) k' ∧
        o = if k₀ = k' then none else some k₀) → ∀ (k : P.Out → Top P U K T C Prop), (∀ a {X X'}, Moved C key t X X' →
        val C key h (fun _ => none) 0 (k a) (t, X, s) ≤ val C key h (fun _ => none) 1 (k a) (t, X', s)) →
        mean (cell (i, n, some k₀) X) (fun r => val C key h (fun _ => none) 0 (k r.1) (t, r.2, s)) ≤
        mean (cell (i, n, o) X') fun r => val C key h (fun _ => none) 1 (k r.1) (t, r.2, s) := fun m e k ih => by
      simpa using cell_moved m e _ _ (fun _ => val_le_one) fun r r' y => y.1 ▸ ih r.1 y.2
    rcases x with x | ⟨i, n⟩ | ⟨i, n, k₀⟩
    · simp only [val_ask, top, mean_map]; exact mean_mono _ fun r hr => ih r.1 (m.mono (host_grows hr))
    · simp only [val_ask, top, mean_map, mean_bind, true_or, if_true, Fin.reduceEq, if_false, false_or]
      refine mean_mono _ fun a ha => cells (m.mono (total_sums _ _ a ha).1) ?_ k fun a => ih a
      by_cases c : i ∈ C
      exacts [.inl ⟨c, if_pos c⟩, .inr ⟨c, a.1, (total_sums _ _ a ha).2, by simp [c]⟩]
    · by_cases c : i ∈ C
      · simp only [val_ask, top, mean_map, c, true_or, or_true, if_true]
        exact cells m (.inl ⟨c, rfl⟩) k fun a => ih a
      rw [← total_drop (C := C) (key := key) (ky := fun _ => none) (i := i) (n := n) (others i n) t
        (fun t => val C key h (fun _ => none) 0 (.ask (.inr (.ask i n k₀)) k) (t, X, s))
        fun z t => val_early (by decide) z _ t _]
      simp only [val_ask, top, mean_map, mean_bind, c, true_or, if_true, Fin.reduceEq, false_and, or_self, if_false]
      exact mean_mono _ fun a ha => cells (m.mono (total_sums _ _ a ha).1) (.inr ⟨c, a.1, (total_sums _ _ a ha).2, rfl⟩) k
        fun a => ih a

/-! ## Rule 1 against rule 2 -/
theorem total_hit {i n} (hi : i ∉ C) (l : List τ.Id) (hl : l.Nodup) (t : Tb P U K T)
    (miss : ∃ j ∈ l, j ∉ C ∧ t ((j, some i), none, n) = none) (k : T) :
    mean (total C key (fun _ => none) i n l t) (fun r => ind (k = r.1)) ≤ (Fintype.card T : ℝ≥0∞)⁻¹ := by
  induction l generalizing t k with
  | nil => simp at miss
  | cons j l ih =>
    simp only [total, mean_bind, mean_map]
    by_cases d : ∃ j' ∈ l, j' ∉ C ∧ t ((j', some i), none, n) = none
    · obtain ⟨j', h1, h2, h3⟩ := d
      refine mean_le _ fun a ha => le_trans (le_of_eq (mean_congr _ fun b _ => ind_congr sub_eq_iff_eq_add'.symm))
        (ih (List.nodup_cons.1 hl).2 a.2 ⟨j', h1, h2, ?_⟩ (k - a.1))
      rw [(mem_ro _ ha).1]
      exact (@update_of_ne _ _ (_) _ _ (fun y => (List.nodup_cons.1 hl).1 (by cases (Prod.mk.inj (Prod.mk.inj y).1).1; exact h1))
        _ _).trans h3
    obtain ⟨j', h1, h2, h3⟩ := miss
    obtain rfl : j' = j := (List.mem_cons.1 h1).resolve_right fun y => d ⟨j', y, h2, h3⟩
    have hid : Hid C (j', some i) := ⟨h2, fun _ y => by cases y; exact hi⟩
    rw [if_pos hid, rd, ro_none _ h3, mean_map]
    -- the rest does not read the new place, so the two draws commute
    have swap : ∀ (l : List τ.Id), j' ∉ l → ∀ (t : Tb P U K T) (v : T) (φ : T → ℝ≥0∞) {d},
        mean (total C key (fun _ => none) i n l (@update _ _ d t ((j', some i), none, n) (some v))) (fun b => φ b.1) =
        mean (total C key (fun _ => none) i n l t) fun b => φ b.1 := by
      intro l hl
      induction l with
      | nil => intro t v φ d; simp [total]
      | cons a l ih =>
        intro t v φ d
        have ne : ∀ o : Option K, (((a, some i), o, n) : Slot τ × Option K × P.Node U) ≠ ((j', some i), none, n) :=
          fun o y => hl (by cases (Prod.mk.inj (Prod.mk.inj y).1).1; exact List.mem_cons_self)
        simp only [total, mean_bind, mean_map]
        generalize (if Hid C (a, some i) then none else some (key (a, some i))) = o
        have e : @update _ _ d t ((j', some i), none, n) (some v) ((a, some i), o, n) = t ((a, some i), o, n) :=
          update_of_ne (ne o) ..
        rcases c : t ((a, some i), o, n) with _ | w
        · rw [rd, rd, ro_none _ c, ro_none _ (e.trans c), mean_map, mean_map]
          refine mean_congr _ fun w _ => ?_
          obtain rfl : d = fun a b => propDecidable (a = b) := Subsingleton.elim ..
          dsimp only
          rw [@update_comm _ (_) _ _ _ (ne o).symm]
          exact ih (fun y => hl (List.mem_cons_of_mem _ y)) _ v (fun b => φ (w + b))
        · rw [rd, rd, ro_some _ c, ro_some _ (e.trans c), mean_pure, mean_pure]
          exact ih (fun y => hl (List.mem_cons_of_mem _ y)) _ v (fun b => φ (w + b))
    refine le_trans (le_of_eq (mean_congr (g' := fun v => mean (total C key (fun _ => none) i n l t) fun b =>
      ind (k = v + b.1)) _ fun v _ => by dsimp only; exact swap l (List.nodup_cons.1 hl).1 t v fun b => ind (k = v + b))) ?_
    rw [mean_comm]
    refine mean_le _ fun b _ => le_of_eq ?_
    exact (mean_congr _ fun v _ => ind_congr ⟨fun y => eq_sub_of_add_eq y.symm, fun y => (eq_sub_iff_add_eq.1 y).symm⟩).trans
      ((mean_ind_eq _ _).trans (unif_apply _))
def asks : (O ⊕ Calls' P U K T C) ⊕ Cover P U T → Bool | .inr (.ask ..) => true | _ => false
def strays : (O ⊕ Calls' P U K T C) ⊕ Cover P U T → Bool | .inr (.pad i _) => i ∈ C | _ => false
theorem one_le_two {p : Top P U K T C Prop} {q : ℕ} (hp : p.Calls asks q) (hs : p.Calls strays 0) (u) :
    val C key h (fun _ => none) 1 p u ≤ val C key h (fun _ => none) 2 p u + q * (Fintype.card T : ℝ≥0∞)⁻¹ := by
  induction p generalizing q u with
  | ret a => simp [val, lawWith]
  | draw l k ih =>
    simp only [val, lawWith, mean_bind]; rw [← mean_add_const]; exact mean_mono _ fun b _ => ih b (hp b) (hs b) u
  | ask x k ih =>
    obtain ⟨t, X, s⟩ := u
    have hs' : ∀ r, (k r).Calls strays 0 := fun r => (hs.2 r).mono (Nat.sub_le ..)
    have drop : ∀ (i n) (z) (k : P.Out → Top P U K T C Prop), mean (total C key (fun _ => none) i n (others i n) t) (fun a =>
        mean (cell z X) fun r => val C key h (fun _ => none) 1 (k r.1) (a.2, r.2, s)) =
        mean (cell z X) fun r => val C key h (fun _ => none) 1 (k r.1) (t, r.2, s) := fun i n z k =>
      total_drop _ t (fun t => mean (cell z X) fun r => val C key h (fun _ => none) 1 (k r.1) (t, r.2, s)) fun y t c => by
        rw [mean_comm]; exact mean_congr _ fun r _ => val_early (by decide) y _ t _ c
    rcases x with x | ⟨i, n⟩ | ⟨i, n, k₀⟩
    · simp only [val_ask, top, mean_map]; rw [← mean_add_const]; exact mean_mono _ fun r _ => ih r.1 (hp.2 r.1) (hs' _) _
    · have c : i ∉ C := by simpa [strays] using hs.1
      simp only [val_ask, top, mean_map, mean_bind, if_true, Fin.reduceEq, if_false, c, or_self]
      rw [drop, ← mean_add_const]; exact mean_mono _ fun r _ => ih r.1 (hp.2 r.1) (hs' _) _
    obtain ⟨q, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, (Nat.sub_add_cancel hp.1).symm⟩
    have hk : ∀ r, (k r).Calls asks q := hp.2
    have more : (q : ℝ≥0∞) * (Fintype.card T : ℝ≥0∞)⁻¹ ≤ (q + 1 : ℕ) * (Fintype.card T : ℝ≥0∞)⁻¹ := by gcongr; simp
    by_cases c : i ∈ C
    · simp only [val_ask, top, mean_map, c, true_or, or_true, if_true]
      rw [← mean_add_const]; exact mean_mono _ fun r _ => (ih r.1 (hk _) (hs' _) _).trans (add_le_add le_rfl more)
    by_cases g : Full C i n t
    · simp only [val_ask, top, mean_map, mean_bind, c, g, Fin.reduceEq, not_true, and_false, or_self, if_false]
      rw [← mean_add_const]; refine mean_mono _ fun a _ => ?_
      rw [← mean_add_const]; exact mean_mono _ fun r _ => (ih r.1 (hk _) (hs' _) _).trans (add_le_add le_rfl more)
    simp only [val_ask, top, mean_map, mean_bind, c, g, Fin.reduceEq, not_false_eq_true, and_true, or_true, if_true,
      false_and, or_self, if_false]
    refine (mean_le_add_bad _ (B := fun a => k₀ = a.1) (g' := fun a => mean (cell (i, n, some k₀) X)
      fun r : P.Out × Cells P U T => val C key h (fun _ => none) 1 (k r.1) (a.2, r.2, s)) (fun _ => mean_le_one _ fun _ => val_le_one)
      fun a _ b => le_of_eq (by rw [if_neg b])).trans ?_
    rw [drop, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    refine add_le_add ((mean_mono _ fun r _ => ih r.1 (hk _) (hs' _) _).trans (mean_add_const ..).le) (total_hit c _ (nodup_toList _) t ?_ k₀)
    by_contra y
    exact g fun j hj hc e => y ⟨j, hj, hc, e⟩
end Resets
