import Refine.Freshet.Proof.Carry.Hidden.Hits
/-! # Guesses rarely meet a hidden value -/
noncomputable section
namespace Refine.Freshet.Whole.Hid
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.RangeKeys.Spec (Vals cut zeros pack numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}
open Frame Oracle
open _root_.RangeKeys (leaves_map leaves_serve leaves_serve_inv)
variable {α : Type} (T : Y.Table) (a : Rho × Mat) (k : Pairs Y) (pub : Party Y → Bytes)

/-- The chance that the watch finds a guess. -/
def finds (p : Prog (Move Y) Move.Reply α) (t : Kept Y) (w : Watch Y) (m : Dealing.State Y.G) : ℝ≥0∞ :=
  mean (below T a k (p.serve (watch a pub) (t, w)) m) fun r => ind r.1.2.2.found
/-- The same from a state whose hidden values are drawn anew, off the faults that stand already. -/
def odds (p : Prog (Move Y) Move.Reply α) (t : Kept Y) (w : Watch Y) (m : Dealing.State Y.G) : ℝ≥0∞ :=
  mean (unif (Store Y)) fun S => ind (¬ Bad S t w) * finds T a k pub p (fill S w.shown t) w m
/-- What is left to pay with u guesses and n requests to come. -/
def left (u n : ℕ) (t : Kept Y) (tried : List Bytes) : ℝ≥0∞ := (u + tried.countP (¬ Named t ·)) * (Y.lots * ε) +
  n * (Y.s.n * (Y.lots ^ 2 * ε)) + u * (Y.U * Y.s.n * ε') + n * ((u + tried.length) * ε')
variable {T a k pub} {t t' : Kept Y} {w : Watch Y} {m : Dealing.State Y.G} {p : Prog (Move Y) Move.Reply α} {y : Move Y} {S : Store Y}
  {f : y.Reply → Prog (Move Y) Move.Reply α} {u n : ℕ}
theorem below_leaves {β : Type} {P : β → Prop} {q : Below Y β} (h : Leaves P q) : ∀ v ∈ (below T a k q m).support, P v.1 :=
  Keyed.fixed_leaves T (leaves_serve h _ _)
theorem finds_le : finds T a k pub p t w m ≤ 1 := mean_ind_le_one ..
theorem finds_dead (h : w.dead ∧ ¬ w.found) : finds T a k pub p t w m = 0 := by
  have step (y) (u : Kept Y × Watch Y) (h : u.2.dead ∧ ¬ u.2.found) : Leaves (fun r => r.2.2.dead ∧ ¬ r.2.2.found) (watch a pub y u) :=
    leaves_map _ fun _ => ⟨Or.inl h.1, fun c => Or.elim c h.2 fun c => c.1 (.inl h.1)⟩
  exact (mean_ind_eq_zero ..).2 fun v hv => (below_leaves (leaves_serve_inv (I := fun u : Kept Y × Watch Y => u.2.dead ∧ ¬ u.2.found) step p h) v hv).2
theorem finds_ask : finds T a k pub (.ask y f) t w m =
    mean (below T a k (relay a pub y t) m) fun v => finds T a k pub (f v.1.1) v.1.2 (w.next a y t v.1.2) v.2 := by
  rw [finds, Prog.ask_eq, serve_seq, serve_call, below_bind, mean_bind, watch, below_map, mean_map]; rfl
variable (a w y t) in
/-- The watch after a move that finds nothing. -/
def quiet : Watch Y := { w.next a y t t with found := False }
theorem next_le (hw : ¬ w.found) {sh S₀} : finds T a k pub p (fill S (quiet a t w y).shown t') (w.next a y (fill S₀ sh t) (fill S (quiet a t w y).shown t')) m ≤
    ind (Bad S t' (quiet a t w y)) + ind (¬ Bad S t' (quiet a t w y)) * finds T a k pub p (fill S (quiet a t w y).shown t') (quiet a t w y) m := by
  by_cases c : Bad S t' (quiet a t w y)
  · exact finds_le.trans (ind_pos c ▸ le_self_add)
  rw [ind_pos c, one_mul]
  refine le_add_left (le_of_eq (congrArg (finds T a k pub p _ · m) ?_))
  simp only [Watch.next, quiet, opened_fill, sane_fill]
  exact congrArg _ (eq_false fun h => h.elim hw fun h => c (.inl h.2))

section Steps
variable (ok : Y.Ok) (sane : Sane a t w.shown) (hw : ¬ w.found) (ht : Spread t)
include ok sane hw ht
theorem odds_guess {x} {f : Unit → Prog (Move Y) Move.Reply α} (ih : odds T a k pub (f ()) t (quiet a t w (.guess x)) m ≤ left u n t (x :: w.tried)) :
    odds T a k pub (.ask (.guess x) f) t w m ≤ left (u + 1) n t w.tried := by
  have sh : (quiet a t w (.guess x)).shown = w.shown := sup_bot_eq _
  refine (mean_mono _ (g' := fun S => ind (Hidden (fill S w.shown t).notes w.shown x) + ind (¬ Bad S t (quiet a t w (.guess x))) *
    finds T a k pub (f ()) (fill S (quiet a t w (.guess x)).shown t) (quiet a t w (.guess x)) m) fun S _ => ?_).trans ?_
  · by_cases c : Bad S t w
    · rw [ind_neg (not_not.2 c), zero_mul]; exact zero_le
    rw [ind_pos c, one_mul, finds_ask, show relay a pub (.guess x) _ = pure ((), _) from rfl, below_pure, mean_pure]
    have := next_le (T := T) (a := a) (k := k) (pub := pub) (p := f ()) (y := .guess x) (t := t) (t' := t) (S := S) (S₀ := S) (m := m) (sh := w.shown) hw
    rw [sh] at this ⊢
    refine this.trans (add_le_add (ind_mono fun b => ?_) le_rfl)
    rw [Bad, sh] at b
    exact b.elim (fun ⟨z, hz, h⟩ => (List.mem_cons.1 hz).elim (· ▸ h) fun hz => (c (.inl ⟨z, hz, h⟩)).elim) fun b => (c (.inr b)).elim
  rw [mean_add]
  refine (add_le_add (guess_mass ok sane x) ih).trans_eq ?_
  rw [left, left, List.countP_cons, List.length_cons]
  by_cases c : Named t x <;> simp only [c, not_true, not_false_iff, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> push_cast <;> ring
theorem odds_other (hd : ¬ Asks t y) (hy : triedBy y = []) (ih : ∀ r t' m', Spread t' →
      odds T a k pub (f r) t' (quiet a t w y) m' ≤ left u n t' w.tried) : odds T a k pub (.ask y f) t w m ≤ left u n t w.tried := by
  rw [odds, ← mean_patch (opened a t y)]
  refine mean_le _ fun V _ => ?_
  by_cases ex : ∃ S₀, Spread (fill (patch (opened a t y) V S₀) w.shown t)
  swap; · exact mean_le _ fun S _ => by rw [ind_neg (not_not.2 (.inr fun c => ex ⟨S, c⟩)), zero_mul]; exact zero_le
  obtain ⟨S₀, h₀⟩ := ex
  generalize e₀ : fill (patch (opened a t y) V S₀) w.shown t = t₀ at h₀
  have sh : (quiet a t w y).shown = w.shown ⊔ opened a t y := rfl
  have tr : (quiet a t w y).tried = w.tried := congrArg (· ++ w.tried) hy
  have hd₀ : ¬ Asks t₀ y := e₀ ▸ hd
  have same := below_leaves (T := T) (a := a) (k := k) (m := m) (relay_same (a := a) (pub := pub) y hd₀)
  refine (mean_mono _ (g' := fun S => mean (below T a k (relay a pub y t₀) m) fun v => ind (¬ Bad S v.1.2 (quiet a t w y)) *
    finds T a k pub (f v.1.1) (fill S (quiet a t w y).shown v.1.2) (quiet a t w y) v.2) fun S _ => ?_).trans ?_
  · by_cases c : Bad (patch (opened a t y) V S) t w
    · rw [ind_neg (not_not.2 c), zero_mul]; exact zero_le
    have e : fill (patch (opened a t y) V S) w.shown t = fill S (quiet a t w y).shown t₀ := by rw [fill_patch _ _ _ S₀, e₀, sh]
    have s : Spread (fill S (quiet a t w y).shown t₀) := e ▸ not_not.1 fun b => c (.inr b)
    have sane₀ : Sane a t₀ w.shown := by rw [← e₀, sane_fill]; exact sane
    rw [ind_pos c, one_mul, finds_ask]
    conv_lhs => enter [1]; rw [e]
    rw [relay_fill y hd₀ fun κ l z d mb hm run hz hy => show_fill ok rfl (fun c => run (.inr (.inl c)))
      ((sane₀.2 mb hm κ l fun c => run (.inr (.inl c))).2 z hz) (fun j e he => (sane₀.1 κ j l e he).1) h₀ s fun ps j b h1 h2 =>
        .inr (by rw [← opened_fill, e₀, hy]; exact ⟨mb, hm, run, z, hz, ps, h1, h2⟩), below_map, mean_map]
    refine mean_mono _ fun v hv => (next_le hw).trans_eq ?_
    rw [ind_neg, zero_add]
    have sm : Same (fill S (quiet a t w y).shown t₀) (fill S (quiet a t w y).shown v.1.2) := (same v hv).fill
    rintro (⟨x, hx, h⟩ | b)
    · exact c (.inl ⟨x, tr ▸ hx, e ▸ hidden_mono le_sup_left (sm.hidden h)⟩)
    · exact b (sm.spread s)
  rw [mean_comm]
  refine mean_le _ fun v hv => (ih _ _ _ ((same v hv).spread h₀)).trans_eq ?_
  rw [left, left, show Named v.1.2 = Named t from funext fun x => by simp only [Named, (same v hv).ends]; rw [← e₀, ends_fill]]
theorem odds_deal (hd : Asks t y) (ih : ∀ r t' m', Spread t' → odds T a k pub (f r) t' (quiet a t w y) m' ≤ left u n t' w.tried) :
    odds T a k pub (.ask y f) t w m ≤ left u (n + 1) t w.tried := by
  obtain ⟨κ, l, req, z, mb, hm, rfl, run, hz⟩ := hd
  have U := (sane.2 mb hm κ l fun c => run (.inr (.inl c))).1 z hz
  have sh : (quiet a t w (.ask κ l (.deal req))).shown = w.shown := sup_bot_eq _
  let h₀ : Secret Y := epsilon fun h => ∀ m, Injective (h.2 m)
  let q (R : Fresh Y) := below T a k (answer (Y.group mb a) κ l (R.with h₀) t (.deal req)) m
  have dealt R : ∀ v ∈ (q R).support, Dealt κ l (R.with h₀) t v.1.2 := below_leaves (answer_dealt hz)
  let G (v : ((Said × More Y) × Kept Y) × Dealing.State Y.G) (S : Store Y) := ind (¬ Bad S v.1.2 (quiet a t w (.ask κ l (.deal req)))) *
    finds T a k pub (f v.1.1) (fill S (quiet a t w (.ask κ l (.deal req))).shown v.1.2) (quiet a t w (.ask κ l (.deal req))) v.2
  refine (mean_mono _ (g' := fun S => mean (Fresh.law Y) fun R => mean (unif (Secret Y)) fun h => ind (∃ m, ¬ Injective (h.2 m)) +
    ind (∀ m, Injective (h₀.2 m)) * mean (q R) fun v => ind (∃ x ∈ w.tried, Meets t v.1.2 κ l x h) + G v (put κ l h S)) fun S _ => ?_).trans ?_
  · by_cases c : Bad S t w
    · rw [ind_neg (not_not.2 c), zero_mul]; exact zero_le
    rw [ind_pos c, one_mul, finds_ask, relay_answer (t := fill S w.shown t) hm run, below_bind, below_sample, mean_bind, mean_map, mean_fresh]
    refine mean_mono _ fun R _ => mean_mono _ fun h _ => ?_
    by_cases good : ∀ m, Injective (h.2 m)
    swap; · exact (mean_le_one _ fun _ => finds_le).trans (ind_pos (not_forall.1 good) ▸ le_self_add)
    have good₀ : ∀ m, Injective (h₀.2 m) := epsilon_spec (p := fun h : Secret Y => ∀ m, Injective (h.2 m)) ⟨h, good⟩
    rw [ind_pos good₀, one_mul, show R.with h = (R.with h₀).with h from rfl, answer_deal hz (fun m => Option.map_eq_none_iff.1 (U.2.2.1 m))
      (Option.not_isSome_iff_eq_none.1 (by rw [U.2.2.2.1]; nofun)) U.2.2.2.2.1 (deal_leaves ok rfl U (fun m _ => good m) fun m _ => good₀ m),
      below_map, mean_map]
    refine le_add_left (mean_mono _ fun v hv => ?_)
    have := next_le (T := T) (a := a) (k := k) (pub := pub) (p := f v.1.1) (y := .ask κ l (.deal req)) (t := t) (t' := v.1.2) (S := put κ l h S) (S₀ := S)
      (m := v.2) (sh := w.shown) hw
    rw [sh] at this
    refine this.trans (add_le_add (ind_mono fun b => bad_dealt U (dealt R v hv) good c ?_) (by simp only [G, sh, le_refl]))
    rwa [Bad, sh] at b
  rw [mean_comm]
  refine mean_le _ fun R _ => ?_
  simp only [mean_add, mean_mul, mean_const]
  by_cases good₀ : ∀ m, Injective (h₀.2 m)
  swap
  · rw [ind_neg good₀, zero_mul, add_zero]
    refine spread_mass.trans (le_add_right (le_add_right (le_add_left ?_)))
    push_cast; rw [add_mul, one_mul]; exact le_add_self
  have turn : mean (unif (Store Y)) (fun S => mean (unif (Secret Y)) fun h => mean (q R) fun v => G v (put κ l h S)) =
      mean (q R) fun v => mean (unif (Store Y)) (G v) := by
    simp only [mean_comm (unif (Secret Y)) (q R)]
    rw [mean_comm]
    exact congrArg _ (funext fun v => mean_put _)
  rw [ind_pos good₀, one_mul, turn, mean_comm (unif (Secret Y)) (q R), ← mean_add, ← mean_const (q R) (mean _ _), ← mean_add]
  refine mean_le _ fun v hv => ?_
  have D := dealt R v hv
  have sp : Spread v.1.2 := fun κ' i j hj e he => by
    by_cases c : (κ', i) = (κ, l)
    · cases c
      rcases D.2 with d | d
      · exact ht κ l j hj e (d ▸ he)
      · obtain ⟨e', he', -, g⟩ := d j
        cases he'.symm.trans he
        exact g ▸ good₀ j
    · exact ht κ' i j hj e (D.1 κ' i c ▸ he)
  refine (add_le_add spread_mass (add_le_add (list_mass (P := fun x => Named v.1.2 x ∧ ¬ Named t x) _ (meets_mass ok sane U D)) (ih _ _ _ sp))).trans ?_
  have count : w.tried.countP (fun x => Named v.1.2 x ∧ ¬ Named t x) + w.tried.countP (¬ Named v.1.2 ·) = w.tried.countP (¬ Named t ·) := by
    generalize w.tried = L
    induction L with
    | nil => rfl
    | cons x L ih =>
      have := named_mono (x := x) U D
      simp only [List.countP_cons, ← ih]
      by_cases c : Named t x <;> by_cases d : Named v.1.2 x <;> simp_all <;> omega
  rw [left, left, ← count]
  push_cast
  exact le_of_le_of_eq (le_add_right (c := u * ε') le_rfl) (by ring)
end Steps

theorem left_mono {n'} (h : n ≤ n') : left u n t w.tried ≤ left u n' t w.tried := by unfold left; gcongr
theorem odds_le (ok : Y.Ok) (p : Prog (Move Y) Move.Reply α) : ∀ {u n t w m}, p.Calls Move.isGuess u → p.Calls Move.isSent n → Spread t →
    ¬ w.found → odds T a k pub p t w m ≤ left u n t w.tried := by
  induction p with
  | ret v =>
    intro u n t w m _ _ _ hw
    have e (t) : finds T a k pub (.ret v) t w m = 0 := (mean_pure ..).trans (ind_neg hw)
    exact mean_le _ fun S _ => by rw [e, mul_zero]; exact zero_le
  | draw l f ih =>
    intro u n t w m hu hn ht hw
    have e (t) : finds T a k pub (.draw l f) t w m = mean l fun b => finds T a k pub (f b) t w m := mean_bind ..
    simp only [odds, e, ← mean_mul]
    rw [mean_comm]
    exact mean_le _ fun b _ => ih b (hu b) (hn b) ht hw
  | ask y f ih =>
    intro u n t w m hu hn ht hw
    by_cases sane : Sane a t w.shown
    swap
    · refine mean_le _ fun S _ => ?_
      have dead (t') : (w.next a y (fill S w.shown t) t').dead ∧ ¬ (w.next a y (fill S w.shown t) t').found :=
        ⟨Or.inr (by rwa [sane_fill]), fun c => Or.elim c hw fun c => c.1 (.inr (by rwa [sane_fill]))⟩
      rw [finds_ask, mean_congr _ fun v _ => finds_dead (dead _), mean_const, mul_zero]
      exact zero_le
    by_cases hd : Asks t y
    · have e : y.isGuess = false ∧ y.isSent = true ∧ triedBy y = [] := by obtain ⟨_, _, _, _, _, _, rfl, _⟩ := hd; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hn.1; rw [e.2.1] at this; simp at this; omega⟩
      refine odds_deal ok sane hw ht hd fun r t' m' s => ?_
      simpa [quiet, Watch.next, e.2.2] using ih r (w := quiet a t w y) (m := m') (by simpa [e.1] using hu.2 r) (by simpa [e.2.1] using hn.2 r) s id
    cases hy : y.isGuess with
    | true =>
      obtain ⟨x, rfl⟩ : ∃ x, y = .guess x := by cases y <;> first | exact ⟨_, rfl⟩ | cases hy
      obtain ⟨u, rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by have : 1 ≤ u := hu.1; omega⟩
      exact odds_guess ok sane hw ht (ih () (hu.2 ()) (hn.2 ()) ht id)
    | false =>
      have e : triedBy y = [] := by cases y <;> first | rfl | cases hy
      refine odds_other ok sane hw ht hd e fun r t' m' s => ?_
      have := ih r (w := quiet a t w y) (m := m') (by simpa [hy] using hu.2 r) (hn.2 r) s id
      exact (this.trans (left_mono (Nat.sub_le ..))).trans_eq (by simp [quiet, Watch.next, e])

end Refine.Freshet.Whole.Hid
