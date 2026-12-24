import Graupel.Adaptive.Keygen.Witness.PadTurn
/-! # The coordinator with pads: the store and a whole run -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control.Padding
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind sure_pure)
open Graupel.Keygen.Whole (View Reply Message Point Padded honest handed)
open Graupel.Keygen.Whole.Relay (Path Gives sure_each mem_honest mem_uploaders moves_pure lists_plain)
open Plan
attribute [local irreducible] rowsUnderSk rowsUnderOk Keygen.Whole.places Keygen.Whole.group Keygen.Whole.Group.read Keygen.Whole.phi
variable {T N : ℕ} {D : Tape} {E : Evaluator} {F : Primitives E} {u : Party → Keygen.Whole.Held} {d : Keygen.Whole.Drawn}
  {g : (z : Ask) → z.Ans} {U : Pads.Edge → Padded} {p : Plan} {ω : Party → D.Ω} {c : Config (scheme F T N)} {l : List Release.Entry}
  {ι : ℕ} {y : Board D E} {k : Pads.Cover} {n : Party → ℕ} {b : Bool} {i : Party}

section
attribute [local irreducible] Plan.view Plan.dealt Plan.added Plan.point each
theorem state_last (h : n i = 31) : ({ state T N U p true n with round := update (state T N U p true n).round i 32 } : Run) =
    state T N U p true (update n i 32) := by
  rw [state, state, run_last h]
  dsimp only
  congr 1
  funext j
  by_cases e : j = i
  · subst e; rw [update_self, if_pos (by omega), if_pos (by omega)]
  · rw [update_of_ne e]
theorem secrets_vow (s : Run) (w v) : ({ s with vow := w } : Run).secrets T N i v = s.secrets T N i v := by simp only [Run.secrets, Run.points]
/-- The last round. -/
theorem sure_store (fit : Fits T N D (model F T N) p ω (T - 1)) (some : (honest N (p.down N 31)).Nonempty) (hc : fallen T N F c = p.down N 30)
    (view : y.view = p.view T N 31) (knows : p.Knows T (p.down N 30) (p.run T N false (p.level N 31)).given y)
    (tr : Tracks T N p k (p.level N 31) (p.down N 30))
    (said : Dressed T N p 31 y fun j => if j ∈ honest N (p.down N 30) then pads T N U p 31 j else 0)
    (good : ∀ b, ∀ j ∈ honest N (p.down N 31), ∀ O, own T N (p.down N 31) (state T N U p b (p.mid N 31 j)) j O (p.view T N 31) (p.view T N 31) 31) :
    Sure g ((turn T N D F p.when 31 y fun _ _ _ => .store 0 0).serve (served T N D F d u U) (k, true, ω, state T N U p false (p.level N 31), c, l))
      fun z => ∃ c', z.2.2 = (true, ω, state T N U p true (p.level N 32), c', l) ∧ z.2.1.fallen = p.down N 31 ∧ fallen T N F c' = p.down N 31 ∧
        (Quiet c.log → Quiet c'.log) ∧ c'.log.pub = (p.view T N 31).table ∧
        (∀ j ∈ honest N (p.down N 31), c'.state j = holding (p.secrets T N j)) ∧
        z.1.view = p.view T N 31 ∧ p.Knows T (p.down N 31) (p.run T N false (p.level N 31)).given z.1 := by
  rw [turn_eq]
  refine sure_opening (κ := 30) (f := closing T N D F 31 fun _ _ _ => .store 0 0) (s := state T N U p false (p.level N 31)) fit (by omega) le_rfl
    state_held hc view (by rw [state_given]; exact knows) tr (fun _ => said) fun y' c' k' view' f hc' knows' tr' _ => ?_
  rw [state_given] at knows'
  replace view' := view'.trans view
  have moves : Keygen.Whole.Relay.Moves (still g) (p.view T N 31) 31 (.store 0 0) (p.view T N 31) := ⟨_, rfl, rfl⟩
  unfold closing
  refine sure_serve_bind.2 ((sure_each (I := fun m s => ∃ b c₁, s = (k', true, ω, state T N U p b (p.mid N 31 m), c₁, l) ∧
      c₁.log.events = c'.log.events ∧ ∀ j ∈ honest N (p.down N 31), j.val < m →
        b = true ∧ c₁.log.pub = (p.view T N 31).table ∧ c₁.state j = holding (p.secrets T N j))
    (P := fun _ _ _ => True) ?_ ⟨false, c', by rw [mid_zero], rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩).mono ?_)
  · rintro i _ ⟨b, c₁, rfl, events, now⟩
    have hc₁ : fallen T N F c₁ = p.down N 31 := (fallen_congr events).trans hc'
    by_cases hi : i ∈ honest N (p.down N 31)
    swap
    · refine sure_absent (hc₁ ▸ hi) ⟨⟨b, c₁, ?_, events, fun j m lt => now j m ?_⟩, trivial, fun _ _ _ => id⟩
      · rw [mid_next, level_still (by omega) (by omega) hi, ← mid_self, update_eq_self]
      · have : j.val ≠ i.val := fun e => hi (Fin.ext e ▸ m)
        omega
    have up := level_up (by omega) le_rfl hi
    have here : p.mid N 31 i i = 31 := mid_self.trans up.1
    have at' := tr'.now i up.1.le
    rw [up.1] at at'
    refine sure_present at'.1 (at'.2 ▸ moves) tr'.moved (sure_step' (hc₁ ▸ hi) ((congrFun state_round i).trans here)
      (state_view.trans (run_view here (by omega) le_rfl)) moves (hc₁ ▸ good b i hi _) (fun h => absurd rfl h) fun _ => ?_)
    have noted : (state T N U p b (p.mid N 31 i)).note T N (fallen T N F c₁) i (y'.standing N) (.store 0 0) = state T N U p true (p.mid N 31 i) := by
      rw [state, note_vow, hc₁, state]; cases b <;> rfl
    dsimp only
    rw [noted, state_last here, show (state T N U p true (p.mid N 31 i)).secrets T N i (p.view T N 31) = p.secrets T N i from
      (secrets_vow ..).trans (secrets_eq fit.room (fun k => by unfold mid; split_ifs <;> simp) up)]
    refine ⟨⟨true, ⟨⟨(p.secrets T N i).table, c₁.log.events⟩, update c₁.state i (holding (p.secrets T N i)), ()⟩,
      by rw [mid_next, up.2]; rfl, (events_pub _ _).trans events, fun j m lt => ⟨rfl, rfl, ?_⟩⟩, trivial, fun _ _ _ => id⟩
    by_cases e : j = i
    · subst e; exact update_self j _ c₁.state
    · have := Fin.val_ne_of_ne e
      exact (update_of_ne e _ c₁.state).trans (now j m (by omega)).2.2
  rintro ⟨m, _⟩ ⟨⟨b, c₁, rfl, events, now⟩, -⟩
  obtain ⟨j, hj⟩ := some
  obtain ⟨rfl, pub, -⟩ := now j hj j.2
  have hc₁ := (fallen_congr events).trans hc'
  dsimp only
  rw [view']
  refine sure_view' moves (tr'.fallen.trans hc₁.symm) _ ⟨c₁, by rw [mid_all], tr'.fallen, hc₁, fun q => ?_, pub,
    fun j m => (now j m j.2).2.2, rfl, knows'.some, knows'.facts⟩
  unfold Quiet; rw [events]; exact f.quiet q
end

/-! ## The plan with pads -/
variable (T N U) in
/-- The plan q, with the pads in the values that stand for the commitments of fallen parties. -/
def covering (q : Plan) : Plan :=
  { q with c := fun j => if j ∈ q.down N 30 then (q.view T N 30).check (q.H j) + (pads T N U q 30 j).2.2.2 else 0 }
variable {q : Plan}
theorem total_eq' (room : T ≤ N) (h : Fixed T N u q) (low : ι ≤ 29) (ne : ι ≠ 24)
    (said : Dressed T N (covering T N U q) ι y fun j => if j.val < N then pads T N U (covering T N U q) ι j else 0) :
    y.total = (q.view T N ι).share q.ρ.d.whole (q.ρ.own T N ∅) 1 ι := by
  obtain ⟨m, hm⟩ := said
  have v : (covering T N U q).view T N ι = q.view T N ι := (if_neg (by omega)).trans (if_neg (by omega)).symm
  rw [← total_eq (y := { y with said := m }) room h fun j => let s := (hm j).1
    ⟨v ▸ s.padded, v ▸ s.rows, v ▸ s.shown, v ▸ s.list, s.points, s.idle⟩, Board.total, Board.total,
    sum_congr rfl (g := fun j => (m j).padded + if j.val < N then pads T N U (covering T N U q) ι j else 0) fun j _ => by
      obtain ⟨x, a, b⟩ := (hm j).2; rw [a, b ne (by omega) (by omega)], sum_add_distrib, ← sum_filter]
  exact add_eq_left.2 (side_cancel _)
theorem passes_vow {C s w O v v'} (low : 22 ≤ ι) (high : ι ≤ 30) (h : own T N C s i O v v' ι) : own T N C { s with vow := w } i O v v' ι := by
  interval_cases ι <;> exact h
theorem passes_last {C} {s : Run} {w O v v'} (a : s.Echo N C 31 v) (b : ∀ j ∈ honest N C, s.own j = s.own i)
    (c : ∑ j with j.val < N, (if j ∈ s.own i then w j else v.commits j) = 0) : own T N C { s with vow := w } i O v v' 31 := ⟨a, b, c⟩
theorem passes' (room : T ≤ N) (h : Fixed T N u q) (sizes : q.ρ.Sizes T N ∅) (bit : q.ρ.d.made.bit = 1) (keeps : q.ρ.Keeps)
    (k4 : (q.ρ.v29 T N ∅).K4 T) (same : ∀ v J, q.ρ.sums v J = J) (set : q.O = honest N (q.down N 30)) (hp : p = covering T N U q)
    (low : 22 ≤ ι) (high : ι ≤ 31) (b) {j} (hj : j ∈ honest N (p.down N ι)) {O} (listed : ι = 30 → O = p.O) :
    own T N (p.down N ι) (state T N U p b (p.mid N ι j)) j O (p.view T N ι) (p.view T N (ι + 1)) ι := by
  have lt := (mem_honest.1 hj).1
  obtain ⟨ρ, O', H⟩ : p.ρ = q.ρ ∧ p.O = honest N (p.down N 30) ∧ p.H = q.H := hp ▸ ⟨rfl, set, rfl⟩
  by_cases fin : ι = 31
  · subst fin
    have own (i) (m : i ∈ honest N (p.down N 31)) : (p.run T N b (p.mid N 31 j)).own i = p.O := if_pos (mid_range (by omega) le_rfl m j).1
    refine passes_last (echo_mid (by omega) le_rfl) (fun i m => (own i m).trans (own j hj).symm) ?_
    have fit := fit_none h.one room h.most
    have whole : Path.checkHom (q.ρ.v31 T N ∅) q.ρ.d.whole = 0 := by
      rw [← Path.sum_handed fit q.ρ.d.whole, map_sum]; exact Path.check_all fit same h.coins
    have zero : ∑ i : Party with i.val < N, (pads T N U p 30 i).2.2.2 = 0 := by
      simp only [← Prod.snd_sum]; rw [show ∑ i : Party with i.val < N, pads T N U p 30 i = 0 from side_cancel _]; rfl
    rw [← h.sum, map_sum] at whole
    refine Eq.trans (sum_congr rfl fun i m => ?_) (sum_add_distrib.trans ((congrArg₂ (· + ·) whole zero).trans (add_zero _)))
    have lt := (mem_filter.1 m).2
    show (if i ∈ (p.run T N b (p.mid N 31 j)).own j then (if 30 ≤ p.mid N 31 j i then _ else 0) else p.c i) = _
    rw [own j hj, O']
    split_ifs with a a'
    · subst hp; rfl
    · have := (mem_honest.1 a).2
      unfold mid level last at a'
      simp only [mem_down] at this a'
      split_ifs at a' <;> omega
    · subst hp; exact if_pos (not_not.1 fun c => a (mem_honest.2 ⟨lt, c⟩))
  refine passes_vow low (by omega) ?_
  rw [← ρ] at sizes bit keeps k4
  interval_cases ι
  · trivial
  · intro b
    show p.ρ.d.made.bit b - (p.ρ.own T N ∅ (.bit b) : ℤ) = 1
    rw [bit, Path.own, Finset.sum_apply, sum_eq_zero (f := fun i => (p.ρ.f i).own (.bit b)) fun _ _ => rfl, Int.cast_zero, sub_zero]; rfl
  · trivial
  · exact fun a => sizes.2.1 j (mem_uploaders.2 ⟨mem_honest.2 ⟨lt, notMem_empty _⟩, a⟩)
  · exact Path.lengths sizes
  · trivial
  · exact ⟨echo_mid (by omega) (by omega), k4⟩
  · have := lists_plain (fit_none h.one room h.most) sizes keeps (ρ ▸ h.none) (ρ ▸ h.lists) (mem_honest.2 ⟨lt, notMem_empty j⟩)
    refine ⟨this.1.trans ?_, this.2⟩
    rw [points_eq (dealt_mid room (by omega) _) (by have := mid_range (by omega) (by omega) hj j; omega), ρ, h.none, Pi.zero_apply, add_zero,
      point_eq room, ← ρ]
    rfl
  · rw [listed rfl, O']
    refine ⟨echo_mid (by omega) (by omega), hj, fun i m => ?_⟩
    rw [echo_mid (T := T) (b := b) (k := j) (by omega) (by omega) i m]; rfl
  · exact absurd rfl fin
theorem start_eq' (h : Fixed T N u q) : ({ Run.start q.ρ.f q.ρ.x q.ρ.K with
    held := handed N (q.down N 21) (mixed (q.down N 21) 0 u) q.ρ.d.whole, round := fun _ => 22 } : Run) =
    state T N U (covering T N U q) false ((covering T N U q).level N 22) := by
  have e : (covering T N U q).level N 22 = fun _ => 22 := funext fun j => by unfold level last; split_ifs <;> omega
  rw [e, ← h.held]
  unfold state run Run.start
  dsimp only
  congr 1
  exact funext₂ fun _ _ => (if_neg (by omega)).symm
theorem Dressed.parts {a} (h : Dressed T N p ι y a) : ∃ m : Party → Message, (∀ j, p.Said T N ι j (m j)) ∧ ∀ j,
    (y.said j).rows = (m j).rows ∧ (y.said j).shown = (m j).shown ∧ (y.said j).list = (m j).list ∧ (y.said j).points = (m j).points :=
  let ⟨m, hm⟩ := h; ⟨m, fun j => (hm j).1, fun j => let ⟨_, e, _⟩ := (hm j).2; by rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
theorem sure_relay (hp : p = covering T N U q) (fit : Fits T N D (model F T N) p ω (T - 1)) (h : Fixed T N u q) (gives : Gives (still g) p.ρ.P)
    (δ : p.ρ.δ = 0) (same : ∀ v J, p.ρ.sums v J = J) (set : p.O = honest N (p.down N 30))
    (pass : ∀ ι, 22 ≤ ι → ι ≤ 31 → ∀ b, ∀ j ∈ honest N (p.down N ι), ∀ O, (ι = 30 → O = p.O) →
      own T N (p.down N ι) (state T N U p b (p.mid N ι j)) j O (p.view T N ι) (p.view T N (ι + 1)) ι) :
    Sure g ((relay T N D F p.when).serve (served T N D F p.ρ.d u U)
        (.start 0, false, ω, .start p.ρ.f p.ρ.x p.ρ.K, ⟨⟨View.start.table, []⟩, blank T N, ()⟩, [])) fun z =>
      ∃ c, z.2.2 = (true, ω, state T N U p true (p.level N 32), c, []) ∧ z.2.1.fallen = p.down N 32 ∧ fallen T N F c = p.down N 32 ∧ Quiet c.log ∧
        c.log.pub = (p.view T N 31).table ∧ (∀ j ∈ honest N (p.down N 31), c.state j = holding (p.secrets T N j)) ∧
        z.1.view = p.view T N 31 ∧ p.Knows T (p.down N 32) (p.run T N true (p.level N 32)).given z.1 := by
  have plain (ι) (a : ι ≠ 23 ∧ ι ≠ 24 ∧ ι ≠ 30) (j x O) (e : ∀ s : Run, s.note T N (p.down N ι) j O x = s) : p.Notes T N ι j x O :=
    fun s _ _ => by rw [e, if_neg a.1, if_neg a.2.1, if_neg a.2.2]
  have tot {ι} {y : Board D E} (low : ι ≤ 29) (ne : ι ≠ 24) (said : Dressed T N p ι y fun j => if j.val < N then pads T N U p ι j else 0) :
      y.total = (p.view T N ι).share p.ρ.d.whole (p.ρ.own T N ∅) 1 ι := by
    subst hp
    exact (total_eq' fit.room h low ne said).trans (congrArg (View.share · _ _ _ ι) ((if_neg (by omega)).trans (if_neg (by omega)).symm))
  obtain ⟨coins, none, lists, zero, some, start, values⟩ : p.ρ.P.coin = p.ρ.d.coin ∧ p.ρ.e = 0 ∧ (p.ρ.lists = fun _ y => y) ∧
      (∀ j ∈ p.down N 21, p.H j = 0) ∧ (honest N (p.down N 31)).Nonempty ∧ ({ Run.start p.ρ.f p.ρ.x p.ρ.K with
        held := handed N (p.down N 21) (mixed (p.down N 21) 0 u) p.ρ.d.whole, round := fun _ => 22 } : Run) = state T N U p false (p.level N 22) ∧
      p.c = fun j => if j ∈ p.down N 30 then (p.view T N 30).check (p.H j) + (pads T N U p 30 j).2.2.2 else 0 := by
    rw [hp]; exact ⟨h.coins, h.none, h.lists, fun _ => h.zero, h.some, start_eq' (q := q) (U := U) h, rfl⟩
  clear hp h
  have coin (k) : p.ρ.d.coin k = p.ρ.P.coin k := (congrFun coins k).symm
  have nothing : fallen T N F (⟨⟨View.start.table, []⟩, blank T N, ()⟩ : Config (scheme F T N)) = p.down N 20 := by
    ext j; rw [mem_fallen, mem_down]; exact iff_of_false List.not_mem_nil (by omega)
  unfold relay
  refine sure_serve_bind.2 ((sure_up (fall_quiet ..) (eq_empty_of_forall_notMem fun _ m => List.not_mem_nil (mem_fallen.1 m)).symm
    (sure_fall fit.can _ (fun j _ m => List.not_mem_nil (mem_fallen.1 m)) (by
    rw [nothing, down_succ le_rfl]; exact (card_le_card (down_mono (by omega))).trans fit.few))).mono ?_)
  rintro ⟨y, k, _⟩ ⟨⟨c, rfl, f, e⟩, ek⟩
  have hc : fallen T N F c = p.down N 21 := by rw [f.fallen, nothing, down_succ le_rfl]
  have quiet : Quiet c.log := f.quiet fun _ m => absurd m List.not_mem_nil
  have view : y.view = p.view T N 22 := congrArg Board.view e
  have knows : p.Knows T (p.down N 21) (p.run T N false (p.level N 22)).given y := by
    rw [given_early (by omega), show y = _ from e, ← down_succ le_rfl]
    exact Knows.fall (s := .start p.ρ.f p.ρ.x p.ρ.K) (C := p.down N 20) ⟨fun j => iff_of_false nofun (by rw [mem_down]; omega), nofun⟩ fit.coins
      fun j m => (zero j (down_succ (p := p) (ι := 20) le_rfl ▸ mem_union_right _ m)).symm
  have tr : Tracks T N p k (p.level N 22) (p.down N 21) := by
    rw [show k = _ from ek]
    refine ⟨hc, rfl, rfl, fun j _ => ?_⟩
    rw [show p.level N 22 j = 22 by unfold level last; split_ifs <;> omega]
    exact ⟨rfl, rfl⟩
  refine sure_serve_bind.2 (show Sure g (Prog.serve _ _ (k, true, ω, { Run.start p.ρ.f p.ρ.x p.ρ.K with
    held := handed N (fallen T N F c) (mixed (fallen T N F c) 0 u) p.ρ.d.whole, round := fun _ => 22 }, c, [])) _ from ?_)
  rw [hc, start]
  clear e f ek
  refine sure_serve_bind.2 ((sure_turn (κ := 21) fit le_rfl (by omega) hc view knows tr (by omega) fun y' _ _ _ => ?_).mono ?_)
  · exact ⟨fun _ => moves_pure rfl, fun j m => ⟨plain _ (by omega) _ _ _ fun _ => rfl, pass 22 le_rfl (by omega) _ j m _ nofun⟩⟩
  clear hc view knows tr
  rintro ⟨y, _⟩ ⟨c, k, rfl, f, hc, view, said, knows, tr⟩
  replace quiet := f.quiet quiet
  rw [given_same (b' := false) (by omega)] at knows
  refine sure_serve_bind.2 ((sure_turn (κ := 22) fit (by omega) (by omega) hc view knows tr (fun _ => said) fun y' _ k e => ?_).mono ?_)
  · have tot : y'.total = (p.ρ.came T N ∅, p.ρ.P.coin 0, 0, 0) := (tot (by omega) (by omega) (e le_rfl)).trans (coin 0 ▸ rfl)
    simp only [tot]
    refine ⟨fun _ => ⟨_, rfl, ?_⟩, fun j m => ⟨fun s a b => ?_, pass 23 (by omega) (by omega) _ j m _ nofun⟩⟩
    · show _ = _
      rw [show still g (.inl (.expandA ((p.ρ.P.coin 0).bytes 10))) = _ from gives.a,
        show still g (.inl (.halvesSk ((p.ρ.P.coin 0).bytes 12))) = _ from gives.sk,
        show still g (.inl (.halvesOk ((p.ρ.P.coin 0).bytes 12))) = _ from gives.ok]
      rfl
    · rw [given_early le_rfl] at k
      refine congrArg (fun x => ({ s with given := update s.given j x } : Run)) ?_
      rw [a, b rfl]
      refine congrArg _ (funext fun i => ite_congr rfl (fun o => ?_) fun _ => rfl)
      exact (seen_elim k 0 _ _ (fun i x e => (k.facts i x e).2.2.2 j (mem_honest.1 m).2) i).trans (if_pos o)
  clear hc view knows said f tr
  rintro ⟨y, _⟩ ⟨c, k, rfl, f, hc, view, said, knows, tr⟩
  replace quiet := f.quiet quiet
  have noted : p.Knows T (p.down N 23) (p.run T N false (p.level N 24)).given (y.noted T N) := by
    obtain ⟨m, a, b⟩ := said.parts
    have := knows_noted (y := { y with said := m }) fit.room ⟨knows.some, knows.facts⟩ a
    simp only [Board.noted, ← fun j => (b j).2.2.2] at this
    exact ⟨this.some, this.facts⟩
  refine sure_serve_bind.2 ((sure_turn (κ := 23) (y := y.noted T N) fit (by omega) (by omega) hc view noted tr (fun _ => said) fun y' _ k e => ?_).mono ?_)
  · obtain ⟨m, a, b⟩ := (e (by omega)).parts
    have rows := sum_uploads fit.room rfl fun j => (a j).rows
    simp only [fun j => (b j).1, ← Prod.fst_sum, ← Prod.snd_sum, rows]
    refine ⟨fun _ => ⟨_, rfl, ?_⟩, fun j m => ⟨fun s _ _ => ?_, pass 24 (by omega) (by omega) _ j m _ nofun⟩⟩
    · show _ = _
      rw [← add_zero (Prod.snd _), ← δ]; rfl
    refine congrArg (fun x => ({ s with extra := update s.extra j x } : Run)) (sum_congr rfl fun i a => ?_)
    have lt := (mem_filter.1 a).2
    have level := level_dealt (p := p) (j := i) (ι := 24) le_rfl (lt.trans_le fit.room)
    rcases e : y'.seen i with _ | x
    · exact (if_neg fun b => by simpa [e] using (k.some i).2 (down_mono (by omega) b)).symm
    rw [Option.elim_some, k.dealing e lt, (k.facts i x e).2.2.1]
    split_ifs with b
    · exact congrArg (fun x : Party → Point => _ - x j) (if_neg fun c => level.1 c b)
    · exact sub_eq_zero.2 (congrFun ((if_pos (level.2 b)).trans (dealt_eq lt)).symm j)
  clear hc view knows said f tr noted
  rintro ⟨y, _⟩ ⟨c, k, rfl, f, hc, view, said, knows, tr⟩
  replace quiet := f.quiet quiet
  rw [given_same (b' := false) (by omega)] at knows
  refine sure_serve_bind.2 ((sure_turn (κ := 24) fit (by omega) (by omega) hc view knows tr (fun _ => said) fun y' _ k e => ?_).mono ?_)
  · have tot : y'.total.2.1 = p.ρ.P.coin 1 := (congrArg (·.2.1) (tot (by omega) (by omega) (e (by omega)))).trans (coin 1)
    simp only [tot]
    refine ⟨fun _ => ⟨_, rfl, ?_⟩, fun j m => ⟨plain _ (by omega) _ _ _ fun _ => rfl, pass 25 (by omega) (by omega) _ j m _ nofun⟩⟩
    show _ = _
    rw [gives.bits]; rfl
  clear hc view knows said f tr
  rintro ⟨y, _⟩ ⟨c, k, rfl, f, hc, view, said, knows, tr⟩
  replace quiet := f.quiet quiet
  rw [given_same (b' := false) (by omega)] at knows
  refine sure_serve_bind.2 ((sure_turn (κ := 25) fit (by omega) (by omega) hc view knows tr (fun _ => said) fun y' _ k e => ?_).mono ?_)
  · obtain ⟨m, a, b⟩ := (e (by omega)).parts
    simp only [tot (by omega) (by omega) (e (by omega)), fun j => (b j).2.1, sum_uploads fit.room rfl fun j => (a j).shown]
    refine ⟨fun _ => ⟨_, rfl, ?_⟩, fun j m => ⟨plain _ (by omega) _ _ _ fun _ => rfl, pass 26 (by omega) (by omega) _ j m _ nofun⟩⟩
    show _ = _
    simp only [View.share, one_smul]; rfl
  clear hc view knows said f tr
  rintro ⟨y, _⟩ ⟨c, k, rfl, f, hc, view, said, knows, tr⟩
  replace quiet := f.quiet quiet
  rw [given_same (b' := false) (by omega)] at knows
  refine sure_serve_bind.2 ((sure_turn (κ := 26) fit (by omega) (by omega) hc view knows tr (fun _ => said) fun y' _ k e => ?_).mono ?_)
  · have tot : y'.total.2.1 = p.ρ.P.coin 2 := (congrArg (·.2.1) (tot (by omega) (by omega) (e (by omega)))).trans (coin 2)
    simp only [tot]
    refine ⟨fun _ => ⟨_, rfl, ?_⟩, fun j m => ⟨plain _ (by omega) _ _ _ fun _ => rfl, pass 27 (by omega) (by omega) _ j m _ nofun⟩⟩
    show _ = _
    rw [gives.weights]; rfl
  clear hc view knows said f tr
  rintro ⟨y, _⟩ ⟨c, k, rfl, f, hc, view, said, knows, tr⟩
  replace quiet := f.quiet quiet
  rw [given_same (b' := false) (by omega)] at knows
  refine sure_serve_bind.2 ((sure_turn (κ := 27) fit (by omega) (by omega) hc view knows tr (fun _ => said) fun y' a k e => ?_).mono ?_)
  · simp only [tot (by omega) (by omega) (e (by omega))]
    refine ⟨fun _ => ⟨_, rfl, ?_⟩, fun j m => ⟨plain _ (by omega) _ _ _ fun _ => rfl, pass 28 (by omega) (by omega) _ j m _ nofun⟩⟩
    show _ = _
    rw [← same (p.view T N 28) fun d => _]
    simp only [View.share, one_smul]; rfl
  clear hc view knows said f tr
  rintro ⟨y, _⟩ ⟨c, k, rfl, f, hc, view, said, knows, tr⟩
  replace quiet := f.quiet quiet
  rw [given_same (b' := false) (by omega)] at knows
  refine sure_serve_bind.2 ((sure_turn (κ := 28) fit (by omega) (by omega) hc view knows tr (fun _ => said) fun y' _ k e => ?_).mono ?_)
  · have tot : y'.total.2.1 = p.ρ.P.coin 3 := (congrArg (·.2.1) (tot (by omega) (by omega) (e (by omega)))).trans (coin 3)
    obtain ⟨m, a, b⟩ := (e (by omega)).parts
    have lists : (fun j => (y'.said j).list) = p.ρ.lists (p.ρ.v29 T N ∅) (p.ρ.listed T N ∅) := by
      rw [lists]
      funext j
      unfold Path.listed
      dsimp only
      rw [(b j).2.2.1, (a j).list, if_neg (notMem_empty j), none, Pi.zero_apply, add_zero, point_eq fit.room]
      exact if_congr (and_iff_right rfl) rfl rfl
    simp only [tot, lists]
    refine ⟨fun _ => ⟨_, rfl, ?_⟩, fun j m => ⟨plain _ (by omega) _ _ _ fun _ => rfl, pass 29 (by omega) (by omega) _ j m _ nofun⟩⟩
    show _ = _
    rw [gives.factors]; rfl
  clear hc view knows said f tr
  rintro ⟨y, _⟩ ⟨c, k, rfl, f, hc, view, said, knows, tr⟩
  replace quiet := f.quiet quiet
  rw [given_same (b' := false) (by omega)] at knows
  refine sure_serve_bind.2 ((sure_turn (κ := 29) fit (by omega) (by omega) hc view knows tr (fun _ => said) fun y' a k _ => ?_).mono ?_)
  · have values : (fun j => (y'.seen j).elim 0 fun x => y'.view.check x.1.held +
        (if j ∈ p.down N 30 then pads T N U p 30 j else 0).2.2.2) = p.c := by
      rw [values, a, show y.view = _ from view]
      refine funext fun j => (seen_elim k 0 (fun j x => (p.view T N 30).check x.1.held + (if j ∈ p.down N 30 then pads T N U p 30 j else 0).2.2.2)
        (fun j => (p.view T N 30).check (p.H j) + (pads T N U p 30 j).2.2.2) (fun i x e => ?_) j)
      rw [(k.facts i x e).2.1, if_pos ((k.some i).1 (by rw [e]; rfl))]
    have names : y'.standing N = p.O := by
      rw [set]; ext j
      simp only [Board.standing, mem_filter, mem_univ, true_and, mem_honest, ← k.some, Option.not_isSome_iff_eq_none]
    simp only [values, names]
    exact ⟨fun _ => moves_pure rfl, fun j m => ⟨fun _ _ _ => rfl, pass 30 (by omega) (by omega) _ j m _ fun _ => rfl⟩⟩
  clear hc view knows said f tr
  rintro ⟨y, _⟩ ⟨c, k, rfl, f, hc, view, said, knows, tr⟩
  replace quiet := f.quiet quiet
  rw [given_same (b' := false) (by omega)] at knows
  refine sure_serve_bind.2 ((sure_store fit some hc view knows tr said fun b j m O => pass 31 (by omega) le_rfl b j m O nofun).mono ?_)
  clear hc view knows f tr said
  rintro ⟨y, k, _⟩ ⟨c, rfl, sync, hc, still, pub, states, view, knows⟩
  rw [given_same (b' := true) (by omega), ← state_given (U := U)] at knows
  refine (sure_up (fall_quiet ..) (sync.trans hc.symm) (sure_due (κ := 31) fit (by omega) le_rfl state_held hc knows)).mono ?_
  rintro ⟨z, k', _⟩ ⟨⟨c', rfl, f, hc', knows', e⟩, ek⟩
  rw [state_given] at knows'
  exact ⟨c', rfl, (congrArg Pads.Cover.fallen ek).trans hc', hc', f.quiet (still quiet), f.pub.trans pub, f.state ▸ states,
    (congrArg Board.view e).trans view, knows'⟩
end Graupel.Adaptive.Keygen.Control.Padding
