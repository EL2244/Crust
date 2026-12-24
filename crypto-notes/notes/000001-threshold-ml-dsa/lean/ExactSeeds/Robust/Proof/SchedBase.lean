import ExactSeeds.Robust.Proof.SchedTask
/-! One round of a path, the order of rounds, and the rounds that lie before a view. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Sched
open Classical Finset Function Common Engine Relation Setup
open Shares (Rg Seat Place Product Wire)
open SeedEngine (Meets)
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g g' : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}
  {w : List Reply} {r : Request X.Γ} {l : List (Refusal X.Γ)} {s : Step}

/-! ## One round -/

/-- The reply of a step that takes no round. -/
def skipOf (u : X.G.Sight) : Step → List Reply
  | .levels .. => if ∀ c, ¬ Fold u c then [.tick] else []
  | _ => []
/-- The number of the last round inside a step. -/
def lastOf (u : X.G.Sight) : Step → ℕ
  | .shift _ => if u.full then 0 else 1
  | .levels .. => u.levels
  | _ => 0
theorem skipOf_eq (h : v.task = u.task) : skipOf v = skipOf u := by funext s; cases s <;> simp only [skipOf, fold_eq h]
theorem lastOf_eq (h : v.task = u.task) : lastOf v = lastOf u := by
  funext s; cases s <;> simp only [lastOf, (task_eq h).2.2.1, (task_eq h).2.2.2.2.2.2]
theorem skips_eq : u.skips X.t = skipOf u (u.step X.t) := by
  unfold Sight.skips
  simp only [folding_folds]
  generalize u.step X.t = s
  cases s <;> simp [skipOf]
theorem next_task : (X.next u e y).task = u.task := rfl
theorem next_key : (X.next u e y).key = u.key := rfl
theorem next_sub : (X.next u e y).sub = if u.Ends X.t then 0 else u.sub + 1 := rfl
theorem next_got : ((X.next u e y).seen a).got = (u.seen a).got + e.on a := rfl
theorem next_z : ((X.next u e y).seen a).z c g = if u.level X.t c = some (a, g) then (y.2 c).2 else (u.seen a).z c g := rfl
theorem next_wt : ((X.next u e y).seen a).wt c =
    if (X.next u e y).level X.t c = some (a, 0) then (y.2 c).1 else (u.seen a).wt c := by
  have : ∀ {v v' : X.G.Sight}, v.task = v'.task → v.clock X.t = v'.clock X.t → v.level X.t c = v'.level X.t c := fun h q =>
    Option.ext fun ⟨b, n⟩ => by simp only [level_iff, fold_eq h, blocks_eq h, q, (task_eq h).2.2.2.2.2.2]
  exact if_congr (Eq.congr_left (this (by rfl) (by rfl))) rfl rfl
theorem arm_gate {Γ : Profile} {G : Engine Γ} {t} {u : G.Sight} {y} : ((u.arm t y).seen a).gate = match (u.arm t y).step t, u.task with
    | .low a' g, .run r _ => if a = a' then r.gates.getD g default else (u.seen a).gate
    | _, _ => (u.seen a).gate := rfl
/-- A party notes the gate as it enters Low, and keeps it in all other rounds. -/
theorem next_gate (q : u.key = .inl r) (s : (X.next u e y).step X.t = .low a g) : ((X.next u e y).seen a).gate = r.gates.getD g default := by
  obtain ⟨l, q⟩ := key_inl.1 q
  have {v : X.G.Sight} (q : v.task = .run r l) (s : (v.arm X.t y).step X.t = .low a g) :
      ((v.arm X.t y).seen a).gate = r.gates.getD g default := by
    rw [arm_gate, s, q]
    exact if_pos rfl
  exact this q s
theorem next_gate_old (s : ∀ g, (X.next u e y).step X.t ≠ .low a g) : ((X.next u e y).seen a).gate = (u.seen a).gate := by
  refine arm_gate.trans ?_
  split
  · rename_i m _
    exact if_neg fun n => s _ (by subst n; exact m)
  · rfl
theorem next_doubt : ((X.next u e y).seen a).doubt = match (X.next u e y).step X.t with
    | .band a' _ D => if a = a' then D else (u.seen a).doubt
    | _ => (u.seen a).doubt := rfl
theorem next_chal (q : u.au = false) : (((X.next u e y).seen a).ct, ((X.next u e y).seen a).c) = X.ch u e a := by
  change ((if u.au then _ else X.ch u e a).1, (if u.au then _ else X.ch u e a).2) = _
  rw [q]; rfl
theorem next_c_audit (q : u.au = true) : ((X.next u e y).seen a).c = (u.seen a).c := by
  change (if u.au then _ else X.ch u e a).2 = _
  rw [q]; rfl
theorem next_split : (X.next u e y).view = (if u.Ends X.t then u.view ++ [u.said X.t e] else u.view) ++
    skipOf u (stepOn (X.next u e y) (if u.Ends X.t then u.view ++ [u.said X.t e] else u.view)) := congrArg (_ ++ ·) skips_eq
theorem next_view : (X.next u e y).view = u.view ++ u.replies X.t e (X.ch u e) := by
  have : (u.took X.t e (X.ch u e)).skips X.t =
    skipOf u (stepOn (X.next u e y) (if u.Ends X.t then u.view ++ [u.said X.t e] else u.view)) := skips_eq
  rw [next_split, Sight.replies, this]
  split_ifs <;> simp
/-- A round that ends its step adds the reply, and that of a step that takes no round. -/
theorem moves (n : u.Ends X.t) : (X.next u e y).view =
    u.view ++ [u.said X.t e] ++ skipOf u (stepOn (X.next u e y) (u.view ++ [u.said X.t e])) := by rw [next_split, if_pos n]
theorem moves_not (n : ¬ u.Ends X.t) : (X.next u e y).view = u.view ++ skipOf u (stepOn (X.next u e y) u.view) := by
  rw [next_split, if_neg n]
/-- A reply that a party takes is zero off the places of its round. -/
theorem on_zero (t : X.Takes u e y) (n : ¬ u.Holds X.t a z) : e.on a z = 0 := by
  unfold Msg.on
  split
  · rw [← t.2.1]; exact if_neg n
  · rfl

/-! ## What a path keeps -/

theorem after_task (h : X.After u v) : v.task = u.task := by
  induction h with
  | refl => rfl
  | tail _ s ih => obtain ⟨e, y, -, rfl⟩ := s; exact ih
theorem after_key (h : X.After u v) : v.key = u.key := (task_eq (after_task h)).1
theorem after_au (h : X.After u v) : v.au = u.au := (task_eq (after_task h)).2.2.2.2.1
theorem after_names (h : X.After u v) (a : ℕ) : (v.seen a).name = (u.seen a).name ∧ (v.seen a).kept = (u.seen a).kept ∧
    (v.seen a).fresh = (u.seen a).fresh ∧ (v.seen a).tag = (u.seen a).tag ∧ (v.seen a).lay = (u.seen a).lay ∧
    (v.seen a).slot = (u.seen a).slot := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | tail _ s ih => obtain ⟨e, y, -, rfl⟩ := s; exact ih
theorem after_lay (h : X.After u v) (a : ℕ) : (v.seen a).lay = (u.seen a).lay := (after_names h a).2.2.2.2.1
theorem after_view (h : X.After u v) : u.view <+: v.view := by
  induction h with
  | refl => rfl
  | tail _ s ih => obtain ⟨e, y, -, rfl⟩ := s; rw [next_view]; exact ih.trans (List.prefix_append _ _)
theorem grown_after (h : X.Grown u) (p : X.After u v) : X.Grown v := let ⟨u₀, f, q⟩ := h; ⟨u₀, f, q.trans p⟩
theorem grown_next (h : X.Grown u) (t : X.Takes u e y) : X.Grown (X.next u e y) := grown_after h (.single ⟨e, y, t, rfl⟩)
theorem grown_of (h : X.First u₀) (p : X.After u₀ u) : X.Grown u := ⟨u₀, h, p⟩
theorem grown_open (h : X.Opening u₀) (p : X.After u₀ u) : X.Grown u := ⟨u₀, .inl h, p⟩
theorem grown_ind {I : X.G.Sight → Prop} (h : X.Grown u) (first : ∀ u, X.First u → I u)
    (next : ∀ u e y, X.Grown u → X.Takes u e y → I u → I (X.next u e y)) : I u := by
  obtain ⟨u₀, f, p⟩ := h
  induction p with
  | refl => exact first _ f
  | tail p s ih => obtain ⟨e, y, t, rfl⟩ := s; exact next _ e y ⟨_, f, p⟩ t ih
theorem first_run (h : X.First u) (q : u.au = false) : X.Opening u := h.resolve_right fun ⟨_, _, _, e, _⟩ => by rw [e] at q; cases q
theorem open_run (h : X.Opening u) : ∃ r, u.key = .inl r ∧ r.attempts.length ≤ X.G.most ∧ r.attempts.Nodup :=
  let ⟨_, r, _, a, b, e⟩ := h; ⟨r, by rw [e]; rfl, a, b⟩
theorem open_view (h : X.Opening u) : u.view = [] := by obtain ⟨m, r, l, -, -, e⟩ := h; rw [e]; rfl
theorem open_got (h : X.Opening u) : (u.seen a).got = 0 := by obtain ⟨m, r, l, -, -, e⟩ := h; rw [e]; rfl
theorem step_nil (q : u.key = .inl r) (h : u.view = []) : u.step X.t = .top := (step_run q).trans (step_top.2 h)
theorem ends_nil (q : u.key = .inl r) (h : u.view = []) : u.Ends X.t := by unfold Sight.Ends; rw [step_nil q h]; trivial
theorem first_view (h : X.First u) : u.view = skipOf u (stepOn u []) := by
  rcases h with h | ⟨z, zs, g, rfl, -⟩
  · obtain ⟨r, q, -⟩ := open_run h
    rw [on_run q, open_view h]; rfl
  · exact (List.nil_append _).trans skips_eq
theorem first_sub (h : X.First u) : u.sub = 0 := by rcases h with ⟨m, r, l, -, -, e⟩ | ⟨z, zs, g, e, -⟩ <;> rw [e] <;> rfl
theorem chal (h : X.Grown u) (q : u.key = .inl r) (a : ℕ) : ((u.seen a).ct, (u.seen a).c) = chalOf X.H X.pk r u.view.head? a := by
  refine grown_ind (I := fun u => u.key = .inl r → ((u.seen a).ct, (u.seen a).c) = chalOf X.H X.pk r u.view.head? a) h ?_ ?_ q
  · intro u f q
    obtain ⟨m, r', l, -, -, e⟩ := first_run f (run_au q)
    rw [e]; rfl
  · intro u e y _ _ _ (q : u.key = .inl r)
    rw [next_chal (run_au q), Setup.ch, q]
    change chalOf X.H X.pk r (u.view ++ [u.said X.t e]).head? a = _
    congr 1
    by_cases n : u.view = []
    · rw [moves (ends_nil q n), n]; rfl
    · rw [next_view, List.head?_append_of_ne_nil _ n, List.head?_append_of_ne_nil _ n]
/-- The challenges stay once Top has its reply, and in an audit. -/
theorem after_c (h : X.Grown u) (p : X.After u v) (n : u.au = true ∨ u.view ≠ []) (a : ℕ) : (v.seen a).c = (u.seen a).c := by
  rcases q : u.key with r | l
  · have n := n.resolve_left (by simp [run_au q])
    have := (chal (grown_after h p) ((after_key p).trans q) a).trans (by
      obtain ⟨t, ht⟩ := after_view p
      rw [← ht, List.head?_append_of_ne_nil _ n, ← chal h q a] : _ = ((u.seen a).ct, (u.seen a).c))
    exact congrArg Prod.snd this
  · induction p with
    | refl => rfl
    | tail p s ih => obtain ⟨e, y, -, rfl⟩ := s; rw [next_c_audit ((after_au p).trans (audit_au q)), ih]
theorem stepOn_after (h : X.Grown u) (p : X.After u v) (q : w <+: u.view) : stepOn v w = stepOn u w := by
  rcases k : u.key with r | l
  · rw [on_run k, on_run ((after_key p).trans k)]
    by_cases n : u.view = []
    · obtain rfl : w = [] := by simpa [n] using q
      rfl
    · congr 1
      funext a
      simp only [Sight.hints, after_c h p (.inr n)]
  · rw [on_audit k, on_audit ((after_key p).trans k)]
/-- All steps of a path are read under the challenges of its last view. -/
theorem step_on (h : X.Grown u) (p : X.After u v) : u.step X.t = stepOn v u.view := (stepOn_after h p List.prefix_rfl).symm

/-! ## Rounds inside a step -/

theorem step_tick {E} (h : r.step E w = .levels a g) : r.step E (w ++ [.tick]) = .commit .first a g := by
  obtain ⟨c, w1, A⟩ := step_levels h
  exact A.step (.commit c)
theorem on_tick (h : stepOn v w = .levels a g) : stepOn v (w ++ [.tick]) = .commit .first a g := by
  rcases q : v.key with r | l
  · rw [on_run q] at h ⊢; exact step_tick h
  · rw [on_audit q] at h ⊢
    obtain ⟨rfl, rfl, rfl⟩ := audit_levels.1 h; rfl
theorem skip_cases (s : Step) : skipOf u s = [] ∨ ((∀ c, ¬ Fold u c) ∧ skipOf u s = [.tick] ∧ ∃ a g, s = .levels a g) := by
  cases s <;> simp [skipOf]
  tauto
theorem skip_skip : skipOf u (stepOn v (w ++ skipOf u (stepOn v w))) = [] := by
  rcases skip_cases (u := u) (stepOn v w) with h | ⟨-, h, a, g, s⟩ <;> rw [h]
  · rw [List.append_nil, h]
  · rw [on_tick s]; rfl
theorem skips (h : X.Grown u) : skipOf u (u.step X.t) = [] := by
  refine grown_ind (I := fun u => skipOf u (u.step X.t) = []) h (fun u f => ?_) fun u e y _ _ _ => ?_
  · rw [← stepOn_self, first_view f]; exact skip_skip (w := [])
  · rw [← stepOn_self, next_split]; exact skip_skip
/-- A view of a path stands at the levels only if its test folds. -/
theorem levels_fold (h : X.Grown u) (s : u.step X.t = .levels a g) : ∃ c, Fold u c := by simpa [s, skipOf] using skips h
/-- A round that does not end its step keeps the replies and the step. -/
theorem stays (h : X.Grown u) (t : X.Takes u e y) (n : ¬ u.Ends X.t) :
    (X.next u e y).view = u.view ∧ (X.next u e y).step X.t = u.step X.t := by
  have s := step_on h (.single ⟨e, y, t, rfl⟩)
  have : (X.next u e y).view = u.view := by rw [moves_not n, ← s, skips h, List.append_nil]
  exact ⟨this, by rw [← stepOn_self, this, s]⟩
theorem ends_iff (l : u.sub ≤ lastOf u (u.step X.t)) : u.Ends X.t ↔ u.sub = lastOf u (u.step X.t) := by
  unfold Sight.Ends
  generalize u.step X.t = s at l
  cases s <;> simp only [lastOf] at l ⊢ <;> try (simp; omega)
  cases h : u.full <;> simp [h] at l ⊢
  exact l
theorem sub_le (h : X.Grown u) : u.sub ≤ lastOf u (u.step X.t) := by
  refine grown_ind (I := fun u => u.sub ≤ lastOf u (u.step X.t)) h (fun u f => ?_) fun u e y G t ih => ?_
  · rw [first_sub f]; exact Nat.zero_le _
  · rw [next_sub]
    split_ifs with n
    · exact Nat.zero_le _
    · rw [(stays G t n).2, lastOf_eq next_task]
      have := (ends_iff ih).not.1 n
      omega
theorem ends (h : X.Grown u) : u.Ends X.t ↔ u.sub = lastOf u (u.step X.t) := ends_iff (sub_le h)
theorem sub_zero (h : X.Grown u) (e : u.step X.t = s) (n : lastOf u s = 0) : u.sub = 0 := by
  have := sub_le h
  rw [e, n] at this
  omega

/-! ## The order of rounds -/

/-- Along a path the replies grow, or they stay and the round inside the step rises. -/
theorem rises (p : TransGen X.Follows u v) : u.view.length < v.view.length ∨ (u.view = v.view ∧ u.sub < v.sub) := by
  have one {u v : X.G.Sight} (s : X.Follows u v) : u.view.length < v.view.length ∨ (u.view = v.view ∧ u.sub < v.sub) := by
    obtain ⟨e, y, -, rfl⟩ := s
    by_cases n : u.Ends X.t
    · left; rw [moves n]; simp
    · rw [next_sub, if_neg n, moves_not n]
      rcases skipOf u (stepOn (X.next u e y) u.view) with _ | _ <;> simp
  induction p with
  | single s => exact one s
  | tail _ s ih =>
    rcases ih with i | ⟨i, i'⟩ <;> rcases one s with j | ⟨j, j'⟩
    · exact .inl (i.trans j)
    · exact .inl (j ▸ i)
    · exact .inl (i ▸ j)
    · exact .inr ⟨i.trans j, i'.trans j'⟩
theorem same (p : X.After u v) (l : v.view.length ≤ u.view.length) (s : v.sub ≤ u.sub) : u = v := by
  rcases reflTransGen_iff_eq_or_transGen.1 p with rfl | p
  · rfl
  · have := rises p
    omega
section Paths
variable {R : X.G.Sight → X.G.Sight → Prop} (ρ : ∀ u v, R u v → X.Follows u v)
include ρ
theorem after_of (p : ReflTransGen R u v) : X.After u v := by
  induction p with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail (ρ _ _ s)
/-- Each round of each step before a view lies on any path to it, but for the steps that take no round. -/
theorem reach_on (h : X.First u₀) (p : ReflTransGen R u₀ v) {s : ℕ} (q : w <+: v.view) (k : skipOf v (stepOn v w) = [])
    (l : s ≤ lastOf v (stepOn v w)) (lt : w.length < v.view.length ∨ s < v.sub) :
    ∃ u, ReflTransGen R u₀ u ∧ TransGen R u v ∧ u.view = w ∧ u.sub = s := by
  induction p with
  | refl =>
    have lt := lt.resolve_right (by simp [first_sub h])
    rw [first_view h] at lt
    obtain rfl : w = [] := by
      rcases skip_cases (u := u₀) (stepOn u₀ []) with j | ⟨-, j, -⟩ <;> simp_all
    simp [k] at lt
  | @tail u _ p f' ih =>
    have f := ρ _ _ f'
    obtain ⟨e, y, t, rfl⟩ := id f
    have G := grown_of h (after_of ρ p)
    rw [skipOf_eq next_task] at k
    rw [lastOf_eq next_task] at l
    have back (q : w <+: u.view) (lt : w.length < u.view.length ∨ s ≤ u.sub) :
        ∃ u', ReflTransGen R u₀ u' ∧ TransGen R u' (X.next u e y) ∧ u'.view = w ∧ u'.sub = s := by
      by_cases c : w.length < u.view.length ∨ s < u.sub
      · rw [stepOn_after G (.single f) q] at k l
        obtain ⟨u', a, b, c⟩ := ih q k l c
        exact ⟨u', a, b.tail f', c⟩
      · have := q.length_le
        exact ⟨u, p, .single f', (q.eq_of_length (by omega)).symm, by omega⟩
    by_cases n : u.Ends X.t
    · rw [next_sub, if_pos n] at lt
      have lt := lt.resolve_right (by omega)
      by_cases c : w.length ≤ u.view.length
      · have q' := List.prefix_of_prefix_length_le q (after_view (.single f)) c
        refine back q' (c.lt_or_eq.imp_right fun c => ?_)
        obtain rfl := q'.eq_of_length c
        rwa [← step_on G (.single f), ← (ends G).1 n] at l
      · have m := moves (e := e) (y := y) n
        have c' : w.length = (u.view ++ [u.said X.t e]).length := by
          rw [m] at lt
          rcases skip_cases (u := u) (stepOn (X.next u e y) (u.view ++ [u.said X.t e])) with j | ⟨-, j, -⟩ <;>
            rw [j] at lt <;> simp at lt ⊢ <;> omega
        obtain rfl := prefix_eq_of_length q (m ▸ List.prefix_append _ _) c'
        rw [k, List.append_nil] at m
        rw [m] at lt; omega
    · rw [next_sub, if_neg n, (stays G t n).1] at lt
      rw [(stays G t n).1] at q
      exact back q (by omega)
end Paths
theorem reach (h : X.First u₀) (p : X.After u₀ v) {s : ℕ} (q : w <+: v.view) (k : skipOf v (stepOn v w) = [])
    (l : s ≤ lastOf v (stepOn v w)) (lt : w.length < v.view.length ∨ s < v.sub) :
    ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.view = w ∧ u.sub = s ∧ u.step X.t = stepOn v w :=
  let ⟨u, a, b, c, d⟩ := reach_on (fun _ _ => id) h p q k l lt
  ⟨u, a, b, c, d, c ▸ step_on (grown_of h a) b.to_reflTransGen⟩
/-- A path of one or more rounds begins with a reply that its first view takes. -/
theorem opens (p : TransGen X.Follows u v) : ∃ e y, X.Takes u e y ∧ X.After (X.next u e y) v := by
  obtain ⟨_, ⟨e, y, t, rfl⟩, q⟩ := TransGen.head'_iff.1 p
  exact ⟨e, y, t, q⟩
/-- An attempt with no mark at a view has none at the views before it. -/
theorem active_back (p : X.After u v) (q : v.Active a) : u.Active a := by
  obtain ⟨r, l, k, n, q⟩ := q
  refine ⟨r, l, (after_task p).symm.trans k, n, fun φ h => q φ ?_⟩
  obtain ⟨t, ht⟩ := after_view p
  rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
/-- A place that stands before a view stands on each path to it. -/
theorem on_path {R : X.G.Sight → X.G.Sight → Prop} (r : ∀ u v, R u v → X.Follows u v) (h : X.First u₀) (p : ReflTransGen R u₀ v)
    (l : X.After u₀ u) (l' : TransGen X.Follows u v) (q : u.Holds X.t a z) :
    ∃ u', ReflTransGen R u₀ u' ∧ TransGen R u' v ∧ u'.Holds X.t a z := by
  have G := grown_of h l
  have A := l'.to_reflTransGen
  have s := step_on G A
  obtain ⟨u', b, c, d, f⟩ := reach_on r h p (after_view A) (s ▸ skipOf_eq (after_task A) ▸ skips G)
    (s ▸ lastOf_eq (after_task A) ▸ sub_le G) ((rises l').imp_right And.right)
  have b' := after_of r b
  refine ⟨u', b, c, (holds_congr ((after_task b').trans (after_task l).symm) d f ?_
    fun a => (after_lay b' a).trans (after_lay l a).symm).2 q⟩
  rw [step_on (grown_of h b') (after_of r c.to_reflTransGen), d, s]
end ExactSeeds.Robust.Proof.Sched
