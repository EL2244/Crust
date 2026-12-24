import ExactSeeds.SlotRuns.Proof.InvDefs
/-! One round of a path, the order of rounds, and the rounds that lie before a view. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Sched
open Classical Finset Function Common Engine Relation Setup
open ExactSeeds.Proof hiding Holds Facts Shape.length
open SeedEngine (Meets)
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g g' : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}
  {w : List Reply}

/-! ## One round -/

/-- The replies of the steps that take no round. -/
def skipOf (Γ : Profile) : Step → List Reply
  | .levels .. => if Γ.fast then [.tick] else []
  | .verdict .early .. => [.pass]
  | _ => []
/-- The number of the last round inside a step. -/
def lastOf {Γ : Profile} (G : Engine Γ) (one : Bool) : Step → ℕ
  | .shift _ => if Γ.fast then 0 else 1
  | .levels .. => G.levels one
  | _ => 0
/-- The step at the replies `w`, under the request and the challenges of the view `v`. -/
def stepOn (v : X.G.Sight) (w : List Reply) : Step := step X.Γ v.req (fun a => scale (v.seen a).c (low X.t)) w
theorem stepOn_self : stepOn u u.view = u.step X.t := rfl
theorem skips_eq : u.skips X.t = skipOf X.Γ (u.step X.t) := rfl
theorem next_req : (X.next u e y).req = u.req := rfl
theorem next_one : (X.next u e y).one = u.one := rfl
theorem next_sub : (X.next u e y).sub = if u.Ends X.t then 0 else u.sub + 1 := rfl
theorem next_got : ((X.next u e y).seen a).got = (u.seen a).got + e.on a := rfl
theorem next_z : ((X.next u e y).seen a).z c g = if u.level X.t c = some (a, g) then (y.2 c).2 else (u.seen a).z c g := rfl
theorem next_wt : ((X.next u e y).seen a).wt c =
    if (X.next u e y).level X.t c = some (a, 0) then (y.2 c).1 else (u.seen a).wt c := rfl
theorem next_gate : ((X.next u e y).seen a).gate = match (X.next u e y).step X.t with
    | .low a' g => if a = a' then u.req.gates.getD g default else (u.seen a).gate
    | _ => (u.seen a).gate := rfl
theorem next_doubt : ((X.next u e y).seen a).doubt = match (X.next u e y).step X.t with
    | .band a' _ D => if a = a' then D else (u.seen a).doubt
    | _ => (u.seen a).doubt := rfl
theorem next_view : (X.next u e y).view = u.view ++ u.replies X.t e (X.ch u e) := by
  change (if u.Ends X.t then u.view ++ [u.said X.t e] else u.view) ++ _ = u.view ++ ((if u.Ends X.t then [u.said X.t e] else []) ++ _)
  split_ifs <;> simp
/-- A round that ends its step adds the reply, and those of steps that take no round. -/
theorem moves (n : u.Ends X.t) : (X.next u e y).view =
    u.view ++ [u.said X.t e] ++ skipOf X.Γ (stepOn (X.next u e y) (u.view ++ [u.said X.t e])) := by
  change (if u.Ends X.t then u.view ++ [u.said X.t e] else u.view) ++
    skipOf X.Γ (stepOn (X.next u e y) (if u.Ends X.t then u.view ++ [u.said X.t e] else u.view)) = _
  rw [if_pos n]
theorem moves_not (n : ¬ u.Ends X.t) : (X.next u e y).view = u.view ++ skipOf X.Γ (stepOn (X.next u e y) u.view) := by
  change (if u.Ends X.t then u.view ++ [u.said X.t e] else u.view) ++
    skipOf X.Γ (stepOn (X.next u e y) (if u.Ends X.t then u.view ++ [u.said X.t e] else u.view)) = _
  rw [if_neg n]
/-- A reply that a party takes is zero off the places of its round. -/
theorem on_zero (t : X.Takes u e y) (n : ¬ u.Holds X.t a z) : e.on a z = 0 := by
  unfold Msg.on
  split
  · rw [← t.2.1]; exact if_neg n
  · rfl

/-! ## What a path keeps -/

theorem after_req (h : X.After u v) : v.req = u.req := by
  induction h with
  | refl => rfl
  | tail _ s ih => obtain ⟨e, y, -, rfl⟩ := s; exact ih
theorem after_one (h : X.After u v) : v.one = u.one := by simp only [Sight.one, after_req h]
theorem after_names (h : X.After u v) (a : ℕ) : (v.seen a).name = (u.seen a).name ∧ (v.seen a).kept = (u.seen a).kept ∧
    (v.seen a).fresh = (u.seen a).fresh ∧ (v.seen a).tag = (u.seen a).tag := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl, rfl⟩
  | tail _ s ih => obtain ⟨e, y, -, rfl⟩ := s; exact ih
theorem after_lay (h : X.After u v) (a : ℕ) : (v.seen a).lay = (u.seen a).lay := by
  induction h with
  | refl => rfl
  | tail _ s ih => obtain ⟨e, y, -, rfl⟩ := s; exact ih
theorem after_view (h : X.After u v) : u.view <+: v.view := by
  induction h with
  | refl => rfl
  | tail _ s ih => obtain ⟨e, y, -, rfl⟩ := s; rw [next_view]; exact ih.trans (List.prefix_append _ _)
theorem grown_after (h : X.Grown u) (p : X.After u v) : X.Grown v := let ⟨u₀, f, q⟩ := h; ⟨u₀, f, q.trans p⟩
theorem grown_next (h : X.Grown u) (t : X.Takes u e y) : X.Grown (X.next u e y) := grown_after h (.single ⟨e, y, t, rfl⟩)
theorem grown_of (h : X.First u₀) (p : X.After u₀ u) : X.Grown u := ⟨u₀, h, p⟩
theorem grown_ind {I : X.G.Sight → Prop} (h : X.Grown u) (first : ∀ u, X.First u → I u)
    (next : ∀ u e y, X.Grown u → X.Takes u e y → I u → I (X.next u e y)) : I u := by
  obtain ⟨u₀, f, p⟩ := h
  induction p with
  | refl => exact first _ f
  | tail p s ih => obtain ⟨e, y, t, rfl⟩ := s; exact next _ e y ⟨_, f, p⟩ t ih
theorem first_view (h : X.First u) : u.view = [] := by obtain ⟨-, -, m, e⟩ := h; rw [e]; rfl
theorem first_sub (h : X.First u) : u.sub = 0 := by obtain ⟨-, -, m, e⟩ := h; rw [e]; rfl
theorem first_got (h : X.First u) : (u.seen a).got = 0 := by obtain ⟨-, -, m, e⟩ := h; rw [e]; rfl
theorem step_nil (h : u.view = []) : u.step X.t = .top := step_top.2 h
theorem ends_nil (h : u.view = []) : u.Ends X.t := by unfold Sight.Ends; rw [step_nil h]; trivial
theorem chal (h : X.Grown u) (a : ℕ) : ((u.seen a).ct, (u.seen a).c) = chalOf X.Γ X.H X.pk u.req u.view.head? a := by
  refine grown_ind (I := fun u => ((u.seen a).ct, (u.seen a).c) = chalOf X.Γ X.H X.pk u.req u.view.head? a) h ?_ ?_
  · rintro u ⟨-, -, m, e⟩; rw [e]; rfl
  · intro u e y _ _ _
    change chalOf X.Γ X.H X.pk u.req (u.view ++ [u.said X.t e]).head? a = chalOf X.Γ X.H X.pk u.req _ a
    congr 1
    by_cases n : u.view = []
    · rw [moves (ends_nil n), n]; rfl
    · rw [next_view, List.head?_append_of_ne_nil _ n, List.head?_append_of_ne_nil _ n]
/-- The challenges stay once Top has its reply. -/
theorem after_c (h : X.Grown u) (p : X.After u v) (n : u.view ≠ []) (a : ℕ) : (v.seen a).c = (u.seen a).c := by
  have := (chal (grown_after h p) a).trans (by
    obtain ⟨t, ht⟩ := after_view p
    rw [after_req p, ← ht, List.head?_append_of_ne_nil _ n, ← chal h a] : _ = ((u.seen a).ct, (u.seen a).c))
  exact congrArg Prod.snd this
theorem stepOn_after (h : X.Grown u) (p : X.After u v) (q : w <+: u.view) : stepOn v w = stepOn u w := by
  by_cases n : u.view = []
  · obtain rfl : w = [] := by simpa [n] using q
    rfl
  · simp only [stepOn, after_req p, after_c h p n]
/-- All steps of a path are read under the challenges of its last view. -/
theorem step_on (h : X.Grown u) (p : X.After u v) : u.step X.t = stepOn v u.view := (stepOn_after h p List.prefix_rfl).symm

/-! ## Rounds inside a step -/

section Steps
variable {Γ : Profile} {r : RunReq Γ.N} {E : ℕ → Vec 6 ℤ}
theorem step_tick (h : step Γ r E w = .levels a g) : step Γ r E (w ++ [.tick]) = .verdict .first a g := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H with | levels c => simpa using A.step (.first c)
theorem step_pass (h : step Γ r E w = .verdict .early a g) : step Γ r E (w ++ [.pass]) = .low a g := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H with | early c => simpa [pre, c] using A.step (hd := pre (Γ.short r)) .low
theorem skip_cases (s : Step) : skipOf Γ s = [] ∨ (Γ.fast = true ∧ skipOf Γ s = [.tick] ∧ ∃ a g, s = .levels a g) ∨
    (skipOf Γ s = [.pass] ∧ ∃ a g, s = .verdict .early a g) := by
  rcases s with _ | _ | _ | _ | ⟨_ | _ | _ | _, _, _⟩ | _ | _ | _ | _ <;> simp [skipOf]
theorem skip_skip : skipOf Γ (step Γ r E (w ++ skipOf Γ (step Γ r E w))) = [] := by
  rcases skip_cases (Γ := Γ) (step Γ r E w) with h | ⟨-, h, a, g, s⟩ | ⟨h, a, g, s⟩ <;> rw [h]
  · rw [List.append_nil, h]
  · rw [step_tick s]; rfl
  · rw [step_pass s]; rfl
end Steps
theorem skips (h : X.Grown u) : skipOf X.Γ (u.step X.t) = [] := by
  refine grown_ind (I := fun u => skipOf X.Γ (u.step X.t) = []) h (fun u f => ?_) fun u e y _ _ _ => ?_
  · rw [step_nil (first_view f)]; rfl
  · rw [← stepOn_self]
    by_cases n : u.Ends X.t
    · rw [moves n]; exact skip_skip
    · rw [moves_not n]; exact skip_skip
/-- No view of a path waits for a Verdict that was sent beside Mark. -/
theorem not_early (h : X.Grown u) : u.step X.t ≠ .verdict .early a g := fun s => by simpa [s, skipOf] using skips h
/-- A view of a path stands at the levels only if check 1 folds. -/
theorem levels_slow (h : X.Grown u) (s : u.step X.t = .levels a g) : X.Γ.fast = false := by simpa [s, skipOf] using skips h
/-- A round that does not end its step keeps the replies and the step. -/
theorem stays (h : X.Grown u) (t : X.Takes u e y) (n : ¬ u.Ends X.t) :
    (X.next u e y).view = u.view ∧ (X.next u e y).step X.t = u.step X.t := by
  have s := step_on h (.single ⟨e, y, t, rfl⟩)
  have : (X.next u e y).view = u.view := by rw [moves_not n, ← s, skips h, List.append_nil]
  exact ⟨this, by rw [← stepOn_self, this, s]⟩
theorem ends_iff (l : u.sub ≤ lastOf X.G u.one (u.step X.t)) : u.Ends X.t ↔ u.sub = lastOf X.G u.one (u.step X.t) := by
  unfold Sight.Ends
  generalize u.step X.t = s at l
  cases s <;> simp only [lastOf] at l ⊢ <;> try (simp; omega)
  cases h : X.Γ.fast <;> simp [h] at l ⊢
  exact l
theorem sub_le (h : X.Grown u) : u.sub ≤ lastOf X.G u.one (u.step X.t) := by
  refine grown_ind (I := fun u => u.sub ≤ lastOf X.G u.one (u.step X.t)) h (fun u f => ?_) fun u e y G t ih => ?_
  · rw [first_sub f]; exact Nat.zero_le _
  · rw [next_sub]
    split_ifs with n
    · exact Nat.zero_le _
    · rw [(stays G t n).2, next_one]
      have := (ends_iff ih).not.1 n
      omega
theorem ends (h : X.Grown u) : u.Ends X.t ↔ u.sub = lastOf X.G u.one (u.step X.t) := ends_iff (sub_le h)

/-! ## The order of rounds -/

/-- Along a path the replies grow, or they stay and the round inside the step rises. -/
theorem rises (p : TransGen X.Follows u v) : u.view.length < v.view.length ∨ (u.view = v.view ∧ u.sub < v.sub) := by
  have one {u v : X.G.Sight} (s : X.Follows u v) : u.view.length < v.view.length ∨ (u.view = v.view ∧ u.sub < v.sub) := by
    obtain ⟨e, y, -, rfl⟩ := s
    by_cases n : u.Ends X.t
    · left; rw [moves n]; simp
    · rw [next_sub, if_neg n, moves_not n]
      rcases skipOf X.Γ (stepOn (X.next u e y) u.view) with _ | _ <;> simp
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
variable {R : X.G.Sight → X.G.Sight → Prop} (r : ∀ u v, R u v → X.Follows u v)
include r
theorem after_of (p : ReflTransGen R u v) : X.After u v := by
  induction p with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail (r _ _ s)
/-- Each round of each step before a view lies on any path to it, but for the steps that take no round. -/
theorem reach_on (h : X.First u₀) (p : ReflTransGen R u₀ v) {s : ℕ} (q : w <+: v.view) (k : skipOf X.Γ (stepOn v w) = [])
    (l : s ≤ lastOf X.G v.one (stepOn v w)) (lt : w.length < v.view.length ∨ s < v.sub) :
    ∃ u, ReflTransGen R u₀ u ∧ TransGen R u v ∧ u.view = w ∧ u.sub = s := by
  induction p with
  | refl => simp [first_view h, first_sub h] at lt
  | @tail u _ p f' ih =>
    have f := r _ _ f'
    obtain ⟨e, y, t, rfl⟩ := id f
    have G := grown_of h (after_of r p)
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
        rwa [← step_on G (.single f), next_one, ← (ends G).1 n] at l
      · have m := moves (e := e) (y := y) n
        have c' : w.length = (u.view ++ [u.said X.t e]).length := by
          rw [m] at lt
          rcases skip_cases (Γ := X.Γ) (stepOn (X.next u e y) (u.view ++ [u.said X.t e])) with j | ⟨-, j, -⟩ | ⟨j, -⟩ <;>
            rw [j] at lt <;> simp at lt ⊢ <;> omega
        obtain rfl := prefix_eq_of_length q (m ▸ List.prefix_append _ _) c'
        rw [k, List.append_nil] at m
        rw [m] at lt; omega
    · rw [next_sub, if_neg n, (stays G t n).1] at lt
      rw [(stays G t n).1] at q
      exact back q (by omega)
end Paths
theorem reach (h : X.First u₀) (p : X.After u₀ v) {s : ℕ} (q : w <+: v.view) (k : skipOf X.Γ (stepOn v w) = [])
    (l : s ≤ lastOf X.G v.one (stepOn v w)) (lt : w.length < v.view.length ∨ s < v.sub) :
    ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.view = w ∧ u.sub = s ∧ u.step X.t = stepOn v w :=
  let ⟨u, a, b, c, d⟩ := reach_on (fun _ _ => id) h p q k l lt
  ⟨u, a, b, c, d, c ▸ step_on (grown_of h a) b.to_reflTransGen⟩
/-- A path of one or more rounds begins with a reply that its first view takes. -/
theorem opens (p : TransGen X.Follows u v) : ∃ e y, X.Takes u e y ∧ X.After (X.next u e y) v := by
  obtain ⟨_, ⟨e, y, t, rfl⟩, q⟩ := TransGen.head'_iff.1 p
  exact ⟨e, y, t, q⟩
/-- What a round holds reads the request, the replies, the step and the round inside it. -/
theorem holds_congr (r : u.req = u'.req) (q : u.view = u'.view) (s : u.sub = u'.sub) (t : u.step X.t = u'.step X.t)
    (l : (u.seen a).lay = (u'.seen a).lay) : u.Holds X.t a z ↔ u'.Holds X.t a z := by
  have o : u.one = u'.one := by simp only [Sight.one, r]
  have k : u.clock X.t = u'.clock X.t := by simp only [Sight.clock, t, o, s]
  have n (c) : u.level X.t c = u'.level X.t c := by simp only [Sight.level, k, o]
  have b : u.Active a = u'.Active a := by simp only [Sight.Active, r, q]
  unfold Sight.Holds
  split <;> simp only [t, o, s, k, n, b, l]
/-- An attempt with no mark at a view has none at the views before it. -/
theorem active_back (p : X.After u v) (q : v.Active a) : u.Active a := by
  refine ⟨after_req p ▸ q.1, fun φ h => q.2 φ ?_⟩
  obtain ⟨t, ht⟩ := after_view p
  rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
/-- A place that stands before a view stands on each path to it. -/
theorem on_path {R : X.G.Sight → X.G.Sight → Prop} (r : ∀ u v, R u v → X.Follows u v) (h : X.First u₀) (p : ReflTransGen R u₀ v)
    (l : X.After u₀ u) (l' : TransGen X.Follows u v) (q : u.Holds X.t a z) :
    ∃ u', ReflTransGen R u₀ u' ∧ TransGen R u' v ∧ u'.Holds X.t a z := by
  have G := grown_of h l
  have A := l'.to_reflTransGen
  have s := step_on G A
  obtain ⟨u', b, c, d, f⟩ := reach_on r h p (after_view A) (s ▸ skips G) (s ▸ after_one A ▸ sub_le G)
    ((rises l').imp_right And.right)
  have b' := after_of r b
  refine ⟨u', b, c, (holds_congr ((after_req b').trans (after_req l).symm) d f ?_
    ((after_lay b' a).trans (after_lay l a).symm)).2 q⟩
  rw [step_on (grown_of h b') (after_of r c.to_reflTransGen), d, s]
end ExactSeeds.SlotRuns.Proof.Sched
