import MoulinUnaided.Proof.Box.EndLeaves
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α β : Type} {s s' : State G} {r c k : ℕ} {j : Party G} {u : Run G}

theorem sum_spare {ι : Type} {t : Finset ι} {f g : ι → ℕ} {i : ι} (hi : i ∈ t) (h : f i + k ≤ g i)
    (o : ∀ x ∈ t, x ≠ i → f x ≤ g x) : ∑ x ∈ t, f x + k ≤ ∑ x ∈ t, g x := by
  have := sum_le_sum (s := t.erase i) fun x hx => o x (mem_of_mem_erase hx) (ne_of_mem_erase hx)
  rw [← add_sum_erase t f hi, ← add_sum_erase t g hi]; omega
theorem sum_set_le (f : α → ℕ) {a b : α} (h : f b + k ≤ f a) :
    ∀ {l : List α} {c : ℕ}, l[c]? = some a → ((l.set c b).map f).sum + k ≤ (l.map f).sum
  | x :: l, 0, e => by cases e; simp only [List.set, List.map_cons, List.sum_cons]; omega
  | x :: l, c + 1, e => by have := sum_set_le f h (l := l) (c := c) e; simp only [List.set, List.map_cons, List.sum_cons]; omega
theorem somes_le {x : Tn → Option α} {y : Tn → Option β} (h : ∀ i, (x i).isSome → (y i).isSome) : somes x ≤ somes y :=
  card_le_card fun i hi => mem_filter.2 ⟨mem_univ i, h i (mem_filter.1 hi).2⟩

def State.duty (s : State G) : ℕ := ∑ r ∈ range s.runs.length, ∑ j with s.Leads r j, (s.place r j).stage.left
def State.owed (s : State G) : ℕ := (s.requests.map fun a => if s.Leads a.run a.party then a.attempts.left else 0).sum
theorem State.budget_eq (s : State G) : s.budget =
    (G.N - s.met) + 2 * (G.R - s.made) + 2 * (G.B - s.batches) + 3 * (G.Rh - s.reshares) + s.duty + s.owed := rfl
theorem duty_put {a : PartyRun G} (h : s.Leads r j → a.stage.left + k ≤ (s.place r j).stage.left) (hk : ¬ s.Leads r j → k = 0) :
    (s.put r j a).duty + k ≤ s.duty := by
  show ∑ r' ∈ range s.runs.length, ∑ j' with s.Leads r' j', (update s.place r (update (s.place r) j a) r' j').stage.left + k ≤
    ∑ r' ∈ range s.runs.length, ∑ j' with s.Leads r' j', (s.place r' j').stage.left
  by_cases l : s.Leads r j
  · obtain ⟨u, hu, -⟩ := id l
    refine sum_spare (mem_range.2 (List.getElem?_eq_some_iff.1 hu).1) ?_ fun x _ hx => by rw [update_of_ne hx]
    rw [update_self]
    exact sum_spare (mem_filter.2 ⟨mem_univ j, l⟩) (by rw [update_self]; exact h l) fun x _ hx => by rw [update_of_ne hx]
  · rw [hk l, add_zero]
    refine sum_le_sum fun r' _ => sum_le_sum fun j' hj => ?_
    by_cases hr : r' = r
    · subst hr; rw [update_self, update_of_ne fun e : j' = j => l (e ▸ (mem_filter.1 hj).2)]
    · rw [update_of_ne hr]
theorem pays_put {a : PartyRun G} (h : s.Leads r j → a.stage.left + k ≤ (s.place r j).stage.left) (hk : ¬ s.Leads r j → k = 0) :
    (s.put r j a).budget + k ≤ s.budget := by
  have := duty_put h hk
  rw [s.budget_eq]
  show (G.N - s.met) + 2 * (G.R - s.made) + 2 * (G.B - s.batches) + 3 * (G.Rh - s.reshares) + (s.put r j a).duty + s.owed + k ≤ _
  omega
theorem pays_wave {a b : Request G} (e : s.requests[c]? = some a) (run : b.run = a.run) (seat : b.party = a.party)
    (h : b.attempts.left + k ≤ a.attempts.left) (hk : ¬ s.Leads a.run a.party → k = 0) : (s.request c b).budget + k ≤ s.budget := by
  have := sum_set_le (k := k) (fun a : Request G => if s.Leads a.run a.party then a.attempts.left else 0) (b := b) (by
    rw [run, seat]; split_ifs with l
    · exact h
    · rw [hk l]) e
  rw [s.budget_eq]
  show (G.N - s.met) + 2 * (G.R - s.made) + 2 * (G.B - s.batches) + 3 * (G.Rh - s.reshares) + s.duty +
    ((s.requests.set c b).map fun a => if s.Leads a.run a.party then a.attempts.left else 0).sum + k ≤ _
  unfold State.owed; omega
theorem pays_start (w : ∀ a ∈ s.requests, a.run < s.runs.length) (first) {st : Party G → Stage G} (h : ∀ j, (st j).left ≤ k) :
    (s.start u first st).2.duty ≤ s.duty + k ∧ (s.start u first st).2.owed = s.owed := by
  have ld {r} (hr : r < s.runs.length) (j) : (s.start u first st).2.Leads r j ↔ s.Leads r j := by
    unfold State.Leads; rw [show (s.start u first st).2.runs = s.runs ++ [u] from rfl, List.getElem?_append_left hr]
  refine ⟨?_, congrArg List.sum (List.map_congr_left fun a ha => by rw [ld (w a ha)])⟩
  unfold State.duty
  rw [show (s.start u first st).2.runs.length = s.runs.length + 1 from List.length_append, sum_range_succ]
  refine add_le_add (sum_le_sum fun r hr => ?_) ((sum_le_card_nsmul _ _ k fun j _ => ?_).trans ?_)
  · simp only [ld (mem_range.1 hr)]
    simp only [State.start, update_of_ne (mem_range.1 hr).ne, le_refl]
  · simp only [State.start, update_self]
    split_ifs
    · exact Nat.zero_le k
    · exact h j
  · exact (Nat.mul_le_mul_right k (card_le_one.2 fun a ha b hb =>
      (mem_filter.1 ha).2.unique (mem_filter.1 hb).2)).trans (one_mul k).le
theorem pays_new (w : ∀ a ∈ s.requests, a.run < s.runs.length) {first} {st : Party G → Stage G} {held fair made batches hands}
    (cap : 2 * (G.R - made) + 2 * (G.B - batches) + 3 * (G.Rh - hands) + k ≤
      2 * (G.R - s.made) + 2 * (G.B - s.batches) + 3 * (G.Rh - s.reshares)) (h : ∀ j, (st j).left ≤ k) :
    (State.start { s with held := held, fair := fair, made := made, batches := batches, reshares := hands } u first st).2.budget ≤
      s.budget := by
  obtain ⟨h1, h2⟩ := pays_start (s := { s with held := held, fair := fair, made := made, batches := batches, reshares := hands })
    (u := u) w first h
  rw [s.budget_eq, State.budget_eq, h2]
  change _ ≤ s.duty + k at h1
  show (G.N - s.met) + 2 * (G.R - made) + 2 * (G.B - batches) + 3 * (G.Rh - hands) + _ + s.owed ≤ _
  omega

theorem pays_after {y0 l0 L y yq} {x : Then G} (hs : (s.place r j).stage = .opens y0 l0 x) :
    Yields (fun o => (o.elim s (·.2)).budget ≤ s.budget) (s.after r j u L y yq x) := by
  have put (a : PartyRun G) (h : a.stage.left ≤ x.more) : (s.put r j a).budget ≤ s.budget :=
    pays_put (k := 0) (fun _ => by rw [hs]; exact h) fun _ => rfl
  cases x <;> simp only [State.after]
  · exact .any fun _ => .any fun _ => .pure (put _ le_rfl)
  · split_ifs
    · exact .pure (put _ le_rfl)
    · exact .pure le_rfl
  · exact .pure (put _ le_rfl)
  · exact .any fun _ => .pure (put _ le_rfl)
  · split_ifs
    · exact .pure (put _ le_rfl)
    · exact .pure le_rfl
theorem pays_begin (e : s.runs[r]? = some u) (key L d dw pool ts m) :
    Yields (fun o => (o.elim s (·.2)).budget ≤ s.budget) (s.begin r j u key L d dw pool ts m) := by
  unfold State.begin
  refine .ite (fun h => .any fun mu => .pure ?_) fun _ => .pure (Nat.le_refl _)
  have put := duty_put (s := s) (r := r) (j := j) (k := 0)
    (a := ⟨L, .serving d dw { pool with attempts := fun i => if i ∈ ts then none else pool.attempts i }⟩) (fun _ => Nat.zero_le _) fun _ => rfl
  have x : somes (fun i => if i ∈ ts then pool.attempts i else none) ≤ #ts :=
    card_le_card fun i hi => by_contra fun n => by simpa [n] using (mem_filter.1 hi).2
  have h := h.2.2
  rw [s.budget_eq, State.budget_eq]
  show (G.N - (s.met + _)) + 2 * (G.R - s.made) + 2 * (G.B - s.batches) + 3 * (G.Rh - s.reshares) + (s.put r j _).duty +
    ((s.requests ++ [_]).map fun a : Request G => if s.Leads a.run a.party then a.attempts.left else 0).sum ≤ _
  rw [List.map_append, List.sum_append, ← State.owed]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Attempts.left, State.leads_iff e]
  split_ifs at h ⊢ <;> omega
theorem took_more (x : Then G) (yq) : (x.took yq).more = x.more := by cases x <;> rfl
theorem pays_step (e : s.runs[r]? = some u) (x : Item G) : Yields
    (fun o => (o.elim s (·.2)).budget + (s.lawCost (.net r j x) + s.checkCost (.net r j x)) ≤ s.budget) (s.step r j u x) := by
  have c1 : s.lawCost (.net r j x) + s.checkCost (.net r j x) ≤ 1 := by
    cases x <;> simp only [State.lawCost, State.checkCost] <;> (try split_ifs) <;> omega
  have c0 (n : ¬ s.Leads r j) : s.lawCost (.net r j x) + s.checkCost (.net r j x) = 0 := by
    cases x <;> simp [State.lawCost, State.checkCost, n]
  have put (a : PartyRun G) (h : a.stage.left + 1 ≤ (s.place r j).stage.left) :
      (s.put r j a).budget + (s.lawCost (.net r j x) + s.checkCost (.net r j x)) ≤ s.budget :=
    pays_put (fun _ => by omega) c0
  have put0 (a : PartyRun G) (h : a.stage.left ≤ (s.place r j).stage.left) : (s.put r j a).budget ≤ s.budget :=
    pays_put (k := 0) (fun _ => h) fun _ => rfl
  unfold State.step
  dsimp only
  split
  · next hs => simp only [State.lawCost, State.checkCost, hs]; exact .pure (by simpa using put0 _ (by rw [hs]; rfl))
  · next hs => exact .pure (put _ (by rw [hs]; rfl))
  · next hs => exact .pure (put _ (by rw [hs]; rfl))
  · next hs => exact .pure (put0 _ (by rw [hs]; exact (congrArg (1 + ·) (took_more ..)).le))
  · next hs =>
    split_ifs with t
    · exact .pure (put _ (by rw [hs]; exact (add_comm ..).le))
    · exact .pure (by simp [State.lawCost, State.checkCost, e, t])
  · next hs =>
    split_ifs
    · exact pays_after hs
    · exact .pure le_rfl
  · split_ifs
    · exact .pure (put0 _ (Nat.zero_le _))
    · exact .pure le_rfl
  · exact pays_begin e ..
  · next hs => exact .pure (put0 _ (by rw [hs]; rfl))
  · next x _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 _ =>
    refine .pure ?_
    cases x <;> simp only [State.lawCost, State.checkCost, Option.elim, add_zero, le_refl, zero_add]
    · rw [if_neg]
      · rfl
      · intro h; split at h
        · next hs => exact h2 _ _ _ _ _ rfl hs
        · next hs => exact h3 _ _ _ _ _ rfl hs
        · cases h.2
    · rw [if_neg]
      · rfl
      · intro h; split at h
        · next hs => exact h5 _ _ _ _ rfl hs
        · cases h.2.1
theorem pays_follow (L : Seen G) : Yields (fun o => (o.elim s (·.2)).budget ≤ s.budget) (s.follow r j u L) := by
  have put0 (a : PartyRun G) (h : a.stage.left = 0) : (s.put r j a).budget ≤ s.budget :=
    pays_put (k := 0) (fun _ => by rw [h]; exact Nat.zero_le _) fun _ => rfl
  unfold State.follow
  split
  · split_ifs
    · exact .any fun _ => .pure (put0 _ rfl)
    · exact .pure le_rfl
  · split_ifs
    · exact .pure (put0 _ rfl)
    · exact .pure le_rfl
  · exact .pure le_rfl
end MoulinUnaided.Box
