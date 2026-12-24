import Refine.GlazeLasting.Statement.SetupSteps
import Refine.GlazeProof.Proof.HashDraws
import Rust.Std.Spec
/-! # Folds over parts of a range, draws in batches, and calls that end or leave the text without a value -/
noncomputable section
namespace Refine.GlazeLasting.Setup.Share
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Classical
open Glaze (Flow Runs draws)
variable {α β γ σ τ : Type}

theorem fold_filter (p : α → Bool) (g : τ → α → Option τ) (l : List α) (t : τ) :
    (l.filter p).foldlM g t = l.foldlM (fun t x => if p x then g t x else some t) t := by
  induction l generalizing t with
  | nil => rfl
  | cons x l ih => by_cases c : p x <;> simp [c, ih, List.foldlM_cons]
theorem fold_counted (p : α → Bool) (g : τ → α × ℕ → Option τ) (l : List α) (t : τ) (n : ℕ) : ((l.filter p).zipIdx n).foldlM g t =
    (l.foldlM (fun (s : τ × ℕ) x => if p x then (g s.1 (x, s.2)).map (·, s.2 + 1) else some s) (t, n)).map (·.1) := by
  induction l generalizing t n with
  | nil => rfl
  | cons x l ih =>
    by_cases c : p x
    · simp only [List.filter_cons_of_pos c, List.zipIdx_cons, List.foldlM_cons, if_pos c]
      cases g t (x, n) <;> simp [ih]
    · simp [c, ih, List.foldlM_cons]
theorem ite_bind (c : Prop) [Decidable c] (a b : Option α) (f : α → Option β) : (if c then a >>= f else b >>= f) = (if c then a else b) >>= f := by
  split <;> rfl
theorem map_fold (f : ℕ → Option α) (n : ℕ) : (List.range n).mapM f = (List.range' 0 n).foldlM (fun v i => (f i).map (v ++ [·])) [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.mapM_append, List.range'_concat, List.foldlM_append, ← ih]
    cases (List.range n).mapM f <;> cases h : f n <;> simp [h]
theorem mapM_none {f : α → Option β} {l : List α} {x} (m : x ∈ l) (h : f x = none) : l.mapM f = none := by
  induction l with
  | nil => cases m
  | cons y l ih =>
    rw [List.mapM_cons]
    rcases List.mem_cons.1 m with rfl | m
    · rw [h]; rfl
    · rw [ih m]; cases f y <;> rfl
theorem mapM_some {f : α → Option β} {l : List α} (h : ∀ x ∈ l, (f x).isSome) : ∃ D, l.mapM f = some D ∧ List.Forall₂ (fun x y => f x = some y) l D := by
  induction l with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons y l ih =>
    obtain ⟨D, e, r⟩ := ih fun x m => h x (List.mem_cons_of_mem _ m)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h y List.mem_cons_self)
    exact ⟨v :: D, by rw [List.mapM_cons, hv, e]; rfl, .cons hv r⟩
theorem filter_succ (p : ℕ → Bool) (i : ℕ) : (List.range (i + 1)).filter p = (List.range i).filter p ++ if p i then [i] else [] := by
  rw [List.range_succ, List.filter_append]; cases c : p i <;> simp [c]
theorem filter_le (p : ℕ → Bool) (i : ℕ) : ((List.range i).filter p).length ≤ i := (List.length_filter_le ..).trans (by simp)
theorem erase_filter (n i : ℕ) : (List.range n).erase i = (List.range' 0 n).filter (· ≠ i) := by
  rw [List.nodup_range.erase_eq_filter, List.range_eq_range']; exact List.filter_congr fun x _ => by by_cases c : x = i <;> simp [c]
theorem count_le (p : ℕ → Bool) {i n : ℕ} (h : i < n) (c : p i) : ((List.range i).filter p).length < ((List.range n).filter p).length := by
  induction h with
  | refl => simp [List.range_succ, List.filter_append, c]
  | step _ ih => rw [List.range_succ, List.filter_append, List.length_append]; omega
theorem get_count (p : ℕ → Bool) {i n : ℕ} (h : i < n) (c : p i) : ((List.range n).filter p)[((List.range i).filter p).length]! = i := by
  induction h with
  | refl => simp [List.range_succ, List.filter_append, c]
  | step h ih => rw [List.range_succ, List.filter_append, getElem!_pos _ _ (by have := count_le p h c; simp; omega), List.getElem_append_left (count_le p h c),
      ← getElem!_pos (List.filter _ _) _ (count_le p h c), ih]
theorem near_count : ∀ N ≤ 32, ∀ T ≤ N, ∀ i < N, 1 ≤ T → (((List.range N).erase i).filter fun j => (j + N - i % N) % N < T).length + 1 = T := by
  decide +kernel

/-! ## Draws in batches -/
theorem draws_add (d : ℕ → Option (α × ℕ)) (n m i : ℕ) : draws d (n + m) i = (draws d n i).bind fun p => (draws d m p.2).map fun q => (p.1 ++ q.1, q.2) := by
  induction m with
  | zero => cases draws d n i <;> simp [draws]
  | succ m ih =>
    rw [← Nat.add_assoc, draws, ih]
    cases draws d n i with
    | none => rfl
    | some p =>
      simp only [Option.bind_some, draws]
      cases draws d m p.2 with
      | none => rfl
      | some q => cases h : d q.2 <;> simp [h]
/-- Draw number x of a stream, or zero if there is none. -/
def nth (f : Flow) (x : ℕ) : ZQ := ((draws (drawQ f) (x + 1) 0).map (·.1[x]!)).getD 0
theorem nth_eq {f : Flow} {m x : ℕ} {p} (h : draws (drawQ f) m 0 = some p) (hx : x < m) : p.1[x]! = nth f x := by
  obtain ⟨k, rfl⟩ : ∃ k, m = x + 1 + k := ⟨m - (x + 1), by omega⟩
  rw [draws_add] at h
  obtain ⟨q, e, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 h
  have := Glaze.draws_length e
  rw [nth, e, Option.map_some, Option.getD_some, getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), getElem!_pos q.1 x (by omega)]

/-- The call x ends in Q, or it does not end and y has no value. -/
def Goes (y : Option β) (x : Result α) (Q : α → Prop) : Prop := x = .div ∧ y = none ∨ x ⦃ Q ⦄
theorem Goes.bind {y : Option β} {x : Result α} {f : α → Result γ} {P Q} (h : Goes y x P) (h' : ∀ a, P a → Goes y (f a) Q) : Goes y (x >>= f) Q := by
  rcases h with ⟨rfl, e⟩ | h
  · exact .inl ⟨by simp, e⟩
  · obtain ⟨a, rfl, ha⟩ := spec_imp_exists h
    simpa using h' a ha
theorem Goes.step {y : Option β} {x : Result α} {f : α → Result γ} {Q} (h : x ⦃ a => Goes y (f a) Q ⦄) : Goes y (x >>= f) Q := Goes.bind (.inr h) fun _ h => h
theorem Goes.of {y : Option β} {x : Result α} {s : Option γ} {R} (h : Runs x s R) (e : s = none → y = none) : Goes y x fun a => ∃ v ∈ s, R a v := by
  cases s with
  | none => exact .inl ⟨h, e rfl⟩
  | some v => exact .inr (spec_mono h fun a r => ⟨v, rfl, r⟩)
theorem Goes.runs {y : Option β} {x : Result α} {R} (h : Goes y x fun a => ∃ v ∈ y, R a v) : Runs x y R := by
  rcases h with ⟨rfl, rfl⟩ | h
  · rfl
  · obtain ⟨a, rfl, v, rfl, r⟩ := spec_imp_exists h
    exact Glaze.Runs.ok r
theorem Goes.loop {y : Option β} (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (I : ℕ → σ → Prop) (post : γ → Prop) (a b : Usize) (s : σ)
    (hab : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, a.val ≤ i.val → i.val < b.val → nextOf it = .ok (some i, it') → I i.val s →
      Goes y (body (it, s)) fun r => ∃ s', r = cont (it', s') ∧ I (i.val + 1) s')
    (hd : ∀ it it' s, nextOf it = .ok (none, it') → I b.val s → body (it, s) ⦃ r => ∃ z, r = done z ∧ post z ⦄) : Goes y (loop body (⟨a, b⟩, s)) post := by
  have key : ∀ n (it : Span) s, it.end = b → a.val ≤ it.start.val → it.start.val + n = b.val → I it.start.val s → Goes y (Std.loop body (it, s)) post := by
    intro n
    induction n with
    | zero =>
      intro it s h1 _ h3 h4
      obtain ⟨⟨o, it'⟩, e, e1, -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_neg (by omega)] at e1
      obtain ⟨rfl, -⟩ := e1
      rw [Glaze.loop_turn]
      refine Goes.step (spec_mono (hd it it' s e (by rwa [← h3])) ?_)
      rintro _ ⟨z, rfl, h⟩
      exact .inr ((spec_ok _).2 h)
    | succ n ih =>
      intro it s h1 h2 h3 h4
      obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_pos (by omega)] at e1
      obtain ⟨rfl, e1⟩ := e1
      rw [Glaze.loop_turn]
      refine Goes.bind (hs _ it it' s h2 (by omega) e h4) ?_
      rintro _ ⟨s', rfl, h⟩
      rw [← e1] at h
      exact ih it' s' (e2.trans h1) (by omega) (by omega) h
  exact key (b.val - a.val) ⟨a, b⟩ s rfl le_rfl (by dsimp only; omega) h0

end Refine.GlazeLasting.Setup.Share
