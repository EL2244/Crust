import Graupel.Moves.Quantum.Proof.KeyFreeTwin
/-! # In the world free the names that are not shown stay hidden -/
noncomputable section
namespace Graupel.Reshare.Moves.Named
open Classical Finset Common Common.Hop Graupel.Reshare.Moves.Rare
open Function hiding eval
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {α : Type} {F : Prims E L kem.CT} {i : ℕ} {N : Naming L kem} {g : (z : Cell L kem) → z.Ans}
  {m u b : ℕ} {n : L.Place → ℕ} {p : Guest L kem α}
namespace Free
theorem total_le {φ ψ : α → State N → ℝ≥0∞} (h : ∀ g κ e f, walks (moves F i g) φ p (begin N m n u κ e f) ≤ walks (moves F i g) ψ p (begin N m n u κ e f)) :
    total N m n u (free F i) p φ ≤ total N m n u (free F i) p ψ :=
  mean_mono _ fun κ _ => mean_mono _ fun e _ => mean_mono _ fun f _ =>
    runs_le (noDraw_world F i _ _) (noDraw_world F i _ _) fun g => by have := h g κ e f; rwa [← ev_free] at this
theorem total_const (c : ℝ≥0∞) : total N m n u (free F i) p (fun _ _ => c) = c := by simp only [total, runs, mean_const]
/-- Each name is drawn anew on the left, and the right run bets on it. -/
theorem total_bets (φ : N.H → α → State N → ℝ≥0∞) (φ' : N.H → Key → α → State N → ℝ≥0∞)
    (h : ∀ η y g κ e f, walks (moves F i g) (φ η) p (begin N m n u κ e (update f η y)) ≤ walks (moves F i g) (φ' η y) p (begin N m n u κ e f)) :
    total N m n u (free F i) p (fun a s => ∑ η, φ η a s) ≤ total N m n u (free F i) p fun a s => ∑ η, mean (unif Key) fun y => φ' η y a s := by
  simp only [total, runs, mean_sum]
  refine sum_le_sum fun η _ => mean_mono _ fun κ _ => mean_mono _ fun e _ => ?_
  rw [mean_redraw η]
  refine mean_mono _ fun f _ => ?_
  rw [mean_comm]
  exact mean_mono _ fun y _ => runs_le (noDraw_world F i _ _) (noDraw_world F i _ _) fun g => by
    have := h η y g κ e f; rwa [← ev_free] at this
theorem one_bet (w : Laws F i N u b) (k : Key) (x : PrfIn kem.CT) :
    ∑ η, mean (unif Key) (fun y => ind (y = k ∧ N.may η x)) ≤ b * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have : mean (unif Key) (fun y => ind (y = k)) = (2 ^ 256 : ℝ≥0∞)⁻¹ := by
    rw [mean_ind_eq, unif_apply, show Fintype.card Key = 256 ^ 32 by simp [Key, ByteString]]; norm_num
  simp only [ind_and, mean_mul_const, this, ← mul_sum]
  rw [mul_comm]
  refine mul_le_mul_left ?_ _
  simp only [ind, sum_boole]
  exact_mod_cast w.few x
/-- One run of a meek player with an invariant. -/
theorem walks_meek {φ ψ : α → State N → ℝ≥0∞} (I : State N → Prop) (last : ∀ a s, I s → φ a s ≤ ψ a s)
    (next : ∀ x s, s.ρ.Lets x → I s → I (pass F i (freely i g s) x s).2) {s : State N} (a : Meek s.ρ p) (o : I s) :
    walks (moves F i g) φ p s ≤ walks (moves F i g) ψ p s := by
  induction p generalizing s with
  | ret => exact last _ s o
  | draw q k ih => exact mean_mono _ fun y z => ih y (a y z) o
  | ask c k ih =>
    rcases c with (_ | x) | _ | _
    exacts [ih _ (a _) o, ih _ (a.2 _) (next x s a.1 o), ih _ (a _) o, ih _ (a _) o]

/-! ## Reads that are logged with their key -/
def Keyed : Event L kem.CT → Bool | .asked .. | .used _ _ _ true => true | _ => false
/-- The key y was read on an input that may go with η. -/
def Bet (η : N.H) (y : Key) (l : List (Event L kem.CT)) : Prop := ∃ x, N.may η x ∧ (.asked y x ∈ l ∨ ∃ h, .used h y x true ∈ l)
theorem weight (w : Laws F i N u b) (l : List (Event L kem.CT)) :
    ∑ η : N.H, mean (unif Key) (fun y => ind (Bet η y l)) ≤ l.countP Keyed * (b * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
  induction l with
  | nil => simp [Bet]
  | cons e l ih =>
    have one : ∑ η : N.H, mean (unif Key) (fun y => ind (Bet η y [e])) ≤ (if Keyed e then 1 else 0 : ℕ) * (b * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
      rcases e with ⟨h, k, x, _ | _⟩ | ⟨k, x⟩ | _ | _
      case used.true | asked =>
        refine le_trans (sum_le_sum fun η _ => mean_mono _ fun y _ => ind_mono ?_) ((one_bet w k x).trans (by simp [Keyed]))
        rintro ⟨_, a, c | ⟨_, c⟩⟩ <;> cases List.mem_singleton.1 c; exact ⟨rfl, a⟩
      all_goals simp [Bet]
    rw [List.countP_cons, Nat.cast_add, add_mul]
    refine le_trans ?_ (add_le_add ih one)
    rw [← sum_add_distrib]
    refine sum_le_sum fun η _ => (mean_mono _ fun y _ => (ind_mono ?_).trans (ind_or_le ..)).trans (mean_add ..).le
    rintro ⟨x, a, c | ⟨h, c⟩⟩ <;> rcases List.mem_cons.1 c with c | c
    exacts [.inr ⟨x, a, .inl (List.mem_singleton.2 c)⟩, .inl ⟨x, a, .inl c⟩, .inr ⟨x, a, .inr ⟨h, List.mem_singleton.2 c⟩⟩, .inl ⟨x, a, .inr ⟨h, c⟩⟩]
variable {G : Val L kem} {v : Vault L kem}
theorem news_keyed (x : Door L kem) : (news F G x v).countP Keyed ≤ if x.asks then 1 else 128 := by
  rcases x with ⟨s, ek, x⟩ | _ | _ | _ | _
  · have a (r : Read kem) : (marks v s r.1 r.2.1 r.2.2).countP Keyed ≤ 1 := by
      unfold marks; (repeat' split) <;> simp [Keyed, List.countP_cons]
    have b (l : List (Read kem)) : (l.flatMap fun r => marks v s r.1 r.2.1 r.2.2).countP Keyed ≤ l.length := by
      induction l with
      | nil => rfl
      | cons r l ih => rw [List.flatMap_cons, List.countP_append, List.length_cons]; have := a r; omega
    have c : (closing G v s ek x).countP Keyed = 0 := by cases x <;> rfl
    rw [news_key, List.countP_append, c, zero_add]
    exact (b _).trans (reads_length ..)
  · exact le_rfl
  · refine List.countP_le_length.trans ?_
    simp only [news]; cases v.origin _ <;> simp [Door.asks]
  all_goals exact Nat.zero_le _
theorem raw_logged {c : Door L kem} {r k x} (a : (r, k, x) ∈ raws F v c) : .asked k x ∈ news F G c v ∨ ∃ h, .used h k x true ∈ news F G c v := by
  rcases c with ⟨s, ek, y⟩ | _ | _ | _ | _
  · obtain ⟨⟨p, k', x'⟩, m, z⟩ := List.mem_map.1 a
    cases z
    have up {e} (z : e ∈ marks v s p k' x') : e ∈ news F G (.key s ek y) v :=
      news_key .. ▸ List.mem_append_right _ (List.mem_flatMap.2 ⟨_, firsts_sub F G v s y m, z⟩)
    have o : ¬ Coined x' := by
      rcases y with _ | _ | _ | ⟨n, _, k, _⟩ | _ | _ | _ | _ <;> simp only [firsts, reads, readAt] at m
      case link =>
        cases z : (v.ring s).sent n k <;> simp only [z, Option.elim, List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with m | m <;> cases m <;> exact id
      case keep => obtain ⟨_, -, z⟩ := List.mem_map.1 m; cases z; exact id
      all_goals cases List.mem_singleton.1 m; exact id
    rcases z : v.label s p with _ | h
    · exact .inl (up (by simp [marks, z]))
    by_cases q : v.Hidden h
    · exact .inr ⟨h, up (marks_shut z q o ▸ List.mem_singleton_self _)⟩
    · exact .inl (up (by simp [marks, z, q]))
  · cases List.mem_singleton.1 a; exact .inl (List.mem_singleton_self _)
  all_goals cases a
theorem bet_moves {η : N.H} {y} (c : Visit L kem) (s : State N) (a : Bet η y s.v.log) : Bet η y (moves F i g c s).2.v.log := by
  rcases c with (_ | x) | _ | _ <;> try exact a
  obtain ⟨z, a, c⟩ := a
  exact ⟨z, a, turn_log .. ▸ c.imp (List.mem_append_right _) (.imp fun _ => List.mem_append_right _)⟩
end Free
open Free in
/-- **In free no program names a point that is hit, and a meek one seldom loses.** -/
theorem frees : Frees := fun E L kem F i N m n u b one _ w => by
  refine ⟨fun p => ?_, fun p meek => ?_⟩
  · refine le_trans (total_le fun g κ e f => walks_mono (fun o s => ?_) p _) (le_trans (total_bets
      (fun η o s => ind (∃ z ∈ o, ¬ s.Stop i ∧ ¬ s.Shown η ∧ s.f η = z.1 ∧ N.may η z.2)) (fun η y o _ => ind (∃ z ∈ o, y = z.1 ∧ N.may η z.2))
      fun η y g κ e f => twin_walks w one (fun o s a _ _ => ind_mono fun ⟨z, c, _, _, d⟩ => ⟨z, c, a ▸ d⟩)
        (fun o s a _ => ind_neg fun ⟨_, _, c, d, _⟩ => a.elim c d) (fun x s t _ a q q' => ?_) ..)
      ((total_le fun g κ e f => walks_mono (fun o s => ?_) p _).trans (total_const _).le))
    · refine (ind_mono fun ⟨z, a, c, η, d⟩ => ?_).trans (ind_exists_mem_le univ _)
      exact ⟨η, mem_univ _, z, a, c, d⟩
    · refine (walks_le (·.Lost) (fun c s a => ?_) (fun o s a => (ind_neg fun ⟨_, _, c, _⟩ => c (.inl a)).le) q s a).trans zero_le
      rcases c with (_ | x) | _ | _; exacts [a, lost_pass a, a, a]
    · rcases o with _ | z
      · simp
      · simpa using one_bet w z.1 z.2
  · refine le_trans (total_le fun g κ e f => ?_) (le_trans (total_bets (fun η _ s => ind (s.blame η)) (fun η y _ t => ind (Bet η y t.v.log))
      fun η y g κ e f => twin_walks w one (fun _ s _ _ a => (ind_neg a).trans_le zero_le) (fun _ _ _ a => ind_neg a)
        (fun x s t a _ q q' => ?_) ..) ((total_le fun g κ e f => ?_).trans (total_const _).le))
    · obtain ⟨I, first, next⟩ := w.covers g κ e f m n
      refine walks_meek (fun s => ¬ s.foul ∧ (¬ s.Stop i → I s ∧ Base i κ s)) (fun _ s a => ?_) (fun x s o a => ?_) meek
        ⟨id, fun _ => ⟨first, base_begin w ..⟩⟩
      · exact (ind_mono fun c => (c.resolve_left a.1).imp fun η d => ⟨mem_univ η, d⟩).trans (ind_exists_mem_le univ _)
      · have z (c : s.Fresh i x) := next s x (a.2 (Fresh.go c)).1 (a.2 (Fresh.go c)).2 c o
        refine ⟨fun c => c.elim a.1 fun c => c.2.elim (· o) (z c.1).1, fun c => ?_⟩
        have d : s.Fresh i x := not_not.1 fun d => c (stop_pass fun q => d q.1)
        exact ⟨(z d).2 c, base_pass w (a.2 (Fresh.go d)).2 d o⟩
    · obtain ⟨r, z, a, c⟩ := a
      refine (walks_le (fun _ => True) (fun _ _ _ => trivial) (fun _ _ _ => ind_le_one _) q s trivial).trans
        (le_walks (fun t : State N => Bet η y t.v.log) bet_moves (fun _ _ d => (ind_pos d).ge) q' _ ⟨z, c, ?_⟩)
      exact turn_log .. ▸ (raw_logged a).imp (List.mem_append_left _) (.imp fun _ => List.mem_append_left _)
    · refine walks_meek (fun s => s.v.log.countP Keyed + s.ρ.room.q + 128 * s.ρ.room.m ≤ 256 * m) (fun _ s a => (weight w _).trans ?_)
        (fun x s o a => ?_) meek (by simp [begin, start, Vault.first, Turns.first, Room.first]; omega)
      · exact mul_le_mul_left (by exact_mod_cast (by omega : s.v.log.countP Keyed ≤ 256 * m)) _
      · have q := news_keyed (F := F) (G := fun ρ => freely i g s (planted (freely i g s) x s, ρ)) (v := s.v) x
        have := o.1.2.1; have := o.1.2.2.1
        simp only [pass, State.after, Turns.next, Room.next]
        rw [turn_log, List.countP_append]
        cases z : x.asks <;> simp only [z, Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true, if_false] at * <;> omega
end Graupel.Reshare.Moves.Named
