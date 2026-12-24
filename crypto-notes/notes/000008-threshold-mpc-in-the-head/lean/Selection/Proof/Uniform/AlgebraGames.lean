import Selection.Proof.Uniform.Algebra
/-! The uniform game for solutions, with a fixed answer and with a search function. -/
namespace Selection.Mqom.Uniform
open Faest Faest.Enum
open Faest.Prog hiding pure bind
variable {P : Params}

theorem up_dot (u v : Point P) : (up (u.dot v) : L P) = dot (u.map up) (v.map up) := by
  simp only [Point.dot, up_sum, up_mul, dot, Fin.getElem_fin, Vector.getElem_map]

theorem add_pointDot (u v x : Point P) : (u + v).dot x = u.dot x + v.dot x := up_inj <| by
  rw [up_add, up_dot, up_dot, up_dot, ← add_dot]; congr 1; ext i hi : 1; simp [up_add]

theorem sum_single {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) {c : α} (hc : c ∈ l) (a : L P) :
    (l.map fun e => if e = c then a else 0).sum = a := by
  induction l with
  | nil => cases hc
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons]
    split
    · subst b
      rw [List.map_congr_left (g := fun _ => 0 * a) fun e he => by rw [ite_eq_right fun (h : e = c) => hl.1 (h ▸ he), L.zero_mul],
        sum_map_mul, L.zero_mul, L.add_zero]
    · rw [ih hl.2 (by grind), L.zero_add]

theorem single_dot (c : Fin P.n) (r : Base P) (x : Point P) :
    Point.dot (.ofFn fun e => if e = c then r else 0) x = r * x[c] := up_inj <| by
  rw [← sum_single (List.nodup_finRange P.n) (List.mem_finRange c) (up (r * x[c])), Point.dot, up_sum]
  congr 2; funext e
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
  split
  · subst e; rfl
  · rw [up_mul, up_zero, L.zero_mul]

theorem eval_shift (s : System P) (b : Vector (Point P) P.n) (x : Point P) :
    System.eval ⟨s.A, s.b + b⟩ x = s.eval x + b.map (Point.dot · x) := by
  ext i hi : 1
  simp only [System.eval, Vector.getElem_ofFn, Fin.getElem_fin, Vector.getElem_add, Vector.getElem_map, add_pointDot]
  exact up_inj (by simp only [up_add, L.add_assoc])

theorem vec_add_cancel {α : Type} [Add α] {n : Nat} (h : ∀ a b c : α, a + b = a + c → b = c) (u v w : Vector α n)
    (e : u + v = u + w) : v = w :=
  Vector.ext fun i hi => h u[i] _ _ (by simpa using congrArg (·[i]) e)

theorem vec_add_cancel' {α : Type} [Add α] {n : Nat} (h : ∀ a b c : α, a + c = b + c → a = b) (u v w : Vector α n)
    (e : u + w = v + w) : u = v :=
  Vector.ext fun i hi => h _ _ w[i] (by simpa using congrArg (·[i]) e)

theorem shift_inj (A : Vector (Vector (Point P) P.n) P.n) (b : Vector (Point P) P.n) (s s' : System P)
    (h : (⟨s.A + A, s.b + b⟩ : System P) = ⟨s'.A + A, s'.b + b⟩) : s = s' := by
  have h1 := vec_add_cancel' (n := P.n) (α := Base P) fun _ _ _ => Base.add_right_cancel
  injection h with hA hb
  cases s; cases s'; congr 1
  · exact vec_add_cancel' (vec_add_cancel' h1) _ _ _ hA
  · exact vec_add_cancel' h1 _ _ _ hb

/-- The values at two different points differ by a uniform vector. -/
theorem reg_difference {x x' : Point P} (h : x ≠ x') : Reg fun s : System P => s.eval x + s.eval x' := by
  obtain ⟨c, hc⟩ : ∃ c : Fin P.n, x[c] + x'[c] ≠ 0 := Classical.byContradiction fun n => h <|
    Vector.ext fun c hc => Base.add_right_cancel <|
      (Classical.byContradiction fun e => n ⟨⟨c, hc⟩, e⟩ : x[c] + x'[c] = 0).trans (Base.add_self _).symm
  refine reg_of_shifts (· + ·) (vec_add_cancel fun _ _ _ => Base.add_left_cancel) fun d => ?_
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice fun i : Fin P.n => Base.exists_mul hc d[i]
  refine ⟨fun s => ⟨s.A, s.b + .ofFn fun i => .ofFn fun e => if e = c then r i else 0⟩, fun s s' e => ?_, fun s => ?_⟩
  · injection e with hA hb
    cases s; cases s'; congr 1
    exact vec_add_cancel' (vec_add_cancel' fun _ _ _ => Base.add_right_cancel) _ _ _ hb
  · rw [eval_shift, eval_shift]
    generalize s.eval x = u, s.eval x' = v
    refine Vector.ext fun i hi => ?_
    have := hr ⟨i, hi⟩
    simp only [Vector.getElem_add, Vector.getElem_map, Vector.getElem_ofFn]
    rw [single_dot, single_dot, show d[i] = _ from this.symm]
    exact up_inj (by simp only [up_add, up_mul]; grind)

theorem add_eq_zero (u v : Point P) : u + v = 0 ↔ u = v := by
  constructor
  · exact fun h => Vector.ext fun i hi => Base.add_right_cancel <|
      (by simpa using congrArg (·[i]) h : u[i] + v[i] = 0).trans (Base.add_self _).symm
  · rintro rfl; ext i hi : 1; simp [Base.add_self]

theorem advMq_answer (H : Hashes P) (f : System P → Point P → Point P) : advMqUniform H (fun s y => pure (some (f s y))) =
    avg fun x => avg fun s : System P => ind (s.eval (f s (s.eval x)) = s.eval x) := by
  simp only [advMqUniform, prob_eq, bind_eq, pure_eq, expect_bind, withFns, lift_pure, expect_pure, Option.map_some,
    beq_iff_eq, Option.some.injEq]
  rw [isUnif_point]
  exact avg_congr fun x => isUnif_system _

theorem mq_search (H : Hashes P) (search : System P → Point P → Point P)
    (h : ∀ (s : System P) x, s.eval (search s (s.eval x)) = s.eval x) :
    advMqUniform H (fun s y => pure (some (search s y))) = 1 := by
  simp only [advMq_answer, h, ind_true, avg_const]

theorem mq_fixed (H : Hashes P) (x' : Point P) :
    advMqUniform H (fun _ _ => pure (some x')) =
      1 / 2 ^ (128 + P.tail) + (1 - 1 / 2 ^ (128 + P.tail)) / 2 ^ (128 + P.tail) := by
  have hc : (card (Point P) : Rat) = 2 ^ (128 + P.tail) := by rw [card_point]; exact_mod_cast rfl
  have e (ε : Rat) (hε : ε = 1 / card (Point P)) x : avg (fun s : System P => ind (s.eval x' = s.eval x)) =
      ind (x = x') * (1 - ε) + ε := by
    by_cases h : x = x'
    · simp only [h, ind_true, avg_const]; grind
    · simp only [← add_eq_zero (System.eval _ x')]
      rw [(reg_difference (Ne.symm h)).ind_eq, ind_false h, ← hε]; grind
  rw [advMq_answer H fun _ _ => x', avg_congr (e _ (congrArg (1 / ·) hc.symm)), avg_add, avg_const, avg_mul_right,
    avg_ind_eq, hc]
  generalize (2 : Rat) ^ (128 + P.tail) = y
  grind

end Selection.Mqom.Uniform
