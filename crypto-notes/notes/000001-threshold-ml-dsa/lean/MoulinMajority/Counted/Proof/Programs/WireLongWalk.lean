import MoulinMajority.Counted.Proof.Programs.ByteStub
open Common Cost
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
namespace MoulinMajority.Counted.Programs.Wire
open Classical Shared.Games Shared.GamesMoulin MoulinMajority Cost.Val
open Cost.Data (code)
variable {X Y Z : Type} {E : Library} {v w : Val} {c c' c'' g : Code} {a b k m m' n : ℕ} {r : _root_.Cost.Rep X}

theorem size_small (h : n < 2 ^ 257) : n.size ≤ 257 := Nat.size_le.2 h
theorem again_owed {l : List X} (I : List X → Val → Prop) (T : List X → ℕ) (hk : k < 2 ^ 257)
    (step : ∀ d x t, l = d ++ x :: t → ∀ u s, r x u → I d s →
      ∃ j, Ev E (pair (pair v s) u) () (fun _ => I (d ++ [x])) c j ∧ T d + j ≤ T (d ++ [x]) + n) : ∀ (t d : List X) u s,
    l = d ++ t → many r k t u → I d s → ∃ s' j, _root_.Cost.again (run E (_root_.Cost.cell c)) t.length (pair v (pair u s)) = pure (pair v (pair (num 0) s'), j) ∧
      I l s' ∧ T d + j ≤ T l + t.length * (n + 280) + 1
  | [], d, u, s, e, h, g => ⟨s, 1, by rw [many_nil.1 h]; rfl, by simpa [e] using g, by simp [e]⟩
  | x :: t, d, _, s, e, h, g => by
    obtain ⟨u, u', rfl, h1, h2⟩ := h.split
    obtain ⟨j₀, p, q⟩ := step d x t e u s h1 g
    obtain ⟨s₁, j₁, g1, g2, g3⟩ := p.out
    obtain ⟨s', j, g4, g5, g6⟩ := again_owed I T hk step t (d ++ [x]) u' s₁ (by simp [e]) h2 g2
    have e1 : run E (_root_.Cost.cell c) (pair v (pair (pair u u') s)) = pure (pair (num 1) (pair v (pair u' s₁)), Nat.size 1 + 22 + j₁) := by
      simp only [run]
      show ((((run E c (pair (pair v s) u)).bind _).bind _).bind _).bind _ = _
      rw [g1]; exact congrArg Prog.ret (Prod.ext rfl (by simp only; omega))
    refine ⟨s', Nat.size 1 + 22 + j₁ + j + (t.length + 1).size, ?_, g5, ?_⟩
    · rw [List.length_cons, _root_.Cost.again, e1]; show (if num 1 = num 0 then _ else _root_.Cost.again _ _ (pair v (pair u' s₁))).bind _ = _
      rw [if_neg (by simp), g4]; rfl
    · have := size_small (h.1.trans_lt hk)
      simp only [List.length_cons, Nat.size_one, Nat.succ_mul] at *; omega
theorem walkOwed {l : List X} {x : Y} {e : Z} {s₀ : _root_.Cost.Rep Y} {s₁ : _root_.Cost.Rep Z} (I : List X → Val → Prop) (T : List X → ℕ) (hk : k < 2 ^ 257)
    (h : Ev E v l (many r k) c m) (h' : Ev E v x s₀ c' m') (start : ∀ s, s₀ x s → I [] s)
    (step : ∀ d x t, l = d ++ x :: t → ∀ u s, r x u → I d s →
      ∃ j, Ev E (pair (pair v s) u) () (fun _ => I (d ++ [x])) c'' j ∧ T d + j ≤ T (d ++ [x]) + n) (stop : ∀ s, I l s → s₁ e s) :
    Ev E v e s₁ (walk c c' c'') (m + m' + l.length * (n + 280) + 16 + T l) := by
  obtain ⟨u, j, h1, h2, h3⟩ := h.out; obtain ⟨s, j', h4, h5, h6⟩ := h'.out
  obtain ⟨s', i, g1, g2, g3⟩ := again_owed I T hk step l [] u s rfl h2 (start s h5)
  refine ⟨s', 1 + (j + j' + 1) + 1 + (3 + 1 + 1) + 1 + i + 1 + 3 + 1, ?_, stop s' g2, by omega⟩
  simp only [run, h1, h4]
  show ((_root_.Cost.again (run E (_root_.Cost.cell c'')) u.rounds (pair v (pair u s))).bind _).bind _ = _
  rw [h2.2.1, g1]; rfl
def units : List Unit := List.replicate 257 ()
abbrev roundsCode (c g : Code) : Code := walk (quote (code units)) c (.comp g (.comp .snd .fst))
theorem size_units : (code units).size = 515 := by decide +kernel
theorem evRounds {f : X → X} {x : X} (I : ℕ → _root_.Cost.Rep X) (T : ℕ → ℕ) (h : Ev E v x (I 0) c m)
    (step : ∀ i < 257, ∀ s, I i (f^[i] x) s → ∃ j, Ev E s (f^[i + 1] x) (I (i + 1)) g j ∧ T i + j ≤ T (i + 1) + n) :
    Ev E v (f^[257] x) (I 257) (roundsCode c g) (m + 257 * n + 2 ^ 17 + T 257) := by
  have U : Ev E v units (many any units.length) (quote (code units)) 515 :=
    ⟨_, _, run_quote .., many_code fun _ _ => trivial, size_units.le⟩
  have L : units.length = 257 := List.length_replicate
  refine (walkOwed (n := n + 4) (fun d s => I d.length (f^[d.length] x) s) (fun d => T d.length) (by rw [L]; decide) U h
    (fun _ => id) (fun d y t e u s _ p => ?_) fun s p => by rwa [L] at p).le (by simp only [L]; omega)
  have lt : d.length < 257 := by have := congrArg List.length e; simp [L] at this; omega
  obtain ⟨j, p1, p2⟩ := step _ lt s p
  refine ⟨3 + j + 1, (((Ev.soFar (e := ()) (s := fun _ t => t = s) rfl).comp fun _ e => e ▸ p1)).as fun _ q => by simpa using q, ?_⟩
  simp only [List.length_append, List.length_singleton]; omega
abbrev revCode (c : Code) : Code := walk c (.num 0) (.pair .snd (.comp .snd .fst))
theorem evRev {l : List X} (h : Ev E v l (many r k) c m) (hk : l.length < 2 ^ 257) :
    Ev E v l.reverse (many r l.length) (revCode c) (m + 17 + l.length * 285) := by
  have : Ev E v l (many r l.length) c m := h.as fun _ u => u.le le_rfl
  have := size_small hk
  exact (inferInstance : Ev E v l.reverse _ _ _).le (by have := Nat.mul_le_mul_left l.length (show 5 + l.length.size + 23 ≤ 285 by omega); omega)

def ex : _root_.Cost.Rep Bytes := fun y w => w = code y
theorem ex_sized {y : Bytes} (h : ex y w) : sized (8 * y.length + 2) y w := sized_pack.2 ⟨h, le_rfl⟩
def glue (s : Option Bytes × List Bytes) (y : Bytes) : Option Bytes × List Bytes := s.1.elim (some y, s.2) fun p => (none, (p ++ y) :: s.2)
def glued (l : List Bytes) := l.foldl glue (none, [])
def joined (l : List Bytes) : List Bytes := ((glued l).1.toList ++ (glued l).2).reverse
theorem glued_snoc (d : List Bytes) (y : Bytes) : glued (d ++ [y]) = glue (glued d) y := by simp [glued]
theorem glued_spec (l : List Bytes) : (joined l).flatten = l.flatten ∧ 2 * (glued l).2.length + (glued l).1.toList.length = l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [joined, glued]
  | append_singleton d y ih =>
    rw [joined, glued_snoc, List.flatten_append, ← ih.1, List.length_append, ← ih.2, joined]
    rcases glued d with ⟨_ | p, o⟩ <;> simp [glue]; omega
theorem joined_length (l : List Bytes) : 2 * (joined l).length ≤ l.length + 1 := by
  have := (glued_spec l).2; rw [joined, List.length_reverse, List.length_append]
  rcases e : (glued l).1 with _ | p <;> simp [e] at this ⊢ <;> omega
theorem glued_bits (l : List Bytes) : (glued l).2.flatten.length ≤ l.flatten.length := by
  rw [← (glued_spec l).1, joined]; simp [List.length_flatten]
theorem join_made : Made 200 fun g => ∀ E (l : List Bytes) w k, l.length < 2 ^ 257 → many ex k l w →
    Ev E w (joined l) (many ex (joined l).length) g (l.length * 700 + 80 * l.flatten.length + 400) := by
  apply Exists.intro; refine ⟨fun E l w k hl h => ?_, ?_⟩
  · have A := walkOwed (E := E) (v := w) (n := 100) (e := glued l) (s₁ := fun x s => maybe ex x.1 s.fst ∧ many ex x.2.length x.2 s.snd)
      (c'' := .ite (.comp .fst (.comp .snd .fst)) (.pair (.num 0) (.pair (.comp (ap .add (ap .low .fst (_root_.Cost.span .fst)) (ap .shl .snd (_root_.Cost.span .fst)))
        (.pair (.comp .snd (.comp .fst (.comp .snd .fst))) .snd)) (.comp .snd (.comp .snd .fst))))
        (.pair (.pair (.num 1) .snd) (.comp .snd (.comp .snd .fst))))
      (fun d s => maybe ex (glued d).1 s.fst ∧ many ex (glued d).2.length (glued d).2 s.snd) (fun d => 80 * (glued d).2.flatten.length) hl
      (ev_id (h.le le_rfl)) (Ev.blank (r := fun (_ : Unit) s => s = num 0) (x := ()) (h := ⟨rfl⟩)) (fun _ e => e ▸ ⟨rfl, many_nil.2 rfl⟩)
      (fun d y t e u s p q => ?_) fun _ => id
    · have B : Ev E w ((glued l).1.toList ++ (glued l).2) (many ex (joined l).length) _ _ :=
        A.comp (c' := .ite .fst (.pair (.comp .snd .fst) .snd) .snd) (m' := 10) fun s q => by
          rw [joined, List.length_reverse]
          rcases e : (glued l).1 with _ | p <;> rw [e] at q
          · exact ⟨_, _, run_else (by rw [run, show s.fst = num 0 from q.1]) rfl, q.2, by decide⟩
          · exact ⟨_, _, run_then rfl (by have := q.1.1; intro z; rw [z] at this; simp [Val.fst] at this) rfl, many.cons q.1.2 q.2, by decide⟩
      have := joined_length l; have := glued_bits l
      have hj : ((glued l).1.toList ++ (glued l).2).length = (joined l).length := by rw [joined, List.length_reverse]
      have := evRev B (by omega)
      rw [hj] at this
      exact this.le (by omega)
    · rw [glued_snoc]
      rcases e' : glued d with ⟨_ | x, o⟩ <;> rw [e'] at q
      · exact ⟨_, ⟨_, _, run_else ((show run E _ _ = pure (s.fst, 5) from rfl).trans (by rw [show s.fst = num 0 from q.1])) rfl, ⟨⟨rfl, p⟩, q.2⟩, le_rfl⟩,
          by simp [glue]⟩
      · have P : Ev E (pair (pair w s) u) x (sized _) (.comp .snd (.comp .fst (.comp .snd .fst))) 7 := ⟨_, _, rfl, ex_sized q.1.2, le_rfl⟩
        have Q : Ev E (pair (pair w s) u) y (sized _) .snd 1 := ev_snd (ex_sized p)
        have N : Ev E (pair (pair w s) u) () (fun _ t => t = num 0) (.num 0) 1 := ⟨_, _, rfl, rfl, le_rfl⟩
        have R : Ev E (pair (pair w s) u) () (fun _ t => t = s.snd) (.comp .snd (.comp .snd .fst)) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
        obtain ⟨_, j, z1, ⟨_, _, rfl, rfl, z, _, rfl, z2, rfl⟩, z3⟩ :=
          (N.two ((inferInstance : Ev E (pair (pair w s) u) (x ++ y) (sized _) _ _).two R)).out
        have := wd_le (8 * x.length + 2)
        refine ⟨5 + j + 1, ⟨pair (num 0) (pair z s.snd), _, run_then (x := s.fst) rfl
          (by have := q.1.1; intro z; rw [z] at this; simp [Val.fst] at this) z1,
          ⟨rfl, many.cons z2.1 q.2⟩, le_rfl⟩, ?_⟩
        simp only [glue, Option.elim, List.flatten_cons, List.length_append]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem rounds_flatten (l : List Bytes) : ∀ i, (joined^[i] l).flatten = l.flatten
  | 0 => rfl | i + 1 => by rw [Function.iterate_succ_apply', (glued_spec _).1, rounds_flatten l i]
theorem rounds_short (l : List Bytes) : ∀ i j, l.length ≤ 2 ^ (j + i) → (joined^[i] l).length ≤ 2 ^ j
  | 0, _, h => h
  | i + 1, j, h => by
    have := rounds_short l i (j + 1) (by rwa [add_right_comm]); have := joined_length (joined^[i] l)
    rw [Function.iterate_succ_apply']; rw [pow_succ] at *; omega
theorem flat_made : Made 900 fun g => ∀ E (l : List Bytes) w k, l.length < 2 ^ 257 → many ex k l w →
    Ev E w l.flatten ex g (1400 * l.length + 20560 * l.flatten.length + 2 ^ 19) := by
  apply Exists.intro; refine ⟨fun E l w k hl h => ?_, ?_⟩
  · have A := evRounds (E := E) (v := w) (f := joined) (x := l) (g := join_made.code) (n := 80 * l.flatten.length + 1100)
      (fun _ x s => many ex x.length x s ∧ x.length ≤ l.length) (fun i => 1400 * (l.length - (joined^[i] l).length))
      (ev_id ⟨h.le le_rfl, le_rfl⟩) fun i _ s p => by
        have := joined_length (joined^[i] l); have q := p.2
        have J := join_made.spec E _ s _ (q.trans_lt hl) p.1
        rw [rounds_flatten] at J; rw [Function.iterate_succ_apply']
        refine ⟨_, J.as fun _ z => ⟨z, ?_⟩, by omega⟩
        rcases Nat.eq_zero_or_pos (joined^[i] l).length with e | e <;> omega
    have S := rounds_short l 257 0 (by simpa using hl.le)
    have F := rounds_flatten l 257
    refine (A.comp (c' := .ite .id .fst (.num 1)) (m' := 4) fun s p => ?_).le (by omega)
    generalize joined^[257] l = o at S F p
    rcases o with _ | ⟨y, _ | _⟩
    · exact ⟨_, _, run_else (by rw [many_nil.1 p.1]; rfl) rfl, F ▸ rfl, by decide⟩
    · obtain ⟨u, t, rfl, q, -⟩ := p.1.split
      exact ⟨_, _, run_then rfl Val.noConfusion rfl, by rw [← F, List.flatten_singleton]; exact q, by decide⟩
    · simp at S
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Wire
