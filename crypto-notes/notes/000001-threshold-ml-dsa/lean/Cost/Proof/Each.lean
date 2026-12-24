import Cost.Proof.Sim
import Cost.Proof.Shape
/-! # Loops in programs: rounds, foldlM, each and mapM -/
noncomputable section
set_option linter.unusedVariables false
namespace Cost
open Classical Common Val
open Data (code)
open scoped ENNReal
variable {Q α β σ : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library}
  {v : Val} {r : Rep α} {r' : Rep β} {c c' c'' : Code} {n n' n'' N : ℕ}

/-- At most k rounds of step, which goes on with a state or stops with a value. -/
def rounds (step : σ → Prog Q R (σ ⊕ β)) (last : σ → β) : ℕ → σ → Prog Q R β
  | 0, s => .ret (last s) | k + 1, s => (step s).bind fun | .inl s => rounds step last k s | .inr b => .ret b
/-- The rule for loops. left k s bounds the steps to come from the state s with k rounds left, so costs may be spread. -/
theorem Sim.again {step : σ → Prog Q R (σ ⊕ β)} {last : σ → β} {f : Val → Run (Val × ℕ)} {S : ℕ → Rep σ}
    {left : ℕ → σ → ℕ} (done : ∀ s w, S 0 s w → r' (last s) w ∧ 1 ≤ left 0 s)
    (next : ∀ k s w, S (k + 1) s w → Sim δ J (fun a (y : Val × ℕ) g => match a with
      | .inl s' => y.1.fst ≠ num 0 ∧ S k s' y.1.snd ∧ y.2 + g + (k + 1).size + left k s' ≤ left (k + 1) s
      | .inr b => y.1.fst = num 0 ∧ r' b y.1.snd ∧ y.2 + g + (k + 1).size ≤ left (k + 1) s) (step s) (f w)) :
    ∀ k s w, S k s w → Sim δ J (fun b (y : Val × ℕ) g => r' b y.1 ∧ y.2 + g ≤ left k s) (rounds step last k s) (again f k w)
  | 0, s, w, h => .ret (done s w h)
  | k + 1, s, w, h => by
    refine (next k s w h).bind ?_
    rintro (s' | b) y g ⟨h1, h2, h3⟩
    · change Sim _ _ _ _ (Prog.bind (if y.1.fst = num 0 then _ else _) _)
      rw [if_neg h1]
      exact (Sim.again done next k s' _ h2).right _ fun b z g' ⟨h4, h5⟩ => ⟨h4, by simp only; omega⟩
    · change Sim _ _ _ _ (Prog.bind (if y.1.fst = num 0 then _ else _) _)
      rw [if_pos h1]
      exact .ret ⟨h2, by simp only; omega⟩
theorem foldlM_rounds (f : β → α → Prog Q R β) : ∀ (l : List α) (b : β), l.foldlM f b = rounds
    (fun s : List α × β => match s.1 with | [] => .ret (.inr s.2) | a :: l => (f s.2 a).bind fun b => .ret (.inl (l, b)))
    (·.2) l.length (l, b)
  | [], b => rfl
  | a :: l, b => by
    rw [List.foldlM_cons, List.length_cons, rounds, bind_bind]
    exact congrArg (Prog.bind _) (funext fun b => foldlM_rounds f l b)
/-- The loop's state is v, the rest of the list and the value so far. -/
abbrev foldBody (c : Code) : Code := .pair (.num 1) (.pair .fst (.pair (.comp .snd (.comp .fst .snd))
  (.comp c (.pair (.pair .fst (.comp .snd .snd)) (.comp .fst (.comp .fst .snd))))))
abbrev foldCode (c c' c'' : Code) : Code :=
  .comp (.comp .snd .snd) (.comp (.loop (foldBody c'')) (.comp (.pair (.comp .fst .snd) .id) (.pair .id (.pair c c'))))
/-- I i holds the value so far when i items are left. -/
theorem Ex.fold {f : β → α → Prog Q R β} {b : β} {l : List α} {k : ℕ} (I : ℕ → Rep β) (h : Ev E v l (many r k) c n)
    (h' : Ev E v b (I l.length) c' n') (step : ∀ i < l.length, ∀ (y : Held (I (i + 1))) (z : Held r),
      Ex E δ J (pair (pair v y.w) z.w) (f y.a z.a) (I i) c'' n'') :
    Ex E δ J v (l.foldlM f b) (I 0) (foldCode c c' c'') (n + n' + k * (n'' + k.size + 23) + 16) := by
  obtain ⟨x, y, m, e₁, h1, h4, h5⟩ := evTwice h h'
  refine ⟨?_⟩
  rw [foldlM_rounds, run, run, run, run, e₁]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (again _ x.rounds (pair v (pair x y))) _) _)
  rw [h1.2.1]
  refine ((Sim.again (r' := fun b w => I 0 b w.snd.snd) (left := fun i _ => i * (n'' + k.size + 23) + 1)
    (S := fun i s w => i ≤ l.length ∧ s.1.length = i ∧ w.fst = v ∧ many r k s.1 w.snd.fst ∧ I i s.2 w.snd.snd)
    (fun s w h => ⟨h.2.2.2.2, by omega⟩) ?_ _ _ _ ⟨le_rfl, rfl, rfl, h1, h4⟩).right' _).right _ ?_
  · rintro i ⟨_ | ⟨a, l'⟩, b⟩ w ⟨g1, g2, rfl, g4, g5⟩
    · cases g2
    obtain ⟨u, t, e, g6, g7⟩ := g4.split
    have := step i g1 ⟨b, _, g5⟩ ⟨a, w.snd.fst.fst, by rw [e]; exact g6⟩
    refine ((((this.out.maps (fun b => Sum.inl (l', b)) _).right' _).right' _).right' _).mono ?_
    rintro _ _ g ⟨_, ⟨_, ⟨_, ⟨b', z, ⟨k1, k2⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have := Nat.size_le_size (g1.trans h1.1)
    exact ⟨by simp [Val.fst], ⟨by omega, by simpa using g2, rfl, by change many r k l' w.snd.fst.snd; rw [e]; exact g7, k1⟩,
      by simp only [Nat.size_one, Nat.succ_mul]; omega⟩
  · rintro b _ g ⟨z, ⟨k1, k2⟩, rfl⟩
    have := Nat.mul_le_mul_right (n'' + k.size + 23) h1.1
    exact ⟨k1, by simp only; omega⟩
instance Ex.foldlM {f : β → α → Prog Q R β} {b : β} {l : List α} {k : ℕ} {s : Held r' → Held r → Rep β} {s' : Held r' → Rep β}
    {r₁ : Rep β} [h : Ev E v l (many r k) c n] [h' : Ev E v b r' c' n']
    [h'' : ∀ (y : Held r') (z : Held r), Ex E δ J (pair (pair v y.w) z.w) (f y.a z.a) (s y z) c'' n'']
    [e : ∀ y, Const (s y) (s' y)] [e' : Const s' r₁] [u : Sub r₁ r'] :
    Ex E δ J v (l.foldlM f b) r' (foldCode c c' c'') (n + n' + k * (n'' + k.size + 23) + 16) := by
  obtain rfl := e'.out
  exact Ex.fold (fun _ => r') h h' fun i _ y z => ((e y).out ▸ h'' y z).mono u.out le_rfl

/-! ## each -/
/-- A round of each writes the value of c at the number of the round. -/
abbrev eachBody (c : Code) : Code := ap .put .snd (.pair (.comp .snd .fst) (.comp c .fst))
theorem run_eachBody (i : ℕ) (s : Val) : run E (round (eachBody c)) (pair (pair v (num i)) s) =
    (run E c (pair v (num i))).bind fun y =>
      .ret (pair (num 1) (pair (pair v (num (i + 1))) (s.put (num i).path y.1)), y.2 + 3 * i.size + 28) := by
  simp only [run]
  change ((((((run E c (pair v (num i))).bind _).bind _).bind _).bind _).bind _).bind _ = _
  simp only [bind_bind]
  refine congrArg _ (funext fun y => congrArg Prog.ret (Prod.ext rfl ?_))
  simp only [Op.run, Val.snd, Val.fst, Val.nat, Val.size, Nat.size_one]; omega
theorem again_each : ∀ (k i : ℕ) (f : Fin k → Prog Q R β) (s : Val), i + k ≤ N →
    (∀ j : Fin k, Ex E δ J (pair v (num (i + j))) (f j) r' c n) →
    Sim δ J (fun g (y : Val × ℕ) e => (∀ j : Fin k, r' (g j) (y.1.snd.get (num (i + j)).path)) ∧
      (∀ j < i, y.1.snd.get (num j).path = s.get (num j).path) ∧ y.2 + e ≤ k * (n + 4 * N.size + 28) + 1)
      (each k f) (again (run E (round (eachBody c))) k (pair (pair v (num i)) s))
  | 0, i, f, s, _, _ => .ret ⟨fun j => j.elim0, fun _ _ => rfl, by simp⟩
  | k + 1, i, f, s, hk, h => by
    rw [again, run_eachBody]
    refine Sim.bind ((h 0).out.right' _) ?_
    rintro a _ g ⟨y, ⟨h1, h2⟩, rfl⟩
    change Sim _ _ _ _ (Prog.bind (if num 1 = num 0 then _ else _) _)
    rw [if_neg (by simp)]
    refine ((again_each k (i + 1) (fun j => f j.succ) (s.put (num i).path y.1) (by omega) fun j => by
      rw [Nat.add_right_comm]; exact h j.succ).maps _ _).mono ?_
    rintro _ _ g' ⟨a', z, ⟨h3, h4, h5⟩, rfl, rfl⟩
    have := Nat.size_le_size (show i ≤ N by omega); have := Nat.size_le_size (show k + 1 ≤ N by omega)
    refine ⟨fun j => ?_, fun j hj => ?_, by simp only [Nat.succ_mul] at *; omega⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · change r' a (z.1.snd.get (num i).path); rw [h4 i (by omega), get_put, if_pos rfl]; exact h1
      · have := h3 j; rwa [Nat.add_right_comm] at this
    · change z.1.snd.get _ = _; rw [h4 j (by omega), get_put, if_neg (by simp; omega)]
/-- As many rounds of c as cn gives, from the state that c' gives. -/
abbrev times (cn c' c : Code) : Code := .comp .snd (.comp (.loop (round c)) (.pair cn (.pair (.pair .id (.num 0)) c')))
theorem size_fin {k : ℕ} (j : Fin k) (h : k ≤ N) : sized (wd N) j (num j) :=
  ⟨rfl, wd_eq N ▸ Nat.succ_le_succ (Nat.size_le_size (j.isLt.le.trans h))⟩
instance Ex.each {k : ℕ} {f : Fin k → Prog Q R β} {s : Held (sized (wd N) : Rep (Fin k)) → Rep β}
    [hk : Up E v k N c' n'] [h : ∀ i : Held (sized (wd N) : Rep (Fin k)), Ex E δ J (pair v i.w) (f i.a) (s i) c n]
    [e : Const s r'] : Ex E δ J v (each k f) (table r') (times c' (.num 0) (eachBody c)) (N * (n + 4 * N.size + 28) + n' + 12) := by
  obtain rfl := e.out
  obtain ⟨_, m, g1, ⟨rfl, g2⟩, g3⟩ := hk.ev.out
  refine ⟨?_⟩
  simp only [run, g1]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (again (run E (round (eachBody c))) k (pair (pair v (num 0)) (num 0))) _) _)
  refine ((again_each (r' := r') (N := N) (n := n) k 0 f (num 0) (by omega) fun j => ?_).right' _).right _ ?_
  · rw [Nat.zero_add]; exact h ⟨j, num j, size_fin j g2⟩
  · rintro g _ e ⟨y, ⟨h1, -, h2⟩, rfl⟩
    have := Nat.mul_le_mul_right (n + 4 * N.size + 28) g2
    exact ⟨fun j => by have := h1 j; rwa [Nat.zero_add] at this, by simp only [Nat.size_zero]; omega⟩
end Cost
