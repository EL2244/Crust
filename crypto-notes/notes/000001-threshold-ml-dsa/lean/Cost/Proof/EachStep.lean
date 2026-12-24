import Cost.Proof.Step
import Cost.Proof.Each
/-! # Loops in steps that refuse: retry, each and foldlM, with discard, tryCatch and seqRight -/
noncomputable section
set_option linter.unusedVariables false
namespace Cost
open Classical Common Val
open Data (code)
open scoped ENNReal
variable {Q α β ε σ : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library} {Φ : σ → ℕ} {S S₀ S₁ S₂ S' : Rep σ}
  {re : Rep ε} {v : Val} {r : Rep α} {r' : Rep β} {c c' c'' : Code} {n n' n'' N : ℕ}

instance St.discard {m : Steps ε σ R α} [h : St E δ J Φ re v S m r S' c n] : St E δ J Φ re v S (discard m) any S' c n :=
  ⟨fun s t hS => by
    rw [← Sim.bind_ret (run E c _)]
    refine Sim.bind (k := fun p : Except ε α × σ => ExceptT.bindCont (fun _ => (Pure.pure () : Steps ε σ R _)) p.1 p.2)
      (h.out s t hS) ?_
    rintro ⟨_ | _, s'⟩ y g ⟨h1, h2, h3⟩
    exacts [.ret ⟨h1, h2, h3⟩, .ret ⟨⟨h1.1, trivial⟩, h2, h3⟩]⟩
instance St.seqRight {m : Steps ε σ R α} {m' : Unit → Steps ε σ R β} [h : St E δ J Φ re v S (m >>= fun _ => m' ()) r' S' c n] :
    St E δ J Φ re v S (SeqRight.seqRight m m') r' S' c n := h
/-- After c, the code c' runs on the input with the refusal and on the new state, if c refused. -/
abbrev orCatch (c c' : Code) : Code := .comp (.ite (.comp .fst (.comp .fst .snd)) .snd
  (.comp c' (.pair (.pair (.comp .fst .fst) (.comp .snd (.comp .fst .snd))) (.comp .snd .snd)))) (.pair .id c)
instance St.tryCatch {m : Steps ε σ R α} {k : ε → Steps ε σ R α} {f : Held re → Rep α} {g : Held re → Rep σ} {r₁ r₂ : Rep α}
    [h : St E δ J Φ re v S m r₁ S₁ c n] [h' : ∀ z : Held re, St E δ J Φ re (pair v z.w) S₁ (k z.a) (f z) (g z) c' n']
    [e : Const f r₂] [d : Drop g S₂] [j : Join r₁ r₂ r] [j' : Join S₁ S₂ S'] :
    St E δ J Φ re v S (tryCatch m k) r S' (orCatch c c') (n + n' + 23) := ⟨fun s t hS => by
  obtain rfl := e.out
  refine Sim.bind ((h.out s t hS).right' _) ?_
  rintro ⟨a, s'⟩ _ g ⟨y, ⟨h1, h2, h3⟩, rfl⟩
  change Sim _ _ _ _ (Prog.bind (Prog.bind (if y.1.fst.fst = num 0 then _ else _) _) _)
  cases a with
  | ok a =>
    rw [if_neg (by rw [h1.1]; simp)]
    exact .ret ⟨⟨h1.1, j.left _ _ h1.2⟩, j'.left _ _ h2, by simp only at *; omega⟩
  | error e =>
    rw [if_pos h1.1]
    refine (((((h' ⟨e, _, h1.2⟩).out s' _ h2).right' _).right' _).right _ ?_)
    rintro b _ g' ⟨_, ⟨z, ⟨h4, h5, h6⟩, rfl⟩, rfl⟩
    exact ⟨outcome_mono j.right h4, j'.right _ _ (d.out _ _ _ h5), by simp only at *; omega⟩⟩

/-! ## One round -/
/-- The loop's state is (x, (outcome so far, state)). A round runs c on (x, state), stops at a refusal, and else runs ok. -/
abbrev stRound (c ok : Code) : Code := .comp (.ite (.comp .fst (.comp .fst .snd)) ok (.pair (.num 0) (.pair (.comp .fst .fst)
  (.pair (.pair (.num 0) (.comp .snd (.comp .fst .snd))) (.comp .snd .snd))))) (.pair .id (.comp c (.pair .fst (.comp .snd .snd))))
theorem Sim.stRound {m : Steps ε σ R α} {k : α → Steps ε σ R β} {s} {x acc t : Val} {ok : Code} {j : ℕ}
    {P : Except ε α × σ → Val × ℕ → ℕ → Prop} {T : Except ε β × σ → Val × ℕ → ℕ → Prop}
    (h : Sim δ J P (m.run.run s) (run E c (pair x t)))
    (no : ∀ e s' y g, P (.error e, s') y g → y.1.fst.fst = num 0 ∧ ∀ i ≤ y.2 + 32 + (j + 1).size,
      T (.error e, s') (pair x (pair (pair (num 0) y.1.fst.snd) y.1.snd), i) g)
    (yes : ∀ a s' y g, P (.ok a, s') y g → y.1.fst.fst ≠ num 0 ∧ ∃ u d, run E ok (pair (pair x (pair acc t)) y.1) = pure (u, d) ∧
      ∀ i ≤ y.2 + d + 15 + (j + 1).size, Sim δ J (fun b (z : Val × ℕ) g' => T b (z.1, i + z.2) (g + g')) ((k a).run.run s')
        (if u.fst = num 0 then pure (u.snd, 0) else Cost.again (run E (Cost.stRound c ok)) j u.snd)) :
    Sim δ J T ((m >>= k).run.run s) (Cost.again (run E (Cost.stRound c ok)) (j + 1) (pair x (pair acc t))) := by
  rw [Cost.again, run]
  change Sim _ _ _ _ (Prog.bind (Prog.bind _ _) _)
  rw [bind_bind]
  refine Sim.bind (k := fun p : Except ε α × σ => ExceptT.bindCont k p.1 p.2) ((h.right' _).right' _) ?_
  rintro ⟨a, s'⟩ _ g ⟨_, ⟨y, hP, rfl⟩, rfl⟩
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (if y.1.fst.fst = num 0 then _ else _) _) _) _)
  cases a with
  | error e =>
    rw [if_pos (no e s' y g hP).1]
    change Sim _ _ _ _ (Prog.bind (if num 0 = num 0 then _ else _) _)
    rw [if_pos rfl]
    exact .ret ((no e s' y g hP).2 _ (by simp only [Nat.size_zero]; omega))
  | ok a =>
    obtain ⟨h1, u, d, h2, h3⟩ := yes a s' y g hP
    rw [if_neg h1, h2]
    refine (h3 (y.2 + d + 15 + (j + 1).size) le_rfl).right _ fun b z g' hT => ?_
    convert hT using 2
    simp only; omega

/-! ## retry -/
/-- At most k tries of m, and then the refusal e. -/
def retry (m : Steps ε σ R (Option α)) (e : ε) : ℕ → Steps ε σ R α
  | 0 => throw e | k + 1 => m >>= fun o => o.elim (retry m e k) pure
abbrev retryOk : Code := .ite (.comp .snd (.comp .fst .snd))
  (.pair (.num 0) (.pair (.comp .fst .fst) (.pair (.pair (.num 1) (.comp .snd (.comp .snd (.comp .fst .snd)))) (.comp .snd .snd))))
  (.pair (.num 1) (.pair (.comp .fst .fst) (.pair (.comp .fst (.comp .snd .fst)) (.comp .snd .snd))))
theorem Sim.retry {m : Steps ε σ R (Option α)} {e : ε} {x acc : Val} {S : ℕ → Rep σ} {left : ℕ → σ → ℕ}
    (he : outcome re r (.error e) acc) (done : ∀ s t, S 0 s t → S' s t ∧ 1 + Φ s ≤ left 0 s)
    (next : ∀ k s t, S (k + 1) s t → Sim δ J (fun a (y : Val × ℕ) g => outcome re (maybe r) a.1 y.1.fst ∧
      (a.1 = .ok none → S k a.2 y.1.snd ∧ y.2 + g + 41 + (k + 1).size + left k a.2 ≤ left (k + 1) s) ∧
      (a.1 ≠ .ok none → S' a.2 y.1.snd ∧ y.2 + g + 41 + (k + 1).size + Φ a.2 ≤ left (k + 1) s)) (m.run.run s) (run E c (pair x t))) :
    ∀ k s t, S k s t → Sim δ J (fun a (y : Val × ℕ) g => outcome re r a.1 y.1.snd.fst ∧ S' a.2 y.1.snd.snd ∧
      y.2 + g + Φ a.2 ≤ left k s) ((Cost.retry m e k).run.run s) (Cost.again (run E (Cost.stRound c retryOk)) k (pair x (pair acc t)))
  | 0, s, t, h => .ret ⟨he, (done s t h).1, (done s t h).2⟩
  | k + 1, s, t, h => by
    refine Sim.stRound (next k s t h) (fun e s' y g ⟨h1, _, h3⟩ => ⟨h1.1, fun i hi => ⟨⟨rfl, h1.2⟩, (h3 (by simp)).1, by
      have := (h3 (by simp)).2; simp only at *; omega⟩⟩) fun a s' y g ⟨h1, h2, h3⟩ => ⟨by rw [h1.1]; simp, ?_⟩
    cases a with
    | none =>
      refine ⟨pair (num 1) (pair x (pair acc y.1.snd)), 22, ?_, fun i hi => ?_⟩
      · rw [run]; change Prog.bind (if y.1.fst.snd = num 0 then _ else _) _ = _; rw [if_pos (show _ = num 0 from h1.2)]; rfl
      · rw [if_neg (by simp [Val.fst])]
        exact (Sim.retry he done next k s' _ (h2 rfl).1).mono fun b z g' ⟨h4, h5, h6⟩ =>
          ⟨h4, h5, by have := (h2 rfl).2; simp only at *; omega⟩
    | some a =>
      refine ⟨pair (num 0) (pair x (pair (pair (num 1) y.1.fst.snd.snd) y.1.snd)), 26, ?_, fun i hi => ?_⟩
      · rw [run]; change Prog.bind (if y.1.fst.snd = num 0 then _ else _) _ = _
        rw [if_neg (fun e => by have := h1.2.1; rw [e] at this; simp [Val.fst] at this)]; rfl
      · rw [if_pos (show Val.fst (pair (num 0) _) = num 0 from rfl)]
        exact .ret ⟨⟨rfl, h1.2.2⟩, (h3 (by simp)).1, by have := (h3 (by simp)).2; simp only at *; omega⟩
abbrev retryCode (cn ce c : Code) : Code := .comp .snd (.comp (.loop (stRound c retryOk))
  (.pair (.comp cn .fst) (.pair .fst (.pair (.pair (.num 0) (.comp ce .fst)) .snd))))
/-- The rule with a budget left k s for k more tries from the state s. -/
theorem St.retryBy {m : Steps ε σ R (Option α)} {e : ε} {k b : ℕ} {S : ℕ → Rep σ} {left : ℕ → σ → ℕ}
    (hk : Ev E v k (sized b) c' n') (he : Ev E v e re c'' n'') (done : ∀ s t, S 0 s t → S' s t ∧ 1 + Φ s ≤ left 0 s)
    (next : ∀ k s t, S (k + 1) s t → Sim δ J (fun a (y : Val × ℕ) g => outcome re (maybe r) a.1 y.1.fst ∧
      (a.1 = .ok none → S k a.2 y.1.snd ∧ y.2 + g + 41 + (k + 1).size + left k a.2 ≤ left (k + 1) s) ∧
      (a.1 ≠ .ok none → S' a.2 y.1.snd ∧ y.2 + g + 41 + (k + 1).size + Φ a.2 ≤ left (k + 1) s)) (m.run.run s) (run E c (pair v t)))
    (start : ∀ s t, S k s t → left k s ≤ n + Φ s) :
    St E δ J Φ re v (S k) (retry m e k) r S' (retryCode c' c'' c) (n + n' + n'' + 14) := ⟨fun s t hS => by
  obtain ⟨_, i, h1, ⟨rfl, -⟩, h2⟩ := hk.out; obtain ⟨w, j, h3, h4, h5⟩ := he.out
  have e₁ : run E (.pair (.comp c' .fst) (.pair .fst (.pair (.pair (.num 0) (.comp c'' .fst)) .snd))) (pair v t) =
      Pure.pure (pair (num k) (pair v (pair (pair (num 0) w) t)), i + j + 11) := by
    simp only [run, Val.fst, Val.snd]
    change Prog.bind (Prog.bind (run E c' v) _) _ = _
    rw [h1]
    change Prog.bind (Prog.bind (Prog.bind (Prog.bind (Prog.bind (run E c'' v) _) _) _) _) _ = _
    rw [h3]
    exact congrArg Prog.ret (Prod.ext rfl (by simp only [Nat.size_zero]; omega))
  rw [run, run, e₁]
  refine ((Sim.retry (acc := pair (num 0) w) ⟨rfl, h4⟩ done next k s t hS).right' _).right _ ?_
  rintro a _ g ⟨y, ⟨h6, h7, h8⟩, rfl⟩
  exact ⟨h6, h7, by have := start s t hS; simp only; omega⟩⟩
/-- At most N tries, each paid in full. -/
instance St.retry {m : Steps ε σ R (Option α)} {e : ε} {k : ℕ} {r₀ : Rep ε} [hk : Up E v k N c' n']
    [he : Ev E v e r₀ c'' n''] [u₀ : Sub r₀ re] [h : St E δ J Φ re v S m (maybe r) S₁ c n] [b : Bare S₁ S₂] [u : Sub S₂ S] :
    St E δ J Φ re v S (retry m e k) r S (retryCode c' c'' c) (N * (n + 41 + N.size) + 1 + n' + n'' + 14) := by
  obtain ⟨_, _, -, ⟨-, hN⟩, -⟩ := hk.ev.out
  refine (St.retryBy (S := fun i s t => i ≤ N ∧ S s t) (left := fun i s => i * (n + 41 + N.size) + 1 + Φ s) (b := wd N)
    (hk.ev.mono (fun _ => Sub.out _ _) le_rfl) (he.mono (fun _ => u₀.out _ _) le_rfl) (fun s t h => ⟨h.2, by omega⟩)
    (fun i s t hS => (h.out s t hS.2).mono fun a y g ⟨h1, h2, h3⟩ => ?_) fun s t _ => ?_).mono
    (fun s t h => ⟨hN, h⟩) (fun _ _ => id) (fun _ _ => id) le_rfl
  · have := Nat.size_le_size hS.1; have h4 := u.out _ _ (b.out _ _ h2)
    exact ⟨h1, fun _ => ⟨⟨by omega, h4⟩, by rw [Nat.succ_mul]; omega⟩, fun _ => ⟨h4, by rw [Nat.succ_mul]; omega⟩⟩
  · have := Nat.mul_le_mul_right (n + 41 + N.size) hN; omega
end Cost
