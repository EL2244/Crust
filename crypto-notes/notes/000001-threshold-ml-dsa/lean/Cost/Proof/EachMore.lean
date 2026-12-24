import Cost.Proof.EachHost
import Cost.Proof.StepCase
import Cost.Proof.ShapeFold
import Common.Laws
/-! # mapM, rounds with a last value, and programs in StateT -/
noncomputable section
set_option linter.unusedVariables false
namespace Cost
open Classical Common Val
open Data (code)
open scoped ENNReal
variable {Q α β ε σ : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library} {Φ : σ → ℕ} {S S₀ S₁ S₂ : Rep σ}
  {re : Rep ε} {v : Val} {r : Rep α} {r' : Rep β} {c c' c'' : Code} {n n' n'' N k : ℕ}

/-! ## mapM -/
theorem many_step {l : List β} {i : ℕ} {x : β} {u t : Val} (h : r' x u) (h' : many r' (k - (i + 1)) l t) (e : i < k) :
    many r' (k - i) (x :: l) (pair u t) := (many.cons h h').le (by have := h'.1; simp only [List.length_cons]; omega)
abbrev consIn (c : Code) : Code := .pair (.comp c (.pair (.comp .fst .fst) .snd)) (.comp .snd .fst)
/-- The values of f on a list, last first. -/
theorem Ex.revMap {f : α → Prog Q R β} {l : List α} (h : Ev E v l (many r k) c n)
    (h' : ∀ z : Held r, Ex E δ J (pair v z.w) (f z.a) r' c' n') :
    Ex E δ J v (l.foldlM (fun acc a => (· :: acc) <$> f a) []) (many r' k) (foldCode c (.num 0) (consIn c'))
      (n + 1 + k * (n' + 10 + k.size + 23) + 16) :=
  (Ex.fold (fun i => many r' (l.length - i)) h ⟨_, _, rfl, many_nil.2 rfl, le_rfl⟩ fun i hi y z =>
    ⟨((h' z).out.maps _ _).right _ (by
      rintro _ _ g ⟨a, w, ⟨h1, h2⟩, rfl, rfl⟩
      exact ⟨many_step h1 y.ok hi, by simp only; omega⟩)⟩).mono (fun _ _ u => u.le (u.1.trans h.long)) le_rfl
instance Ex.mapM {f : α → Prog Q R β} {l : List α} {s : Held r → Rep β} {s' : Held (many r' k) → Rep (List β)} {r₁}
    [h : Ev E v l (many r k) c n] [h' : ∀ z : Held r, Ex E δ J (pair v z.w) (f z.a) (s z) c' n'] [e : Const s r']
    [h'' : ∀ z : Held (many r' k), Ev E (pair v z.w) z.a.reverse (s' z) c'' n''] [e' : Const s' r₁] :
    Ex E δ J v (l.mapM f) r₁ (.comp c'' (.pair .id (foldCode c (.num 0) (consIn c'))))
      (n + 1 + k * (n' + 10 + k.size + 23) + 16 + n'' + 3) := by
  obtain rfl := e.out
  rw [List.mapM_eq_reverse_foldlM_cons]
  exact Ex.map (h := Ex.revMap h h') (h' := h'')
abbrev consSt (c : Code) : Code := andThen (.comp c (.pair (.pair (.comp .fst (.comp .fst .fst)) (.comp .snd .fst)) .snd))
  (tagged 1 (.pair .snd (.comp .snd (.comp .fst .fst))))
instance St.mapM {f : α → Steps ε σ R β} {l : List α} {s : Held r → Rep β} {g : Held r → Rep σ}
    {s' : Held (many r' k) → Rep (List β)} {r₁} [h : Ev E v l (many r k) c n] [p : Bare S S₀]
    [h' : ∀ z : Held r, St E δ J Φ re (pair v z.w) S₀ (f z.a) (s z) (g z) c' n'] [e : Const s r'] [d : Drop g S₁]
    [p' : Bare S₁ S₂] [u : Sub S₂ S₀] [h'' : ∀ z : Held (many r' k), Ev E (pair v z.w) z.a.reverse (s' z) c'' n''] [e' : Const s' r₁] :
    St E δ J Φ re v S (l.mapM f) r₁ S₀ (andThen (foldStCode c (.num 0) (consSt c')) (tagged 1 c''))
      (n + 1 + k * (n' + 49 + k.size + 56) + 37 + (n'' + 7) + 23) := by
  obtain rfl := e.out
  rw [List.mapM_eq_reverse_foldlM_cons]
  refine St.map (h := ((St.fold (fun i => many r' (l.length - i)) h ⟨_, _, rfl, many_nil.2 rfl, le_rfl⟩ fun i hi y z => ?_).mono
    p.out (fun _ _ u => u.le (u.1.trans h.long)) (fun _ _ => id) le_rfl)) (h' := h'')
  refine (St.bind' (k := fun b => Pure.pure (b :: y.a)) (r := r') (S₁ := S₀) (n := n' + 12) (n' := 7 + 7) ⟨fun a t hS => ?_⟩
    (fun b => St.pure (h := ⟨_, _, rfl, many_step b.ok y.ok hi, le_rfl⟩)) fun _ _ => id).mono (fun _ _ => id) (fun _ _ => id)
    (fun _ _ => id) (by omega)
  exact ((h' z).out a t hS).right _ fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, u.out _ _ (p'.out _ _ (d.out z _ _ h2)), by simp only; omega⟩

/-! ## rounds -/
/-- The loop's state is ((v, state), value), where the value is 0 until a round stops. -/
abbrev roundsBody (c : Code) : Code := .comp (.ite (.comp .fst .snd) (.pair (.num 0) (.pair (.num 0) .snd))
  (.pair (.num 1) (.pair (.pair (.comp .fst (.comp .fst .fst)) (.comp .snd .snd)) (.num 0)))) (.pair .id (.comp c .fst))
abbrev roundsCode (cn cs c cl : Code) : Code := .comp (.ite .snd (.comp .snd .snd) (.comp cl .fst))
  (.comp (.loop (roundsBody c)) (.pair cn (.pair (.pair .id cs) (.num 0))))
theorem rounds_last (step : σ → Prog Q R (σ ⊕ β)) (last : σ → β) : ∀ k s, rounds step last k s =
    (rounds (β := σ ⊕ β) (fun s => (step s).bind fun x => .ret (Sum.map id Sum.inr x)) Sum.inl k s).bind fun x =>
      .ret (Sum.elim last id x)
  | 0, s => rfl
  | k + 1, s => by
    rw [rounds, rounds, bind_bind, bind_bind]
    refine congrArg _ (funext fun x => ?_)
    cases x with
    | inl s => exact rounds_last step last k s
    | inr b => rfl
/-- At most N rounds of step, each paid in full. -/
theorem Ex.rounds {step : σ → Prog Q R (σ ⊕ β)} {last : σ → β} {s : σ} {cs cl : Code} {a b : ℕ} (hk : Ev E v k (upto N) c' n')
    (hs : Ev E v s S cs a) (h : ∀ z : Held S, Ex E δ J (pair v z.w) (step z.a) (either S r') c n)
    (hl : ∀ z : Held S, Ev E (pair v z.w) (last z.a) r' cl b) :
    Ex E δ J v (Cost.rounds step last k s) r' (roundsCode c' cs c cl) (N * (n + N.size + 23) + n' + a + b + 14) := by
  obtain ⟨_, i, h1, ⟨rfl, hN⟩, h2⟩ := hk.out; obtain ⟨w, j, h3, h4, h5⟩ := hs.out
  have e₁ : run E (.pair c' (.pair (.pair .id cs) (.num 0))) v = Pure.pure (pair (num k) (pair (pair v w) (num 0)), i + j + 5) := by
    simp only [run, h1, h3]
    exact congrArg Prog.ret (Prod.ext rfl (by simp only [Nat.size_zero]; omega))
  refine ⟨?_⟩
  rw [rounds_last, run, run, e₁]
  refine Sim.bind ((Sim.again (last := Sum.inl) (r' := fun (x : σ ⊕ β) u => x.elim (fun s => u.snd = num 0 ∧ ∃ t, u.fst = pair v t ∧ S s t)
      fun y => u.snd.fst = num 1 ∧ r' y u.snd.snd) (left := fun i _ => i * (n + N.size + 23) + 1)
    (S := fun i s u => i ≤ N ∧ ∃ t, u = pair (pair v t) (num 0) ∧ S s t) (fun s u ⟨_, t, e, hS⟩ => ⟨⟨e ▸ rfl, t, e ▸ rfl, hS⟩, by omega⟩)
    ?_ k s _ ⟨hN, w, rfl, h4⟩).right' _) ?_
  · rintro i s _ ⟨hi, t, rfl, hS⟩
    have := Nat.size_le_size hi
    refine Sim.bind (((h ⟨s, t, hS⟩).out.right' _).right' _) ?_
    rintro x _ g ⟨_, ⟨y, ⟨k1, k2⟩, rfl⟩, rfl⟩
    change Sim _ _ _ _ (Prog.bind (Prog.bind (if y.1.fst = num 0 then _ else _) _) _)
    cases x with
    | inl s' =>
      rw [if_pos k1.1]
      exact .ret ⟨by simp [Val.fst], ⟨by omega, _, rfl, k1.2⟩, by simp only [Nat.size_one, Nat.size_zero, Nat.succ_mul]; omega⟩
    | inr y' =>
      rw [if_neg (by rw [k1.1]; simp)]
      exact .ret ⟨rfl, k1, by simp only [Nat.size_zero, Nat.succ_mul]; omega⟩
  · rintro x _ g ⟨y, ⟨k1, k2⟩, rfl⟩
    have := Nat.mul_le_mul_right (n + N.size + 23) hN
    change Sim _ _ _ _ (Prog.bind (Prog.bind (if y.1.snd = num 0 then _ else _) _) _)
    cases x with
    | inl s' =>
      obtain ⟨k3, t, k4, k5⟩ := k1
      obtain ⟨u, m, k6, k7, k8⟩ := (hl ⟨s', t, k5⟩).out
      rw [if_pos k3]
      change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (run E cl y.1.fst) _) _) _)
      rw [k4, k6]
      exact .ret ⟨k7, by simp only; omega⟩
    | inr y' =>
      rw [if_neg (fun e => by have := k1.1; rw [e] at this; simp [Val.fst] at this)]
      exact .ret ⟨k1.2, by simp only; omega⟩

/-! ## A program in StateT, run on a state. Each rule moves the state inward. -/
variable {s : σ} {T : Rep (α × σ)} {T' : Rep (β × σ)}
instance Ex.stPure {a : α} [h : Ex E δ J v (Pure.pure (a, s)) T c n] : Ex E δ J v ((Pure.pure a : StateT σ (Prog Q R) α) s) T c n := h
instance Ex.stBind {m : StateT σ (Prog Q R) α} {f : α → StateT σ (Prog Q R) β}
    [h : Ex E δ J v (m s >>= fun p => f p.1 p.2) T' c n] : Ex E δ J v ((m >>= f) s) T' c n := h
instance Ex.stMap {m : StateT σ (Prog Q R) α} {f : α → β} [h : Ex E δ J v ((fun p => (f p.1, p.2)) <$> m s) T' c n] :
    Ex E δ J v ((f <$> m) s) T' c n := h
instance Ex.stGet {T : Rep (σ × σ)} [h : Ex E δ J v (Pure.pure (s, s)) T c n] :
    Ex E δ J v ((MonadState.get : StateT σ (Prog Q R) σ) s) T c n := h
instance Ex.stRead {f : σ → StateT σ (Prog Q R) β} [h : Ex E δ J v (f s s) T' c n] :
    Ex E δ J v ((MonadState.get >>= f) s) T' c n := h
instance Ex.stSet {x : σ} {T : Rep (PUnit × σ)} [h : Ex E δ J v (Pure.pure ((), x)) T c n] :
    Ex E δ J v ((set x : StateT σ (Prog Q R) PUnit) s) T c n := h
instance Ex.stModify {f : σ → σ} {T : Rep (PUnit × σ)} [h : Ex E δ J v (Pure.pure ((), f s)) T c n] :
    Ex E δ J v ((modify f : StateT σ (Prog Q R) PUnit) s) T c n := h
instance Ex.stLift {p : Prog Q R α} [h : Ex E δ J v ((·, s) <$> p) T c n] : Ex E δ J v ((liftM p : StateT σ (Prog Q R) α) s) T c n := h
instance Ex.stIte {P : Prop} {_ : Decidable P} {m m' : StateT σ (Prog Q R) α}
    [h : Ex E δ J v (@_root_.ite _ P (propDecidable P) (m s) (m' s)) T c n] : Ex E δ J v ((if P then m else m') s) T c n := by
  split_ifs at h ⊢ <;> exact h
instance Ex.stIteClassical {P : Prop} {m m' : StateT σ (Prog Q R) α}
    [h : Ex E δ J v (@_root_.ite _ P (propDecidable P) (m s) (m' s)) T c n] :
    Ex E δ J v ((@_root_.ite _ P (propDecidable P) m m') s) T c n := Ex.stIte
instance Ex.stElim {o : Option β} {m : StateT σ (Prog Q R) α} {f : β → StateT σ (Prog Q R) α}
    [h : Ex E δ J v (o.elim (m s) fun b => f b s) T c n] : Ex E δ J v (o.elim m f s) T c n := by cases o <;> exact h
instance Ex.stRun {m : StateT σ (Prog Q R) α} [h : Ex E δ J v (m s) T c n] : Ex E δ J v (m.run s) T c n := h
end Cost
