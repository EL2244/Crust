import Cost.Proof.StepCase
/-! # Programs that may fail

The rules read OptionT.run of a program as it stands. The result is held as an option. -/
noncomputable section
set_option linter.unusedVariables false
namespace Cost
open Classical Common Val
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library} {v : Val} {r : Rep α} {r' r₁ r₂ : Rep β}
  {c c' c'' : Code} {n n' n'' : ℕ}

theorem maybe_mono {s : Rep α} (h : ∀ a w, r a w → s a w) : ∀ o w, maybe r o w → maybe s o w
  | none, _, u => u | some _, _, u => ⟨u.1, h _ _ u.2⟩
instance Ex.optPure {a : α} {T : Rep (Option α)} [h : Ex E δ J v (Pure.pure (some a)) T c n] :
    Ex E δ J v (OptionT.run (Pure.pure a : OptionT (Prog Q R) α)) T c n := h
instance Ex.optFailure : Ex E δ J v (OptionT.run (failure : OptionT (Prog Q R) α)) (maybe never) (.num 0) 1 :=
  ⟨.ret ⟨rfl, le_rfl⟩⟩
instance Ex.optMk {p : Prog Q R (Option α)} {T : Rep (Option α)} [h : Ex E δ J v p T c n] :
    Ex E δ J v (OptionT.run (OptionT.mk p)) T c n := h
instance Ex.optLift {p : Prog Q R α} {T : Rep (Option α)} [h : Ex E δ J v (some <$> p) T c n] :
    Ex E δ J v (OptionT.run (OptionT.lift p)) T c n := h
/-- After c, the code c' runs on the input with the value, unless c failed. -/
abbrev orFail (c c' : Code) : Code := .comp (.ite .snd (.comp c' (.pair .fst (.comp .snd .snd))) (.num 0)) (.pair .id c)
instance Ex.optBind {m : OptionT (Prog Q R) α} {k : α → OptionT (Prog Q R) β} {T : Rep (Option α)} {f : Held r → Rep (Option β)}
    {T' : Rep (Option β)} [h : Ex E δ J v m.run T c n] [i : AsMaybe T r]
    [h' : ∀ z : Held r, Ex E δ J (pair v z.w) (k z.a).run (f z) c' n'] [e : Const f T'] [i' : AsMaybe T' r'] :
    Ex E δ J v (OptionT.run (m >>= k)) (maybe r') (orFail c c') (n + n' + 11) := by
  obtain rfl := e.out
  refine ⟨Sim.next (k := fun o : Option α => match o with | some a => (k a).run | none => Pure.pure none) h
    fun a w j g hr hn => ?_⟩
  have hr := i.out _ _ hr
  rw [run]
  change Sim _ _ _ _ (Prog.bind (if w = num 0 then _ else _) _)
  cases a with
  | none => rw [if_pos (show w = num 0 from hr)]; exact .ret ⟨rfl, by simp only [Nat.size_zero]; omega⟩
  | some a =>
    rw [if_neg (by rintro rfl; exact absurd hr.1 (by simp [Val.fst]))]
    refine ((h' ⟨a, w.snd, hr.2⟩).out.right' _).right _ ?_
    rintro b _ g' ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨i'.out _ _ h1, by simp only at *; omega⟩
instance Ex.optIte {P : Prop} {d : PLift (Decidable P)} {m m' : OptionT (Prog Q R) α} {T : Rep (Option α)}
    [h : Ex E δ J v (@_root_.ite _ P d.down m.run m'.run) T c n] : Ex E δ J v (OptionT.run (@_root_.ite _ P d.down m m')) T c n := by
  split_ifs at h ⊢ <;> exact h
instance Ex.optElim {o : Option β} {m : OptionT (Prog Q R) α} {k : β → OptionT (Prog Q R) α} {T : Rep (Option α)}
    [h : Ex E δ J v (o.elim m.run fun a => (k a).run) T c n] : Ex E δ J v (OptionT.run (o.elim m k)) T c n := by
  cases o <;> exact h
example {u : Val} (x : ℕ) [Has (sized 9) x u] (l : PMF ℕ) [Listed E l 1 2 (sized 9) 3] : ∃ r c n, Ex E δ J (pair v u)
    (OptionT.run do let y ← OptionT.lift (sample l); if y = x then pure y else failure) r c n := ⟨_, _, _, inferInstance⟩
end Cost
