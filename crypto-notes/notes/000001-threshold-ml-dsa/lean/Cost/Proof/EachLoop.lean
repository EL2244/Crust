import Cost.Proof.EachStep
/-! # each and foldlM in steps that refuse. The state is held after each round as before it. -/
noncomputable section
set_option linter.unusedVariables false
namespace Cost
open Classical Common Val
open Data (code)
open scoped ENNReal
variable {Q α β ε σ γ : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library} {Φ : σ → ℕ} {S S₀ S₁ S₂ S' : Rep σ}
  {re : Rep ε} {v : Val} {r : Rep α} {r' : Rep β} {c c' c'' : Code} {n n' n'' N : ℕ}

/-- A map on the value of a step, with no code. -/
theorem Sim.onOk {m : Steps ε σ R α} {s} {M : Run γ} {P : Except ε α × σ → γ → ℕ → Prop} {T : Except ε β × σ → γ → ℕ → Prop}
    (h : Sim δ J P (m.run.run s) M) (f : α → β) (no : ∀ e s y g, P (.error e, s) y g → T (.error e, s) y g)
    (yes : ∀ a s y g, P (.ok a, s) y g → T (.ok (f a), s) y g) : Sim δ J T ((m >>= fun a => pure (f a)).run.run s) M := by
  rw [← Sim.bind_ret M]
  refine Sim.bind (k := fun p : Except ε α × σ => ExceptT.bindCont (fun a => (Pure.pure (f a) : Steps ε σ R _)) p.1 p.2) h ?_
  rintro ⟨_ | _, s'⟩ y g hP
  exacts [.ret (no _ _ _ _ hP), .ret (yes _ _ _ _ hP)]

/-! ## each -/
abbrev eachOk : Code := .pair (.num 1) (.pair
  (.pair (.comp .fst (.comp .fst .fst)) (ap .add (.comp .snd (.comp .fst .fst)) (.num 1)))
  (.pair (.pair (.num 1) (ap .put (.comp .snd (.comp .fst (.comp .snd .fst)))
    (.pair (.comp .snd (.comp .fst .fst)) (.comp .snd (.comp .fst .snd))))) (.comp .snd .snd)))
/-- The values from place i on, beside the cells of acc below i. -/
def fromOn {k : ℕ} (r : Rep β) (i : ℕ) (acc : Val) : Rep (Fin k → β) := fun g w =>
  (∀ j : Fin k, r (g j) (w.get (num (i + j)).path)) ∧ ∀ j < i, w.get (num j).path = acc.get (num j).path
theorem again_eachSt : ∀ (k i : ℕ) (f : Fin k → Steps ε σ R β) (acc : Val) (s t), i + k ≤ N →
    (∀ j : Fin k, St E δ J Φ re (pair v (num (i + j))) S (f j) r' S c n) → S s t →
    Sim δ J (fun a (y : Val × ℕ) g => outcome re (fromOn r' i acc) a.1 y.1.snd.fst ∧ S a.2 y.1.snd.snd ∧
      y.2 + g + Φ a.2 ≤ k * (n + 4 * N.size + 65) + 1 + Φ s) ((each k f).run.run s)
      (again (run E (stRound c eachOk)) k (pair (pair v (num i)) (pair (pair (num 1) acc) t)))
  | 0, i, f, acc, s, t, _, _, hS => .ret ⟨⟨rfl, fun j => j.elim0, fun _ _ => rfl⟩, hS, by simp⟩
  | k + 1, i, f, acc, s, t, hk, h, hS => by
    have := Nat.size_le_size (show i ≤ N by omega); have := Nat.size_le_size (show k + 1 ≤ N by omega)
    refine Sim.stRound ((h 0).out s t hS) (fun e s' y g ⟨h1, h2, h3⟩ => ⟨h1.1, fun j hj => ⟨⟨rfl, h1.2⟩, h2, by
      simp only [Nat.succ_mul] at *; omega⟩⟩) fun a s' y g ⟨h1, h2, h3⟩ => ⟨by rw [h1.1]; simp,
        pair (num 1) (pair (pair v (num (i + 1))) (pair (pair (num 1) (acc.put (num i).path y.1.fst.snd)) y.1.snd)),
        3 * i.size + 50, congrArg Prog.ret (Prod.ext rfl ?_), fun d hd => ?_⟩
    · simp only [Op.run, Val.snd, Val.fst, Val.nat, Val.size, Nat.size_one]; omega
    rw [if_neg (by simp [Val.fst])]
    refine (again_eachSt k (i + 1) (fun j => f j.succ) _ s' _ (by omega) (fun j => by
      rw [Nat.add_right_comm]; exact h j.succ) h2).onOk _ ?_ ?_
    · exact fun e s₂ z g' ⟨h4, h5, h6⟩ => ⟨h4, h5, by simp only [Nat.succ_mul] at *; omega⟩
    · rintro b s₂ z g' ⟨⟨h0, h4, h5⟩, h6, h7⟩
      refine ⟨⟨h0, fun j => ?_, fun j hj => ?_⟩, h6, by simp only [Nat.succ_mul] at *; omega⟩
      · refine Fin.cases ?_ (fun j => ?_) j
        · change r' a (z.1.snd.fst.snd.get (num i).path); rw [h5 i (by omega), get_put, if_pos rfl]; exact h1.2
        · have := h4 j; rwa [Nat.add_right_comm] at this
      · change z.1.snd.fst.snd.get _ = _; rw [h5 j (by omega), get_put, if_neg (by simp; omega)]
abbrev eachStCode (cn c : Code) : Code := .comp .snd (.comp (.loop (stRound c eachOk))
  (.pair (.comp cn .fst) (.pair (.pair .fst (.num 0)) (.pair (.pair (.num 1) (.num 0)) .snd))))
theorem St.each' {k : ℕ} {f : Fin k → Steps ε σ R β} (hk : Ev E v k (upto N) c' n')
    (h : ∀ i : Held (sized (wd N) : Rep (Fin k)), St E δ J Φ re (pair v i.w) S (f i.a) r' S c n) :
    St E δ J Φ re v S (each k f) (table r') S (eachStCode c' c) (N * (n + 4 * N.size + 65) + n' + 17) := ⟨fun s t hS => by
  obtain ⟨_, m, g1, ⟨rfl, g2⟩, g3⟩ := hk.out
  have e₁ : run E (.pair (.comp c' .fst) (.pair (.pair .fst (.num 0)) (.pair (.pair (.num 1) (.num 0)) .snd))) (pair v t) =
      Pure.pure (pair (num k) (pair (pair v (num 0)) (pair (pair (num 1) (num 0)) t)), m + 13) := by
    simp only [run]
    change Prog.bind (Prog.bind (run E c' v) _) _ = _
    rw [g1]
    exact congrArg Prog.ret (Prod.ext rfl (by simp only [Nat.size_zero, Nat.size_one]; omega))
  rw [run, run, e₁]
  refine ((again_eachSt (r' := r') (re := re) (Φ := Φ) (N := N) (n := n) k 0 f (num 0) s t (by omega) (fun j => ?_) hS).right' _).right _ ?_
  · rw [Nat.zero_add]; exact h ⟨j, num j, size_fin j g2⟩
  · rintro a _ e ⟨y, ⟨h1, h2, h3⟩, rfl⟩
    have := Nat.mul_le_mul_right (n + 4 * N.size + 65) g2
    exact ⟨outcome_mono (fun g w u j => by have := u.1 j; rwa [Nat.zero_add] at this) h1, h2, by simp only; omega⟩⟩
instance St.each {k : ℕ} {f : Fin k → Steps ε σ R β} {s : Held (sized (wd N) : Rep (Fin k)) → Rep β}
    {g : Held (sized (wd N) : Rep (Fin k)) → Rep σ} [hk : Up E v k N c' n'] [b : Bare S S₀]
    [h : ∀ i : Held (sized (wd N) : Rep (Fin k)), St E δ J Φ re (pair v i.w) S₀ (f i.a) (s i) (g i) c n] [e : Const s r']
    [d : Drop g S₁] [b' : Bare S₁ S₂] [u : Sub S₂ S₀] :
    St E δ J Φ re v S (each k f) (table r') S₀ (eachStCode c' c) (N * (n + 4 * N.size + 65) + n' + 17) := by
  obtain rfl := e.out
  exact (St.each' hk.ev fun i => (h i).mono (fun _ _ => id) (fun _ _ => id)
    (fun _ _ x => u.out _ _ (b'.out _ _ (d.out i _ _ x))) le_rfl).mono b.out (fun _ _ => id) (fun _ _ => id) le_rfl

/-! ## foldlM -/
/-- The round's input is ((v, value so far), rest of the list). -/
abbrev foldIn (c : Code) : Code := .comp c (.pair (.pair (.comp .fst .fst) (.comp .fst (.comp .snd .fst))) .snd)
abbrev foldOk : Code := .pair (.num 1) (.pair (.pair (.pair (.comp .fst (.comp .fst (.comp .fst .fst)))
  (.comp .snd (.comp .fst .snd))) (.comp .snd (.comp .snd (.comp .fst .fst)))) .snd)
theorem again_foldSt {f : β → α → Steps ε σ R β} {k : ℕ} (I : ℕ → Rep β) : ∀ (l : List α) (b : β) (x y o : Val) (s t),
    (∀ i < l.length, ∀ (y : Held (I (i + 1))) (z : Held r), St E δ J Φ re (pair (pair v y.w) z.w) S (f y.a z.a) (I i) S c n) →
    many r k l x → I l.length b y → o.fst = num 1 → o.snd = y → S s t →
    Sim δ J (fun a (y : Val × ℕ) g => outcome re (I 0) a.1 y.1.snd.fst ∧ S a.2 y.1.snd.snd ∧
      y.2 + g + Φ a.2 ≤ l.length * (n + k.size + 56) + 1 + Φ s) ((l.foldlM f b).run.run s)
      (again (run E (stRound (foldIn c) foldOk)) l.length (pair (pair (pair v y) x) (pair o t)))
  | [], b, x, y, o, s, t, _, _, hb, h1, h2, hS => .ret ⟨⟨h1, h2 ▸ hb⟩, hS, by simp⟩
  | a :: l, b, x, y, o, s, t, h, hl, hb, _, _, hS => by
    obtain ⟨u, x', rfl, g1, g2⟩ := hl.split
    have := Nat.size_le_size hl.1
    simp only [List.length_cons] at *
    refine Sim.stRound (P := fun a (z : Val × ℕ) g => outcome re (I l.length) a.1 z.1.fst ∧ S a.2 z.1.snd ∧
      z.2 + g + Φ a.2 ≤ n + 12 + Φ s) (((h _ (Nat.lt_succ_self _) ⟨b, y, hb⟩ ⟨a, u, g1⟩).out s t hS).right _
        fun _ _ _ ⟨a, b, c⟩ => ⟨a, b, by simp only; omega⟩) (fun e s' z g ⟨h1, h2, h3⟩ => ⟨h1.1, fun j hj =>
      ⟨⟨rfl, h1.2⟩, h2, by simp only [Nat.succ_mul] at *; omega⟩⟩) fun a' s' z g ⟨h1, h2, h3⟩ => ⟨by rw [h1.1]; simp,
        pair (num 1) (pair (pair (pair v z.1.fst.snd) x') z.1), 26, rfl, fun d hd => ?_⟩
    rw [if_neg (by simp [Val.fst])]
    have e : z.1 = pair z.1.fst z.1.snd := by have := h1.1; cases hz : z.1 <;> simp_all [Val.fst, Val.snd]
    change Sim _ _ _ _ (again _ _ (pair (pair (pair v z.1.fst.snd) x') z.1))
    rw [e]
    exact (again_foldSt I l a' x' _ _ s' _ (fun i hi => h i (by omega)) g2 h1.2 h1.1 rfl h2).mono
      fun b w g' ⟨h4, h5, h6⟩ => ⟨h4, h5, by simp only [Nat.succ_mul] at *; omega⟩
abbrev foldStCode (c c' c'' : Code) : Code := .comp .snd (.comp (.loop (stRound (foldIn c'') foldOk)) (.comp
  (.pair (.comp .fst .snd) (.pair (.pair (.pair (.comp .fst .fst) (.comp .snd .snd)) (.comp .fst .snd))
    (.pair (.pair (.num 1) (.comp .snd .snd)) (.comp .snd .fst)))) (.pair .id (.comp (.pair c c') .fst))))
theorem St.fold {f : β → α → Steps ε σ R β} {b : β} {l : List α} {k : ℕ} (I : ℕ → Rep β) (h : Ev E v l (many r k) c n)
    (h' : Ev E v b (I l.length) c' n') (step : ∀ i < l.length, ∀ (y : Held (I (i + 1))) (z : Held r),
      St E δ J Φ re (pair (pair v y.w) z.w) S (f y.a z.a) (I i) S c'' n'') :
    St E δ J Φ re v S (l.foldlM f b) (I 0) S (foldStCode c c' c'') (n + n' + k * (n'' + k.size + 56) + 37) := ⟨fun s t hS => by
  obtain ⟨x, y, m, e₁, h1, h4, h5⟩ := evTwice h h'
  rw [run, run, run, run, run]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (Prog.bind (Prog.bind (run E (.pair c c') v) _) _) _) _) _)
  rw [e₁]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (again _ x.rounds (pair (pair (pair v y) x) (pair (pair (num 1) y) t))) _) _)
  rw [h1.2.1]
  refine ((again_foldSt I l b x y _ s t step h1 h4 rfl rfl hS).right' _).right _ ?_
  rintro a _ g ⟨z, ⟨h6, h7, h8⟩, rfl⟩
  have := Nat.mul_le_mul_right (n'' + k.size + 56) h1.1
  exact ⟨h6, h7, by simp only [Nat.size_one]; omega⟩⟩
instance St.foldlM {f : β → α → Steps ε σ R β} {b : β} {l : List α} {k : ℕ} {s : Held r' → Held r → Rep β}
    {s' : Held r' → Rep β} {g : Held r' → Held r → Rep σ} {g' : Held r' → Rep σ} {r₁ : Rep β} [h : Ev E v l (many r k) c n]
    [h' : Ev E v b r' c' n'] [p : Bare S S₀]
    [h'' : ∀ (y : Held r') (z : Held r), St E δ J Φ re (pair (pair v y.w) z.w) S₀ (f y.a z.a) (s y z) (g y z) c'' n'']
    [e : ∀ y, Const (s y) (s' y)] [e' : Const s' r₁] [u : Sub r₁ r'] [d : ∀ y, Drop (g y) (g' y)] [d' : Drop g' S₁]
    [p' : Bare S₁ S₂] [u' : Sub S₂ S₀] :
    St E δ J Φ re v S (l.foldlM f b) r' S₀ (foldStCode c c' c'') (n + n' + k * (n'' + k.size + 56) + 37) := by
  obtain rfl := e'.out
  exact (St.fold (fun _ => r') h h' fun i _ y z => ((e y).out ▸ h'' y z).mono (fun _ _ => id) u.out
    (fun _ _ x => u'.out _ _ (p'.out _ _ (d'.out y _ _ ((d y).out z _ _ x)))) le_rfl).mono p.out (fun _ _ => id) (fun _ _ => id) le_rfl
end Cost
