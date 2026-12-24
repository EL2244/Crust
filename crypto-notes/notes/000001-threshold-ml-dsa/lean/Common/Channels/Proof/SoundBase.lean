import Common.Channels.Proof.Shape
/-! # Facts that hold but for a small chance, along runs of channel code -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal

section Likely
variable {α β Q σ : Type} {R : Q → Type} {p : PMF α} {P P' : α → Prop} {ε ε' : ℝ≥0∞}
/-- `P` fails with chance `ε` at most. -/
def Likely (p : PMF α) (P : α → Prop) (ε : ℝ≥0∞) : Prop := mean p (fun a => ind (¬ P a)) ≤ ε
theorem Likely.mono (h : Likely p P ε) (hP : ∀ a, P a → P' a) (he : ε ≤ ε') : Likely p P' ε' :=
  (mean_ind_mono _ fun a _ n k => n (hP a k)).trans (h.trans he)
theorem Likely.pure {a : α} (h : P a) : Likely (.pure a) P 0 := by rw [Likely, mean_pure, ind_neg (not_not.2 h)]
theorem Likely.sure (h : ∀ a, P a) : Likely p P 0 := mean_le _ fun a _ => (ind_neg (not_not.2 (h a))).le
theorem Likely.map {f : α → β} {P : β → Prop} (h : Likely p (fun a => P (f a)) ε) : Likely (p.map f) P ε := by
  rw [Likely, mean_map]; exact h
theorem Likely.bind {f : α → PMF β} {P₂ : β → Prop} (h : Likely p P ε) (hf : ∀ a, P a → Likely (f a) P₂ ε') :
    Likely (p.bind f) P₂ (ε + ε') := by
  rw [Likely, mean_bind]
  refine (mean_le_add_bad _ (g' := fun _ => ε') (B := fun a => ¬ P a) (fun _ => mean_ind_le_one ..)
    fun a _ k => hf a (not_not.1 k)).trans ?_
  rw [mean_const, add_comm]; exact add_le_add_left h _
theorem Likely.bind0 {f : α → PMF β} {P₂ : β → Prop} (h : Likely p P 0) (hf : ∀ a, P a → Likely (f a) P₂ ε) :
    Likely (p.bind f) P₂ ε := zero_add ε ▸ h.bind hf
theorem Likely.avoid [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α → β) (e : (unif α).map f = unif β)
    (S : Finset β) {k : ℕ} (hk : #S ≤ k) : Likely (unif α) (f · ∉ S) (k / Fintype.card β) := by
  have := mean_unif_set (S : Set β) k (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hk)
  rw [← e, mean_map] at this
  simpa only [Likely, not_not, mem_coe] using this
/-- Two hosts that give the same answers while an invariant holds, but for errors of two kinds. -/
theorem win_le_of_likely {h h' : (x : Q) → σ → PMF (R x × σ)} {Inv : ℕ → σ → Prop} {c : Q → ℕ} {o : Q → Bool} {δ δ' : ℝ≥0∞}
    (step : ∀ x s m, c x ≤ m → Inv m s → ∃ (γ : Type) (p : PMF γ) (f g : γ → R x × σ), h x s = p.map f ∧ h' x s = p.map g ∧
      Likely p (fun r => f r = g r ∧ Inv (m - c x) (f r).2) (c x * δ + (o x).toNat * δ'))
    (A : Prog Q R Prop) {m n : ℕ} (hm : A.Spent c m) (hn : A.Calls o n) {s : σ} (hs : Inv m s) :
    win h A s ≤ win h' A s + (m * δ + n * δ') := by
  induction A generalizing m n s with
  | ret a => simp only [win_ret]; exact le_self_add
  | draw p k ih =>
    simp only [win_draw]
    rw [← mean_add_const]
    exact mean_mono _ fun b _ => ih b (hm b) (hn b) hs
  | ask x k ih =>
    obtain ⟨γ, p, f, g, e, e', l⟩ := step x s m hm.1 hs
    rw [win_ask, win_ask, e, e', mean_map, mean_map]
    refine (mean_le_add_bad _ (g' := fun r => win h' (k (g r).1) (g r).2 + ((m - c x : ℕ) * δ + (n - (o x).toNat : ℕ) * δ'))
      (B := fun r => ¬ (f r = g r ∧ Inv (m - c x) (f r).2)) (fun _ => win_le_one ..) fun r _ b => ?_).trans ?_
    · obtain ⟨b1, b2⟩ := not_not.1 b
      rw [← b1]
      exact ih _ (hm.2 _) (hn.2 _) b2
    · rw [mean_add_const, add_assoc]
      refine add_le_add_right ((add_le_add_right l _).trans_eq ?_) _
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm.1
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn.1
      simp only [Nat.add_sub_cancel]; push_cast; ring
end Likely

variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} (bad : τ.Id → Prop)
/-- The primitives on the simulator's tables. -/
def onTables (c : Option τ.Id) (x : Γ.Prim) (z : Γ.Net × Table Γ) : PMF (x.Ans × Γ.Net × Table Γ) :=
  (lawWith (lookH (ρ := ρ) bad) (serve Γ.random bad c x z) (.init ρ)).map Prod.fst
theorem law_serve_prim (c : Option τ.Id) (x : Γ.Prim) (z : Γ.Net × Table Γ) (b : Board ρ) :
    lawWith (lookH bad) (serve Γ.random bad c x z) b = (onTables bad c x z).map (·, b) := by
  have two {X Y β : Type} [Fintype Y] [Nonempty Y] (T : X → Option Y) (k : X) (f : Y × (X → Option Y) → β) :
      lawWith (lookH bad) (f <$> lookup T k) b =
        ((lawWith (lookH (ρ := ρ) bad) (f <$> lookup T k) (.init ρ)).map Prod.fst).map (·, b) := by
    simp only [lawWith_map, law_lookup, PMF.map_comp]; rfl
  have one {β : Type} (a : β) : lawWith (lookH bad) (pure a) b =
      ((lawWith (lookH (ρ := ρ) bad) (pure a) (.init ρ)).map Prod.fst).map (·, b) := by
    erw [lawWith, lawWith, PMF.pure_map, PMF.pure_map]
  rw [onTables]
  cases x with
  | stream j x =>
    cases c with
    | none => exact one _
    | some i => simp only [serve]; split_ifs; exacts [one _, one _, two ..]
  | G a j r => exact two ..
  | key => exact one _
theorem law_run {β : Type} (s : Sim Γ) (c : Option τ.Id) (p : Γ.Code β) (b : Board ρ) :
    lawWith (lookH bad) (s.run bad c p) b = (lawWith (onTables bad c) p (s.net, s.tags)).map
      fun r => ((r.1, { s with net := r.2.1, tags := r.2.2 }), b) := by
  have key (z : Γ.Net × Table Γ) : lawWith (lookH bad) (p.serve (serve Γ.random bad c) z) b =
      (lawWith (onTables bad c) p z).map (·, b) := by
    induction p generalizing z with
    | ret a => erw [lawWith, lawWith, PMF.pure_map]; rfl
    | draw q k ih => simp only [Prog.serve, lawWith, ih, PMF.map_bind]; rfl
    | ask x k ih =>
      erw [Prog.serve, lawWith_seq, law_serve_prim, lawWith, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => ih r.1 r.2)
  rw [Sim.run, lawWith_map]
  erw [key, PMF.map_comp]; rfl
variable {bad}
theorem tables_stream {i j : τ.Id} (hi : ¬ bad i) (x : Γ.Input) (z : Γ.Net × Table Γ) :
    onTables bad (some i) (.stream j x) z = if bad j then .pure (Γ.F (z.1.named (Γ.keyOf x.2.2.2.1.1) i j) (Γ.hashed x), z)
      else ((z.2 (Γ.handle i j x, x)).elim (unif _) .pure).map fun y => (y, z.1, update z.2 (Γ.handle i j x, x) (some y)) := by
  simp only [onTables, serve, if_neg hi]
  split_ifs
  · erw [lawWith, PMF.pure_map]; rfl
  · simp only [Suite.random, lawWith_map, PMF.map_comp]
    exact (congrArg _ (law_lookup ..)).trans ((PMF.map_comp ..).trans rfl)
theorem tables_G (c : Option τ.Id) (a j r) (z : Γ.Net × Table Γ) :
    onTables bad c (.G a j r) z = ((z.1.G (a, j, r)).elim (unif _) .pure).map
      fun y => (y, { z.1 with G := update z.1.G (a, j, r) (some y) }, z.2) := by
  simp only [onTables, serve, lawWith_map, PMF.map_comp]
  erw [law_lookup _ z.1.G (a, j, r), PMF.map_comp, PMF.map_comp]; rfl
end Common.Channels
