import Ml87.Glaze.Centred.Game.Proof.Argument.SaltsSteps
-- A copy of `Glaze.Centred.Game.Proof.Argument.Boards` at the constants of ML-DSA-87.
/-! # Part C: the board answers as the ghost does -/
noncomputable section
namespace Glaze.Game.Argument.Salted
open Common hiding Vec
open Function Classical JointTest
open scoped ENNReal
variable {Γ : Setting} {α β : Type}
attribute [local irreducible] each HashTree.grow HashTree.climb rowOf through pointAt poly coeffs held work HashTree.path leafValues HashTree.walk

theorem leaves_bind {Q : Type} {R : Q → Type} {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) :
    Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem _root_.Glaze.Game.Argument.Tied.of_left {Rel : α → β → Prop} {p : PMF α} (p' : PMF β) (h : ∀ a ∈ p.support, ∀ b, Rel a b) : Tied Rel p p' :=
  fun F F' _ le => by simpa using mean_le p fun a ha => le_mean p' fun b _ => le a b (h a ha b)
/-- Two hosts that are tied until a flag of the first is up. -/
theorem until_flag {Q σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop}
    {Up : σ → Prop} (stays : ∀ x s, Up s → ∀ r ∈ (h x s).support, Up r.2)
    (hh : ∀ x s t, Inv s t → Tied (fun r r' => Up r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) (h x s) (h' x t)) (p : Prog Q R α) {s t} (hs : Inv s t) :
    Tied (fun r r' => Up r.2 ∨ r.1 = r'.1) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure (.inr rfl)
  | draw l k ih => exact Tied.draw l fun b => ih b hs
  | ask x k ih =>
    refine Tied.bind (hh x s t hs) fun r r' c => c.elim (fun up => .of_left _ fun a ha _ => .inl (lawWith_inv stays _ up a ha)) fun c => ?_
    have := ih r.1 c.2
    rwa [c.1] at this ⊢

/-! ## One table -/
/-- The table of the simulator holds the challenges and the digests. -/
def Merged (u : Book Γ × Table₃ Γ) (T : Table₃ Γ) : Prop := ∀ z, T z = if IsChallenge z then u.2 z else u.1.table z
def Stray (y : Ora₃ Γ ⊕ Σ z : Ora₃ Γ, z.Ans) : Bool := y.elim (fun _ => false) fun z => decide (IsChallenge z.1)
theorem stray_reading (p : Code₃ Γ α) : (reading p).Calls Stray 0 := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ⟨le_rfl, ih⟩
theorem stray_writing {z : Ora₃ Γ} (h : ¬ IsChallenge z) (v) : (writing z v).Calls Stray 0 := .call_zero (by simp [Stray, h]) 0
theorem stray_pool (r : Root Γ) (B) : (fakePool r B).Calls Stray 0 :=
  Prog.Calls.bind_le (b := 0) (.each (a := 0) fun _ => .sample_bind fun _ => .sample_bind fun _ => (stray_reading _).map)
    (fun _ => .sample_bind fun _ => (stray_reading _).bind (b := 0) fun _ => (stray_reading _).bind (b := 0) fun _ =>
      (stray_writing id _).bind (b := 0) fun _ => .pure _ _) (by simp)
theorem stray_prove (m : Faked) (id : B32) (i : Party Γ.ρ) (s) : (m.prove id i s).Calls Stray 0 := by
  unfold Faked.prove
  dsimp only
  cases m.block (s.1 / m.B.K)
  · trivial
  refine .sample_bind fun _ => (stray_writing (by exact fun h => h) _).bind (b := 0) fun _ => .sample_bind fun _ => (stray_reading _).bind (b := 0) fun _ =>
    .sample_bind fun _ => (stray_reading _).bind (b := 0) fun _ => .sample_bind fun _ => .sample_bind fun _ => .sample_bind fun _ =>
    (stray_reading _).bind (b := 0) fun _ => (stray_reading _).bind (b := 0) fun _ =>
    Prog.Calls.bind_le (b := 0) (.each (a := 0) fun _ => .ite (.sample_bind fun _ => ?_) (.pure _ _)) (fun _ => .pure _ _) (by simp)
  exact (stray_writing (by exact fun h => h) _).bind (b := 0) fun _ => .pure _ _
variable {Q τ : Type} {R : Q → Type} (g : (x : Q) → τ → PMF (R x × τ))
theorem tied_pen {p : Pen Γ α} (hp : p.Calls Stray 0) {k U} {d : Desk Γ} (h : Merged (k, U) d.table) (t : τ) :
    Tied (fun r r' => ∃ T, r'.1 = (r.1.1, { d with table := T }) ∧ Merged (r.1.2, r.2) T)
      (lawWith (oracle Γ) (book p k) U) (lawWith g (d.pen p) t) := by
  rw [lawWith_book, Desk.pen, lawWith_map, Pen.on, lawWith_serve, PMF.map_comp]
  refine Coupled.map ((Tied.run (Inv := fun u (v : Table₃ Γ × τ) => Merged u v.1) ?_ hp h).mono
    fun r r' c => ⟨r'.2.1, by rw [c.1]; rfl, c.2⟩)
  rintro (z | ⟨z, v⟩) ⟨k, U⟩ ⟨T, t⟩ o h
  · have e : (lawWith g ((T z).elim ((fun v => (v, update T z (some v))) <$> sample z.law) fun v => pure (v, T)) t) =
        (oracle Γ z T).map (·, t) := by
      rcases e : T z with _ | v
      · rw [oracle, ro_none _ e]; simp only [Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
      · rw [oracle, ro_some _ e]; simp only [Option.elim_some, lawWith_pure, PMF.pure_map]
    simp only [e, PMF.map_comp]
    by_cases c : IsChallenge z
    · rw [pen_challenge c]
      refine Coupled.map ((tied_ro _ ((h z).trans (if_pos c)).symm).mono ?_)
      rintro _ _ ⟨v, rfl, rfl, -⟩
      refine ⟨rfl, fun y => ?_⟩
      by_cases a : y = z
      · subst a; simp [c]
      · simpa [update_of_ne a] using h y
    · rw [pen_digest c]
      refine Coupled.map ((tied_ro _ ((h z).trans (if_neg c)).symm).mono ?_)
      rintro _ _ ⟨v, rfl, rfl, -⟩
      refine ⟨rfl, fun y => ?_⟩
      by_cases a : y = z
      · subst a; simp [c]
      · simpa [update_of_ne a] using h y
  · have c : ¬ IsChallenge z := by simpa [Stray] using o
    rw [← lawWith_call (pen Γ)]
    erw [pen_write z v k U]
    simp only [lawWith_pure, PMF.pure_map]
    refine Coupled.pure ⟨trivial, fun y => ?_⟩
    by_cases a : y = z
    · subst a; simp [c, Book.put]
    · simpa [Book.put, update_of_ne a] using h y
theorem extract_eq {u : Book Γ × Table₃ Γ} {T} (h : Merged u T) (r B) : T.extract r B = u.1.table.extract r B := by
  have a (l r) : T (.tree l r) = u.1.table (.tree l r) := (h _).trans (if_neg id)
  have b (l r) : T (.node l r) = u.1.table (.node l r) := (h _).trans (if_neg id)
  have c (b y t) : T (.block b y t) = u.1.table (.block b y t) := (h _).trans (if_neg id)
  have d (b p x s) : T (.leaf b p x s) = u.1.table (.leaf b p x s) := (h _).trans (if_neg id)
  have e (b p x s) : T (.entries b p x s) = u.1.table (.entries b p x s) := (h _).trans (if_neg id)
  have f : T.passing = u.1.table.passing := by funext _ _ _ _; simp only [Table₃.passing, b, d]
  have f' : T.columns = u.1.table.columns := by funext _ _ _; simp only [Table₃.columns, f]
  have p : T.poolLeaf = u.1.table.poolLeaf := by funext _ _ _; simp only [Table₃.poolLeaf, a]
  have q : T.behind = u.1.table.behind := by funext _ _ _; simp only [Table₃.behind, p, c]
  simp only [Table₃.extract, f', p, q, e]
theorem calls_extract (T : Table₃ Γ) (r B) : (T.extract r B).Calls (fun y => decide ¬ IsChallenge y) 0 :=
  Prog.Calls.bind_le (b := 0) (.each (a := 0) fun b => by
    cases T.behind r B b; exacts [trivial, (Prog.Calls.call_zero (by simp [IsChallenge]) 0).map]) (fun _ => .pure _ _) (by simp)

/-! ## The uses -/
variable (C : Finset (Party Γ.ρ))
structure Beside (n : Noted Γ) (s : Two' Γ) (U : Table₃ Γ) (d : Desk Γ × Ideal Γ) : Prop where
  table : Merged (s.1, U) d.1.table
  faked : ∀ x, d.1.faked x = (s.2.faked x).map (·.1)
  found : d.1.found = s.2.found
  board : d.2 = s.2.board
  made : ∀ x ∈ n.committed, s.2.faked x ≠ none
theorem differs_stays (n : Noted Γ) (x : Use Γ) (s : Two' Γ) (h : s.2.differs) : Leaves (fun r => r.2.2.differs) (runTwo C n x s) := by
  obtain ⟨s, g⟩ := s
  cases x with
  | commit => exact leaves_bind _ fun _ => leaves_bind _ fun _ => h
  | accept => exact leaves_bind _ fun _ => leaves_bind _ fun _ => h
  | prove id i c r =>
    simp only [runTwo]
    cases g.faked (id, i)
    · exact h
    · refine leaves_bind _ fun _ => ?_
      split_ifs <;> exact leaves_bind _ fun _ => .inl h
  | verify =>
    refine leaves_bind _ fun _ => ?_
    dsimp only; split_ifs
    exacts [leaves_bind _ fun _ => leaves_bind _ fun _ => .inl h, h]
theorem use_tied {cap} {n : Noted Γ} {x : Use Γ} (a : n.Allows C cap x) {s U d} (h : Beside n s U d) {τ} (g : (x : Empty) → τ → PMF (Nothing x × τ))
    (t : τ) : Tied (fun r r' => r.1.2.2.differs ∨ r.1.1 = r'.1.1 ∧ Beside (n.after x) r.1.2 r.2 r'.1.2)
      (lawWith (oracle Γ) (runTwo C n x s) U) (lawWith g (boarding C n x d) t) := by
  obtain ⟨k, G⟩ := s
  obtain ⟨d, _⟩ := d
  obtain rfl : _ = G.board := h.board
  cases x with
  | commit id i B e =>
    refine Tied.draw _ fun ⟨root, z⟩ => ?_
    simp only [Desk.made, bind_map_left]
    refine (tied_pen g (stray_pool ..) h.table t).seq ?_
    rintro ⟨⟨m, k'⟩, U'⟩ ⟨_, t'⟩ ⟨T, rfl, e⟩
    refine Tied.ret (.inr ⟨rfl, e, fun x => ?_, h.found, rfl, fun x hx => ?_⟩) <;> by_cases a : x = (id, i)
    · simp [a]
    · simpa [update_of_ne a] using h.faked x
    · simp [a]
    · simpa [update_of_ne a] using h.made x (hx.resolve_left a)
  | accept r B =>
    simp only [runTwo, boarding, Desk.look, show d.found = G.found from h.found]
    rcases e : G.found r with _ | v
    · simp only [Option.elim_none, bind_map_left]
      have := tied_pen g (stray_reading (d.table.extract r B)) h.table t
      rw [lawWith_book, pen_only (calls_extract ..), PMF.map_comp, ← PMF.map_id (lawWith g ..)] at this
      rw [← extract_eq h.table]
      refine Tied.seq this.of_map ?_
      rintro ⟨v, U'⟩ ⟨_, t'⟩ ⟨T, rfl, e⟩
      exact Tied.draw _ fun _ => Tied.ret (.inr ⟨trivial, e, h.faked, rfl, rfl, h.made⟩)
    · simp only [Option.elim_some, pure_bind]
      exact Tied.draw _ fun _ => Tied.ret (.inr ⟨trivial, h.table, h.faked, by rw [← e, update_eq_self]; exact h.found, rfl, h.made⟩)
  | prove id i c r =>
    obtain ⟨⟨m, e⟩, hm⟩ := Option.ne_none_iff_exists'.1 (h.made _ a.1)
    have hd : d.faked (id, i) = some m := by rw [h.faked, hm]; rfl
    replace hm : G.faked (id, i) = some (m, e) := hm
    simp only [runTwo, boarding, Desk.opening, hm, hd, Option.elim_some]
    rw [hd, Option.elim_some]
    refine Tied.draw _ fun ⟨ok, z⟩ => ?_
    by_cases same : ok ↔ Able m.B (e c.n) c r
    swap
    · refine .of_left _ fun y hy _ => .inl (lawWith_leaves (P := fun y : _ × Two' Γ => y.2.2.differs) ?_ _ y hy)
      dsimp only; split_ifs <;> exact leaves_bind _ fun _ => .inr same
    by_cases able : Able m.B (e c.n) c r
    · simp only [if_pos able, if_pos (same.2 able)]
      refine (tied_pen g (stray_prove ..) h.table t).seq ?_
      rintro ⟨⟨o, k'⟩, U'⟩ ⟨_, t'⟩ ⟨T, rfl, e⟩
      exact Tied.ret (.inr ⟨rfl, e, h.faked, h.found, rfl, h.made⟩)
    · simp only [if_neg able, if_neg (mt same.1 able), pure_bind]
      exact Tied.ret (.inr ⟨rfl, h.table, h.faked, h.found, rfl, h.made⟩)
  | verify r c o =>
    refine (tied_pen g (stray_reading _) h.table t).seq ?_
    rintro ⟨⟨ok, k'⟩, U'⟩ ⟨_, t'⟩ ⟨T, rfl, e⟩
    dsimp only
    split_ifs
    · rw [show d.found = G.found from h.found]
      refine Tied.draw _ fun ⟨_, z⟩ => Tied.draw _ fun ⟨yes, z⟩ => Tied.ret ?_
      cases yes
      exacts [.inl (.inr (by simp)), .inr ⟨rfl, e, h.faked, rfl, rfl, h.made⟩]
    · exact Tied.ret (.inr ⟨rfl, e, h.faked, h.found, rfl, h.made⟩)

theorem run_tied (cap) (D : Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ) Prop) {τ} (g : (x : Empty) → τ → PMF (Nothing x × τ)) (t : τ) :
    Tied (fun r r' => r.2.1.2.2.differs ∨ r.1 = r'.1)
      (lawWith (under (oracle Γ) (serving C cap readOne (runTwo C))) D (({}, {}, {}), fun _ => none))
      (lawWith (under g (serving C cap (fun z s => (fun r => (r.1, r.2, s.2)) <$> s.1.pen (reading (ora₃ z))) (boarding C))) D
        (({}, {}, {}), t)) := by
  refine until_flag (Inv := fun s t => s.1.1 = t.1.1 ∧ Beside s.1.1 s.1.2 s.2 t.1.2) (Up := fun s : (Noted Γ × Two' Γ) × _ => s.1.2.2.differs)
    ?_ ?_ D (by exact ⟨rfl, fun _ => (ite_self _).symm, fun _ => rfl, rfl, rfl, fun _ h => False.elim h⟩)
  · rintro (z | x) ⟨⟨n, s⟩, U⟩ up r hr
    · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      refine lawWith_leaves (P := fun y : _ × Noted Γ × Two' Γ => y.2.2.2.differs) ?_ _ y hy
      simp only [serving, readOne, Functor.map_map]
      exact leaves_bind _ fun _ => up
    · erw [served_use] at hr
      split_ifs at hr
      · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exact lawWith_leaves (differs_stays C n x s up) _ y hy
      · rwa [(PMF.mem_support_pure_iff ..).1 hr]
  rintro (z | x) ⟨⟨n, s⟩, U⟩ ⟨⟨_, d⟩, t⟩ ⟨rfl, h⟩
  · refine Coupled.map ?_
    simp only [serving, readOne, Functor.map_map]
    refine Tied.fmap ((tied_pen _ (stray_reading _) h.table t).mono ?_)
    rintro ⟨⟨o, k'⟩, U'⟩ ⟨_, t'⟩ ⟨T, rfl, e⟩
    exact .inr ⟨rfl, rfl, e, h.faked, h.found, h.board, h.made⟩
  · refine Coupled.map ?_
    simp only [serving]
    split_ifs with a
    · exact Tied.fmap ((use_tied C a h _ t).mono fun _ _ c => c.imp id fun c => ⟨c.1, rfl, c.2⟩)
    · exact Tied.ret (.inr ⟨rfl, rfl, h⟩)
theorem boards_hold : Boards := by
  intro Γ C cap q m D _ _ _
  unfold two three chance
  simp only [Env.pr_eq_mean, Env.random, mean_pure, mean_lawWith_map, mean_lawWith_serve]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) (le_trans (run_tied C cap D _ _ _ (fun r => ind r.1) (fun _ => ind_le_one _)
    fun r r' c => ind_mono fun a => c.elim (absurd · a.2) (· ▸ a.1)) (by rw [one_mul, add_zero]))

end Glaze.Game.Argument.Salted
