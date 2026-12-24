import Ml87.Glaze.Centred.Game.Proof.Argument.Paths
import Ml87.Glaze.Groups.Proof.Argument.Pens
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.Boards` for keys on small groups.
/-! # Part C: the board answers as the ghost does -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Argument (Tied anyOf_spec)
open Glaze.Game.Argument.Salted (tied_ro leaves_bind until_flag)
variable {Γ : Setting} {α β : Type} {κ : Kind}
attribute [local irreducible] each HashTree.grow HashTree.climb lineOf through pointAt poly coeffs held grind HashTree.path leafValues HashTree.walk front growing solved

theorem leaves_map {Q : Type} {R : Q → Type} {P : β → Prop} {f : α → β} {p : Prog Q R α} (h : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) := by
  induction p with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun b => ih b (h b)

/-! ## One table -/
/-- The table of the simulator holds the challenges and all other values. -/
def Merged (u : Table₃ Γ × Table₃ Γ) (T : Table₃ Γ) : Prop := ∀ z, T z = if IsChallenge z then u.2 z else u.1 z
def Stray (y : Ora₃ Γ ⊕ Σ z : Ora₃ Γ, z.Ans) : Bool := y.elim (fun _ => false) fun z => decide (IsChallenge z.1)
theorem stray_reading (p : Code₃ Γ α) : (reading p).Calls Stray 0 := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ⟨le_rfl, ih⟩
theorem stray_writing {z : Ora₃ Γ} (h : ¬ IsChallenge z) (v) : (writing z v).Calls Stray 0 := .call_zero (by simp [Stray, h]) 0
theorem stray_blank (b : Name Γ) : (blank κ b).Calls Stray 0 := .sample_bind fun _ => .sample_bind fun _ => (stray_reading _).map
theorem stray_pool (id : Sid) (i : Party Γ.ρ) (K x) : (fakePool id i K x).Calls Stray 0 :=
  Prog.Calls.bind_le (b := 0) (.each (a := 0) fun _ => (stray_blank _).bind (b := 0) fun _ => (stray_reading _).bind (b := 0) fun _ => .sample_bind fun _ =>
      (stray_reading _).bind (b := 0) fun _ => (stray_writing (by exact fun h => h) _).bind (b := 0) fun _ => .pure _ _)
    (fun _ => (stray_blank _).bind (b := 0) fun _ => (stray_writing (by exact fun h => h) _).bind (b := 0) fun _ => .pure _ _) (by simp)
theorem stray_proof (y : Blank κ) (b : Name Γ) (s) : (y.prove b s).Calls Stray 0 := by
  unfold Blank.prove
  refine (stray_reading _).bind (b := 0) fun _ => .sample_bind fun _ => (stray_reading _).bind (b := 0) fun ⟨_, _⟩ => .sample_bind fun _ =>
    (stray_reading _).bind (b := 0) fun ⟨_, _⟩ => (stray_reading _).bind (b := 0) fun _ =>
    Prog.Calls.bind_le (b := 0) (.each (a := 0) fun _ => .ite (.sample_bind fun _ => ?_) (.pure _ _)) (fun _ => .pure _ _) (by simp)
  exact (stray_writing (by exact fun h => h) _).bind (b := 0) fun _ => .pure _ _
theorem stray_prove (m : Faked) (id : Sid) (i : Party Γ.ρ) (s τ) : (m.prove id i s τ).Calls Stray 0 := by
  unfold Faked.prove
  dsimp only
  cases m.page (s.n / m.K)
  · trivial
  exact .sample_bind fun _ => (stray_writing (by exact fun h => h) _).bind (b := 0) fun _ => .sample_bind fun _ => (stray_writing (by exact fun h => h) _).bind (b := 0) fun _ =>
    .sample_bind fun _ => (stray_proof _ _ _).bind (b := 0) fun _ => .pure _ _
attribute [local irreducible] Blank.prove Faked.prove fakePool
variable {Q τ : Type} {R : Q → Type} (g : (x : Q) → τ → PMF (R x × τ))
theorem tied_pen {p : Pen Γ α} (hp : p.Calls Stray 0) {k U} {d : Desk Γ} (h : Merged (k, U) d.table) (t : τ) :
    Tied (fun r r' => ∃ T, r'.1 = (r.1.1, { d with table := T }) ∧ Merged (r.1.2, r.2) T) (lawWith (oracle Γ) (book p k) U) (lawWith g (d.pen p) t) := by
  rw [lawWith_book, Desk.pen, lawWith_map, Pen.on, lawWith_serve, PMF.map_comp]
  refine Coupled.map ((Tied.run (Inv := fun u (v : Table₃ Γ × τ) => Merged u v.1) ?_ hp h).mono fun r r' c => ⟨r'.2.1, by rw [c.1]; rfl, c.2⟩)
  rintro (z | ⟨z, v⟩) ⟨k, U⟩ ⟨T, t⟩ o h
  · have e : (lawWith g ((T z).elim ((fun v => (v, update T z (some v))) <$> sample z.law) fun v => pure (v, T)) t) = (oracle Γ z T).map (·, t) := by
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
    · subst a; simp [c]
    · simpa [update_of_ne a] using h y
theorem extract_eq {u : Table₃ Γ × Table₃ Γ} {T} (h : Merged u T) (id l K x) : T.extract id l K x = u.1.extract id l K x := by
  have a (b l r) : T (.tree b l r) = u.1 (.tree b l r) := (h _).trans (if_neg fun c => c)
  have b (l r) : T (.fork l r) = u.1 (.fork l r) := (h _).trans (if_neg fun c => c)
  have c (κ b y t) : T (.digest κ b y t) = u.1 (.digest κ b y t) := (h _).trans (if_neg fun c => c)
  have d (κ b p x) : T (.leaf κ b p x) = u.1 (.leaf κ b p x) := (h _).trans (if_neg fun c => c)
  have e (b p x s) : T (.entries b p x s) = u.1 (.entries b p x s) := (h _).trans (if_neg fun c => c)
  have n (b x s) : T (.node b x s) = u.1 (.node b x s) := (h _).trans (if_neg fun c => c)
  have f : T.leafAt = u.1.leafAt := by funext _ _ _ _; simp only [Table₃.leafAt, b, d]
  have f₀ (κ) : T.passing (κ := κ) = u.1.passing := by funext _ _ _ _; simp only [Table₃.passing, f]
  have f' (κ) : T.columns (κ := κ) = u.1.columns := by funext _ _ _; simp only [Table₃.columns, f₀]
  have p : T.opened = u.1.opened := by funext _ _ _ _; simp only [Table₃.opened, a, e]
  have q : T.matrix = u.1.matrix := by funext _ _ _; simp only [Table₃.matrix, Table₃.behind, c, f']
  have r : T.sheet = u.1.sheet := by funext _ _ _; simp only [Table₃.sheet, n, p, q]
  simp only [Table₃.extract, q, r]
theorem calls_matrix (T : Table₃ Γ) (κ b d) : (T.matrix κ b d).Calls (fun y => decide ¬ IsChallenge y) 0 := by
  unfold Table₃.matrix
  cases T.behind κ b d; exacts [trivial, (Prog.Calls.call_zero (by simp [IsChallenge]) 0).map]
theorem calls_extract (T : Table₃ Γ) (id l K x) : (T.extract id l K x).Calls (fun y => decide ¬ IsChallenge y) 0 :=
  Prog.Calls.bind_le (b := 0) (.each (a := 0) fun b => by
    unfold Table₃.sheet; generalize anyOf _ = o; cases o; exacts [trivial, (calls_matrix ..).map])
    (fun _ => (calls_matrix ..).bind (b := 0) fun _ => .pure _ _) (by simp)

/-! ## The uses -/
variable (C : Finset (Party Γ.ρ))
structure Beside (n : Noted Γ) (s : Two' Γ) (U : Table₃ Γ) (d : Desk Γ × Board Γ) : Prop where
  table : Merged (s.1, U) d.1.table
  faked : ∀ x, d.1.faked x = (s.2.faked x).map (·.1)
  found : d.1.found = s.2.found
  board : d.2 = s.2.board
  made : ∀ x ∈ n.committed, s.2.faked x ≠ none ∧ x.2 ∉ C
theorem differs_stays (n : Noted Γ) (x : Use Γ) (s : Two' Γ) (h : s.2.differs) : Leaves (fun r => r.2.2.differs) (runTwo C n x s) := by
  obtain ⟨s, g⟩ := s
  cases x with
  | commit => exact leaves_bind _ fun _ => leaves_bind _ fun _ => h
  | accept => exact leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_bind _ fun _ => h
  | prove id i c r =>
    simp only [runTwo]
    rcases g.faked (id, i) with _ | ⟨m, _, y⟩
    · exact h
    simp only [Option.elim_some]
    cases able m y c r
    · exact .inl h
    · refine leaves_bind _ fun τ => ?_
      cases τ
      exacts [.inl h, leaves_bind _ fun _ => .inl h]
  | proveKey id i c =>
    simp only [runTwo]
    cases g.faked (id, i)
    · exact h
    · refine leaves_bind _ fun _ => ?_
      split_ifs <;> exact leaves_bind _ fun _ => .inl h
  | verify | verifyKey =>
    refine leaves_bind _ fun _ => ?_
    dsimp only; split_ifs
    exacts [leaves_bind _ fun _ => leaves_bind _ fun _ => .inl h, h]
theorem use_tied {cap} {n : Noted Γ} {x : Use Γ} (a : n.Allows C cap x) {s U d} (h : Beside C n s U d) {τ} (g : (x : Empty) → τ → PMF (Nothing x × τ))
    (t : τ) : Tied (fun r r' => r.1.2.2.differs ∨ r.1.1 = r'.1.1 ∧ Beside C (n.after x) r.1.2 r.2 r'.1.2)
      (lawWith (oracle Γ) (runTwo C n x s) U) (lawWith g (boarding C n x d) t) := by
  obtain ⟨k, G⟩ := s
  obtain ⟨d, _⟩ := d
  obtain rfl : _ = G.board := h.board
  cases x with
  | commit id i K B κ e =>
    refine Tied.draw _ fun ⟨x, z⟩ => ?_
    simp only [Desk.made, bind_map_left]
    refine (tied_pen g (stray_pool ..) h.table t).seq ?_
    rintro ⟨⟨m, k'⟩, U'⟩ ⟨_, t'⟩ ⟨T, rfl, e⟩
    refine Tied.ret (.inr ⟨rfl, e, fun x => ?_, h.found, rfl, fun x hx => ?_⟩) <;> by_cases o : x = (id, i)
    · simp [o]
    · simpa [update_of_ne o] using h.faked x
    · simpa [o] using a.1
    · simpa [update_of_ne o] using h.made x (hx.resolve_left o)
  | accept id l K x =>
    simp only [runTwo, boarding, Desk.look, show d.found = G.found from h.found, bind_map_left]
    have := tied_pen g (stray_reading (d.table.extract id l K x)) h.table t
    rw [lawWith_book, pen_only (calls_extract ..), PMF.map_comp, ← PMF.map_id (lawWith g ..)] at this
    rw [← extract_eq h.table]
    refine Tied.seq this.of_map ?_
    rintro ⟨v, U'⟩ ⟨_, t'⟩ ⟨T, rfl, e⟩
    exact Tied.draw _ fun _ => Tied.draw _ fun _ => Tied.ret (.inr ⟨trivial, e, h.faked, rfl, rfl, h.made⟩)
  | prove id i c r =>
    obtain ⟨⟨m, κ, y⟩, hm⟩ := Option.ne_none_iff_exists'.1 (h.made _ a.1).1
    have hd : d.faked (id, i) = some m := by rw [h.faked, hm]; rfl
    replace hm : G.faked (id, i) = some (m, κ, y) := hm
    have honest : ∃ j ∈ some i, j ∉ C := ⟨i, rfl, (h.made _ a.1).2⟩
    have node : d.node id i c.n = nodeOf m id i c.n := by rw [Desk.node, hd]; rfl
    simp only [runTwo, boarding, Desk.opening, hm, hd, node, Option.elim_some, board, if_pos honest, Option.elim_none]
    rcases e : able m y c r with _ | ⟨x, w⟩
    · by_cases o : ∃ x y', G.board.bound (nodeOf m id i c.n) = some (some (some i, y')) ∧ y'.Proves x c r
      · exact .of_left _ fun r hr _ => .inl (by cases mem_lawWith_pure.1 hr; exact .inr o)
      · rw [dif_neg o, if_neg (fun c => nomatch c.1)]
        simp only [lawWith_sample_seq, pure, PMF.pure_bind, if_true, Option.elim_none, lawWith]
        exact Coupled.pure (.inr ⟨rfl, h.table, h.faked, h.found, rfl, h.made⟩)
    by_cases o : G.board.bound (nodeOf m id i c.n) = some (some (some i, y))
    swap
    · refine .of_left _ fun r hr _ => .inl (lawWith_leaves (P := fun y : _ × Two' Γ => y.2.2.differs) (leaves_bind _ fun τ => ?_) _ r hr)
      cases τ
      exacts [.inr o, leaves_bind _ fun _ => .inr o]
    have proves : y.Proves x c r := by
      unfold able at e; split at e
      exacts [(anyOf_spec e).1, nomatch e]
    have ex : ∃ x y', G.board.bound (nodeOf m id i c.n) = some (some (some i, y')) ∧ y'.Proves x c r := ⟨x, y, o, proves⟩
    have same : ex.choose = x := by
      obtain ⟨y', b, p⟩ := ex.choose_spec
      obtain rfl : y = y' := by simpa using o.symm.trans b
      exact Option.some.inj (p.1.symm.trans proves.1)
    rw [dif_pos ex, same, Option.elim_some, (Prog.Same.sample_map _ _ _) _ g t]
    refine Tied.draw _ fun τ => ?_
    rcases τ with _ | τ
    · exact Tied.ret (.inr ⟨rfl, h.table, h.faked, h.found, rfl, h.made⟩)
    · refine Tied.fmap ((tied_pen g (stray_prove ..) h.table t).mono ?_)
      rintro ⟨⟨o, k'⟩, U'⟩ ⟨_, t'⟩ ⟨T, rfl, e⟩
      exact .inr ⟨rfl, e, h.faked, h.found, rfl, h.made⟩
  | proveKey id i c =>
    obtain ⟨⟨m, κ, y⟩, hm⟩ := Option.ne_none_iff_exists'.1 (h.made _ a.1).1
    have hd : d.faked (id, i) = some m := by rw [h.faked, hm]; rfl
    replace hm : G.faked (id, i) = some (m, κ, y) := hm
    have key : d.key id i = (id, i, m.listed.2) := by rw [Desk.key, hd]; rfl
    simp only [runTwo, boarding, Desk.tying, hm, hd, Option.elim_some]
    rw [key]
    refine Tied.draw _ fun ⟨ok, z⟩ => ?_
    by_cases same : ok ↔ c.Holds κ
    swap
    · refine .of_left _ fun y hy _ => .inl (lawWith_leaves (P := fun y : _ × Two' Γ => y.2.2.differs) ?_ _ y hy)
      dsimp only; split_ifs <;> exact leaves_bind _ fun _ => .inr same
    by_cases holds : c.Holds κ
    · simp only [if_pos holds, if_pos (same.2 holds)]
      refine (tied_pen g (p := some <$> m.key.prove (id, i, 0) c) (stray_proof m.key (id, i, 0) c).map h.table t).seq ?_
      rintro ⟨⟨o, k'⟩, U'⟩ ⟨_, t'⟩ ⟨T, rfl, e⟩
      exact Tied.ret (.inr ⟨rfl, e, h.faked, h.found, rfl, h.made⟩)
    · simp only [if_neg holds, if_neg (mt same.1 holds), pure_bind]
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
  | verifyKey r c π =>
    refine (tied_pen g (stray_reading _) h.table t).seq ?_
    rintro ⟨⟨ok, k'⟩, U'⟩ ⟨_, t'⟩ ⟨T, rfl, e⟩
    dsimp only
    split_ifs
    · refine Tied.draw _ fun ⟨_, z⟩ => Tied.draw _ fun ⟨yes, z⟩ => Tied.ret ?_
      cases yes
      exacts [.inl (.inr (by simp)), .inr ⟨rfl, e, h.faked, h.found, rfl, h.made⟩]
    · exact Tied.ret (.inr ⟨rfl, e, h.faked, h.found, rfl, h.made⟩)

theorem run_tied (cap) (D : Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ) Prop) {τ} (g : (x : Empty) → τ → PMF (Nothing x × τ)) (t : τ) :
    Tied (fun r r' => r.2.1.2.2.differs ∨ r.1 = r'.1)
      (lawWith (under (oracle Γ) (serving C cap readTwo (runTwo C))) D (({}, fun _ => none, {}), fun _ => none))
      (lawWith (under g (serving C cap (fun z s => (fun r => (r.1, r.2, s.2)) <$> s.1.pen (reading (ora₃ z))) (boarding C))) D (({}, {}, {}), t)) := by
  refine until_flag (Inv := fun s t => s.1.1 = t.1.1 ∧ Beside C s.1.1 s.1.2 s.2 t.1.2) (Up := fun s : (Noted Γ × Two' Γ) × _ => s.1.2.2.differs)
    ?_ ?_ D (by exact ⟨rfl, fun _ => (ite_self _).symm, fun _ => rfl, rfl, rfl, fun _ h => False.elim h⟩)
  · rintro x ⟨⟨n, s⟩, U⟩ up r hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine lawWith_leaves (P := fun y : _ × Noted Γ × Two' Γ => y.2.2.2.differs) ?_ _ y hy
    rcases x with z | x
    · simp only [serving, readTwo, Functor.map_map]
      exact leaves_bind _ fun _ => up
    · simp only [serving]
      split_ifs
      · exact leaves_map (differs_stays C n x s up)
      · exact up
  rintro (z | x) ⟨⟨n, s⟩, U⟩ ⟨⟨_, d⟩, t⟩ ⟨rfl, h⟩
  · refine Coupled.map ?_
    simp only [serving, readTwo, Functor.map_map]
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

end Glaze.Game.Joined.Argument
