import MoulinTables.Proof.Engine.Digest.AgreeParts

/-! # Under a fixed function the two hosts agree until two digests meet -/
noncomputable section
namespace MoulinTables.Digest
open Function Classical Common Forest Scheme
open scoped ENNReal
namespace Fixed

/-- Two hosts that draw nothing agree on related states until the second one reaches a bad state. -/
theorem until_bad {Z Q σ τ : Type} {V : Z → Type} {R : Q → Type} (g : (z : Z) → V z) {k : (x : Q) → σ → Prog Z V (R x × σ)}
    {k' : (x : Q) → τ → Prog Z V (R x × τ)} {f : (x : Q) → σ → R x × σ} {f' : (x : Q) → τ → R x × τ}
    (hk : ∀ x s, fixed g (k x s) = .pure (f x s)) (hk' : ∀ x t, fixed g (k' x t) = .pure (f' x t))
    {Rel : σ → τ → Prop} {Bad : τ → Prop} {o : Q → Bool} (stays : ∀ x t, Bad t → Bad (f' x t).2)
    (step : ∀ x s t, o x = false → Rel s t → ¬ Bad (f' x t).2 → (f x s).1 = (f' x t).1 ∧ Rel (f x s).2 (f' x t).2)
    (P : Prog Q R Prop) (hP : P.Calls o 0) {s t} (h : Rel s t) :
    mean (fixed g (P.serve k s)) (fun r => ind r.1) ≤ mean (fixed g (P.serve k' t)) fun r => ind r.1 + ind (Bad r.2) := by
  have ends (P : Prog Q R Prop) (t) (b : Bad t) : 1 ≤ mean (fixed g (P.serve k' t)) fun r => ind r.1 + ind (Bad r.2) := by
    induction P generalizing t with
    | ret a => exact ((ind_pos b).symm.le.trans le_add_self).trans (mean_pure (a, t) fun r => ind r.1 + ind (Bad r.2)).ge
    | draw l c ih => exact (le_mean l fun y _ => ih y t b).trans (mean_bind ..).ge
    | ask x c ih =>
      show 1 ≤ mean (fixed g (k' x t >>= fun r => (c r.1).serve k' r.2)) _
      rw [KeyOnly.fixed_bind, hk', PMF.pure_bind]; exact ih _ _ (stays x t b)
  induction P generalizing s t with
  | ret a => exact ((mean_pure (a, s) fun r => ind r.1).le.trans le_self_add).trans (mean_pure (a, t) fun r => ind r.1 + ind (Bad r.2)).ge
  | draw l c ih => exact (mean_bind ..).le.trans ((mean_mono l fun y _ => ih y (hP y) h).trans (mean_bind ..).ge)
  | ask x c ih =>
    show mean (fixed g (k x s >>= fun r => (c r.1).serve k r.2)) _ ≤ mean (fixed g (k' x t >>= fun r => (c r.1).serve k' r.2)) _
    rw [KeyOnly.fixed_bind, KeyOnly.fixed_bind, hk, hk', PMF.pure_bind, PMF.pure_bind]
    by_cases b : Bad (f' x t).2
    · exact (mean_le_one _ fun _ => ind_le_one _).trans (ends _ _ b)
    · have ox : o x = false := by have := hP.1; cases e : o x <;> simp_all
      obtain ⟨e, r⟩ := step x s t ox h b
      rw [e]
      exact ih _ (by simpa using hP.2 _) r

variable {B : Scheme} (g : (z : B.Wide) → Wide.Ans B z)
def realV : (c : B.Call) → B.Memo × Seen B.Tag B.D × B.Kept → B.Ans c × B.Memo × Seen B.Tag B.D × B.Kept
  | .inl (.inl z), s => (g (.inl (.inl z)), s)
  | .inl (.inr (.inl t, ds)), (m, k, c) => let r := takeV g t ds (k.read ds) m; (r.1, r.2, k.note t ds r.1, c)
  | .inl (.inr (.inr u, ds)), (m, k, c) => let r := fetchV g u ds (B.label u (k.read ds)) c; (r.1, m, k, r.2)
  | .inr (.inl y), (m, k, c) => let x := growV g (B.wood y.1 y.2) m; let r := fetchV g y.1 x.1 (some y.2) c; (r.1, x.2, k, r.2)
  | .inr (.inr (t, b, d)), (m, k, c) => let r := growV g (one t b) m; (r.1 = [d], r.2, k, c)
def idealV : (c : B.Call) → B.Log → B.Ans c × B.Log
  | .inl (.inl z), s => (g (.inl (.inl z)), s)
  | .inl (.inr (.inl t, ds)), s => let r := takeV g t ds (s.seen.read ds) s.memo
    (r.1, ⟨r.2, s.seen.note t ds r.1, ((s.seen.read ds).map (t, ·)).toList ++ s.trees, s.miss ds ++ s.early⟩)
  | .inl (.inr (.inr u, ds)), s => ((B.label u (s.seen.read ds)).elim (cell g u ds) (placed g u), { s with early := s.miss ds ++ s.early })
  | .inr (.inl y), s => (placed g y.1 y.2, { s with trees := (B.wood y.1 y.2).trees ++ s.trees })
  | .inr (.inr (t, b, d)), s => (s.seen d = some (t, b), { s with trees := (one t b).trees ++ s.trees, early := s.miss [d] ++ s.early })
theorem fixed_real (c s) : fixed g (B.real' c s) = .pure (realV g c s) := by
  obtain ⟨m, k, w⟩ := s
  rcases c with (z | ⟨t | u, ds⟩) | y | ⟨t, b, d⟩
  · rfl
  · exact fixed_map' g (fixed_take g ..) _
  · exact fixed_map' g (fixed_fetch g ..) _
  · rw [real', KeyOnly.fixed_bind, fixed_grow, PMF.pure_bind]; exact fixed_map' g (fixed_fetch g ..) _
  · exact fixed_map' g (fixed_grow g ..) _
theorem fixed_ideal (c s) : fixed g (B.ideal' c s) = .pure (idealV g c s) := by
  rcases c with (z | ⟨t | u, ds⟩) | y | ⟨t, b, d⟩
  · rfl
  · exact fixed_map' g (fixed_take g ..) _
  · simp only [ideal', idealV]; cases B.label u (s.seen.read ds) <;> rfl
  · rfl
  · rfl
theorem grows (c) (s : B.Log) : s.trees ⊆ (idealV g c s).2.trees ∧ s.early ⊆ (idealV g c s).2.early := by
  rcases c with (z | ⟨t | u, ds⟩) | y | ⟨t, b, d⟩ <;> simp only [idealV] <;>
    exact ⟨by first | exact List.subset_append_right .. | exact List.Subset.refl _, by first | exact List.subset_append_right .. | exact List.Subset.refl _⟩
/-- The two states. -/
structure Rel (r : B.Memo × Seen B.Tag B.D × B.Kept) (s : B.Log) : Prop where
  (seen : r.2.1 = s.seen) (true : True' g s.trees s.seen) (left : Sound g s.trees s.early r.1) (right : Sound g s.trees s.early s.memo)
  held : Held g s.trees s.early r.2.2
theorem step (ok : B.Ok) (c r s) (o : B.stray c = false) (h : Rel g r s) (n : ¬ Bad g (idealV g c s).2.trees (idealV g c s).2.early) :
    (realV g c r).1 = (idealV g c s).1 ∧ Rel g (realV g c r).2 (idealV g c s).2 := by
  obtain ⟨m, k, w⟩ := r
  obtain ⟨a, a'⟩ := grows g c s
  obtain ⟨rfl, tr, l, ri, he⟩ : k = s.seen ∧ _ ∧ _ ∧ _ ∧ _ := ⟨h.seen, h.true.mono a, h.left.mono a a', h.right.mono a a', h.held.mono a a'⟩
  rcases c with (z | ⟨t | u, ds⟩) | y | ⟨t, b, d⟩
  · exact ⟨rfl, h⟩
  · simp only [realV, idealV] at *
    rcases e : s.seen.read ds with _ | b
    · rw [e] at n tr l ri he
      have x := take_off n l (t := t) (read_none s e)
      have y := take_off n ri (t := t) (read_none s e)
      have q (d) : s.seen.note t ds d = s.seen := by rw [Seen.note, e]; rfl
      exact ⟨x.1.trans y.1.symm, by simp only [q], by simpa only [q] using tr, x.2, y.2, he⟩
    · rw [e] at n tr l ri he
      obtain ⟨rfl, i⟩ := read_some tr e
      have i' : Within (((some b).map (t, ·)).toList ++ s.trees) (one t b) := within_one.2 ⟨by simp, i⟩
      have x := take_tree n l i'
      have y := take_tree n ri i'
      refine ⟨x.1.trans y.1.symm, by simp only [x.1, y.1], fun d t' b' q => ?_, x.2, y.2, he⟩
      simp only [y.1, Seen.note, e, Option.elim] at q
      by_cases c : d = top g (t, b)
      · subst c
        rw [update_self] at q; cases q
        exact ⟨rfl, i'⟩
      · exact tr d t' b' ((update_of_ne c ..).symm.trans q)
  · simp only [realV, idealV] at *
    unfold Scheme.label
    split_ifs with e
    · obtain ⟨good, q⟩ := e.choose_spec
      obtain ⟨p, i⟩ := read_some tr q
      have x := fetch_own ok n he good i
      rw [p] at x
      exact ⟨x.1, rfl, tr, l, ri, x.2⟩
    · have far : Far g s.trees (s.miss ds ++ s.early) u ds := by
        rcases q : s.seen.read ds with _ | f
        · exact .inl (read_none s q)
        · exact .inr ⟨f, (read_some tr q).1, (read_some tr q).2, fun z good p => e ⟨z, good, p ▸ q⟩⟩
      have x := fetch_far n he far
      exact ⟨x.1, rfl, tr, l, ri, x.2⟩
  · simp only [realV, idealV] at *
    have good : B.Good y.1 y.2 := by simpa [stray] using o
    have i : Within ((B.wood y.1 y.2).trees ++ s.trees) (B.wood y.1 y.2) := fun _ e => List.mem_append_left _ e
    have x := grow_dig n l i
    have z := fetch_own ok n he good i
    rw [x.1]
    exact ⟨z.1, rfl, tr, x.2, ri, z.2⟩
  · simp only [realV, idealV] at *
    have i : Within ((one t b).trees ++ s.trees) (one t b) := fun _ e => List.mem_append_left _ e
    have x := grow_dig n l i
    refine ⟨propext ?_, rfl, tr, x.2, ri, he⟩
    rw [x.1]
    refine ⟨fun e => ?_, fun e => congrArg (· :: []) (tr d t b e).1⟩
    have e' : top g (t, b) = d := (List.cons.inj e).1
    rcases q : s.seen d with _ | ⟨t', b'⟩
    · exact (n (.inr ⟨d, List.mem_append_left _ (by simp [Log.miss, q]), _, (within_one.1 i).1, e'⟩)).elim
    · have := tr d t' b' q
      rw [top_inj n (within_one.1 this.2).1 (within_one.1 i).1 (this.1.trans e'.symm)]
theorem fixed_tops (l : List B.Tree) : fixed g (l.mapM fun τ => (τ, ·) <$> B.tree τ) = .pure (l.map fun τ => (τ, top g τ)) := by
  induction l with
  | nil => rfl
  | cons τ l ih =>
    rw [List.mapM_cons, KeyOnly.fixed_bind, show fixed g ((τ, ·) <$> B.tree τ) = .pure (τ, top g τ) from rfl, PMF.pure_bind, KeyOnly.fixed_bind, ih,
      PMF.pure_bind]; rfl
theorem clash_ge (s : B.Log) : ind (Bad g s.trees s.early) ≤ mean (fixed g s.clash) ind := by
  rw [Log.clash, fixed_map' g (fixed_tops g _)]
  refine (ind_mono ?_).trans (Eq.ge (mean_pure ..))
  rintro (⟨x, hx, y, hy, e⟩ | ⟨d, hd, x, hx, e⟩)
  exacts [.inl ⟨_, List.mem_map_of_mem hx, _, List.mem_map_of_mem hy, e⟩, .inr ⟨d, hd, _, List.mem_map_of_mem hx, e⟩]
end Fixed
open Fixed

theorem agree : Agree := fun B ok P s g => by
  have first : Rel g ((fun _ => none, ∅), fun _ => none, (fun _ => none, ∅)) ⟨(fun _ => none, ∅), fun _ => none, [], []⟩ :=
    ⟨rfl, nofun, ⟨nofun, nofun⟩, ⟨nofun, nofun⟩, ⟨nofun, nofun⟩⟩
  have := until_bad g (fixed_real g) (fixed_ideal g) (Rel := Rel g) (Bad := fun s => Bad g s.trees s.early)
    (fun x t b => b.mono (grows g x t).1 (grows g x t).2) (step g ok) P s first
  have fst {σ : Type} (x : B.Mid (Prop × σ)) : mean (fixed g (Prod.fst <$> x)) ind = mean (fixed g x) fun r => ind r.1 := by
    rw [map_eq_pure_bind, KeyOnly.fixed_bind, mean_bind]; exact mean_congr _ fun r _ => mean_pure ..
  rw [← mean_ind_true, ← mean_ind_true, ← mean_ind_true, realRun, fst, fst, KeyOnly.fixed_bind, mean_bind, ← mean_add]
  exact this.trans (mean_mono _ fun r _ => add_le_add le_rfl (clash_ge g r.2))

end MoulinTables.Digest
