import ExactSeeds.SlotBatch.Proof.Joined.KeysCore
import ExactSeeds.SlotBatch.Statement.Runs
/-! # A seed is drawn only for a run that all honest holders have started -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Keys
open Classical Finset Function Common Suite Acts
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Hash)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {F : Family S} {C : Finset G.H} {o : Option (Rho × Pair)} {k : ℕ}

/-- The names that party `i` has started. -/
def Began (m : S.Memory) (i : G.H) (rid : S.E.Dg) : Prop := ∃ y ∈ m.runs i, y.2.1 = rid
/-- Drawn names were joined by all, and a party that joined a name has started it, where `B` holds the started names. -/
structure Tied (B : G.H → S.E.Dg → Prop) (d : Desk S) : Prop where
  drawn : ∀ rid ∈ d.2, ∃ R ∈ d.1.1.records rid, R.Joined
  began : ∀ rid R i, d.1.1.records rid = some R → R.priv (S.holder i) ≠ none → B i rid
theorem Tied.mono {B B' : G.H → S.E.Dg → Prop} {d : Desk S} (t : Tied B d) (h : ∀ i rid, B i rid → B' i rid) : Tied B' d :=
  ⟨t.drawn, fun rid R i e p => h _ _ (t.began rid R i e p)⟩

theorem base_list (c : Ask S) (d : Desk S × Tape S) : ∀ r ∈ (base o k c d).support, ∀ rid ∈ r.2.1.2,
    rid ∈ d.1.2 ∨ ∃ R ∈ d.1.1.1.records rid, R.Joined := by
  intro r hr rid m
  obtain ⟨y, hy, rfl⟩ := mem_base.1 hr
  obtain ⟨⟨⟨s, v⟩, l⟩, T⟩ := d
  rcases c with c | c
  · obtain ⟨x, -, rfl⟩ := mem_lawWith_map.1 hy; exact .inl m
  · simp only [stepWith] at hy
    split at hy
    · rename_i h
      obtain ⟨x, -, rfl⟩ := mem_lawWith_map.1 hy
      obtain m | m := List.mem_append.1 m
      · exact .inl m
      · rw [List.mem_singleton.1 m]; exact .inr h.choose_spec.2.2
    · obtain ⟨x, -, rfl⟩ := mem_lawWith_map.1 hy; exact .inl m
theorem act_records {d d' : Desk S × Tape S} (a : Act d d') (rid) :
    (d'.1.1.1.records rid).map (fun R => (R.req, R.priv)) = (d.1.1.1.records rid).map fun R => (R.req, R.priv) := by
  have put {f : S.E.Dg → Option S.E.Record} {x R R'} (e : f x = some R) (h : (R'.req, R'.priv) = (R.req, R.priv)) :
      (update f x (some R') rid).map (fun R => (R.req, R.priv)) = (f rid).map fun R => (R.req, R.priv) := by
    by_cases c : rid = x
    · subst c; rw [update_self, e]; exact congrArg some h
    · rw [update_of_ne c]
  cases a with
  | soft e => dsimp only; rw [e]
  | draw => rfl
  | spoil x R y e => exact put e rfl
  | pass i n x r R κ y f out _ e _ _ _ _ e' => dsimp only; rw [e']; exact put e rfl
theorem joined_of {R R' : S.E.Record} (h : (R'.req, R'.priv) = (R.req, R.priv)) (j : R.Joined) : R'.Joined := by
  obtain ⟨a, b⟩ := Prod.mk.inj h
  unfold SeedEngine.Setting.Record.Joined at j ⊢
  rwa [a, b]
theorem tied_quiet {B} {c : Ask S} (q : loud c = false) {d : Desk S × Tape S} (t : Tied B d.1) :
    ∀ r ∈ (base o k c d).support, Tied B r.2.1 := by
  intro r hr
  have a := act_records (act_base q r hr)
  refine ⟨fun rid m => ?_, fun rid R' i e p => ?_⟩
  · obtain ⟨R, e, j⟩ := (base_list c d r hr rid m).elim (t.drawn rid) id
    obtain ⟨R', e', h⟩ := Option.map_eq_some_iff.1 ((a rid).trans (congrArg (Option.map _) (Option.mem_def.1 e)))
    exact ⟨R', e', joined_of h j⟩
  · obtain ⟨R, e', h⟩ := Option.map_eq_some_iff.1 ((a rid).symm.trans (congrArg (Option.map _) e))
    exact t.began rid R i e' ((Prod.mk.inj h).2 ▸ p)
theorem tied_run {B} {α : Type} {p : Prog (Ask S) (Told S) α} (hp : p.Calls loud 0) {d : Desk S × Tape S} (t : Tied B d.1) :
    ∀ r ∈ (lawWith (base o k) p d).support, Tied B r.2.1 :=
  inv_quiet (Inv := fun d : Desk S × Tape S => Tied B d.1) (fun _ _ q h => tied_quiet q h) hp t
theorem tied_draw {B} (i) {d : Desk S × Tape S} (t : Tied B d.1) : ∀ r ∈ (base o k (.inl (.draw i)) d).support, Tied B r.2.1 := by
  intro r hr
  obtain ⟨-, e⟩ | ⟨_, -, e⟩ := base_draw _ r hr <;> rw [e]
  exacts [t, ⟨t.drawn, t.began⟩]
theorem start_records (i x p) {d : Desk S × Tape S} : ∀ r ∈ (base o k (.inl (.start i x p)) d).support, r.2.1.2 = d.1.2 ∧
    (r.2.1.1.1.records = d.1.1.1.records ∨ ∃ rid n, ∃ R : S.E.Record, r.1 = some (rid, n) ∧
      (d.1.1.1.records rid = some R ∨ (d.1.1.1.records rid = none ∧ R.priv = fun _ => none)) ∧
      r.2.1.1.1.records = update d.1.1.1.records rid (some { R with priv := update R.priv i (some p) })) := by
  intro r hr
  obtain ⟨⟨⟨s, v⟩, l⟩, T⟩ := d
  obtain ⟨y, hy, rfl⟩ := mem_base.1 hr
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
  refine ⟨rfl, ?_⟩
  simp only [SeedEngine.Setting.user] at hz
  split at hz
  · obtain rfl := mem_lawWith_pure.1 hz; exact .inl rfl
  split at hz
  swap
  · obtain rfl := mem_lawWith_pure.1 hz; exact .inl rfl
  obtain ⟨w, -, hz⟩ := mem_lawWith_seq.1 hz
  obtain rfl := mem_lawWith_pure.1 hz
  dsimp only
  split
  swap
  · exact .inl rfl
  refine .inr ⟨w.1, _, _, rfl, ?_, rfl⟩
  rcases s.records w.1 with _ | R
  exacts [.inr ⟨rfl, rfl⟩, .inl rfl]
theorem tied_start {B} (i : G.H) (x p) {d : Desk S × Tape S} (t : Tied B d.1) :
    ∀ r ∈ (base o k (.inl (.start (S.holder i) x p)) d).support,
      Tied (fun j rid => B j rid ∨ (j = i ∧ ∃ n, r.1 = some (rid, n))) r.2.1 := by
  intro r hr
  obtain ⟨l, e | ⟨w, n, R₀, a, old, e⟩⟩ := start_records _ x p r hr
  · exact ⟨fun rid m => e ▸ t.drawn rid (l ▸ m), fun rid R j q z => .inl (t.began rid R j (e ▸ q) z)⟩
  refine ⟨fun rid m => ?_, fun rid R j q z => ?_⟩
  · obtain ⟨R, q, jn⟩ := t.drawn rid (l ▸ m)
    rw [e]
    by_cases c : rid = w
    · subst c
      obtain rfl : R = R₀ := old.elim (fun z => Option.some.inj (q.symm.trans z)) fun z => nomatch q.symm.trans z.1
      refine ⟨_, update_self .., fun j a b => ?_⟩
      by_cases c : j = S.holder i
      · simp [c]
      · exact (congrArg Option.isSome (update_of_ne c _ _)).trans (jn j a b)
    · exact ⟨R, (update_of_ne c _ _).trans q, jn⟩
  · rw [e] at q
    obtain ⟨rfl, rfl⟩ | ⟨-, q⟩ := of_update q
    · by_cases c : j = i
      · exact .inr ⟨c, _, a⟩
      · dsimp only at z
        rw [update_of_ne (S.holder.injective.ne c)] at z
        exact old.elim (fun q => .inl (t.began _ _ j q z)) fun q => absurd (congrFun q.2 _) z
    · exact .inl (t.began rid R j q z)

theorem began_shut {m : S.Memory} (i n j rid) (h : Began m j rid) :
    ∃ y ∈ update m.runs i ((m.runs i).modify n fun y => (y.1, y.2.1, false)) j, y.2.1 = rid := by
  obtain ⟨y, hy, e⟩ := h
  by_cases c : j = i
  · subst c
    rw [update_self]
    obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hy
    by_cases b : n = a
    · exact ⟨(y.1, y.2.1, false), List.mem_of_getElem? (i := a) (by simp [List.getElem?_modify, ha, b]), e⟩
    · exact ⟨y, List.mem_of_getElem? (i := a) (by simp [List.getElem?_modify, ha, b]), e⟩
  · exact ⟨y, by rwa [update_of_ne c], e⟩
theorem tied_engine {B} {c : S.E.Call} (h₁ : ∀ i, c ≠ .draw i) (h₂ : ∀ i x p, c ≠ .start i x p) (h₃ : ∀ i n, c ≠ .result i n)
    {z : Upper S × Ground F} (t : Tied B z.2.1.1) :
    ∀ r ∈ (lawWith (under (low F o k) upper) (call (R := Down.Ans) (.inl c)) z).support, Tied B r.2.2.1.1 := by
  intro r hr
  obtain ⟨y, hy, -, e⟩ := mem_engine hr
  exact e ▸ tied_run (layers_quiet c _ h₁ h₂ h₃) t y hy

theorem tied_left (x : S.Calls) (u : Left F) (h : Tied (Began u.1.1) u.2.2.1.1) :
    ∀ r ∈ (left F C o k x u).support, Tied (Began r.2.1.1) r.2.2.2.1.1 := by
  obtain ⟨⟨m, ⟨⟩⟩, z⟩ := u
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have sends (c : S.E.Call) (h₁ : ∀ i, c ≠ .draw i) (h₂ : ∀ i x p, c ≠ .start i x p) (h₃ : ∀ i n, c ≠ .result i n) (i n)
      {g : Call.Ans S.E c → S.Answer × S.Memory × Unit}
      (hg : ∀ a, (g a).2.1 = m ∨ (g a).2.1 = { m with runs := update m.runs i ((m.runs i).modify n fun y => (y.1, y.2.1, false)) }) :
      ∀ y ∈ (lawWith (under (low F o k) upper) (g <$> call (R := Down.Ans) (.inl c)) z).support,
        Tied (Began y.1.2.1) y.2.2.1.1 := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    have t := tied_engine h₁ h₂ h₃ h w hw
    obtain e | e := hg w.1 <;> simp only [e]
    exacts [t, t.mono (began_shut i n)]
  rcases x with x | x
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    exact tied_engine (c := .hash x) (by simp) (by simp) (by simp) h w hw
  cases x with
  | fix t =>
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    exact tied_engine (c := .fix t) (by simp) (by simp) (by simp) h w hw
  | draw i =>
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨v, hv, -, e⟩ := mem_engine hw
    rw [layers_draw] at hv
    obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hv
    rw [lawWith_call] at hb
    have t := tied_draw _ h b hb
    obtain ⟨_ | g, w⟩ := w <;> exact e ▸ t
  | start i x =>
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨v, hv, a, e⟩ := mem_engine hw
    rw [layers_start] at hv
    obtain ⟨b, hb, hv⟩ := mem_lawWith_seq.1 hv
    rw [lawWith_call] at hb
    have t := tied_start i x () h b hb
    obtain ⟨a', w⟩ := w
    dsimp only at a e
    subst a
    obtain ⟨_ | ⟨rid, n⟩, b⟩ := b
    · obtain rfl := mem_lawWith_pure.1 hv
      exact e ▸ t.mono fun _ _ q => q.elim id fun ⟨_, _, q⟩ => nomatch q
    · have t' := tied_run (started_quiet _ x z.1 (some (rid, n))) t v hv
      obtain ⟨b', -, rfl⟩ := mem_lawWith_map.1 hv
      have t'' : Tied _ w.2.1.1 := e ▸ t'
      refine t''.mono (B' := Began { m with runs := update m.runs i (m.runs i ++ [(m.salts i, rid, true)]) }) fun j rid' q => ?_
      obtain ⟨y, old, q⟩ | ⟨rfl, _, q⟩ := q
      · refine ⟨y, ?_, q⟩
        by_cases c : j = i
        · subst c; simpa using .inl old
        · simpa [update_of_ne c] using old
      · cases q
        exact ⟨(m.salts j, rid, true), by simp, rfl⟩
  | join i n a =>
    simp only [parties, host] at hy
    split at hy
    · exact sends _ (by simp) (by simp) (by simp) i n (fun a => by cases a <;> simp) y hy
    · obtain rfl := mem_lawWith_pure.1 hy; exact h
  | round i n a =>
    simp only [parties, host] at hy
    split at hy
    · exact sends _ (by simp) (by simp) (by simp) i n (fun a => by cases a <;> simp) y hy
    · obtain rfl := mem_lawWith_pure.1 hy; exact h
  | verdict i n a =>
    simp only [parties, host] at hy
    split at hy
    swap
    · obtain rfl := mem_lawWith_pure.1 hy; exact h
    rename_i run rid hn
    obtain ⟨w, hw, hy⟩ := mem_lawWith_seq.1 hy
    have t := tied_engine (c := .verdict (S.holder i) run a) (by simp) (by simp) (by simp) h w hw
    obtain ⟨w', hw', hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨v, hv, -, e⟩ := mem_engine hw'
    rw [layers_result] at hv
    obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hv
    rw [lawWith_call, base_result, PMF.mem_support_pure_iff] at hb
    subst hb
    dsimp only at e
    split at hy <;> obtain rfl := mem_lawWith_pure.1 hy <;> exact e ▸ t.mono (began_shut i n)
  | under kid a =>
    simp only [parties, host] at hy
    split at hy
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
      obtain ⟨w', hw', rfl⟩ := mem_lawWith_map.1 hw
      rw [lawWith_call, under_upper_key, PMF.mem_support_map_iff] at hw'
      obtain ⟨b, hb, rfl⟩ := hw'
      obtain ⟨b', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
      exact h
    · obtain rfl := mem_lawWith_pure.1 hy; exact h

/-- No more seeds are drawn than runs are joined by all. -/
theorem drawn_le {E k' N} (f : S.Fits E C k') {u : Left F} (g : Good F N u) (t : Tied (Began u.1.1) u.2.2.1.1) :
    u.2.2.1.1.2.length ≤ u.1.1.joined C := by
  rw [← List.toFinset_card_of_nodup g.1.order.1]
  refine card_le_card fun rid m => mem_filter.2 ⟨mem_univ _, fun i hi => ?_⟩
  obtain ⟨R, e, j⟩ := t.drawn rid (List.mem_toFinset.1 m)
  have all := (f.programs _ _ (g.1.records _ _ e).2.2.1).2.2.2.2.1
  refine t.began rid R i e (Option.isSome_iff_ne_none.1 (j _ (all ▸ mem_univ _) ?_))
  rw [f.sets.2.1]
  simpa using hi

theorem coreRuns {E k'} (f : S.Fits E C k') (g : G.Fits C k') (F : Family S) (O : (rho : Rho) → Pair → Single S rho)
    (M : ∀ rho s, Mirrors F (O rho s) s) (B : S.Forger) (r q n : ℕ) (few : SeedEngine.Setting.Few taken n B ∅)
    (calls : B.Calls (onKeys Sum.isLeft) q) :
    mean (lawWith (left F C none 0) B (Left.start F)) (fun z => ind (z.2.1.1.joined C ≤ r + 1 ∧ Won F C z)) ≤
      ∑ k ∈ range (r + 1), (mean (unif Rho) (fun rho => mean Stock.key fun s =>
        mean (lawWith (right F C (O rho s) (image (S.K.expandA rho) s) k) B (Right.start F (O rho s))) fun z =>
          ind ((O rho s).wins z.2.2.2.2.2 z.1.2.1 z.1.2.2)) + q / 2 ^ 256) := by
  have good := goodStays Γ G S E C k' f g F
  have split : mean (lawWith (left F C none 0) B (Left.start F)) (fun z => ind (z.2.1.1.joined C ≤ r + 1 ∧ Won F C z)) ≤
      ∑ k ∈ range (r + 1), mean (lawWith (left F C none 0) B (Left.start F)) fun z =>
        ind (Won F C z ∧ z.2.2.2.1.1.2[k]? = some z.1.1.1) := by
    refine (mean_ind_mono _ fun z hz ⟨cap, w⟩ => ?_).trans (mean_ind_exists_le _ _ _)
    obtain ⟨N, -, h⟩ := few_inv (good none 0).2 few (good none 0).1 z hz
    have t := lawWith_inv (Inv := fun u : Left F => Tied (Began u.1.1) u.2.2.1.1) tied_left B
      ⟨fun _ e => (by cases e), fun _ _ _ e => (by cases e)⟩ z hz
    obtain ⟨j, -, e⟩ := (won_drawn h w).2
    exact ⟨j, mem_range.2 ((List.getElem?_eq_some_iff.1 e).1.trans_le ((drawn_le f h t).trans cap)), w, e⟩
  refine split.trans (sum_le_sum fun k _ => ?_)
  rw [show left F C none 0 = left F C none k by unfold left low base; rw [step_none 0 k]]
  refine (mean_le_add_bad _ (B := fun z => z.2.2.2.2.2) (g' := fun z => ind ((Won F C z ∧ z.2.2.2.1.1.2[k]? = some z.1.1.1) ∧
    ¬ z.2.2.2.2.2)) (fun _ => ind_le_one _) fun z _ h => ind_mono fun w => ⟨w, h⟩).trans
    (add_le_add ?_ (hitRare_of goodStays Γ G S E C k' f g F k _ B q calls))
  rw [left_early, fresh, mean_bind]
  refine mean_mono _ fun rho _ => ?_
  rw [mean_map]
  refine mean_mono _ fun s _ => ?_
  have c := coupled_support (runs_beside (M rho s) k (good none k).1 (good _ k).2 B) (few_inv (good _ k).2 few (good none k).1)
  refine (c _ _ (fun _ => ind_le_one _) fun z v ⟨⟨N, _, h⟩, rel⟩ => ind_mono fun ⟨⟨w, p⟩, miss⟩ => ?_).trans_eq (by
    rw [one_mul, add_zero])
  obtain (b | ⟨rid, R, p', hR, sp⟩) | ⟨e, b⟩ := rel
  · exact absurd b miss
  · obtain rfl := Option.some.inj (p.symm.trans p')
    exact absurd sp ((won_drawn h w).1 R hR)
  · exact e ▸ won_single b w p
end ExactSeeds.SlotBatch.Joined.Proof.Keys
