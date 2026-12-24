import MoulinTables.Proof.Engine.Digest.Plan
import MoulinCores.Proof.Cells

/-! # Each first call reads a cell that was never read -/
noncomputable section
namespace MoulinTables.Digest
open Finset Function Classical Common Forest Scheme
open MoulinCores (coupled_maps coupled_seq)
open Layer (upd_ne mean_lazy)
open scoped ENNReal
namespace Exact
variable {Q α β σ τ : Type} {R : Q → Type}

/-- Two readings of one draw. -/
def Twin (Rel : α → β → Prop) (p : PMF α) (p' : PMF β) : Prop :=
  ∃ (γ : Type) (μ : PMF γ) (f : γ → α) (g : γ → β), p = μ.map f ∧ p' = μ.map g ∧ ∀ c, Rel (f c) (g c)
theorem Twin.pure {Rel : α → β → Prop} {a b} (h : Rel a b) : Twin Rel (.pure a) (.pure b) :=
  ⟨Unit, .pure (), fun _ => a, fun _ => b, (PMF.pure_map (fun _ => a) ()).symm, (PMF.pure_map (fun _ => b) ()).symm, fun _ => h⟩
theorem Twin.left {Rel : α → β → Prop} {p p'} (h : Twin Rel p p') : Coupled Rel 1 0 p p' := by
  obtain ⟨γ, μ, f, g, rfl, rfl, e⟩ := h; exact coupled_maps μ fun c _ => e c
theorem Twin.right {Rel : α → β → Prop} {p p'} (h : Twin Rel p p') : Coupled (fun b a => Rel a b) 1 0 p' p := by
  obtain ⟨γ, μ, f, g, rfl, rfl, e⟩ := h; exact coupled_maps μ fun c _ => e c
/-- A simulation on the calls that are not marked. -/
theorem run {Rel : σ → τ → Prop} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {o : Q → Bool}
    (H : ∀ x s t, o x = false → Rel s t → Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (h x s) (h' x t))
    (D : Prog Q R α) (hD : D.Calls o 0) {s : σ} {t : τ} (hs : Rel s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (lawWith h D s) (lawWith h' D t) := by
  induction D generalizing s t with
  | ret a => exact Coupled.pure ⟨rfl, hs⟩
  | draw l k ih => exact coupled_seq (Coupled.refl l) fun b b' e => by subst e; exact ih b (hD b) hs
  | ask x k ih =>
    have ox : o x = false := by have := hD.1; cases e : o x <;> simp_all
    exact coupled_seq (H x s t ox hs) fun r r' e => by
      have := ih r.1 (by simpa using hD.2 r.1) e.2; rwa [e.1] at this ⊢

variable {B : Scheme}
/-- The cell is no cell of a digest. -/
def Plain (z : B.A ⊕ B.Raw) : Prop := ∀ t ds, z ≠ .inr (.inl t, ds)
theorem plainA (a : B.A) : Plain (.inl a) := nofun
theorem plainU (u : B.U) (ds) : Plain (.inr (.inr u, ds)) := nofun
/-- The table of digests is the memory, and cells that were not used are empty. -/
structure Nodes (T : Tab B.Below) (m : B.Memo) (W : Tab (Wide.Ans B)) : Prop where
  same : ∀ t ds, T (.inr (.inl t, ds)) = m.1 (t, ds)
  new : ∀ t ds, m.1 (t, ds) = none → W (.inl (.inr (.inl t, ds))) = none
  trees : ∀ y, y ∉ m.2 → W (.inr y) = none
/-- The other cells stay. -/
def Stay (T T' : Tab B.Below) (W W' : Tab (Wide.Ans B)) : Prop := ∀ z, Plain z → T' z = T z ∧ W' (.inl z) = W (.inl z)
theorem Stay.trans {T T' T'' : Tab B.Below} {W W' W''} (a : Stay T T' W W') (b : Stay T' T'' W' W'') : Stay T T'' W W'' :=
  fun z h => ⟨(b z h).1.trans (a z h).1, (b z h).2.trans (a z h).2⟩
theorem Nodes.put {T : Tab B.Below} {m W} (n : Nodes T m W) (t ds) (d : B.D) (t' ds') {i} :
    @update _ _ i T (.inr (.inl t, ds)) (some d) (.inr (.inl t', ds')) = update m.1 (t, ds) (some d) (t', ds') := by
  by_cases e : (t', ds') = (t, ds)
  · cases e; rw [update_self, update_self]
  · rw [upd_ne e, upd_ne fun c => e (by cases c; rfl), n.same]
theorem old {m : B.Memo} {t ds} {d : B.D} {t' ds'} (h : update m.1 (t, ds) (some d) (t', ds') = none) : (t', ds') ≠ (t, ds) ∧ m.1 (t', ds') = none := by
  by_cases e : (t', ds') = (t, ds)
  · cases e; rw [update_self] at h; cases h
  · exact ⟨e, (upd_ne e).symm.trans h⟩
theorem take_twin {T : Tab B.Below} {m W} (n : Nodes T m W) (t ds pick) :
    Twin (fun r r' => r.1 = r'.1.1 ∧ Nodes r.2 r'.1.2 r'.2 ∧ Stay T r.2 W r'.2)
      (lawWith (ro B.laws) (B.raw (.inl t, ds)) T) (lawWith (ro B.wide) (Scheme.take t ds pick m) W) := by
  rw [raw, lawWith_call, Scheme.take]
  rcases h : m.1 (t, ds) with _ | d
  · rw [ro_none B.laws ((n.same t ds).trans h)]
    rcases e : pick.filter fun b => decide ((t, b) ∉ m.2) with _ | b
    · simp only [Option.elim, Scheme.low, lawWith_map, lawWith_call]
      rw [ro_none B.wide (n.new t ds h), PMF.map_comp]
      refine ⟨B.D, unif B.D, _, _, rfl, rfl, fun d => ?_⟩
      dsimp only [comp_apply]
      refine ⟨rfl, ⟨fun t' ds' => n.put t ds d t' ds', fun t' ds' c => ?_, fun y c => ?_⟩, fun z c => ⟨upd_ne (c t ds), ?_⟩⟩
      · exact (upd_ne fun x => (old c).1 (by cases x; rfl)).trans (n.new _ _ (old c).2)
      · rw [upd_ne (by nofun)]; exact n.trees y c
      · exact upd_ne fun x => c t ds (Sum.inl.inj x)
    · have nb : (t, b) ∉ m.2 := of_decide_eq_true (Option.filter_eq_some_iff.1 e).2
      simp only [Option.elim, Scheme.tree, lawWith_map, lawWith_call]
      rw [ro_none B.wide (n.trees _ nb), PMF.map_comp]
      refine ⟨B.D, unif B.D, _, _, rfl, rfl, fun d => ?_⟩
      dsimp only [comp_apply]
      refine ⟨rfl, ⟨fun t' ds' => n.put t ds d t' ds', fun t' ds' c => ?_, fun y c => ?_⟩, fun z c => ⟨upd_ne (c t ds), upd_ne (by nofun)⟩⟩
      · rw [upd_ne (by nofun)]; exact n.new _ _ (old c).2
      · exact (upd_ne fun x => c (.inl (Sum.inr.inj x))).trans (n.trees y fun x => c (.inr x))
  · rw [ro_some B.laws ((n.same t ds).trans h)]
    exact Twin.pure ⟨rfl, n, fun _ _ => ⟨rfl, rfl⟩⟩
theorem grow_near (f : Forest B.Tag) {T : Tab B.Below} {m W} (n : Nodes T m W) :
    Coupled (fun r r' => r.1 = r'.1.1 ∧ Nodes r.2 r'.1.2 r'.2 ∧ Stay T r.2 W r'.2) 1 0
      (lawWith (ro B.laws) (f.digests fun t ds => B.raw (.inl t, ds)) T) (lawWith (ro B.wide) (grow f m) W) := by
  induction f generalizing T m W with
  | nil => exact Coupled.pure ⟨rfl, n, fun _ _ => ⟨rfl, rfl⟩⟩
  | cons t b r ib ir =>
    simp only [digests, grow, lawWith_seq]
    refine coupled_seq (ib n) ?_
    rintro ⟨ds, T₁⟩ ⟨⟨_, m₁⟩, W₁⟩ ⟨rfl, n₁, s₁⟩
    refine coupled_seq (take_twin n₁ t ds (some b)).left ?_
    rintro ⟨d, T₂⟩ ⟨⟨_, m₂⟩, W₂⟩ ⟨rfl, n₂, s₂⟩
    simp only [lawWith_map]
    exact Coupled.map ((ir n₂).mono (fun _ _ e => ⟨congrArg _ e.1, e.2.1, (s₁.trans s₂).trans e.2.2⟩) le_rfl le_rfl)
/-- A call at a cell on which the tables agree. -/
theorem pass_twin {T : Tab B.Below} {W : Tab (Wide.Ans B)} (z : B.A ⊕ B.Raw) (e : T z = W (.inl z)) :
    Twin (fun r r' => r.1 = r'.1 ∧ r.2 z = r'.2 (.inl z) ∧ (∀ y, y ≠ z → r.2 y = T y) ∧ ∀ y, y ≠ .inl z → r'.2 y = W y)
      (ro B.laws z T) (ro B.wide (.inl z) W) := by
  rcases h : T z with _ | v
  · rw [ro_none B.laws h, ro_none B.wide (e.symm.trans h)]
    refine ⟨_, B.laws z, _, _, rfl, rfl, fun v => ?_⟩
    dsimp only
    exact ⟨rfl, by simp, fun _ c => upd_ne c, fun _ c => upd_ne c⟩
  · rw [ro_some B.laws h, ro_some B.wide (e.symm.trans h)]
    exact Twin.pure ⟨rfl, e, fun _ _ => rfl, fun _ _ => rfl⟩
theorem Nodes.off {T T' : Tab B.Below} {m W W'} (n : Nodes T m W) {z} (p : Plain z) (a : ∀ y, y ≠ z → T' y = T y) {w} (pw : Plain w)
    (b : ∀ y, y ≠ .inl w → W' y = W y) : Nodes T' m W' :=
  ⟨fun t ds => (a _ (p t ds).symm).trans (n.same t ds), fun t ds c => (b _ fun x => pw t ds (Sum.inl.inj x).symm).trans (n.new t ds c),
    fun y c => (b (.inr y) nofun).trans (n.trees y c)⟩

/-! ## The ideal host -/
def Alike (u : B.Log × Tab (Wide.Ans B)) (v : Seen B.Tag B.D × Tab B.Below) : Prop :=
  u.1.seen = v.1 ∧ Nodes v.2 u.1.memo u.2 ∧ ∀ z, Plain z → v.2 z = u.2 (.inl z)
theorem alike_pass {m : B.Memo} {T : Tab B.Below} {W} (n : Nodes T m W) (a : ∀ z, Plain z → T z = W (.inl z)) {z} (p : Plain z) :
    Coupled (fun r' r => r'.1 = r.1 ∧ Nodes r.2 m r'.2 ∧ ∀ z, Plain z → r.2 z = r'.2 (.inl z)) 1 0 (ro B.wide (.inl z) W) (ro B.laws z T) :=
  (pass_twin z (a z p)).right.mono (fun _ _ e => ⟨e.1.symm, n.off p e.2.2.1 p e.2.2.2, fun y c => by
    by_cases d : y = z
    · subst d; exact e.2.1
    · exact (e.2.2.1 y d).trans ((a y c).trans (e.2.2.2 _ fun x => d (Sum.inl.inj x)).symm)⟩) le_rfl le_rfl
theorem ideal_step (c : B.Call) (u v) (h : Alike u v) : Coupled (fun r r' => r.1 = r'.1 ∧ Alike r.2 r'.2) 1 0
    (under (ro B.wide) B.ideal' c u) (under (ro B.laws) B.ideal c v) := by
  obtain ⟨s, W⟩ := u; obtain ⟨k, T⟩ := v; obtain ⟨e, n, a⟩ := h
  obtain rfl : s.seen = k := e
  rcases c with (z | ⟨t | y, ds⟩) | y | ⟨t, b, d⟩ <;> simp only [under, ideal', ideal, lawWith_map, PMF.map_comp]
  · simp only [Scheme.low, lawWith_call]
    exact Coupled.map ((alike_pass n a (plainA z)).mono (fun _ _ e => ⟨e.1, rfl, e.2⟩) le_rfl le_rfl)
  · exact Coupled.map ((take_twin n t ds _).right.mono (fun _ _ e => ⟨e.1.symm, congrArg (s.seen.note t ds) e.1.symm, e.2.1, fun z p =>
      (e.2.2 z p).1.trans ((a z p).trans (e.2.2 z p).2.symm)⟩) le_rfl le_rfl)
  · rcases B.label y (s.seen.read ds) with _ | z
    · simp only [Option.elim, Scheme.low, raw, lawWith_call]
      exact Coupled.map ((alike_pass n a (plainU y ds)).mono (fun _ _ e => ⟨e.1, rfl, e.2⟩) le_rfl le_rfl)
    · simp only [Option.elim, Scheme.low, lawWith_map, lawWith_call, PMF.map_comp]
      exact Coupled.map ((alike_pass n a (plainA _)).mono (fun _ _ e => ⟨congrArg (B.read y z) e.1, rfl, e.2⟩) le_rfl le_rfl)
  · simp only [Scheme.low, lawWith_call]
    exact Coupled.map ((alike_pass n a (plainA _)).mono (fun _ _ e => ⟨congrArg (B.read y.1 y.2) e.1, rfl, e.2⟩) le_rfl le_rfl)
  · exact Coupled.map (Coupled.pure ⟨rfl, rfl, n, a⟩)

/-! ## The real host -/
/-- The table of streams is the memory, places that were not used are empty, and the other oracles agree. -/
structure Cells (T : Tab B.Below) (c : B.Kept) (W : Tab (Wide.Ans B)) : Prop where
  other : ∀ a, (¬ ∃ u z, a = B.place u z) → T (.inl a) = W (.inl (.inl a))
  same : ∀ u ds, T (.inr (.inr u, ds)) = c.1 (u, ds)
  new : ∀ u ds, c.1 (u, ds) = none → W (.inl (.inr (.inr u, ds))) = none
  places : ∀ u z, ⟨u, z⟩ ∉ c.2 → W (.inl (.inl (B.place u z))) = none
theorem Cells.stay {T T' : Tab B.Below} {c W W'} (h : Cells T c W) (s : Stay T T' W W') : Cells T' c W' :=
  ⟨fun a x => (s _ (plainA a)).1.trans ((h.other a x).trans (s _ (plainA a)).2.symm), fun u ds => (s _ (plainU u ds)).1.trans (h.same u ds),
    fun u ds x => (s _ (plainU u ds)).2.trans (h.new u ds x), fun u z x => (s _ (plainA _)).2.trans (h.places u z x)⟩
theorem Cells.put {T : Tab B.Below} {c W} (n : Cells T c W) (u ds) (v : B.Val u) (u' ds') {i} :
    @update _ _ i T (.inr (.inr u, ds)) (some v) (.inr (.inr u', ds')) = update c.1 (u, ds) (some v) (u', ds') := by
  by_cases e : (u', ds') = (u, ds)
  · cases e; rw [update_self, update_self]
  · rw [upd_ne e, upd_ne fun x => e (by cases x; rfl), n.same]
theorem old' {c : B.Kept} {u ds} {v : B.Val u} {u' ds'} (h : update c.1 (u, ds) (some v) (u', ds') = none) : (u', ds') ≠ (u, ds) ∧ c.1 (u', ds') = none := by
  by_cases e : (u', ds') = (u, ds)
  · cases e; rw [update_self] at h; cases h
  · exact ⟨e, (upd_ne e).symm.trans h⟩
theorem fetch_near (ok : B.Ok) {T : Tab B.Below} {m c W} (n : Nodes T m W) (h : Cells T c W) (u ds pick) :
    Coupled (fun r r' => r.1 = r'.1.1 ∧ Nodes r.2 m r'.2 ∧ Cells r.2 r'.1.2 r'.2) 1 0
      (lawWith (ro B.laws) (B.raw (.inr u, ds)) T) (lawWith (ro B.wide) (fetch u ds pick c) W) := by
  rw [raw, lawWith_call, fetch]
  rcases g : c.1 (u, ds) with _ | v
  · rw [ro_none B.laws ((h.same u ds).trans g)]
    generalize e : Option.filter _ pick = o
    rcases o with _ | z
    · simp only [Option.elim, Scheme.low, lawWith_map, lawWith_call]
      rw [ro_none B.wide (h.new u ds g), PMF.map_comp]
      refine coupled_maps (B.μ u) fun v _ => ?_
      dsimp only [comp_apply]
      refine ⟨rfl, n.off (plainU u ds) (fun _ x => upd_ne x) (plainU u ds) fun _ x => upd_ne x, fun a x => ?_, fun u' ds' => h.put u ds v u' ds', fun u' ds' x => ?_, fun u' z x => ?_⟩
      · rw [upd_ne (by nofun), upd_ne (by nofun)]; exact h.other a x
      · exact (upd_ne fun y => (old' x).1 (by cases y; rfl)).trans (h.new _ _ (old' x).2)
      · rw [upd_ne (by nofun)]; exact h.places u' z x
    · have nz : ⟨u, z⟩ ∉ c.2 := of_decide_eq_true (Option.filter_eq_some_iff.1 e).2
      simp only [Option.elim, Scheme.low, lawWith_map, lawWith_call]
      have l : B.laws (.inr (.inr u, ds)) = (B.ν (B.place u z)).map (B.read u z) := (ok.law u z).symm
      rw [ro_none B.wide (h.places u z nz), l, PMF.map_comp, PMF.map_comp]
      refine coupled_maps (B.ν (B.place u z)) fun w _ => ?_
      dsimp only [comp_apply]
      refine ⟨rfl, n.off (plainU u ds) (fun _ x => upd_ne x) (plainA (B.place u z)) fun _ x => upd_ne x, fun a x => ?_, fun u' ds' => h.put u ds _ u' ds', fun u' ds' x => ?_, fun u' z' x => ?_⟩
      · rw [upd_ne (by nofun), upd_ne fun y => x ⟨u, z, Sum.inl.inj (Sum.inl.inj y)⟩]; exact h.other a x
      · rw [upd_ne (by nofun)]; exact h.new _ _ (old' x).2
      · exact (upd_ne fun y => x (.inl (ok.apart (a₁ := ⟨u', z'⟩) (a₂ := ⟨u, z⟩) (Sum.inl.inj (Sum.inl.inj y))))).trans (h.places u' z' fun y => x (.inr y))
  · rw [ro_some B.laws ((h.same u ds).trans g)]
    exact Coupled.pure ⟨rfl, n, h⟩
def Near (T : Tab B.Below) (u : (B.Memo × Seen B.Tag B.D × B.Kept) × Tab (Wide.Ans B)) : Prop := Nodes T u.1.1 u.2 ∧ Cells T u.1.2.2 u.2
theorem real_step (ok : B.Ok) (c : B.Call) (T u) (o : B.stray c = false) (h : Near T u) : Coupled (fun r r' => r.1 = r'.1 ∧ Near r.2 r'.2) 1 0
    (lawWith (ro B.laws) (B.real c) T) (under (ro B.wide) B.real' c u) := by
  obtain ⟨⟨m, k, c'⟩, W⟩ := u; obtain ⟨n, h⟩ := h
  have idm {α : Type} (p : PMF α) : p = p.map id := (PMF.map_id p).symm
  rcases c with (z | ⟨t | y, ds⟩) | y | ⟨t, b, d⟩ <;> simp only [under, real', real, lawWith_map, PMF.map_comp]
  · have np : ¬ ∃ u z', z = B.place u z' := of_decide_eq_false o
    simp only [Scheme.low, lawWith_call]
    rw [idm (ro B.laws (.inl z) T)]
    refine Coupled.map ((pass_twin (.inl z) (h.other z np)).left.mono (fun r r' e => ⟨e.1, n.off (plainA z) e.2.2.1 (plainA z) e.2.2.2, fun a x => ?_,
      fun u ds => (e.2.2.1 (.inr (.inr u, ds)) nofun).trans (h.same u ds), fun u ds x => (e.2.2.2 (.inl (.inr (.inr u, ds))) nofun).trans (h.new u ds x),
      fun u z' x => (e.2.2.2 _ fun y => np ⟨u, z', (Sum.inl.inj (Sum.inl.inj y)).symm⟩).trans (h.places u z' x)⟩) le_rfl le_rfl)
    by_cases d : a = z
    · subst d; exact e.2.1
    · exact (e.2.2.1 _ fun y => d (Sum.inl.inj y)).trans ((h.other a x).trans (e.2.2.2 _ fun y => d (Sum.inl.inj (Sum.inl.inj y))).symm)
  · rw [idm (lawWith (ro B.laws) _ T)]
    exact Coupled.map ((take_twin n t ds _).left.mono (fun _ _ e => ⟨e.1, e.2.1, h.stay e.2.2⟩) le_rfl le_rfl)
  · rw [idm (lawWith (ro B.laws) _ T)]
    exact Coupled.map ((fetch_near ok n h y ds _).mono (fun _ _ e => e) le_rfl le_rfl)
  · rw [lawWith_seq, lawWith_seq, PMF.map_bind]
    refine coupled_seq (grow_near _ n) ?_
    rintro ⟨ds, T₁⟩ ⟨⟨_, m₁⟩, W₁⟩ ⟨rfl, n₁, s₁⟩
    simp only [lawWith_map, PMF.map_comp]
    rw [idm (lawWith (ro B.laws) _ T₁)]
    exact Coupled.map ((fetch_near ok n₁ (h.stay s₁) y.1 ds _).mono (fun _ _ e => e) le_rfl le_rfl)
  · exact Coupled.map ((grow_near _ n).mono (fun _ _ e => ⟨congrArg (· = [d]) e.1, e.2.1, h.stay e.2.2⟩) le_rfl le_rfl)
end Exact
open Exact

theorem realForm : RealForm := fun B ok P hP => by
  rw [← mean_ind_true, ← mean_ind_true, mean_lazy, mean_lazy, lawWith_via, realRun, mean_lawWith_map]
  refine le_trans ?_ (mean_lawWith_serve (ro B.wide) B.real' P _ _ fun r => ind r.1.1).ge
  simpa using (run (Rel := Near) (fun c T u => real_step ok c T u) P hP (s := fun _ => none) (t := (_, fun _ => none))
    ⟨⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩).mean_fst_le (fun _ _ e => e.1) ind_le_one
theorem idealForm : IdealForm := fun B P => by
  rw [← mean_ind_true, ← mean_ind_true, mean_lazy, mean_lazy, idealRun, mean_lawWith_map, mean_lawWith_map]
  refine (mean_lawWith_serve (ro B.wide) B.ideal' P _ _ fun r => ind r.1.1).trans_le
    (le_trans ?_ (mean_lawWith_serve (ro B.laws) B.ideal P _ _ fun r => ind r.1.1).ge)
  simpa using (run (Rel := Alike) (o := fun _ => false) (fun c u v _ => ideal_step c u v) P (Prog.Calls.none P 0) (s := (_, fun _ => none)) (t := (_, fun _ => none))
    ⟨rfl, ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩).mean_fst_le (fun _ _ e => e.1) ind_le_one

end MoulinTables.Digest
