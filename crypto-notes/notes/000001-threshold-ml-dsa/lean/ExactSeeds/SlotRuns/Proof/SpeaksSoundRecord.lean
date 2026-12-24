import ExactSeeds.SlotRuns.Proof.SpeaksPath
import ExactSeeds.SlotRuns.Proof.SpeaksOrder
/-! The record of the simulator on the places under a check. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt Reach Going Passed HasSent Has)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st st₀ : X.St} {L : BoxLog X.G} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {y : X.G.Spot} {k : Check} {c : Rg}

/-- A place that stands on some path between two views stands on the path of the table. -/
theorem on_steps {T : X.Tb} (h : X.First u₀) (s : ReflTransGen (X.Steps T) u₀ v) (q : X.After u₀ u) (q' : TransGen X.Follows u v)
    (w : u.Holds X.t a y) : ∃ u', ReflTransGen (X.Steps T) u₀ u' ∧ TransGen (X.Steps T) u' v ∧ u'.Holds X.t a y :=
  on_path (fun _ _ => Steps.follows) h s q q' w
theorem check_third (q : v.check X.t = some (.third, a)) : ∃ g, v.step X.t = .verdict .third a g := by
  unfold Sight.check at q
  split at q
  · rename_i g e
    cases q
    exact ⟨g, e⟩
  · split_ifs at q
    cases q
  · cases q
theorem covers_band {short : Bool} {l} (h : Covers (Γ := X.Γ) short k .long (.band l)) : k = .third := by
  cases k <;> first | rfl | exact h.elim
/-- A place of Band that completed on the attempt lies before the check on Band. -/
theorem Order.band_before (o : Order p pend) (w : p.Whole v) (q : v.check X.t = some (.third, a)) {l}
    (d : p.Done u a' (.plain .long (.band l))) (e : (u.seen a').name = (v.seen a).name) : a' = a ∧ TransGen (X.Steps p.T) u v := by
  obtain ⟨g, sv⟩ := check_third q
  obtain ⟨j, s⟩ := d.2.2.1
  obtain ⟨-, -, ns, came⟩ := o.of_said d.1 s
  obtain ⟨z, wz, sz, ck⟩ := came_check d.1 came (long_step d.2.1)
  obtain ⟨g', D, su, -⟩ := d.2.1
  have gv := Leads.grown w.1
  have far (t : TransGen (X.Steps p.T) v u) : False := by
    have := after_third gv sv (trans_follows t)
    simp [su] at this
  obtain ⟨rfl, t | t⟩ := o.chain wz w (sz.req ▸ ((Leads.grown d.1).holds_lt d.2.1).1) (gv.check_lt q).1.1
    ((after_names (.single sz.follows) a').1.symm.trans e)
  · refine ⟨rfl, ?_⟩
    rcases t.cases_head with rfl | ⟨z', s', t⟩
    · exact (far (.single sz)).elim
    have n : z'.step X.t ≠ .stop := by
      rcases t.cases_head with rfl | ⟨_, s'', -⟩
      · simp [sv]
      · exact s''.goes.1
    obtain rfl := Steps.forced (Leads.grown wz.1) ck s' sz n ns
    rcases reflTransGen_iff_eq_or_transGen.1 t with rfl | t
    · simp [sv] at su
    · exact t
  · exact (far (TransGen.tail' t sz)).elim

section Record
variable (o : Order p pend) (w : p.Whole v)
  (record : ∀ u a y, p.Done u a y → u ≠ v → x.record (u.seen a).name y = (X.vals μ p.m p.st).truth (u.seen a) u.one y)
include record in
theorem done_record (d : p.Done u a y) (s : TransGen (X.Steps p.T) u v) :
    x.record (v.seen a).name y = (X.vals μ p.m p.st).truth (v.seen a) v.one y := by
  have g := Leads.grown d.1
  have t := path_after s.to_reflTransGen
  rw [(after_names t a).1, truth_stays _ g t d.2.1]
  exact record u a y d fun e => once g (trans_follows s) d.2.1 (e ▸ d.2.1)
include o w in
/-- A place that stands on a path to the view has completed before it. -/
theorem held_done (f : X.First u₀) (l : p.Leads u₀) (s : ReflTransGen (X.Steps p.T) u₀ v)
    (h : ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.Holds X.t a y) : ∃ u, p.Done u a y ∧ TransGen (X.Steps p.T) u v := by
  obtain ⟨u, q, q', h⟩ := h
  obtain ⟨z, t, t', h⟩ := on_steps f s q q' h
  exact ⟨z, (o.whole_back w (Leads.path l t) t'.to_reflTransGen).done o h, t'⟩
variable (blank : ∀ name y, (∀ u a, p.Done u a y → (u.seen a).name ≠ name) → x.record name y = 0) (q : v.check X.t = some (k, a))
include o w record blank q
/-- The record holds the true reply of each row under the check. -/
theorem row_record {z} (h : Covers (X.Γ.short v.req) k c z) :
    x.record (v.seen a).name (.plain c z) = (X.vals μ p.m p.st).truth (v.seen a) v.one (.plain c z) := by
  obtain ⟨u₀, f, l, s⟩ := Leads.before o.tidy w.1
  rcases covered f (path_after s) q h with t | ⟨b, e, nd, -⟩
  · obtain ⟨u, d, t⟩ := held_done o w f l s t
    exact done_record record d t
  · cases e
    obtain rfl := covers_band h
    by_cases t : ∃ u a', p.Done u a' (.plain .long (.band b)) ∧ (u.seen a').name = (v.seen a).name
    · obtain ⟨u, a', d, e⟩ := t
      obtain ⟨rfl, t⟩ := o.band_before w q d e
      exact done_record record d t
    · rw [blank _ _ fun u a' d e => t ⟨u, a', d, e⟩, truth_band, if_neg nd]
omit blank in
theorem kept_record (f : Folds X.Γ k c) : (∀ (l : Fin X.G.deep) (b : Fin 14), l.val < (X.G.blocks v.one c).length →
      b.val + 2 < 2 * (X.G.blocks v.one c).getD l 0 →
      x.record (v.seen a).name (.level c l b) = (X.vals μ p.m p.st).truth (v.seen a) v.one (.level c l b)) ∧
    ∀ s, (v.seen a).lay.1.Busy X.Γ.σ c s →
      x.record (v.seen a).name (.opened c s) = (X.vals μ p.m p.st).truth (v.seen a) v.one (.opened c s) := by
  obtain ⟨u₀, e, l, s⟩ := Leads.before o.tidy w.1
  have h := folded_held e (path_after s) q f
  refine ⟨fun n b h₁ h₂ => ?_, fun n b => ?_⟩
  · obtain ⟨u, d, t⟩ := held_done o w e l s ((h.1 n b).1 ⟨h₁, h₂⟩)
    exact done_record record d t
  · obtain ⟨u, d, t⟩ := held_done o w e l s ((h.2 n).1 b)
    exact done_record record d t
omit record in
/-- A masked place under pads that stands in no round before the check and in none from it on is zero in the record and in the view. -/
theorem unsent_record (m : X.Masked y) (k : ¬ y.Packed) (late : ∀ u, X.After v u → ¬ u.Holds X.t a y)
    (h : ∀ u₀ u, X.First u₀ → X.After u₀ v → X.After u₀ u → TransGen X.Follows u v → ¬ u.Holds X.t a y) :
    x.record (v.seen a).name y = 0 ∧ (v.seen a).got y = 0 := by
  obtain ⟨u₀, e, -, s⟩ := Leads.before o.tidy w.1
  refine ⟨blank _ _ fun u a' d e => ?_, got_zero e (path_after s) fun u => h u₀ u e (path_after s)⟩
  have gv := Leads.grown w.1
  obtain ⟨rfl, t | t⟩ := o.chain (o.done_whole d k (.inl m)) w ((Leads.grown d.1).holds_lt d.2.1).1 (gv.check_lt q).1.1 e
  · rcases reflTransGen_iff_eq_or_transGen.1 t with rfl | t
    · exact late _ .refl d.2.1
    · obtain ⟨z, e', -, s'⟩ := Leads.before o.tidy d.1
      exact h z u e' (path_after (s'.trans t.to_reflTransGen)) (path_after s') (trans_follows t) d.2.1
  · exact late _ (path_after t) d.2.1
omit record in
/-- Places of levels that no round holds are zero in the record and in the view. -/
theorem spare_record (f : Folds X.Γ k c) (l : Fin X.G.deep) (b : Fin 14)
    (h : ¬ (l.val < (X.G.blocks v.one c).length ∧ b.val + 2 < 2 * (X.G.blocks v.one c).getD l 0)) :
    x.record (v.seen a).name (.level c l b) = (v.seen a).got (.level c l b) :=
  let ⟨e, e'⟩ := unsent_record (y := .level c l b) o w blank q trivial id (fun _ t => levels_end (Leads.grown w.1) t q l b)
    fun _ u e s t t' hd => h (((folded_held e s q f).1 l b).2 ⟨u, t, t', hd⟩)
  e.trans e'.symm
omit record in
/-- Open in a slot with no product is zero in the record and in the view. -/
theorem idle_record (f : Folds X.Γ k c) {s} (h : ¬ (v.seen a).lay.1.Busy X.Γ.σ c s) :
    x.record (v.seen a).name (.opened c s) = 0 ∧ (v.seen a).got (.opened c s) = 0 :=
  unsent_record (y := .opened c s) o w blank q trivial id (fun _ t => opened_end (Leads.grown w.1) t q s)
    fun _ u e l t t' hd => h (((folded_held e l q f).2 s).2 ⟨u, t, t', hd⟩)
/-- The record holds the true reply of Open in each slot. -/
theorem open_record (f : Folds X.Γ k c) (s) :
    x.record (v.seen a).name (.opened c s) = (X.vals μ p.m p.st).truth (v.seen a) v.one (.opened c s) := by
  by_cases b : (v.seen a).lay.1.Busy X.Γ.σ c s
  · exact (kept_record o w record q f).2 s b
  · rw [(idle_record o w blank q f b).1, truth_idle _ _ b]
/-- The log finds the replies true exactly if they are. -/
theorem sound_true : x.Sound X.t v c ↔ (X.vals μ p.m p.st).True v k a c := by
  unfold Vals.True
  rw [rows_iff (v.seen a) v.one]
  refine ⟨fun h => ?_, fun h k' a' q' => ?_⟩
  · obtain ⟨h, h'⟩ := h k a q
    refine ⟨fun z t => (row_record o w record blank q t).symm.trans (h z t), fun f => ?_⟩
    have r := kept_record o w record q f
    exact ⟨fun l b h₁ h₂ => ((h' f).1 l b).symm.trans (r.1 l b h₁ h₂),
      fun s => ((h' f).2 s).symm.trans (open_record o w record blank q f s)⟩
  · obtain ⟨rfl, rfl⟩ : k = k' ∧ a = a' := by simpa [q] using q'
    refine ⟨fun z t => (row_record o w record blank q t).trans (h.1 z t), fun f => ?_⟩
    have r := kept_record o w record q f
    refine ⟨fun l b => ?_, fun s => (open_record o w record blank q f s).trans ((h.2 f).2 s).symm⟩
    by_cases t : l.val < (X.G.blocks v.one c).length ∧ b.val + 2 < 2 * (X.G.blocks v.one c).getD l 0
    · exact (r.1 l b t.1 t.2).trans ((h.2 f).1 l b t.1 t.2).symm
    · exact spare_record o w blank q f l b t
end Record
end ExactSeeds.SlotRuns.Proof.Setup
