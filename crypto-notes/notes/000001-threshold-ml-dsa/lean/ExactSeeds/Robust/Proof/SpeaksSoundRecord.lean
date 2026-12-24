import ExactSeeds.Robust.Proof.SpeaksSoundBand
/-! The record of the simulator on the places under a test. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
open Shares (Rg Seat Place Product Wire)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st : X.St} {y : X.Party} {L : X.BoxLog} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {z : X.G.Spot} {k : Check} {c : Rg} {q : X.G.Test} {r : Request X.Γ}
  {tr : X.G.H → List X.G.Said} {s : X.G.tallies.State} {τ : X.G.Msg} {d : X.G.Packet}

theorem act_test_au : (v.test k a).au = v.au := by
  unfold Sight.test Sight.au Sight.mode Test.au
  cases v.task <;> rfl
theorem act_test_lead (h : v.au = true → a = 0) : (v.test k a).seen 0 = v.seen a := by
  unfold Sight.test
  cases t : v.task with
  | run => rfl
  | audit => rw [h (by simp [Sight.au, Sight.mode, t])]; rfl
theorem act_test_first (f : (v.test k a).Folds c) : v.test k a = v.test .first a := by
  unfold Sight.test at f ⊢
  cases t : v.task with
  | run => rw [t] at f; rw [f.1.2]
  | audit => rfl

section Record
variable (o : Order p pend)
  (record : ∀ u a z, p.Done u a z → x.record (u.seen a).name z = (X.vals μ p.m p.st).truth u a z)
include record in
theorem act_done_record (d : p.Done u a z) (t : X.After u v) : x.record (v.seen a).name z = (X.vals μ p.m p.st).truth v a z := by
  rw [(after_names t a).1, truth_stays _ (Leads.grown d.1) t d.2.1]
  exact record u a z d
include o in
/-- A place that stands on a path to a view on which all have sent has completed before it. -/
theorem act_held_done (w : p.Whole v) (f : X.First u₀) (l : p.Leads u₀) (s : ReflTransGen (X.Steps p.T) u₀ v)
    (h : ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.Holds X.t a z) : ∃ u, p.Done u a z ∧ X.After u v := by
  obtain ⟨u, q, q', h⟩ := h
  obtain ⟨b, t, t', h⟩ := on_path (fun _ _ => act_follows) f s q q' h
  exact ⟨b, (o.whole_back w (Leads.path l t) t'.to_reflTransGen).done h, path_after t'.to_reflTransGen⟩
variable (blank : ∀ name z, (∀ u a, p.Done u a z → (u.seen a).name ≠ name) → x.record name z = 0)
include o record blank
/-- The record holds the true reply of each row under a check of a run. -/
theorem act_run_record (w : p.Whole v) (h : v.check X.t = some (v.test k a)) (l : a < v.count) (e : v.au = false) {b}
    (cv : (v.test k a).covers 0 c b) : x.record (v.seen a).name (.plain c b) = (X.vals μ p.m p.st).truth v a (.plain c b) := by
  obtain ⟨u₀, f, l₀, s⟩ := Leads.before w.1
  have op := act_opening f ((after_key (path_after s)).2.2.2.2.1.symm.trans e)
  rcases covered op (path_after s) h cv with t | ⟨b', e', nd, no⟩
  · obtain ⟨u, d, t⟩ := act_held_done o w f l₀ s t
    exact act_done_record record d t
  cases e'
  have gv := Leads.grown w.1
  rw [blank _ _ fun u a' d nm => ?_]
  · exact ((truth_band _ _ _).trans (if_neg nd)).symm
  obtain ⟨r, key⟩ := act_key e
  obtain ⟨g, sv⟩ := act_third gv h l key cv
  obtain ⟨rfl, t | t⟩ := act_band_path o w e (fun ⟨_, _, _, k⟩ => by simp [sv] at k) l d nm
  · exact no u (act_from o op l₀ d.1 s t) (path_after t) d.2.1
  · have af := path_after t.to_reflTransGen
    obtain ⟨g', D, su, -⟩ := d.2.1
    obtain ⟨w₁, V, m, w1, ev, -, -, -, sb, -⟩ := step_commit_third ((gv.step key).symm.trans sv)
    have pre := after_view af
    have ne : v.view ≠ [] := by simp [ev]
    have len := pre.length_le
    rw [← act_head pre ne] at sb
    refine act_band_far (Leads.grown d.1) ((after_key af).1.trans key) su (List.IsPrefix.trans ⟨[.band m], by simp [ev]⟩ pre) ?_ sb
    simp only [ev, List.length_append, List.length_cons, List.length_nil] at len ⊢
    omega
/-- The record holds the true reply of each row that a refusal leaves to its audit. -/
theorem act_left_record (w : p.Whole u) {t : X.Shut} (h : X.Closes p.T u t) {b} (cv : t.1.Left c b) :
    x.record t.2.2.name (.plain c b) = (X.vals μ p.m p.st).plain t.2.2 u.full c b := by
  obtain ⟨e, y, tk, -, sh⟩ := h
  have gu := Leads.grown w.1
  have nx : X.After u (X.next u e y) := .single ⟨e, y, tk, rfl⟩
  obtain ⟨r, a, key, lt, en, -, eq⟩ := id sh
  have l : a < u.count := by simpa [Sight.count, key] using lt
  obtain ⟨u₀, f, l₀, s⟩ := Leads.before w.1
  have op := act_opening f ((after_key (path_after s)).2.2.2.2.1.symm.trans (act_au key))
  rcases covered_left op (path_after s) tk sh cv with ⟨u', q, q', hd⟩ | ⟨b', e', nd, no⟩
  · obtain ⟨u', d, t'⟩ : ∃ u', p.Done u' t.1.a (.plain c b) ∧ X.After u' u := by
      rcases reflTransGen_iff_eq_or_transGen.1 q' with rfl | q'
      exacts [⟨_, w.done hd, .refl⟩, act_held_done o w f l₀ s ⟨u', q, q', hd⟩]
    have := act_done_record record d (t'.trans nx)
    subst eq
    rw [← (after_key nx).2.2.1]
    exact this
  cases e'
  rw [blank _ _ fun u' a' d nm => ?_]
  · exact ((truth_band _ _ _).trans (if_neg nd)).symm
  obtain ⟨g, D, su⟩ := act_shut_band gu tk sh cv
  subst eq
  obtain ⟨rfl, t | t⟩ := act_band_path o w (act_au key) (fun ⟨_, _, _, k⟩ => by simp [su] at k) l d (nm.trans (after_names nx a).1)
  · exact no u' (act_from o op l₀ d.1 s t) (path_after t) d.2.1
  · have af := path_after t.to_reflTransGen
    obtain ⟨g', D', su', -⟩ := d.2.1
    have sb := (gu.step key).symm.trans su
    have ne : u.view ≠ [] := fun k => by rw [k] at sb; cases sb
    rw [stepAt, ← act_head (after_view af) ne] at sb
    exact act_band_far (Leads.grown d.1) ((after_key af).1.trans key) su' (after_view af) (act_longer (act_trans t) en) sb
variable (w : p.Whole v) (h : v.check X.t = some (v.test k a)) (l : a < v.count)
include w h l
/-- The record holds the true reply of each row under the test. -/
theorem act_row_record {n b} (cv : (v.test k a).covers n c b) :
    x.record ((v.test k a).seen n).name (.plain c b) = (X.vals μ p.m p.st).plain ((v.test k a).seen n) v.full c b := by
  obtain ⟨a', l', e, run, audit⟩ := test_seen (Leads.grown w.1) l cv
  rw [e]
  rcases Bool.eq_false_or_eq_true v.au with au | au
  · obtain rfl := audit au
    obtain ⟨v₀, u, t, l₀, s, ru, cl, bf, eo, nm, -, pl, lf⟩ := Leads.member w.1 au l'
    have wu := o.whole_before (o.whole_back w l₀ s) (.inl ru) bf
    rw [nm, pl, show v.full = u.full by simp only [Sight.full, eo]]
    exact act_left_record o record blank wu cl ((lf k a n c b rfl).1 cv)
  · obtain ⟨rfl, rfl⟩ := run au
    exact act_run_record o record blank w h l au cv
omit blank l in
theorem act_kept_record (f : (v.test k a).Folds c) (au : v.au = true → a = 0) : (∀ (n : Fin X.G.deep) (b : Fin 14),
      n.val < ((v.test k a).blocks c).length → b.val + 2 < 2 * ((v.test k a).blocks c).getD n 0 →
      x.record (v.seen a).name (.level v.au c n b) = (X.vals μ p.m p.st).truth v a (.level v.au c n b)) ∧
    ∀ s, (v.test k a).Busy c s → x.record (v.seen a).name (.opened v.au c s) = (X.vals μ p.m p.st).truth v a (.opened v.au c s) := by
  obtain ⟨u₀, e, l, s⟩ := Leads.before w.1
  have H := folded_held e (path_after s) h f au
  refine ⟨fun n b h₁ h₂ => ?_, fun n b => ?_⟩
  · obtain ⟨u, d, t⟩ := act_held_done o w e l s ((H.1 n b).1 ⟨h₁, h₂⟩)
    exact act_done_record record d t
  · obtain ⟨u, d, t⟩ := act_held_done o w e l s ((H.2 n).1 b)
    exact act_done_record record d t
omit record h in
/-- A place of a level or of Open that stands in no round before the test and in none from it on is zero in the record and in the view. -/
theorem act_unsent (m : (∃ n b, z = .level v.au c n b) ∨ ∃ s, z = .opened v.au c s) (late : ∀ u, X.After v u → ¬ u.Holds X.t a z)
    (early : ∀ u₀ u, X.First u₀ → X.After u₀ v → X.After u₀ u → TransGen X.Follows u v → ¬ u.Holds X.t a z) :
    x.record (v.seen a).name z = 0 ∧ (v.seen a).got z = 0 := by
  refine ⟨blank _ _ fun u a' d e => ?_, ?_⟩
  · have k : need u a' z = #(u.O \ X.C) ∧ u.au = v.au := by
      rcases m with ⟨n, b, rfl⟩ | ⟨s, rfl⟩ <;> exact ⟨rfl, d.2.1.1.symm⟩
    obtain ⟨rfl, t | t⟩ := o.onePath (d.full o k.1) w k.2 ((Leads.grown d.1).holds_lt d.2.1).1 l e
    · rcases reflTransGen_iff_eq_or_transGen.1 t with rfl | t
      · exact late _ .refl d.2.1
      · obtain ⟨b, e', -, s'⟩ := Leads.before d.1
        exact early b u e' (path_after (s'.trans t.to_reflTransGen)) (path_after s') (act_trans t) d.2.1
    · exact late _ (path_after t) d.2.1
  · obtain ⟨u₀, e, -, s⟩ := Leads.before w.1
    have af := path_after s
    rw [got_same af fun u => early u₀ u e af]
    have same := (after_key af).2.2.2.2.1
    rcases Bool.eq_false_or_eq_true v.au with au | au
    · have := e.got (same.symm.trans au) a
      rw [au] at m
      rcases m with ⟨n, b, rfl⟩ | ⟨s, rfl⟩
      exacts [this.1 c n b, this.2 c s]
    · rw [(act_opening e (same.symm.trans au)).got a]; rfl
omit record in
/-- Places of levels that no round holds are zero in the record and in the view. -/
theorem act_spare (f : (v.test k a).Folds c) (au : v.au = true → a = 0) (n : Fin X.G.deep) (b : Fin 14)
    (t : ¬ (n.val < ((v.test k a).blocks c).length ∧ b.val + 2 < 2 * ((v.test k a).blocks c).getD n 0)) :
    x.record (v.seen a).name (.level v.au c n b) = (v.seen a).got (.level v.au c n b) :=
  let ⟨e, e'⟩ := act_unsent o blank w l (.inl ⟨n, b, rfl⟩) (fun _ s => levels_end (Leads.grown w.1) s h _ n b)
    fun _ u e s q q' hd => t (((folded_held e s h f au).1 n b).2 ⟨u, q, q', hd⟩)
  e.trans e'.symm
/-- The record holds the true reply of Open in each slot. -/
theorem act_open_record (f : (v.test k a).Folds c) (au : v.au = true → a = 0) (s) :
    x.record (v.seen a).name (.opened v.au c s) = (X.vals μ p.m p.st).opened (v.test k a) c s := by
  by_cases b : (v.test k a).Busy c s
  · rw [(act_kept_record o record w h f au).2 s b, act_test_first f]; rfl
  · rw [truth_idle b]
    exact (act_unsent o blank w l (.inr ⟨s, rfl⟩) (fun _ t => opened_end (Leads.grown w.1) t h _ s)
      fun _ u e t q q' hd => b (((folded_held e t h f au).2 s).2 ⟨u, q, q', hd⟩)).1
end Record
end ExactSeeds.Robust.Proof.Setup
