import ExactSeeds.Robust.Proof.LuckPick
import ExactSeeds.Robust.Proof.Check
/-! A new call of the oracle raises the potential by the chance of lucky coins at most. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Luck
open Classical Finset Function Common Engine Relation
open Protocol (partsOf)
open SlotRuns.Proof (Lot lotOf)
open scoped ENNReal
variable {X : Setup} {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {T : X.Tb}

variable {u u₀ : X.G.Sight} {z : X.G.Hash} {y : z.Ans} {d : X.G.Dg} {l : List X.Shut}
theorem new_entry {z' y'} (c : update T z (some y) z' = some y') : T z' = some y' ∨ (z' = z ∧ HEq y' y) := by
  by_cases q : z' = z
  · subst q
    rw [update_self] at c
    exact .inr ⟨rfl, heq_of_eq (Option.some.inj c).symm⟩
  · exact .inl (by rwa [update_of_ne q] at c)
section Old
variable (n : ¬ X.ClashCall T z y) (k : gives z y = some d)
include n k
/-- Off a clash, no call follows the digest that a new answer gives. -/
theorem not_after {r e y'} : update T z (some y) (.chain r d e) ≠ some y' := fun c => by
  rcases new_entry c with c | ⟨c, -⟩
  exacts [n ⟨d, k, .inr (.inl ⟨r, e, .inl (by simp [c])⟩)⟩, n ⟨d, k, .inr (.inl ⟨r, e, .inr c.symm⟩)⟩]
/-- A path of the new table lies in the old one, or ends at the new digest. -/
theorem old_steps {P : X.G.Sight → Prop} (step : ∀ u v, P u → X.Steps T u v → P v) (h : P u₀ ∨ u₀.g = d)
    (w : ReflTransGen (X.Steps (update T z (some y))) u₀ u) : P u ∨ u.g = d := by
  induction w with
  | refl => exact h
  | tail _ s ih =>
    obtain ⟨x, y', t, c, rfl⟩ := s
    have l := ih.resolve_right fun e => not_after n k (e ▸ c)
    rcases new_entry c with c | ⟨rfl, c⟩
    · exact .inl (step _ _ l ⟨x, y', t, c, rfl⟩)
    · obtain rfl := eq_of_heq c
      exact .inr (Option.some.inj k)
theorem old_run (h : X.InRun m (update T z (some y)) u) : X.InRun m T u ∨ u.g = d := by
  obtain ⟨r, pl, g, nm, c, w⟩ := h
  refine old_steps n k (fun _ _ => run_step) ?_ w
  rcases new_entry c with c | ⟨rfl, c⟩
  · exact .inl ⟨r, pl, g, nm, c, .refl⟩
  · obtain rfl := eq_of_heq c
    exact .inr (Option.some.inj k)
/-- The entries of an audit whose name was called come from the old table. -/
theorem old_due (h : X.Due m (update T z (some y)) l) {g} (c : update T z (some y) (.audit (listing l)) = some g) : X.Due m T l := by
  refine ⟨h.1, fun s hs => ?_⟩
  obtain ⟨u, i, e, y', t, c', q⟩ := h.2 s hs
  refine ⟨u, (old_run n k i).resolve_right fun e => not_after n k (e ▸ c'), e, y', t, (new_entry c').resolve_right ?_, q⟩
  rintro ⟨rfl, e'⟩
  obtain rfl := eq_of_heq e'
  obtain ⟨_, _, -, -, -, -, rfl⟩ := q
  refine n ⟨d, k, .inr (.inr ⟨listing l, by simpa [listing] using h.1.1, .inl ?_, ?_⟩)⟩
  · rcases new_entry c with c | ⟨c, -⟩
    · simp [c]
    · cases c
  · exact List.mem_map.2 ⟨_, List.mem_map_of_mem hs, Option.some.inj k⟩
theorem old_path (h : X.Leads m (update T z (some y)) u) : X.Leads m T u ∨ u.g = d := by
  rcases h with h | ⟨s, ss, g, h, c, w⟩
  · exact (old_run n k h).imp_left .inl
  refine old_steps n k (fun _ _ h s => h.path (.single s)) ?_ w
  rcases new_entry c with c' | ⟨rfl, c'⟩
  · exact .inl (.inr ⟨s, ss, g, old_due n k h c, c', .refl⟩)
  · obtain rfl := eq_of_heq c'
    exact .inr (Option.some.inj k)
end Old

variable (μ m st T) in
/-- The new call goes on from a path or names an audit, with lucky coins. -/
def NewLuck (D : X.G.Dg → Lot) : (z : X.G.Hash) → z.Ans → Prop
  | .chain k g e, y => ∃ σ u, Picks m st σ ∧ X.Leads (picked m σ) T u ∧ u.round + 1 = k ∧ u.g = g ∧ X.Takes u e y ∧
      (guess μ m st.values σ D).Luck u e y
  | .audit x, y => ∃ σ s ss, Picks m st σ ∧ X.Due (picked m σ) T (s :: ss) ∧ listing (s :: ss) = x ∧
      (guess μ m st.values σ D).Hidden (auditing X.t s ss y)
  | _, _ => False
theorem lucky_update (n : ¬ X.ClashCall T z y) (k : gives z y = some d) {D} (h : Lucky μ m st (update T z (some y)) D) :
    Lucky μ m st T D ∨ NewLuck μ m st T D z y := by
  obtain ⟨σ, p, h⟩ := h
  simp only [Safe, not_and_or, not_forall, not_not] at h
  rcases h with ⟨u, e, y', l, t, c, w⟩ | ⟨s, ss, g, h, c, w⟩
  · have l' := (old_path n k l).resolve_right fun q => not_after n k (q ▸ c)
    rcases new_entry c with c | ⟨rfl, c⟩
    · exact .inl ⟨σ, p, fun s => s.1 u e y' l' t c w⟩
    · obtain rfl := eq_of_heq c
      exact .inr ⟨σ, u, p, l', rfl, rfl, t, w⟩
  · have h' := old_due n k h c
    rcases new_entry c with c | ⟨rfl, c⟩
    · exact .inl ⟨σ, p, fun q => q.2 s ss g h' c w⟩
    · obtain rfl := eq_of_heq c
      exact .inr ⟨σ, s, ss, p, h', rfl, w⟩
theorem fresh_rare (G : Ground m st T) (D z) :
    mean (X.G.uniform z) (fun y => ind (NewLuck μ m st T D z y)) ≤ .ofReal X.G.perCall := by
  by_cases h : ∃ y, NewLuck μ m st T D z y
  swap
  · exact mean_le _ fun y _ => (ind_neg fun q => h ⟨y, q⟩).le.trans zero_le
  obtain ⟨y₀, h⟩ := h
  cases z with
  | chain k g e =>
    obtain ⟨σ₀, u₀, p₀, l₀, -, g₀, t₀, -⟩ := h
    refine (mean_unif_prod _).le.trans (mean_le _ fun d _ => le_trans (mean_ind_mono _ fun c _ => ?_)
      ((luckRare X (guess μ m st.values σ₀ D) d).1 u₀ e l₀.grown ⟨y₀, t₀⟩))
    rintro ⟨σ, u, p, l, -, q, t, w⟩
    obtain ⟨rfl, a⟩ := pick_unique G p p₀ l l₀ (q.trans g₀.symm)
    exact ⟨t.2.2, (luck_congr l.grown t (pick_alike G p (leads_sourced l) a D)).1 w⟩
  | audit x =>
    obtain ⟨σ₀, s₀, ss₀, p₀, l₀, g₀, -⟩ := h
    refine (mean_unif_prod _).le.trans (mean_le _ fun d _ => le_trans (mean_ind_mono _ fun c _ => ?_)
      ((luckRare X (guess μ m st.values σ₀ D) d).2 s₀ ss₀ fun _ => due_first l₀ _))
    rintro ⟨σ, s, ss, p, l, q, w⟩
    obtain ⟨rfl, rfl, a⟩ := pick_due G p p₀ l l₀ (q.trans g₀.symm)
    exact (hidden_congr ⟨_, due_first l _, .refl⟩ (pick_alike G p (due_sourced l _) (a _) D)).1 w
  | _ => exact h.elim
theorem phi_call (G : Ground m st T) {z} (q : giving z = true) :
    mean (X.G.uniform z) (fun y => if X.ClashCall T z y then 0 else Phi μ m st (update T z (some y))) ≤
      Phi μ m st T + .ofReal X.G.perCall := by
  have k (y : z.Ans) : ∃ d, gives z y = some d := by cases z <;> first | exact ⟨_, rfl⟩ | cases q
  calc _ ≤ mean (X.G.uniform z) fun y => Phi μ m st T +
        mean (Subgaussian.pi (lots m st.values)) fun D => ind (NewLuck μ m st T D z y) := mean_mono _ fun y _ => by
        split_ifs with n
        · exact zero_le
        · exact (mean_ind_mono _ fun D _ => lucky_update n (k y).choose_spec).trans (mean_ind_or_le _ _ _)
    _ ≤ _ := by
        rw [mean_add, mean_const, mean_comm]
        exact add_le_add le_rfl (mean_le _ fun D _ => fresh_rare G D z)
end ExactSeeds.Robust.Proof.Setup.Luck
