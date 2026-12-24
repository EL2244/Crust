import Rime.Estimates.Repair.Proof.MoveMacUnshut
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.MacHop
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} [M : Caps]

omit M in
theorem twinG_same {g' : (z : Spot G) → Spot.Ans z} {α : Type} {Rl : α → α → Prop} (p : Mid T α)
    (h : ∀ a, Rl a a) : TwinG g' (fun _ : α => False) Rl p p :=
  (TwinG.refl g' p).mono (fun _ f => f.elim) fun a _ e => e ▸ h a
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem twin_act (g : Tab3 T) (x : Call T) (o : Over G) (gh : Ghost) (hg : Good g o) :
    TwinG (gs g) (SettledAfter g x o gh) (InStep g x o gh) (act 5 x o) (act 6 x o) := by
  cases x
  case take k r q l => exact twin_take g k r q l o gh hg
  case reload k r q b => exact twin_reload g k r q b o gh hg
  case other h w y => exact twin_other g h w y o gh hg
  all_goals
    unfold act; dsimp only
    try simp only [checked, give, offers_56, streamOf, plain, Over.join, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and,
      false_and, decide_false, Bool.or_false, ↓reduceIte]
  all_goals
    repeat' first
    | (with_reducible apply twinG_side)
    | (with_reducible apply twinG_pure_bind; try dsimp only)
    | (with_reducible apply twinG_bind_bind)
    | (with_reducible apply twinG_ite <;> intro)
    | (with_reducible apply twinG_elim)
    | (with_reducible apply twinG_map)
    | (with_reducible apply twinG_then; intro)
    | (refine TwinG.bind (twinG_unshut' g hg.1 _ _ _ _ _) ?_ ?_)
    | (exact twinG_unshut g hg.1 _ _ _ _ _ (fun u => inStep_same hg rfl) (fun h1 h2 => settled_guess rfl ⟨h1, h2⟩))
    | (rintro _ ⟨rfl, d⟩; exact ⟨_, rfl, settled_guess rfl d⟩)
    | (rintro a b rfl)
    | (refine TwinG.both _ fun _ => .ret ?_)
    | (refine TwinG.left _ (TwinG.right _ (.ret ?_)))
    | (split)
    | (with_reducible apply twinG_pure)
    | (exact inStep_same hg rfl)
    | (exact inStep_same hg (by split <;> rfl))
    | (exact inStep_shut hg rfl rfl rfl (by simp))
    | (refine (twinG_same _ fun _ => ?_).mono (fun _ f => f.elim) fun _ _ r => r)
    | (intro)
omit M in
theorem leaves_lost (g : Tab3 T) (x : Call T) (o : Over G) :
    LeavesG (gs g) (fun b : x.Reply × Over G => b.2 = o) ((·, o) <$> refused x) :=
  LeavesG.map (leavesG_all _ fun _ => rfl)
theorem twin_host (g : Tab3 T) (x : Call T) (o : Over G) (gh : Ghost) (hg : Good g o) :
    TwinG (gs g) (SettledAfter g x o gh) (InStep g x o gh) (if o.lost then (·, o) <$> refused x else act 5 x o)
      (if o.lost then (·, o) <$> refused x else act 6 x o) := by
  split
  · exact (TwinG.of_leaves (leaves_lost g x o)).mono (fun _ f => f.elim) fun a b ⟨e, h⟩ => by
      subst e; exact inStep_same hg (by rw [h])
  · exact twin_act g x o gh hg
theorem made_host (g : Tab3 T) (x : Call T) (o : Over G) :
    LeavesG (gs g) (fun b : x.Reply × Over G => MadeOk g o.made b.2) (if o.lost then (·, o) <$> refused x else act 6 x o) := by
  split
  · exact LeavesG.map (leavesG_all _ fun _ => Or.inl rfl)
  · exact made_act g 6 x o
omit M in
theorem won_next {g : Tab3 T} {x : Call T} {o o' : Over G} {gh : Ghost} (w : Settled g o gh) (hm : MadeOk g o.made o') :
    Settled g o' (gh.next x o o') := by
  rcases w with f | ⟨u, hu, d⟩
  · left; simp [Ghost.next, f]
  · have hu' : u ∈ (gh.next x o o').guesses := by simp [Ghost.next, hu]
    rcases hm with e | ⟨e, he, hmac⟩
    · exact .inr ⟨u, hu', by rw [Doomed, e]; exact d⟩
    · by_cases hi : e.input = u.input g
      · left
        simp only [Ghost.next, Bool.or_eq_true]; right
        simp only [hit, he, decide_eq_true_eq]
        refine ⟨trivial, hi ▸ d.1, .inr (List.mem_map.2 ⟨u, hu, ?_⟩)⟩
        rw [← hmac, hi, d.2]
      · refine .inr ⟨u, hu', ?_, d.2⟩
        rw [he]; simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨Ne.symm hi, d.1⟩
def hostAt (lv : ℕ) (x : Call T) (o : Over G) (st : Still.State T) :
    Prog (Z3 T) (V3 T) (x.Reply × Over G × Still.State T) :=
  (fun r : (x.Reply × Over G) × Still.State T => (r.1.1, r.1.2, r.2)) <$>
    (if o.lost then (·, o) <$> refused x else act lv x o).serve down st
theorem step_at (g : Tab3 T) (x : Call T) (o : Over G) (st : Still.State T) (gh : Ghost) (hg : Good g o)
    {F : x.Reply × (Over G × Still.State T) → ℝ≥0∞} {F' : x.Reply × St T → ℝ≥0∞}
    (one : ∀ r, F r ≤ 1) (won : ∀ r, Settled g r.2.1.1 r.2.2 → 1 ≤ F' r)
    (le : ∀ r s' t', (s' = t'.1 ∧ Good g t'.1.1) → F (r, s') ≤ F' (r, t')) :
    avg (fixed g (hostAt 5 x o st)) F ≤
      avg (fixed g ((fun r => (r.1, r.2, gh.next x o r.2.1)) <$> hostAt 6 x o st)) F' := by
  unfold hostAt
  rw [fixed_map, fixed_map, fixed_map, avg_map, avg_map, avg_map]
  refine (twin_host g x o gh hg).fixed g (fun _ => rfl) st (fun r => one _) (fun b t' w => won _ w) ?_
  rintro a b t' (⟨rfl, hb⟩ | w)
  · exact le _ _ _ ⟨rfl, hb⟩
  · exact (one _).trans (won _ w)
theorem step_le (g : Tab3 T) (x : Call T) (s : Over G × Still.State T) (t : St T)
    {F : x.Reply × (Over G × Still.State T) → ℝ≥0∞} {F' : x.Reply × St T → ℝ≥0∞} (hR : s = t.1 ∧ Good g t.1.1)
    (one : ∀ r, F r ≤ 1) (won : ∀ r, Settled g r.2.1.1 r.2.2 → 1 ≤ F' r)
    (le : ∀ r s' t', (s' = t'.1 ∧ Good g t'.1.1) → F (r, s') ≤ F' (r, t')) :
    avg (fixed g (Law.nest (moves 5 T).host down x s)) F ≤ avg (fixed g (hostG x t)) F' := by
  obtain ⟨⟨o, st⟩, gh⟩ := t
  obtain ⟨rfl, hg⟩ := hR
  exact step_at g x o st gh hg one won le
theorem stay_at (g : Tab3 T) (x : Call T) (o : Over G) (st : Still.State T) (gh : Ghost) (w : Settled g o gh) :
    ∀ r ∈ (fixed g ((fun r => (r.1, r.2, gh.next x o r.2.1)) <$> hostAt 6 x o st)).support, Settled g r.2.1.1 r.2.2 := by
  intro r hr
  unfold hostAt at hr
  rw [fixed_map, fixed_map, PMF.map_comp, PMF.support_map] at hr
  obtain ⟨r'', hr'', rfl⟩ := hr
  exact won_next w ((made_host g x o).support g (fun _ => rfl) st r'' hr'')
theorem stay (g : Tab3 T) (x : Call T) (t : St T) (w : Settled g t.1.1 t.2) :
    ∀ r ∈ (fixed g (hostG x t)).support, Settled g r.2.1.1 r.2.2 :=
  stay_at g x t.1.1 t.1.2 t.2 w
end Rime.Estimates.Repair.Moves.MacHop
