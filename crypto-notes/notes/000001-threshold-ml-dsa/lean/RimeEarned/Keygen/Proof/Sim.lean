import RimeEarned.Keygen.Proof.Steps
/-! # One call after the search -/
noncomputable section
namespace RimeEarned.Keys.Layer
open Classical Function Common Common.Hop Finset RimeCapped RimeCapped.Keygen
open RimeCapped.Keygen.Ideal (Part mem_rest held_mine)
open scoped ENNReal
variable {ρ : Row} {pr : Price} {cp : ℕ} {S : Samplers ρ} {W : World ρ.T} {D : Draws ρ} {i : Fin ρ.T} {g : (z : _) → Both pr S W D z}
  {d : Dealt.State (form pr S W D)} {tr : Tried (setting S W)} {x : Pair} {sh : Part S W} {rc : RimeCapped.State ρ × Purse ρ.K Bytes}

def Sim (g : (z : _) → Both pr S W D z) (i : Fin ρ.T) (c : Dealt.Call (form pr S W D)) (d : Dealt.State (form pr S W D)) (u : State pr S W D)
    (s : Seat.Chair ρ) : Prop := ∀ F F' : c.Reply × _ → ℝ≥0∞, (∀ r s', Bad s' → F (r, s') = 0) → (∀ r s' t', Rel i s' t' → F (r, s') ≤ F' (r, t')) →
  avg (fixed (inner g i) (Dealt.answer (rest S W i) c d)) F ≤ avg (ran g i (host pr S W D i c u) s) fun r => F' (r.1.1, r.1.2, r.2)
theorem sim_pure {c u s r d' u' s'} (h : fixed (inner g i) (Dealt.answer (rest S W i) c d) = .pure (r, d'))
    (h' : ran g i (host pr S W D i c u) s = .pure ((r, u'), s')) (k : Rel i d' (u', s')) : Sim g i c d u s := fun F F' _ le => by
  rw [h, h', avg_pure, avg_pure]; exact le _ _ _ k
variable (e : sh = none ↔ d.shares i = none) (f : Fine i d tr x)
include e f
theorem same : Rel i d (copy i d tr sh rc, seat i d x) := ⟨_, _, _, _, rfl, e, f⟩
theorem sim_ora (c) (h : c.isOra) : Sim g i c d (copy i d tr sh rc) (seat i d x) := by
  cases c <;> cases h <;> exact sim_pure rfl ((ran_inside ..).trans (PMF.pure_map ..)) (same e f)
theorem sim_tries : Sim g i .tries d (copy i d tr sh rc) (seat i d x) :=
  sim_pure (r := none) (by simp only [Dealt.answer, f.star, reduceCtorEq, if_false]; rfl) (by simp only [host, copy, reduceCtorEq, if_false]; rfl)
    (same e f)
theorem sim_deal (y) : Sim g i (.deal y) d (copy i d tr sh rc) (seat i d x) := by
  cases h : d.img with
  | some z =>
    exact sim_pure (r := none) (by simp only [Dealt.answer, f.star, h]; rfl) (by simp only [host, copy, h, reduceCtorEq, and_false, if_false]; rfl)
      (same e f)
  | none =>
    have n : d.group = none := Option.eq_none_iff_forall_ne_some.2 fun z a => by simpa [h] using (f.group z a).2.2.1
    refine sim_pure (d' := { d with img := some (update y (rest S W i) (image d.A (whole x))) }) (by simp only [Dealt.answer, f.star, h]; rfl) ?_
      ⟨tr, x, sh, rc, rfl, e, f.star, f.share, by simp, by simp [n]⟩
    simp only [host, copy, h, Option.isSome_some, and_self, if_true, ran_map, seat, Option.map_none, Option.map_some]
    erw [ran_down]
    rw [sum_update_of_mem (mem_univ _), sdiff_singleton_eq_erase, filter_ne']
    exact PMF.pure_map ..
theorem sim_load (hi : i ∉ W.C) (j E k) : Sim g i (.load j E k) d (copy i d tr sh rc) (seat i d x) := by
  have sm := same (rc := rc) e f
  obtain ⟨rho, A, ks, st, im, shs, lo, gr, rec⟩ := d
  obtain rfl : st = _ := f.star
  by_cases a : j = i
  · subst a
    rcases im with _ | z
    · exact sim_pure (r := false) rfl (by simp [host, copy]; rfl) sm
    by_cases b : shs j = none
    · obtain rfl : gr = none := Option.eq_none_iff_forall_ne_some.2 fun z a => by simpa [b] using (f.group z a).2.2.2
      refine sim_pure (r := true) (d' := ⟨rho, A, ks, _, _, update shs j (some (update E (rest S W j) x, k)), lo, none, rec⟩) ?_ ?_
        ⟨tr, x, some (E, k), rc, rfl, by simp, rfl, by simp, f.img, by simp⟩
      · have c : ∀ C ∈ held j, (setting S W).image A (update E (rest S W j) x C) = z C := fun C c => by
          rw [held_mine c, update_self]; exact (f.img z rfl).symm
        simp only [Dealt.answer, if_pos (show Honest (G := setting S W) j ∧ shs j = none from ⟨hi, b⟩), if_neg (mt mem_rest.1 (not_not.2 rfl)), if_pos c]; rfl
      · simp [host, copy, e.2 b, seat]; rfl
    · exact sim_pure (r := false) (by simp only [Dealt.answer]; rw [if_neg fun c => b c.2]; rfl) (by simp [host, copy, mt e.1 b]; rfl) sm
  · intro F F' z le
    simp only [host, if_neg a]; erw [ran_inside]
    simp only [Dealt.answer, copy, update_of_ne a, if_pos (mem_rest.2 a), fixed_pure, PMF.pure_map, avg_pure]
    rcases im with _ | y
    · exact le _ _ _ sm
    dsimp only
    split_ifs
    · refine le _ _ _ ?_
      exact ⟨tr, x, sh, rc, by simp only [copy, seat, update_comm a], by simpa [update_of_ne (Ne.symm a)] using e, rfl,
        by simpa [update_of_ne (Ne.symm a)] using f.share, f.img, by simpa [update_of_ne (Ne.symm a)] using f.group⟩
    · rw [z _ _ (.inl rfl)]; exact zero_le
    · exact le _ _ _ sm
theorem sim_name (hi : i ∉ W.C) (gid vs) : Sim g i (.name gid vs) d (copy i d tr sh rc) (seat i d x) := by
  have sm := same (rc := rc) e f
  have all : (∀ j, Honest (G := setting S W) j → (update d.shares i sh j).isSome) ↔ ∀ j, Honest (G := setting S W) j → (d.shares j).isSome :=
    forall₂_congr fun j _ => by
      by_cases a : j = i
      · subst a; simp only [update_self, Option.isSome_iff_ne_none, ne_eq, e]
      · rw [update_of_ne a]
  obtain ⟨rho, A, ks, st, im, shs, lo, gr, rec⟩ := d
  obtain rfl : st = _ := f.star
  intro F F' _ le
  simp only [host, ran_bind]; erw [ran_inside]
  simp only [Dealt.answer, copy, fixed_pure, PMF.pure_map, PMF.pure_bind, avg_pure, all]
  rcases im with _ | y
  · obtain rfl : gr = none := Option.eq_none_iff_forall_ne_some.2 fun z a => by simpa using (f.group z a).2.2.1
    exact (le _ _ _ sm).trans (Eq.ge (avg_pure ..))
  rcases gr with _ | z
  · by_cases c : ∀ j, Honest (G := setting S W) j → (shs j).isSome
    · simp only [true_and, if_pos c, Option.isSome_some, if_true, ran_bind]
      erw [ran_down]
      simp only [Seat.host, seat, party, turned, after, RimeEarned.step, Option.elim_none, RimeCapped.answer, Option.map_some, Option.map_none, Option.isSome_some, and_self, if_true, map_pure, fixed_pure,
        PMF.pure_bind, ran_pure, avg_pure]
      refine le _ _ _ ?_
      exact ⟨tr, x, sh, rc, rfl, e, rfl, f.share, f.img, by rintro _ ⟨⟩; exact ⟨rfl, rfl, rfl, c i hi⟩⟩
    · simp only [true_and, if_neg c]
      exact (le _ _ _ sm).trans (Eq.ge (avg_pure ..))
  · simp only [reduceCtorEq, false_and, if_false, Option.isSome_some, if_true, ran_bind]
    erw [ran_down]
    simp only [Seat.host, seat, party, turned, after, RimeEarned.step, Option.elim_none, RimeCapped.answer, Option.map_some, reduceCtorEq, and_false, if_false, map_pure, fixed_pure, PMF.pure_bind, ran_pure,
      avg_pure]
    exact le _ _ _ sm
theorem sim_request (j m) : Sim g i (.request j m) d (copy i d tr sh rc) (seat i d x) := by
  have sm := same (rc := rc) e f
  obtain ⟨rho, A, ks, st, im, shs, lo, gr, rec⟩ := d
  obtain rfl : st = _ := f.star
  rcases gr with _ | y
  · refine sim_pure (r := none) rfl ?_ sm
    simp only [host, copy, Option.isSome_none, Bool.false_eq_true, if_false]
    split_ifs; exacts [rfl, (ran_inside ..).trans (PMF.pure_map ..)]
  obtain ⟨rfl, rfl, rfl, a₄⟩ : y.rho = rho ∧ y.A = A ∧ im = some y.img ∧ (shs i).isSome := f.group y rfl
  intro F F' _ le
  by_cases a : j = i
  · subst a
    obtain ⟨⟨E, k⟩, b⟩ := Option.isSome_iff_exists.1 a₄
    obtain rfl : E (rest S W j) = x := f.share _ b
    simp only [host, copy, b, if_true, Option.isSome_some, ran_map, Dealt.answer, fixed_map, avg_map]
    erw [ran_down, step_mine]
    simp only [Seat.host, fixed_map, avg_map]
    refine avg_le_avg fun r hr => le _ ⟨_, _, _, _, _, _, _, _, update rec j r.2⟩ _ ⟨tr, _, sh, rc, ?_, e, rfl, f.share, f.img, f.group⟩
    have := Mix.leaves_fixed _ (Seat.party_keeps pr D j _ _ m _ rfl rfl) r hr
    simp only [copy, seat, update_idem, update_self, Prod.mk.injEq, true_and]
    exact Prod.ext (congrArg₂ (fun a b => { r.2.1 with key := a, gid := b }) this.1 this.2) rfl
  · simp only [host, if_neg a]; erw [ran_inside]
    simp only [Dealt.answer, copy, update_of_ne a]
    rcases b : shs j with _ | ⟨E, k⟩
    · simp only [fixed_pure, PMF.pure_map, avg_pure]; exact le _ _ _ sm
    · simp only [fixed_map, avg_map, step_other g a]
      refine avg_le_avg fun r _ => le _ _ _ ⟨tr, x, sh, rc, ?_, e, rfl, f.share, f.img, f.group⟩
      simp only [copy, seat, update_comm a, update_of_ne (Ne.symm a)]
theorem sim (hi : i ∉ W.C) (c) : Sim g i c d (copy i d tr sh rc) (seat i d x) := by
  cases c with
  | s | f => exact sim_ora e f _ rfl
  | tries => exact sim_tries e f
  | deal y => exact sim_deal e f y
  | load j E k => exact sim_load e f hi j E k
  | name gid vs => exact sim_name e f hi gid vs
  | request j m => exact sim_request e f j m
end RimeEarned.Keys.Layer
