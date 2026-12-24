import RobustTables.Proof.Run.BareSay
import RobustTools.Proof.Entries

/-! # The run for `u`: an entry of the tally, from opened values -/
noncomputable section
namespace RobustTables.Run.Bare
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {U : Sets p.Party p.f}
  {val : Under → Under} {P : Pub Y C} {S : Priv Y C} {N : Notes Y C} {K : Stock Y} {b : Name} {j l : p.Party} {u : Y.Sight} {G : Y.Ground}

section
variable {H : Type} [Fintype H]
/-- Two goals on one class of one subgroup give one distribution of entries. -/
theorem entry_twin {T : Committing H} {y y' : T.Goal} {last : Prop} {m m' : T.Entry}
    (h : last → m = m' ∧ ∀ c, ∃ t t' I, y c = some (t, I) ∧ y' c = some (t', I) ∧ t - t' ∈ I) (rings) (i i' : Fintype T.Entry) :
    Twin (fun w w' => y.entry rings last m w = y'.entry rings last m' w') (@unif T.Entry i _) (@unif T.Entry i' _) ∧
      (last ∧ y.Tight rings ↔ last ∧ y'.Tight rings) := by
  obtain rfl : i = i' := Subsingleton.elim ..
  by_cases hl : last
  · obtain ⟨rfl, h₂⟩ := h hl
    choose t t' I e e' mem using h₂
    refine ⟨?_, and_congr_right' (forall₂_congr fun c _ => by simp [e, e'])⟩
    have k : Twin (fun w w' => y.entry rings last m w = y'.entry rings last m w') ((unif T.Entry).map id) ((unif T.Entry).map ((t - t') + ·)) :=
      Twin.same_map _ fun w _ => funext fun c => by
        simp only [Committing.Goal.entry, if_pos hl, e, e', Option.elim_some, id, Pi.add_apply, Pi.sub_apply,
          RobustTools.Proof.Entries.pick_add _ (mem c)]
        split_ifs
        · abel
        · rfl
    rwa [PMF.map_id, unif_map_add] at k
  · exact ⟨(Twin.refl _).mono fun w _ _ _ e => e ▸ funext fun c => by simp only [Committing.Goal.entry, if_neg hl], by simp [hl]⟩
theorem total_eq {f : ℕ} {T : Tallying H f} {L : T.Log} {κ : T.Key} {A : Type} [AddCommMonoid A] {φ : T.Own × T.Entry → A} {O : Finset H} {g : H → A}
    (h : ∀ l y, L.made κ l = some y → l ∈ O ∧ φ y.2 = g l) (all : ∀ l ∈ O, L.made κ l ≠ none) : L.total κ φ = ∑ l ∈ O, g l := by
  refine (sum_subset (subset_univ O) fun l _ hl => ?_).symm.trans (sum_congr rfl fun l hl => ?_)
  · cases e : L.made κ l with
    | none => rfl
    | some y => exact absurd (h l y e).1 hl
  · obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 (all l hl)
    rw [e]; exact (h l y e).2
end

/-- An entry under the last digest of a view was made on this view. -/
theorem made_view (good : Good U val P S) (hc : P.Clean) (hG : P.ground b = some G) (hu : Reach P b u) {y} (h : S.tl.made u.last l = some y) :
    l ∈ X.crew b \ C ∧ y.2.1 = u.entering C (S.fill val b G) b l U ∧ ∃ ph, P.runs l b = some (u, ph) := by
  obtain ⟨b', u', G', ph, hG', r, -, e, -, -, -, h₂⟩ := good.made _ _ _ h
  obtain ⟨rfl, rfl⟩ := reach_unique hc (good.runs _ _ _ _ r).2.2.1 hu e
  obtain rfl : G' = G := Option.some.inj (hG'.symm.trans hG)
  exact ⟨(good.runs _ _ _ _ r).1, h₂, ph, r⟩

/-- When the last honest preparer commits, all rounds of its view are complete. -/
theorem all_shown (fit : Fit Y C U) (hM : Masked Y C U) (good : Good U val P S) (link : Link val P S N K) (hG : P.ground b = some G) (hu : Reach P b u)
    (len : u.said.length = Sight.rounds Y b) {u₁} (run : P.runs j b = some (u₁, .talking)) (bef : Before u₁ u) (step : u.said.length = u₁.said.length + 1)
    (others : ∀ l ∈ (X.crew b \ C).erase j, ∃ ph, P.runs l b = some (u, ph)) (folds : Y.blocks b ≠ none) :
    (∀ n < (levels Y b).length, part Y (some n) (N.shown b) = part Y (some n) (opens u (val G.under) (S.masks b) b)) ∧
      part Y none (N.shown b) = part Y none (opens u (val G.under) (S.masks b) b) := by
  have rounds : Sight.rounds Y b = (levels Y b).length + 2 := by
    obtain ⟨l, e⟩ := Option.ne_none_iff_exists'.1 folds
    simp [Sight.rounds, levels, e]
  have one (n : ℕ) (h₁ : 1 ≤ n) (h₂ : n < Sight.rounds Y b) : ∃ u' : Y.Sight, u'.said.length = n ∧
      part Y (cell u' b) (N.shown b) = part Y (cell u' b) (opens u (val G.under) (S.masks b) b) := by
    obtain ⟨u', r, bf, e⟩ := reach_prefix hu (n := n) (by omega)
    have said : u'.said ≠ [] := List.length_pos_iff.1 (by omega)
    refine ⟨u', e, (link.shown b G u' hG ⟨r, said, e ▸ h₂, fun l hl => ?_⟩).trans ((hM fit u' _ b said (e ▸ h₂)).1 u _ bf)⟩
    by_cases k : l = j
    · exact k ▸ good.earlier j b u₁ _ u' run r ⟨bf.1.trans bef.1.symm, List.prefix_of_prefix_length_le bf.2 bef.2 (by omega)⟩ (.inr rfl)
    · obtain ⟨ph, k⟩ := others l (mem_erase.2 ⟨k, hl⟩)
      exact good.earlier l b u ph u' k r bf (.inl (by omega))
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨u', e, k⟩ := one (n + 1) (by omega) (by omega)
    rwa [cell, if_pos (by omega), e, Nat.add_sub_cancel] at k
  · obtain ⟨u', e, k⟩ := one ((levels Y b).length + 1) (by omega) (by omega)
    rwa [cell, if_neg (by omega)] at k

theorem enter_twin (fit : Fit Y C U) (hN : Named Y C U) (hT : Tallied Y C U) (hI : Spanned Y C U) (hM : Masked Y C U) (hv : ∀ v, reply (val v) = reply v)
    (good : Good U val P S) (hc : P.Clean) (link : Link val P S N K) (hG : P.ground b = some G) (hj : j ∈ X.crew b \ C) (hu : Reach P b u)
    (len : u.said.length = Sight.rounds Y b) {u₁} (run : P.runs j b = some (u₁, .talking)) (bef : Before u₁ u) (step : u.said.length = u₁.said.length + 1) :
    Twin (fun r r' => r.1 = r'.1 ∧ Link val P r.2 r'.2.1 r'.2.2) (valued U val (.enter G b j u P.cs) S) (bareOps U val (.enter G b j u P.cs) (N, K)) := by
  obtain ⟨sub, -, -⟩ := sizes fit b
  have seat (l) : P.cs.seat u.last l ≠ none ↔ S.tl.made u.last l ≠ none := by
    have := congrArg (· = none) (good.seats u.last l)
    simpa using not_congr (iff_of_eq this)
  have others : S.tl.Others u.last (X.crew b) j = P.cs.Others u.last (X.crew b) j := propext (forall₂_congr fun l _ => (seat l).symm)
  have e : bareOps U val (.enter G b j u P.cs) (N, K) = (unif (Y.tallying C).Entry).map fun w =>
      (((bareGoal U N G b u).entry univ (P.cs.Others u.last (X.crew b) j) (P.cs.total u.last (X.crew b) j) w,
        P.cs.Others u.last (X.crew b) j ∧ (bareGoal U N G b u).Tight univ), N, K) := by
    simp only [bareOps, under, bared, lawWith_map, lawWith_sample, PMF.map_comp, comp_def]
  rw [e, valued, Tallying.ideal, PMF.map_comp]
  suffices h : S.tl.Others u.last (X.crew b) j → S.tl.total u.last (·.2) = P.cs.total u.last (X.crew b) j ∧
      ∀ c, ∃ t t' I, S.tl.goal u.last (tallyFrame C b u) (u.entering C (S.fill val b G) b j U) c = some (t, I) ∧
        bareGoal U N G b u c = some (t', I) ∧ t - t' ∈ I by
    obtain ⟨twin, tight⟩ := entry_twin (T := (Y.tallying C).commits) h univ _ _
    refine Twin.map (twin.mono fun w _ w' _ k => ⟨Prod.ext ?_ (propext ?_), link.msgs, link.shown, link.stock⟩)
    · rw [← others]; exact k
    · rw [← others]; exact tight
  intro last
  have own (l y) (h : S.tl.made u.last l = some y) : l ∈ (X.crew b \ C).erase j ∧ y.2.1 = u.entering C (S.fill val b G) b l U := by
    obtain ⟨h₁, h₂, ph, r⟩ := made_view good hc hG hu h
    refine ⟨mem_erase.2 ⟨fun k => ?_, h₁⟩, h₂⟩
    subst k
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (r.symm.trans run))
    omega
  have all (l) (hl : l ∈ (X.crew b \ C).erase j) : S.tl.made u.last l ≠ none := last l (by simpa using hl)
  obtain ⟨t₁, t₂⟩ := hT fit (S.fill val b G) b u
  have span := hI fit u (val G.under) (S.masks b) (N.shown b) b (all_shown fit hM good link hG hu len run bef step fun l hl => by
    obtain ⟨y, h⟩ := Option.ne_none_iff_exists'.1 (all l hl)
    exact (made_view good hc hG hu h).2.2)
  have total : S.tl.total u.last (·.2) = P.cs.total u.last (X.crew b) j := by
    refine (total_eq (O := (X.crew b \ C).erase j) (g := fun l => ((P.cs.seat u.last l).map (·.m)).getD 0) (fun l y h => ⟨(own l y h).1, ?_⟩) all).trans ?_
    · have := congrArg (Option.map Prod.snd) (good.seats u.last l)
      rw [h, Option.map_map] at this
      exact (congrArg (·.getD 0) this).symm
    · exact sum_congr (by ext; simp) fun _ _ => rfl
  refine ⟨total, fun c => ?_⟩
  · have tested : RobustTools.Proof.Entries.tested S.tl u.last (u.entering C (S.fill val b G) b j U) c = wires u (val G.under) (S.masks b) b := by
      funext i
      refine Eq.trans ?_ ((add_sum_erase _ _ hj).trans (t₁ i))
      have := total_eq (L := S.tl) (κ := u.last) (φ := (·.1.e c)) (g := fun l => (u.entering C (S.fill val b G) b l U).e c)
        (fun l y h => ⟨(own l y h).1, by rw [(own l y h).2]⟩) all
      rw [RobustTools.Proof.Entries.tested, this, Pi.add_apply, Finset.sum_apply]
    refine ⟨_, -∑ l ∈ C ∩ X.crew b, (u.entering C (plain G) b l U).t (), _, (RobustTools.Proof.Entries.goal_none (good.shut.1 _) c).trans (if_neg fun h => h.1), ?_, ?_⟩
    · rw [RobustTools.Proof.Entries.spanned, tested, span, hv]; rfl
    · have := total_eq (L := S.tl) (κ := u.last) (φ := (·.1.t c)) (g := fun l => (u.entering C (S.fill val b G) b l U).t c)
        (fun l y h => ⟨(own l y h).1, by rw [(own l y h).2]⟩) all
      rw [RobustTools.Proof.Entries.spanned, tested, this, add_sum_erase _ (fun l => (u.entering C (S.fill val b G) b l U).t c) hj, sub_neg_eq_add,
        ← sum_congr rfl fun l hl => congrArg (·.t ()) (hN G (val G.under) (S.masks b) b u l (sub (mem_inter.1 hl).1)).2, inter_comm]
      rw [← sum_inter_add_sum_sdiff _ C, add_comm] at t₂
      exact t₂

end RobustTables.Run.Bare
