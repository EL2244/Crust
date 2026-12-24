import Ml87.Glaze.Centred.Game.Proof.Sessions.Basics
-- A copy of `Glaze.Centred.Game.Proof.Sessions.Middle` at the constants of ML-DSA-87.
/-! # Sessions: from single moves to the whole run -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)
  (K K' : Party Γ.ρ → Party Γ.ρ → B32)

theorem kind_lt (x : Move (scheme Γ)) : kind x < 8 := by
  rcases x with _ | ⟨_, _, _ | x⟩ | _ | _
  any_goals simp [kind]
  cases x <;> simp [kind]
theorem given_open (k : Public) : given₀ U k d (mixed U K K') = given₀ U k ((Γ.test U Z).seen d) K := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [given₀]
  split_ifs with h
  · simp only [dealt, Option.some.injEq, Prod.mk.injEq, true_and]
    congr 1
    · simp only [Deal.heldBy, Deal.mk.injEq, and_true]
      funext V
      split_ifs with c
      · rfl
      · exact (update_off (i := U) fun e : V = U => c (by rw [e]; exact h)).symm
    · funext l
      refine if_neg fun c => ?_
      rcases le_total i l with e | e
      · exact c.1 (by rwa [min_eq_left e])
      · exact c.2 (by rwa [max_eq_left e])
  · rfl
theorem joins_start (k : Public) (u : Pair) : joins (top₀ U k u).1 = ∅ ∧ answers (top₀ U k u).1 = ∅ := by
  constructor <;> simp [joins, answers, top₀, List.filterMap_map, Function.comp_def]
theorem sane_start (k : Public) (u : Pair) : Sane U Z j g N k (top₀ U k u) {} (core₀ U Z) where
  pub := rfl
  pools _ _ h := nomatch h
  ledgers _ _ _ h := nomatch h
  approved _ _ _ h := nomatch h
  bases := ⟨fun _ h => absurd rfl h, fun _ _ _ _ h => nomatch h⟩
  next := ⟨⟨∅, empty_subset _, rfl, fun _ h => absurd h (notMem_empty _)⟩, by rw [(joins_start U k u).1]; simp⟩
  places _ h := absurd rfl h
  count := ⟨∅, empty_subset _, rfl, fun _ h => absurd h (notMem_empty _)⟩
  msgs := ⟨fun _ h => (nomatch h), ∅, rfl, fun _ h => absurd h (notMem_empty _)⟩
  made _ _ _ h := absurd rfl h
  view _ _ _ _ h := nomatch h
  sent _ _ _ h := absurd rfl h
  closedPool _ _ h := h.elim
  bare _ _ _ h := absurd rfl h
  contents _ _ _ _ _ _ _ _ _ _ _ _ _ h := nomatch h
  commits _ _ _ _ _ h := nomatch h
theorem tie_start (h : Lone U (mixed U K K')) : Tie U Z d a K K' (left₀ U d a (mixed U K K')) (now₀ U Z) where
  stop := ⟨if_pos h, id, id⟩
  lone := h
  ghosts := ⟨rfl, rfl, rfl⟩
  table _ := (ite_self _).symm
  seen := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => Iff.rfl⟩
  keys _ := ⟨rfl, rfl⟩
  pools _ := ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ h => nomatch h⟩
  pending _ _ _ _ h := nomatch h
  masks _ _ _ _ _ _ _ h := absurd rfl h
  bare _ _ _ _ h := nomatch h
theorem stop_moves {c} (x) (u : Top Γ × LeftSt Γ) (h : u.2.1.1.2.stop = some c) :
    ∀ r ∈ (leftMove U j g N d a x u).support, r.2.2.1.1.2.stop = some c := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := mem_under.1 hr
  exact lawWith_inv (Inv := fun L : LeftSt Γ => L.1.1.2.stop = some c) (fun y L => stop_stays U j g d a y L) _ h y hy

theorem middle_of (sane : ∀ m < 8, SaneAt m) (tie : ∀ m < 8, TieAt m) : Middle := by
  intro Γ n U B fit g j d a K K'
  set k := (keyOf d a).pub
  let s₀ := (top₀ U k (d.estimate ∅), left₀ U d a (mixed U K K'))
  let p := B (given₀ U k ((Γ.test U n.Z).seen d) K)
  have eL (φ : Result Γ × LeftSt Γ → ℝ≥0∞) : mean (leftRun n U B g j d a (mixed U K K')) φ =
      mean (lawWith (leftMove U j g n.counts d a) p s₀) fun r => φ ((r.1, r.2.1), r.2.2) := by
    rw [leftRun, outer, given_open U n.Z, mean_lawWith_serve]; rfl
  have eR (φ : Result Γ × NowSt U n.Z → ℝ≥0∞) : mean (nowRun n U B g j d a K) φ =
      mean (lawWith (nowMove U n.Z j g n.counts d a K) p (top₀ U k (d.estimate ∅), now₀ U n.Z)) fun r => φ ((r.1, r.2.1), r.2.2) := by
    rw [nowRun, outer, mean_lawWith_serve]; rfl
  simp only [eL, eR]
  by_cases lone : Lone U (mixed U K K')
  swap
  · have hit : ∀ r ∈ (lawWith (leftMove U j g n.counts d a) p s₀).support, r.2.2.1.1.2.stop = some .hit :=
      lawWith_inv (Inv := fun u : Top Γ × LeftSt Γ => u.2.1.1.2.stop = some .hit) (stop_moves U j g n.counts d a) p (if_neg lone)
    refine ⟨le_trans (le_of_eq ((mean_ind_eq_zero ..).2 fun r hr h => ?_)) zero_le,
      le_trans (le_of_eq ((mean_ind_eq_zero ..).2 fun r hr h => ?_)) zero_le, ?_⟩
    · exact nomatch (hit r hr).symm.trans h.2.2
    · exact nomatch (hit r hr).symm.trans h
    · rw [ind_pos lone]; exact (mean_ind_le_one ..).trans le_add_self
  have c := coupled_run (h := leftMove U j g n.counts d a) (h' := nowMove U n.Z j g n.counts d a K)
    (Stop := fun u v => Halted U n.Z j K' u.2 v.2)
    (Inv := fun u v => u.1 = v.1 ∧ Tie U n.Z d a K K' u.2 v.2 ∧ Sane U n.Z j g n.counts k v.1 v.2.1.1 v.2.2.1.1)
    (fun x u v ⟨c, e, h⟩ r hr => ⟨c, stop_moves U j g n.counts d a x u e r hr, h⟩)
    (fun x u v h r hr => by
      obtain ⟨y, hy, rfl⟩ := mem_under.1 hr
      exact lawWith_inv (Inv := fun R => Halted U n.Z j K' u.2 R) (fun y R => halted_right U n.Z j g n.counts d a K K' y u.2 R) _ h y hy)
    (fun _ => True) (fun x ⟨t, L⟩ ⟨t', R⟩ _ ⟨e, h1, h2⟩ => by
      obtain rfl : t = t' := e
      refine (coupled_right (tie _ (kind_lt x) Γ fit.sized U n.Z j g n.counts d a K K' x rfl t L R h2 h1)
        (sane _ (kind_lt x) Γ fit.sized U n.Z j g n.counts d a K x rfl t R h2)).mono (fun r r' ⟨o, s⟩ => o.imp id fun o => ?_) le_rfl le_rfl
      exact ⟨o.1, o.2.1, o.2.2, (s.resolve_left o.2.2.stop.2.1).resolve_left o.2.2.stop.2.2⟩)
    p (only_true p) (s := s₀) (t := (top₀ U k (d.estimate ∅), now₀ U n.Z))
    ⟨rfl, tie_start U n.Z d a K K' lone, sane_start U n.Z j g n.counts k _⟩
  have use {E : Forgery (types Γ) × Top Γ × LeftSt Γ → Prop} {E' : Forgery (types Γ) × Top Γ × NowSt U n.Z → Prop}
      (h : ∀ r r', (Halted U n.Z j K' r.2.2 r'.2.2 ∨ r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Tie U n.Z d a K K' r.2.2 r'.2.2 ∧
        Sane U n.Z j g n.counts k r'.2.1 r'.2.2.1.1 r'.2.2.2.1.1) → E r → E' r') :
      mean (lawWith (leftMove U j g n.counts d a) p s₀) (fun r => ind (E r)) ≤ mean (lawWith (nowMove U n.Z j g n.counts d a K) p
        (top₀ U k (d.estimate ∅), now₀ U n.Z)) fun r => ind (E' r) := by
    simpa only [one_mul, add_zero] using
      c (fun r => ind (E r)) (fun r => ind (E' r)) (fun _ => ind_le_one _) fun r r' o => ind_mono (h r r' o)
  refine ⟨use ?_, use ?_, (use ?_).trans le_self_add⟩
  · rintro r r' (⟨c, e, -⟩ | ⟨e1, e2, -, s⟩) w
    · exact nomatch e.symm.trans w.2.2
    · refine ⟨e1 ▸ w.1, fun m => ?_⟩
      obtain ⟨i, run, x, h1, h2, h3⟩ := s.msgs.1 _ m
      exact w.2.1 i run x (e2 ▸ h1) h2 (by rw [e1]; exact h3.symm)
  · rintro r r' (⟨c, e, h⟩ | ⟨-, -, t, -⟩) w
    · obtain rfl : c = .fail j := Option.some.inj (e.symm.trans w)
      obtain ⟨m, z, hz, h, -⟩ := h rfl
      exact ⟨m, z, hz, h⟩
    · exact nomatch t.stop.1.symm.trans w
  · rintro r r' (⟨c, e, h⟩ | ⟨-, -, t, -⟩) w
    · obtain rfl : c = .hit := Option.some.inj (e.symm.trans w)
      exact h
    · exact nomatch t.stop.1.symm.trans w

end Glaze.Game.Sess
