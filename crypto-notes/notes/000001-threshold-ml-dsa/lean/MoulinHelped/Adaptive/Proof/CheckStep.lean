import MoulinHelped.Adaptive.Proof.CheckGood
/-! # One move in a family of states -/
open MoulinMajority.Check
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Chk
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {S : Spot G} {z : Stand G} {x : Act G} {I : SessionId G} {D T : Table G} {V V' : World G} {v N c : ℕ}
  {r : Broadcast G} {p : Private G} {a : PrepRun G} {k : PreCommit G (PrepResult G)}

variable {X : Type} [AddCommGroup X] {E : X → Table G} {α : Type}
theorem bump_lookup (h : (z.w.tables.lookup I).isSome) : ((bump z I D).w.tables.lookup I).isSome := by
  let _ := Bad.of z.fallen
  obtain ⟨T, e⟩ := Option.isSome_iff_exists.1 h
  exact Option.isSome_iff_exists.2 ⟨_, Stop.lookup_map_eq D z.w.tables e⟩
theorem takes_bump (h : Takes z I c r p a k) : Takes (bump z I D) I c r p a k := h
/-- The three cases of a move. -/
def Cases (g : Oracles) (S : Spot G) (v : ℕ) (E : X → Table G) (N : ℕ) (z : Stand G) (x : Act G) : Prop :=
  ((∀ δ, Host g x (bump z S.I (E δ)) = (Host g x z).map fun y => (y.1, bump y.2 S.I (E δ))) ∧
    ∀ y ∈ (Host g x z).support, Live S y.2 → S.Blind v (view S y.2)) ∨
  (∀ δ, ∀ y ∈ (Host g x (bump z S.I (E δ))).support, Live S y.2 → S.Safe v (view S y.2)) ∨
  ∃ (e : X) (B : Finset X), #B ≤ N ∧ ∀ δ, ∀ y ∈ (Host g x (bump z S.I (E δ))).support, Live S y.2 → ¬ S.Safe v (view S y.2) → e + δ ∈ B
theorem cases_on (hS : S.Ok) (F : S.Family v E N) (ht : Tame z) (hl : Live S z) (hT : (z.w.tables.lookup S.I).isSome)
    (hv : ∀ δ, S.Sane (view S (bump z S.I (E δ)))) (hb : S.Blind v (view S z)) (ha : a.party ∈ S.crew) (h : Takes z S.I c r p a k) :
    Cases g S v E N z (.move (.reply c r p)) := by
  by_cases nd : ∃ κ, k = .done κ
  · obtain ⟨κ, rfl⟩ := nd
    exact .inr (.inl fun δ y hy ly => absurd ly (host_done (takes_bump h) y hy))
  push Not at nd
  have v0 : S.Sane (view S z) := by have := hv 0; rwa [F.zero, bump_zero] at this
  obtain ⟨a', p', T, e, -, H⟩ := view_on hS ht hl v0 hT ha h
  have law (D : Table G) : Host g (.move (.reply c r p)) (bump z S.I D) = (dith a).map (went (bump z S.I D) c r p a k) :=
    host_on (takes_bump h) (bump_lookup hT) nd
  have H0 := (H 0 inner_zero).2
  rw [bump_zero, plus_zero] at H0
  rcases feeds_step hS F nd (fun δ => (H _ (F.inner δ)).1) (fun δ => view_bump hT (F.inner δ) ▸ hv δ) hb with ⟨same, blind⟩ | safe | ⟨e', B, hB, bad⟩
  · refine .inl ⟨fun δ => ?_, fun y hy _ => ?_⟩
    · rw [law, host_on h hT nd, PMF.map_comp]
      refine ext_mean fun f => ?_
      rw [mean_map, mean_map]
      refine mean_congr _ fun u hu => congrArg f ?_
      have e1 : (went (bump z S.I (E δ)) c r p a k u).1 = (went z c r p a k u).1 :=
        (((H _ (F.inner δ)).2 u).1.trans (same δ u (e ▸ hu))).trans (H0 u).1.symm
      exact Prod.ext e1 (went_bump e1)
    · rw [host_on h hT nd, PMF.mem_support_map_iff] at hy
      obtain ⟨u, hu, rfl⟩ := hy
      rw [(H0 u).2]
      exact blind u (e ▸ hu)
  · refine .inr (.inl fun δ y hy _ => ?_)
    rw [law, PMF.mem_support_map_iff] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    rw [((H _ (F.inner δ)).2 u).2]
    exact safe δ u (e ▸ hu)
  · refine .inr (.inr ⟨e', B, hB, fun δ y hy _ ns => ?_⟩)
    rw [law, PMF.mem_support_map_iff] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    rw [((H _ (F.inner δ)).2 u).2] at ns
    exact bad δ u (e ▸ hu) ns
theorem cases_all (hS : S.Ok) (F : S.Family v E N) (ht : Tame z) (hl : Live S z) (hT : (z.w.tables.lookup S.I).isSome)
    (hv : ∀ δ, S.Sane (view S (bump z S.I (E δ)))) (hb : S.Blind v (view S z)) (x : Act G) : Cases g S v E N z x := by
  by_cases hon : On S z x
  · obtain ⟨c, r, p, a, k, rfl, ha, h⟩ := hon
    exact cases_on hS F ht hl hT hv hb ha h
  by_cases tells : Tells S z x
  · exact .inr (.inl fun δ y hy _ => .inl (view_tells (hv δ) (tame_bump ht) tells y hy))
  by_cases fall : ∃ j ∈ S.crew, x = .fall j ∧ z.May j
  · obtain ⟨j, hj, rfl, may⟩ := fall
    exact .inr (.inl fun δ y hy ly => absurd ly (host_fall (z := bump z S.I (E δ)) hj may y hy))
  have v0 : S.Sane (view S z) := by have := hv 0; rwa [F.zero, bump_zero] at this
  exact .inl ⟨fun δ => host_off hT (F.inner δ) hon tells fun j hj e may => fall ⟨j, hj, e, may⟩,
    fun y hy ly => ((near_keeps hS (view_near hS ht hon y hy ly) v0).2 v).2 hb⟩

/-- From a safe state the event is not reached. -/
theorem quiet_zero (fit : G.Fit) (A : Prog (Act G) Act.Reply α) (h : Good z) (hs : S.Ok → Live S z → S.Safe v (view S z)) :
    Stop.reach (Host g) (fun z => Ev S z v) A z = 0 :=
  Stop.reach_zero (Inv := fun z => Good z ∧ (S.Ok → Live S z → S.Safe v (view S z)))
    (fun _ _ hz y hy => ⟨(host_good fit hz.1 y hy).1, fun hS ly => (host_good fit hz.1 y hy).2 S v hS ly (hz.2 hS (host_live y hy ly))⟩)
    (fun _ hz e => e.2.2.2 (hz.2 e.1 e.2.1)) A z ⟨h, hs⟩
/-- A family of states in which no party has listed the coin. -/
def Kin (S : Spot G) (v : ℕ) (E : X → Table G) (z : Stand G) : Prop :=
  (∀ δ, Good (bump z S.I (E δ))) ∧ (z.w.tables.lookup S.I).isSome ∧ (Live S z → S.Blind v (view S z))
variable [Fintype X]
theorem ask_le (fit : G.Fit) (hT : (z.w.tables.lookup S.I).isSome) (h : Cases g S v E N z x) (K : x.Reply → Prog (Act G) Act.Reply α)
    (good : ∀ δ, ∀ y ∈ (Host g x (bump z S.I (E δ))).support, Good y.2)
    (ih : ∀ b z', Kin S v E z' → ∑ δ, Stop.reach (Host g) (fun z => Ev S z v) (K b) (bump z' S.I (E δ)) ≤ N) :
    ∑ δ, mean (Host g x (bump z S.I (E δ))) (fun y => Stop.reach (Host g) (fun z => Ev S z v) (K y.1) y.2) ≤ N := by
  rcases h with ⟨hmap, hnl⟩ | hsafe | ⟨e, B, hB, hbad⟩
  · simp only [hmap, mean_map]
    rw [← mean_sum]
    refine mean_le _ fun y hy => ih y.1 y.2 ⟨fun δ => good δ (y.1, bump y.2 S.I (E δ)) ?_, ?_, hnl y hy⟩
    · rw [hmap δ, PMF.mem_support_map_iff]; exact ⟨y, hy, rfl⟩
    · obtain ⟨m, hm⟩ := host_tables y hy
      let _ := Bad.of S.C
      rw [← hm]; exact Stop.lookup_isSome_append hT
  · refine (Finset.sum_eq_zero fun δ _ => ?_).le.trans zero_le
    exact le_antisymm (mean_le _ fun y hy => (quiet_zero fit _ (good δ y hy) fun _ => hsafe δ y hy).le) zero_le
  · let _ := Bad.of S.C
    calc _ ≤ ∑ δ : X, if e + δ ∈ B then (1 : ℝ≥0∞) else 0 := Finset.sum_le_sum fun δ _ => mean_le _ fun y hy => by
            by_cases hs : Live S y.2 → S.Safe v (view S y.2)
            · rw [quiet_zero fit _ (good δ y hy) fun _ => hs]; exact zero_le
            · rw [Classical.not_imp] at hs
              rw [if_pos (hbad δ y hy hs.1 hs.2)]; exact Stop.reach_le_one _ _
      _ = #B := Stop.sum_shift_mem e B
      _ ≤ N := by exact_mod_cast hB
theorem family (fit : G.Fit) (hS : S.Ok) (F : S.Family v E N) (A : Prog (Act G) Act.Reply α) :
    ∀ z, Kin S v E z → ∑ δ, Stop.reach (Host g) (fun z => Ev S z v) A (bump z S.I (E δ)) ≤ N := by
  have noHit (z : Stand G) (hz : Kin S v E z) (δ) : ¬ Ev S (bump z S.I (E δ)) v := by
    rintro ⟨-, l, ⟨a, ha⟩, -⟩
    rw [view_bump hz.2.1 (F.inner δ)] at ha
    exact hz.2.2 l a ha
  induction A with
  | ret a => exact fun z hz => (Finset.sum_eq_zero fun δ _ => if_neg (noHit z hz δ)).le.trans zero_le
  | draw p k ih =>
    intro z hz
    show ∑ δ, mean p (fun b => Stop.reach (Host g) (fun z => Ev S z v) (k b) (bump z S.I (E δ))) ≤ N
    rw [← mean_sum]
    exact mean_le p fun b _ => ih b z hz
  | ask x k ih =>
    intro z hz
    by_cases hl : Live S z
    swap
    · exact (Finset.sum_eq_zero fun δ _ => quiet_zero fit _ (hz.1 δ) fun _ l => absurd l hl).le.trans zero_le
    have g0 : Good z := by have := hz.1 0; rwa [F.zero, bump_zero] at this
    refine (Finset.sum_congr rfl fun δ _ => if_neg (noHit z hz δ)).trans_le ?_
    exact ask_le fit hz.2.1 (cases_all hS F (tame_of g0.1) hl hz.2.1 (fun δ => (hz.1 δ).2 S hS hl) (hz.2.2 hl) x) k
      (fun δ y hy => (host_good fit (hz.1 δ) y hy).1) ih
end MoulinHelped.Adaptive.Chk
