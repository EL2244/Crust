import RobustTables.Proof.Sound.Stays
import SeedEngine.Proof.SharingTools

/-! # Progress: the tests of (A2) name cheaters alone -/
noncomputable section
namespace RobustTables.Sound
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
namespace Examine
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {u u' : Both' Z} {ε : ℝ}

/-- True claims meet the true points of the sums. -/
theorem meets (ok : X.Ok ε) (m : Named X.R) (n : p.Party → X.Keys) (a : Name) (x : Pair) (μ : Vec 5 Fq) (k : X.Keys) (w : X.Blend) (j : p.Party) :
    (claimed C' m a x μ k j).Meets a m.slot w j (sums C' m n a x μ k w j) := by
  obtain ⟨l₁, -, l₂, -⟩ := ok.rings.linear
  refine ⟨fun t => ?_, fun t => ?_, by simp only [claimed, sums]⟩
  · simp only [claimed, sums, Named.share₁, (ok.panels a).1, mul_sum, map_sum, ← l₁]
    exact sum_congr rfl fun i _ => congrArg _ (by ring)
  · simp only [claimed, sums, Named.share₂, (ok.panels a).2.1, mul_sum, map_sum, ← l₂]
    exact sum_congr rfl fun i _ => congrArg _ (by ring)

theorem batch_eq (ok : X.Ok ε) {a b : Name} (ha : a ∈ X.attempts b) : X.batch (.attempt a) = b := by
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 ha
  cases y <;> simp only [reduceCtorEq, Option.some.injEq] at e
  exact e ▸ ((ok.items b).2 _).1 hy

/-- An event that names cheaters among the members. -/
theorem on_named (ok : X.Ok ε) {a b : Name} (ha : a ∈ X.attempts b) {P : p.Party → Prop} [DecidablePred P] (h : ∀ j ∈ members a \ C, ¬ P j)
    (ne : ({ named := {j ∈ members a | P j} } : Event p).all.Nonempty) : ({ named := {j ∈ members a | P j} } : Event p).On C (X.crew b) := by
  refine ⟨ne, fun j hj => ?_⟩
  simp only [Event.all, union_empty, mem_filter] at hj
  have e := batch_eq ok ha
  refine mem_inter.2 ⟨e ▸ (ok.panels a).2.2 hj.1, by_contra fun c => h j (mem_sdiff.2 ⟨hj.1, c⟩) hj.2⟩

/-- All honest preparers send their points of single keys. -/
theorem single_round (ok : X.Ok ε) {a b : Name} {K : Finset Name} (hK : a ∈ K) (ha : a ∈ X.attempts b) (pass : Passed C b K u.2.1) {z}
    (h : Runs C C' Q key g Z (order (.round (X.crew b) (.single a))) u z u') : Told g Z u u' ∧ ∀ j ∈ X.crew b \ C,
      z j = some (keyPoints C' (u.2.1.points a) a (g.keys a) j) ∧ .keys a (keyPoints C' (u.2.1.points a) a (g.keys a) j) ∈ u'.2.1.told j := by
  have e := batch_eq ok ha
  obtain ⟨r, s, h1, h2, h3⟩ := runs_round (fun _ h => by cases h) h
  obtain ⟨⟨t, rfl, t1, t2⟩, hP⟩ := plays_round (S := X.crew b \ C) (f := fun j => (Round.single a).honest j)
    (I := fun D s => ∃ t, s = ({ u.2.1 with told := t }, u.2.2) ∧ (∀ j, u.2.1.told j ⊆ t j) ∧
      ∀ j ∈ D, .keys a (keyPoints C' (u.2.1.points a) a (g.keys a) j) ∈ t j)
    (P := fun j x => x = some (keyPoints C' (u.2.1.points a) a (g.keys a) j)) (fun D j s x s' _ hj _ ⟨t, e', t1, t2⟩ hp => by
      subst e'
      have au : Front.Audits { u.2.1 with told := t } j a := ⟨e ▸ pass.2 j hj, K, e ▸ pass.1, hK⟩
      have hp := plays_play.1 hp
      simp only [Firm.move, if_pos au, mem_fixed_map, mem_keysOf, exists_eq_left, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨⟨_, rfl, fun l => ?_, fun l hl => ?_⟩, rfl⟩
      · by_cases c : l = j
        · subst c; rw [update_self]; exact (t1 l).trans (Set.subset_insert _ _)
        · rw [update_of_ne c]; exact t1 l
      · by_cases c : l = j
        · subst c; rw [update_self]; exact Set.mem_insert _ _
        · rw [update_of_ne c]; exact t2 l ((mem_insert.1 hl).resolve_left c)) h1 ⟨u.2.1.told, rfl, fun _ => subset_rfl, by simp⟩
  refine ⟨⟨t, t1, h3⟩, fun j hj => ⟨(h2 j (mem_sdiff.1 hj).2).trans (hP j hj), ?_⟩⟩
  rw [h3.front]; exact t2 j hj

/-- True points of single keys give the keys. -/
theorem value_keys (fits : FitsTrue) (fine : X.Fine C C' ε) {S : Finset p.Party} (hS : p.T ≤ #S) (n : p.Party → X.Keys) (a : Name) (k : X.Keys)
    {z : p.Party → X.Keys} (hz : ∀ j ∈ S \ C, z j = keyPoints C' n a k j) {o} (ho : o ∈ owners a)
    (h : Fits X.R.ptsK S (z · o) ∨ ∀ j ∈ S, z j = keyPoints C' n a k j) : valueAt X.R.ptsK 0 S (z · o) = k o := by
  have sh : X.R.ptsK.Shares 0 Set.univ p.f (keyPoints C' n a k · o) (k o) := by
    simp only [keyPoints, if_pos ho, ← fine.card]
    exact Points.shares_fill fine.ok.rings.zero.1 _ _ _ _
  have F := fits p X.R.K X.R.ptsK S (S \ C) (z · o) (keyPoints C' n a k · o) sdiff_subset (fine.outside hS).2
  refine F.2 0 _ sh ?_
  rcases h with h | h
  · exact F.1 ⟨_, sh.of_univ _⟩ h fun j hj => congrFun (hz j hj) o
  · exact fun j hj => congrFun (h j hj) o

/-- The last test on single keys. -/
theorem last_test (fine : X.Fine C C' ε) {a b : Name} (ha : a ∈ X.attempts b) {c : p.Party → X.Claimed} {F : X.Front} {V : Vault p}
    (hc : ∀ j ∈ members a \ C, c j = g.truth C' F V a j) {k : X.Keys} (hk : ∀ o ∈ owners a, k o = g.keys a o) {r}
    (h : Runs C C' Q key g Z (raise { named := {j ∈ members a | (c j).η ≠ k (.inl j) ∨ ∃ l ∈ (members a).erase j, (c j).keys l ≠ k (.inr s(j, l))} }).run u r u') :
    u' = u ∧ ∀ e, r = .error e → e.On C (X.crew b) := by
  obtain ⟨e₁, h⟩ := runs_raise h
  refine ⟨e₁, fun e he => ?_⟩
  rcases h with ⟨rfl, ne⟩ | ⟨rfl, -⟩
  · cases he
    refine on_named fine.ok ha (fun j hj => ?_) ne
    have hm := (mem_sdiff.1 hj).1
    rw [hc j hj]
    rintro (h | ⟨l, hl, h⟩)
    · exact h (hk (.inl j) (by simpa [owners] using hm)).symm
    · refine h ?_
      rw [hk (.inr s(j, l)) ?_]
      · simp only [Fixed.truth, claimed, if_pos hl]
      · have := mem_erase.1 hl
        simp only [owners, mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff, Sym2.mem_iff]
        exact ⟨this.1.symm, by rintro _ (rfl | rfl); exacts [hm, this.2]⟩
  · cases he

/-- The part on single keys. -/
theorem singles (fits : FitsTrue) (fine : X.Fine C C' ε) {a b : Name} {K : Finset Name} (hK : a ∈ K) (ha : a ∈ X.attempts b) (pass : Passed C b K u.2.1)
    {c : p.Party → X.Claimed} {F : X.Front} {V : Vault p} (hc : ∀ j ∈ members a \ C, c j = g.truth C' F V a j) {r}
    (h : Runs C C' Q key g Z (do
      let z : p.Party → X.Keys ← round (X.crew b) (.single a)
      if ¬ ∀ o ∈ owners a, Fits X.R.ptsK (X.crew b) (z · o) then accounts (X.crew b) fun j => .inl (.keys a (z j))
      let k o := valueAt X.R.ptsK 0 (X.crew b) (z · o)
      raise { named := {j ∈ members a | (c j).η ≠ k (.inl j) ∨ ∃ l ∈ (members a).erase j, (c j).keys l ≠ k (.inr s(j, l))} } : X.Work Unit).run u r u') :
    Told g Z u u' ∧ ∀ e, r = .error e → e.On C (X.crew b) := by
  have h₀ := path_run_bind.1 h
  clear h
  rcases h₀ with ⟨e, h, rfl⟩ | ⟨z, u₁, h, h'⟩
  · obtain ⟨x, hx, h⟩ := runs_roundWork h
    have s := single_round fine.ok hK ha pass hx
    rcases h fun j hj => by rw [(s.2 j hj).1]; nofun with ⟨e', he, hon⟩ | ⟨_, he, -⟩
    · cases he; exact ⟨s.1, fun _ he => by cases he; exact hon⟩
    · cases he
  obtain ⟨x, hx, h⟩ := runs_roundWork h
  have s := single_round fine.ok hK ha pass hx
  rcases h fun j hj => by rw [(s.2 j hj).1]; nofun with ⟨e', he, -⟩ | ⟨m, he, hm⟩
  · cases he
  cases he
  have hz : ∀ j ∈ X.crew b \ C, z j = keyPoints C' (u.2.1.points a) a (g.keys a) j := fun j hj =>
    Option.some.inj ((hm j (mem_sdiff.1 hj).1).symm.trans (s.2 j hj).1)
  have pts : u₁.2.1.points = u.2.1.points := by obtain ⟨t, -, q⟩ := s.1; rw [q.front]
  replace h' := path_run_ite.1 h'
  rcases h' with ⟨-, h'⟩ | ⟨fit, h'⟩
  · have ok : ∀ j ∈ X.crew b \ C, True' C' key g u₁.2 j (.inl (.keys a (z j))) ∧ Sent' u₁.2 j (.inl (.keys a (z j))) := fun j hj =>
      ⟨by rw [True', pts]; exact hz j hj, by rw [Sent', hz j hj]; exact (s.2 j hj).2⟩
    have h₀ := path_run_bind.1 h'
    clear h'
    rcases h₀ with ⟨e, h', rfl⟩ | ⟨_, u₂, h', h''⟩
    · obtain ⟨q, -, ⟨e', he, hon⟩ | ⟨he, -⟩⟩ := runs_accounts h' ok
      · cases he; exact ⟨s.1.trans q.told, fun _ he => by cases he; exact hon⟩
      · cases he
    · obtain ⟨q, -, ⟨e', he, -⟩ | ⟨-, all⟩⟩ := runs_accounts h' ok
      · cases he
      obtain ⟨rfl, hon⟩ := last_test fine ha hc (fun o ho => value_keys fits fine (fine.ok.crews b) _ a _ hz ho
        (.inr fun j hj => by have := all j hj; rwa [True', pts] at this)) h''
      exact ⟨s.1.trans q.told, hon⟩
  · obtain ⟨rfl, hon⟩ := last_test fine ha hc (fun o ho => value_keys fits fine (fine.ok.crews b) _ a _ hz ho (.inl (not_not.1 fit o ho))) h'
    exact ⟨s.1, hon⟩

/-- The part after the accounts on the sums. -/
theorem after_sums (fits : FitsTrue) (fine : X.Fine C C' ε) {a b : Name} {K : Finset Name} (hK : a ∈ K) (ha : a ∈ X.attempts b) (pass : Passed C b K u.2.1)
    {c : p.Party → X.Claimed} {F : X.Front} {V : Vault p} (hc : ∀ j ∈ members a \ C, c j = g.truth C' F V a j) {P : p.Party → Prop} [DecidablePred P]
    (hP : ∀ j ∈ members a \ C, ¬ P j) {t : Prop} [Decidable t] {r}
    (h : Runs C C' Q key g Z (do
      raise { named := {j ∈ members a | P j} }
      if t then
        let z : p.Party → X.Keys ← round (X.crew b) (.single a)
        if ¬ ∀ o ∈ owners a, Fits X.R.ptsK (X.crew b) (z · o) then accounts (X.crew b) fun j => .inl (.keys a (z j))
        let k o := valueAt X.R.ptsK 0 (X.crew b) (z · o)
        raise { named := {j ∈ members a | (c j).η ≠ k (.inl j) ∨ ∃ l ∈ (members a).erase j, (c j).keys l ≠ k (.inr s(j, l))} } : X.Work Unit).run u r u') :
    Told g Z u u' ∧ ∀ e, r = .error e → e.On C (X.crew b) := by
  have h₀ := path_run_bind.1 h
  clear h
  rcases h₀ with ⟨e, h, rfl⟩ | ⟨_, u₁, h, h'⟩
  · obtain ⟨rfl, ⟨he, ne⟩ | ⟨he, -⟩⟩ := runs_raise h
    · cases he; exact ⟨(Quiet.refl _).told, fun _ he => by cases he; exact on_named fine.ok ha hP ne⟩
    · cases he
  obtain ⟨rfl, -⟩ := runs_raise h
  replace h' := path_run_ite.1 h'
  rcases h' with ⟨-, h'⟩ | ⟨-, h'⟩
  · exact singles fits fine hK ha pass hc h'
  · obtain ⟨rfl, rfl⟩ := path_run_pure.1 h'
    exact ⟨(Quiet.refl _).told, nofun⟩
end Examine
open Examine

/-- The tests of (A2) on one attempt name cheaters alone. -/
theorem examines_of (fits : FitsTrue) : Examines := by
  intro p X C C' Q ε key g Z fine b K s a c y u r u' hK ha pass hc hy h
  replace h := path_run_lift_bind.1 h
  obtain ⟨w, u₁, h₁, h⟩ := h
  obtain ⟨rfl, rfl, -⟩ := runs_early h₁
  have sub : ∀ j ∈ members a \ C, j ∈ X.crew b \ C := fun j hj =>
    mem_sdiff.2 ⟨batch_eq fine.ok ha ▸ (fine.ok.panels a).2.2 (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
  have hP : ∀ j ∈ members a \ C, ¬ ¬ (c j).Meets a (u₁.2.1.at' (some (.attempt a))).slot (g.early (.blend a K s)) j (y j) := fun j hj => by
    rw [not_not, hc j hj, (hy j (sub j hj)).2]; exact meets fine.ok ..
  replace h := path_run_ite.1 h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · have ok : ∀ j ∈ X.crew b \ C, True' C' key g u₁.2 j (.inl (.sums a K s (y j))) ∧ Sent' u₁.2 j (.inl (.sums a K s (y j))) := fun j hj =>
      ⟨(hy j hj).2, (hy j hj).1⟩
    have h₀ := path_run_bind.1 h
    clear h
    rcases h₀ with ⟨e, h, rfl⟩ | ⟨_, u₂, h, h'⟩
    · obtain ⟨q, -, ⟨e', he, hon⟩ | ⟨he, -⟩⟩ := runs_accounts h ok
      · cases he; exact ⟨q.told, fun _ he => by cases he; exact hon⟩
      · cases he
    · obtain ⟨q, -, -⟩ := runs_accounts h ok
      have := after_sums fits fine hK ha (q.front ▸ pass) hc hP h'
      exact ⟨q.told.trans this.1, this.2⟩
  · exact after_sums fits fine hK ha pass hc hP h

end RobustTables.Sound
