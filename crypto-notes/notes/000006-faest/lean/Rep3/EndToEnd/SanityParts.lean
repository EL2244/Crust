import Rep3.EndToEnd.Sanity
import Rep3.EndToEnd.Fixed
/-! The parts of the game, as `Spec/RealSanity.lean` states them. -/
namespace Faest.Rep3.E2E.Sanity
open Prog hiding pure bind
open List (finRange)
variable {D : Scenario}

theorem nodup_eraseDups {α} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strongRecOn generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨fun m => by simpa using (List.mem_filter.1 (List.mem_eraseDups.1 m)).2, ih _ ?_ _ rfl⟩
      have := List.length_filter_le (fun b => !b == a) l
      simp only [List.length_cons] at h; omega

/-- `t` has the votes and signatures of `s`, and lists each session with a vote once. -/
structure Mirrors (D : Scenario) (s : Memory D.C) (t : (trio D.C).State) : Prop where
  corrupt : t.corrupt = D.corrupt.toList
  votes : t.votes = s.votes
  signed : t.signed = s.signed
  nodup : (t.sessions.map (·.1)).Nodup
  covers : ∀ v ∈ s.votes, v.req.sid ∈ t.sessions.map (·.1)

variable {s : Memory D.C} {t : (trio D.C).State}

theorem sessions_ledger (s : Memory D.C) (pre) : (ledger D s pre).sessions.map (·.1) = (s.votes.map (·.req.sid)).eraseDups := by
  simp [ledger, Function.comp_def]

theorem mirrors_ledger (s : Memory D.C) (pre) : Mirrors D s (ledger D s pre) :=
  ⟨rfl, rfl, rfl, sessions_ledger s pre ▸ nodup_eraseDups _,
    fun v h => sessions_ledger s pre ▸ List.mem_eraseDups.2 (List.mem_map.2 ⟨v, h, rfl⟩)⟩

theorem Mirrors.timesSigned (h : Mirrors D s t) (msg) : D.timesSigned s msg = (trio D.C).timesSigned t msg := by
  unfold Scenario.timesSigned Group.timesSigned
  rw [h.corrupt, h.votes, h.signed, List.countP_eq_length_filter (l := t.sessions), ← List.length_map (as := List.filter _ t.sessions) (·.1)]
  congr 1
  refine Nat.le_antisymm (Fixed.length_le (nodup_eraseDups _) fun a ha => ?_)
    (Fixed.length_le (h.nodup.sublist (List.filter_sublist.map _)) fun a ha => ?_)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 ha)
    obtain ⟨v, m, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hr).1
    obtain ⟨e, he, k⟩ := List.mem_map.1 (h.covers v (List.mem_filter.1 m).1)
    exact List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, List.any_eq_true.2 ⟨_, hr, decide_eq_true k.symm⟩⟩, k⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    obtain ⟨r, hr, e⟩ := List.any_eq_true.1 (List.mem_filter.1 he).2
    exact List.mem_eraseDups.2 (List.mem_map.2 ⟨r, hr, of_decide_eq_true e⟩)

theorem Mirrors.groupWins (h : Mirrors D s t) (owner use strong out) : groupWins D owner s use strong t out = (use &&
    ((finRange 3).any fun i => (D.holding owner s i).any fun h => out.2.all fun σ => withHash D.H (D.C.verifyBits' h.1 out.1 σ)) &&
    decide out.2.Nodup && decide (D.timesSigned s out.1 < out.2.length) && (strong || D.timesSigned s out.1 == 0)) := by
  simp only [Sanity.groupWins, Group.wins, h.timesSigned, List.all_map, Function.id_comp]
  generalize decide out.2.Nodup = a, decide (_ < out.2.length) = b, (strong || _) = c
  cases use <;> cases a <;> cases b <;> cases c <;> simp

theorem Mirrors.wins (h : Mirrors D s t) (owner strong out) :
    D.wins owner strong out s = Sanity.groupWins D owner s ((trio D.C).singleUse t) strong t out := by
  rw [h.groupWins, Scenario.wins]
  simp only [Group.singleUse, h.corrupt, h.votes]

theorem sameWins : SameWins := fun _ owner strong out s pre => (mirrors_ledger s pre).wins owner strong out

theorem ownerAnswers : OwnerAnswers := fun D o => ⟨fun _ _ _ => rfl, fun c e => by simp [Scenario.told, e]⟩

theorem corruptionIsLocal : CorruptionIsLocal := fun D c owner s key q h => by
  have hold {i} (h : i ≠ c) : Scenario.holding { D with corrupt := some c } owner s i = Scenario.holding { D with corrupt := none } owner s i := by
    cases owner <;> simp [Scenario.holding, h.symm]
  have ready {i} (h : i ≠ c) (ses) : Scenario.ready { D with corrupt := some c } owner s ses i = Scenario.ready { D with corrupt := none } owner s ses i := by
    simp only [Scenario.ready, hold h]
  have out {i} (h : i ≠ c) : c ∉ [i] := by simp [h.symm]
  cases q with
  | send | deliver => rfl
  | sign => cases owner <;> rfl
  | join job i ident =>
    cases job with
    | keyGen =>
      simp only [Scenario.parties, Option.some.injEq, Ne.symm h, reduceCtorEq]
      split <;> rfl
    | presign b nonce =>
      have e : Scenario.starting { D with corrupt := some c } = Scenario.starting { D with corrupt := none } := rfl
      simp only [Scenario.parties, hold h, e]
      split
      · simp only [bind_eq, lift_bind, lift_mapList, Scenario.expand, lift_query, ite_eq_right (out h)]; rfl
      · rfl
  | round2 ses i msg a m =>
    simp only [Scenario.parties, ready h]
    split
    · rfl
    simp only [bind_eq, Scenario.expand, lift_query, query_bind, ite_eq_right (out h), ask, pure_eq, pure_bind']
    congr 1; funext _; split <;> rfl
  | round1 ses i Q msg k =>
    obtain ⟨h, rfl⟩ := h
    simp only [Scenario.parties, ready h]
    split
    · rfl
    split
    · rfl
    simp only [bind_eq, lift_bind, lift_mapList, Scenario.expand, lift_query, ite_eq_right (out h), pure_eq, lift_pure]
    refine congrArg _ (funext fun _ => congrArg (Prog.bind · _) (congrArg (mapList · _) (funext fun j => ?_)))
    have : c ∈ [((trio D.C).pair i j).1, ((trio D.C).pair i j).2] ↔ c = j := by
      unfold Group.pair; split <;> simp [h.symm]
    simp only [Scenario.mask, Option.some.injEq, reduceCtorEq, ite_false, lift_query, this]
    split <;> rfl

theorem ctrIsCounterMode : CtrIsCounterMode := fun counter key s j =>
  (eq_bvOfFn fun n h => by
    simp only [ctrStream, Nat.mul_add_div (by decide : 128 > 0), Nat.mul_add_mod, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.add_zero,
      BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]).symm

end Faest.Rep3.E2E.Sanity
