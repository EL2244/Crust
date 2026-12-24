import MoulinMajority.Adaptive.Proof.MoreRedo
import MoulinMajority.Adaptive.Proof.MoreSigner
/-! # The falls of parties in P, on both sides -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {ω ω' : ℕ → Coins G} {tot : ℕ → OutputShares}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {i : Party G}

theorem told_without (z : Stand G) (i : Party G) : Told (z.without i).w = Told z.w := by
  funext no τ
  simp only [Told, without_runs, List.mem_map]
  exact propext (exists_congr fun I => and_congr Iff.rfl
    ⟨fun ⟨_, ⟨a, ha, rfl⟩, e⟩ => ⟨a, ha, e⟩, fun ⟨a, ha, e⟩ => ⟨_, ⟨a, ha, rfl⟩, e⟩⟩)
theorem redoRun_leave (a : PrepRun G) (fed : redoRun z.w ω a = a) : redoRun (z.without i).w ω (z.leave i a) = z.leave i a := by
  have e : (redoRun (z.without i).w ω (z.leave i a)).own.2 = (redoRun z.w ω a).own.2 := by rw [redoRun_own2, redoRun_own2]; rfl
  rw [redoRun_eq, e, fed]; rfl
theorem fall_inv (fit : G.Fit) (h : Inv g P j ω z n l) (hi : i ∈ P) (may : z.May i) : Inv g P j ω (z.without i) n l := by
  refine ⟨by rw [Stand.fallen_without]; exact insert_subset hi h.sub, h.sane.without may, ⟨h.fed.coins, ?_, h.fed.zero, h.fed.length, ?_⟩, h.signer,
    fun b' hb' => ?_, h.clean.without fit h.sane.toTidy may⟩
  · have e : (redo (z.without i).w ω).runs = (z.without i).w.runs := by
      rw [redo_runs, without_runs, List.map_map]
      exact List.map_congr_left fun a ha => redoRun_leave a (redoRun_fed h.fed.redo ha)
    have e' : (redo (z.without i).w ω).tables = (z.without i).w.tables := (congrArg World.tables h.fed.redo :)
    show World.mk _ _ _ _ = World.mk _ _ _ _
    congr 1
  · rw [told_without]; exact h.fed.moved
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    have L := h.live b hb
    split_ifs
    · exact ⟨L.home, fun _ hk => (by cases hk), fun _ hk => by cases hk⟩
    · exact ⟨L.home, by rw [told_without]; exact L.wait, by rw [told_without]; exact L.ready⟩
/-- The task of a commit has passed the tests. -/
theorem committed_ok (h : z.Tidy) {I : SessionId G × (Party G → OutputShares)} (hI : I ∈ z.w.committed) : I.1.1.Ok := by
  let _ := Bad.of z.fallen
  obtain ⟨a, ha, e, -⟩ := (h.tidy.passed.2 I.1).1 (List.mem_map_of_mem hI)
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
  have ok := (h.tidy.runs c a hc).task.1
  obtain ⟨r, -, e'⟩ := Option.map_eq_some_iff.1 e
  rwa [← e']
theorem zeroOn_of_mem (fit : G.Fit) (bears : G.Bears D) {ρ : ℕ} (hi : i ∈ D) (hm : i ∈ G.members ρ) : zeroOn D ρ i = 0 :=
  @Z_corrupt (Bad.of D) G (fit.ok bears) ρ i (mem_inter.2 ⟨hm, by rwa [corrupt_of]⟩)
theorem role_mem (out : j ∉ P) (hi : i ∈ P) (t : Task G) (own : Vals) (c : Coins G) : role P j t own c i = 0 := by
  unfold role
  refine ite_eq_right_iff.2 fun _ => ?_
  · rcases e : (t.parties \ insert j P).min with _ | h
    · rfl
    · have hh : h ∉ P := fun q => (mem_sdiff.1 (mem_of_min e)).2 (mem_insert_of_mem q)
      show (if i = j then _ else if i = h then _ else _) = _
      rw [if_neg fun q : i = j => out (q ▸ hi), if_neg fun q : i = h => hh (q ▸ hi)]
/-- A party of P holds the same points on both sides. -/
theorem gap_mem (goal : Goal g P j ω ω' tot zf nf lf) (h : z.Tidy) (ahead : Toward g P zf nf z n l) (hi : i ∈ P) {no : ℕ}
    (home : ∃ I ∈ z.w.committed[no]?, i ∈ I.1.1.signers ∪ I.1.1.receivers) : gap P j ω' tot z.w n no i = 0 := by
  obtain ⟨I, hI, hm⟩ := home
  have ok := committed_ok h (List.mem_of_getElem? hI)
  rcases hy : n.moved[no]? with _ | y
  · simp only [gap, hy, Option.map_none, Option.bind_fun_none, Option.getD_none]
  simp only [gap, hy, Option.mem_def.1 hI, Option.map_some, Option.bind_some, Option.getD_some, role_mem goal.out hi, add_zero]
  rcases mem_union.1 hm with hs | hr
  · have m := ok.1 (@Task.keepers_subset (Bad.of P) G _ _ hs)
    rw [zeroOn_of_mem goal.fit (goal.bears.mono (subset_insert _ _)) hi m, zeroOn_of_mem goal.fit goal.bears (mem_insert_of_mem hi) m, sub_zero, zero_smul]
  · obtain ⟨yf, hf, -, -, hid⟩ := ahead.moved no I hI y hy
    have e : levels l I.1.1 no = fun _ => 3 := by
      generalize I.1.1 = t at hr
      cases t <;> first | rfl | cases hr
    rw [e] at hid
    rw [goal.pact.total no yf hf, hid.eq_zero, smul_zero]
theorem fall_twin (goal : Goal g P j ω ω' tot zf nf lf) (h : Inv g P j ω z n l) (hi : i ∈ P) (ahead : Toward g P zf nf z n l)
    (near : Near P j ω' tot z n z' n') : z'.history i = z.history i ∧ Near P j ω' tot (z.without i) n (z'.without i) n' := by
  have f : z'.fallen = z.fallen := congrArg List.toFinset near.falls
  have tidy := h.sane.toTidy
  refine ⟨?_, congrArg (· ++ [i]) near.falls, near.opened, ?_, near.notes, ?_⟩
  · have e1 : (z'.history i).rows = (z.history i).rows := by
      have t : z.w.tables = (redo z.w ω).tables := (congrArg World.tables h.fed.redo).symm
      simp only [Stand.history, near.w]
      rw [t]
      simp only [redo, List.filter_map, List.map_map, Function.comp_def]
      exact List.map_congr_left fun y _ => by simp only [goal.pact.rows _ _ _ (.inl hi), fun k a => goal.pact.rows k a _ (.inr hi)]
    have e2 : (z'.history i).prep = (z.history i).prep := by
      simp only [Stand.history, near.w, redo_runs, List.filter_map, List.map_map, Function.comp_def, redoRun_party]
      refine List.map_congr_left fun a ha => Prod.ext (redoRun_own1 a) ?_
      obtain ⟨ha, hp⟩ := List.mem_filter.1 ha
      exact congrArg PartyState.dither (own_fixed goal.pact tidy h.fed.redo ha (of_decide_eq_true hp ▸ hi))
    have e3 : (z'.history i).online = (z.history i).online := by
      have live := h.live
      simp only [Stand.history]
      rw [near.s] at live ⊢
      simp only [lifted, List.filter_map, List.map_map, Function.comp_def] at live ⊢
      refine List.map_congr_left fun b hb => ?_
      obtain ⟨hb, hp⟩ := List.mem_filter.1 hb
      obtain ⟨I, hI, -, hm, -⟩ := (live _ (List.mem_map_of_mem hb)).home
      rw [gap_mem goal tidy ahead (of_decide_eq_true hp ▸ hi) ⟨I, hI, hm⟩, add_zero]
    have e4 : (z'.history i).stored = (z.history i).stored := by simp only [Stand.history, near.s, lifted]
    show Shown.mk _ _ _ _ = Shown.mk _ _ _ _
    congr 1
  · have e : (z'.without i).w.runs = (redo (z.without i).w ω').runs := by
      rw [without_runs, near.w, redo_runs, redo_runs, without_runs, List.map_map, List.map_map]
      refine List.map_congr_left fun a ha => ?_
      have e2 : (redoRun (z.without i).w ω' (z.leave i a)).own.2 = (redoRun z.w ω' a).own.2 := by rw [redoRun_own2, redoRun_own2]; rfl
      simp only [Function.comp]
      rw [redoRun_eq (z.leave i a), e2]
      simp only [Stand.leave, near.w, redoRun_transcript, redoRun_party, redoRun_own1, redoRun_log, redoRun_wait, redoRun_result]
      rw [f]
      congr 3
      funext k
      exact if_ctx_congr Iff.rfl (fun q => congrArg some (streams_fixed tidy h.fed.redo goal.pact.rows ha
        (q.2.imp (fun e : k = i => e ▸ hi) fun e : a.party = i => e ▸ hi))) fun _ => rfl
    have e' := near.w
    have t1 : (z'.without i).w.tables = (redo (z.without i).w ω').tables := (congrArg World.tables e' :)
    have t2 : (z'.without i).w.tags = (redo (z.without i).w ω').tags := (congrArg World.tags e' :)
    have t3 : (z'.without i).w.committed = (redo (z.without i).w ω').committed := (congrArg World.committed e' :)
    generalize (z'.without i).w = u at e t1 t2 t3
    generalize redo (z.without i).w ω' = v at e t1 t2 t3
    cases u; cases v; congr
  · have e : gap P j ω' tot (z.without i).w n = gap P j ω' tot z.w n := rfl
    rw [e]
    simp only [Stand.without, near.s, lifted, List.map_map, Function.comp_def]
    congr 1
    exact List.map_congr_left fun b _ => by split_ifs <;> rfl
end MoulinMajority.Adaptive.More
