import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunOn
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeTake
open MoulinMajority
open moulin_majority_full.coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {ρ : Rels} {A : coordinator.Coordinator} {h : Session G}

variable [X : MoulinMajority.Rust.Ext]
def Onward (h h' : Session G) : Prop := h'.whole = h.whole ∧ (h'.t = h.t ∨ h'.t = h.t.afterCommit)
theorem fail_ref (e' : CoordinatorIs ρ A h) (dead : h.live = false) (x : End) : Ref X.toTables
    (do let (e, B) ← A.fail x; ok ((.Err e : core.result.Result (alloc.vec.Vec link.Reply) End), B))
    (let log := h.log.filter fun _ => 1 < h.opened ∧ h.found.blamed = []
      if ∃ L ∈ log, ¬ L.Whole h.t then failure else pure (Took.error, { h with failed := true, log := none, inquiry := log.map ({ log := · }) }))
    fun r z => CoordinatorIs ρ r.2 z.2 ∧ (z.2.whole = h.whole ∧ z.2.t = h.t) ∧ z.1 = .error ∧ ∃ e, r.1 = .Err e := by
  simp only [Coordinator.fail, plain, bind_tc_ok, uncurry_apply_pair]
  have fin (B I) (hI : Option.Rel (InquiryIs A.quorum.val h.t) B I) : CoordinatorIs ρ { A with log := none, inquiry := B, failed := ⟨true⟩ }
      { h with failed := true, log := none, inquiry := I } := ⟨e'.group, e'.whole, by
        have := e'.steps; cases q : A.steps <;> rw [q] at this; exacts [this, nomatch dead.symm.trans this.1],
      e'.round, e'.done, e'.ready, e'.last, e'.opened, .none, hI,
    e'.found, e'.noted, rfl, e'.parties, e'.small, e'.silent, e'.fresh, e'.begun, e'.open', nofun, fun _ _ m => nomatch m⟩
  have r := e'.log; have op := e'.opened
  have nm : A.found.cheaters.val = [] ↔ h.found.blamed = [] := by rw [← e'.found]; simp [toldOf, Rust.nats]
  generalize A.log = u, h.log = v at r ⊢
  cases r with
  | none => simp only [Option.filter_none, bind_tc_ok, uncurry_apply_pair]; rw [if_neg (by simp)]; exact ref_pure ((spec_ok _).2 ⟨fin _ _ .none, by simp⟩)
  | @some a L r =>
    by_cases c : 1 < h.opened ∧ h.found.blamed = []
    · rw [Option.filter_some_pos (by simpa using c)]
      by_cases w : L.Whole h.t
      swap; · rw [if_pos ⟨L, rfl, w⟩]; exact ref_failure
      rw [if_neg (by simpa using w)]
      refine ref_pure ?_
      dsimp only
      rw [if_pos (by scalar_tac), LawfulMonad.bind_assoc]
      step as ⟨q, hq⟩
      rw [if_pos (by simp [hq, nm, c.2])]
      simp only [LawfulMonad.bind_assoc, bind_tc_ok, uncurry_apply_pair]
      exact spec_bind (inquiry_new_spec e'.group r w) fun B hB => (spec_ok _).2 ⟨fin _ _ (.some hB), by simp⟩
    · rw [Option.filter_some_neg (by simpa using c), if_neg (by simp)]
      refine ref_pure ?_
      dsimp only
      split_ifs with o1
      · rw [LawfulMonad.bind_assoc]
        step as ⟨q, hq⟩
        rw [if_neg (fun z => c ⟨by scalar_tac, nm.1 (by simpa [hq] using z)⟩)]
        simp only [bind_tc_ok, uncurry_apply_pair]
        exact (spec_ok _).2 ⟨fin _ _ .none, by simp⟩
      · simp only [bind_tc_ok, uncurry_apply_pair]; exact (spec_ok _).2 ⟨fin _ _ .none, by simp⟩
theorem land_ref (law : Courses X ρ) {F M} (e : CoordinatorIs ρ { A with round := some F } { h with round := some M }) (a : A.round = none)
    (b : h.round = none) (whole : M.owing h.t = []) : Ref X.toTables (A.receive F) (h.land M) fun r z => CoordinatorIs ρ r.2 z.2 ∧ Onward h z.2 ∧
      TookIs h.t (match r.1 with | .Ok v => .Ok (some v) | .Err x => .Err x) r.2 z.1 := by
  have fl : RoundIs A.quorum.val h.t F M := by have := e.round; cases this; assumption
  have e₀ : CoordinatorIs ρ A h := ⟨e.group, e.whole, e.steps, a ▸ b ▸ .none, e.done, e.ready, e.last, e.opened, e.log, e.inquiry, e.found, e.noted, e.failed, e.parties,
    e.small, e.silent, e.fresh, by simp [b], by simp [b], fun L m => by have := e.logs L m; simp [b] at this ⊢; omega, by simp [a]⟩
  unfold Coordinator.receive Session.land
  have lv : A.steps.isNone = !h.live := by have := e.steps; cases u : A.steps <;> simp_all
  by_cases live : h.live = true
  swap
  · rw [if_pos live, if_pos (by simp [core.option.Option.is_none, lv, live])]
    exact ref_pure ((spec_ok _).2 ⟨e₀, ⟨rfl, .inl rfl⟩, _, rfl⟩)
  rw [if_neg (not_not.2 live), if_neg (by simp [core.option.Option.is_none, lv, live])]
  obtain ⟨wd, bn, got⟩ := e.open' M rfl live
  dsimp only at wd bn got
  have full : M.Full h.t := fun i m => got i m (by
    by_contra n
    have : i ∈ M.owing h.t := List.mem_filter.2 ⟨(Finset.mem_sort _).2 m, by simpa using n⟩
    rw [whole] at this; cases this)
  simp only [plain, bind_tc_ok]
  refine ref_code (readers_spec e₀.group fl) fun sd esd => ref_code esd fun rd ⟨r0, r1, r2⟩ => ?_
  refine ref_code (told_spec e₀.group fl) fun tl ht => ?_
  obtain ⟨rp, erp, k⟩ := spec_imp_exists (replies_spec e₀.group fl full wd A.opened)
  rw [erp, bind_tc_ok]
  by_cases sq : M.b.Squared h.t M.m
  swap
  · rw [if_neg sq] at k ⊢
    obtain ⟨x, rfl⟩ := k
    simp only [pure_bind, Bool.false_eq_true, if_false]
    refine fun l z rn cl => spec_mono (fail_ref (A := { A with steps := none }) (h := { h with live := false }) ⟨e₀.group, e₀.whole, rfl, e₀.round, e₀.done,
      e₀.ready, e₀.last, e₀.opened, e₀.log, e₀.inquiry, e₀.found, e₀.noted, e₀.failed, e₀.parties, e₀.small, e₀.silent, nofun, e₀.begun, fun _ _ => nofun,
      e₀.logs, e₀.fields⟩ rfl x l z rn cl) fun r ⟨u, v, w, y, ey⟩ => ⟨u, ⟨v.1, .inl v.2⟩, by rw [w, ey]; exact ⟨_, rfl⟩⟩
  rw [if_pos sq] at k ⊢
  obtain ⟨y, rs, rfl, ey, -, -, ers⟩ := k
  simp only [uncurry_apply_pair]
  generalize hg : (fun L : Log G => L.landed (M.b.cargo h.t M.m) M.b.told fun j => if h.t.slots ≠ 0 ∧ 2 ≤ L.commons.length ∧ j ∈ h.t.parties then
    some (M.b.own h.t M.m j fun f => !(f matches .echo ..)) else none) = g
  have lg : (match A.log with
      | none => ok none
      | some log => do let log1 ← replay.Log.received log y tl (alloc.vec.Vec.deref rs); ok (some log1)) ⦃ o =>
        Option.Rel (LogIs A.quorum.val h.t) o (h.log.map g) ⦄ := by
    have r := e.log; have ls := e.logs; have fs := e.fields
    dsimp only at r ls fs
    generalize A.log = u, h.log = v at r ls fs
    cases r with
    | none => exact (spec_ok _).2 .none
    | @some a L r =>
      have s := ls L rfl; have := e.small.1
      exact spec_bind (log_landed_spec e₀.group r (by simp at s this; omega) fl full wd (fun z => fs z a rfl F rfl) (by simp at s; omega) erp tl ht)
        fun a' r' => (spec_ok _).2 (.some (hg ▸ r'))
  refine ref_code lg fun o ho => ?_
  have cm (L) (m : L ∈ h.log.map g) : L.sent.length = h.opened ∧ L.commons.length = h.opened := by
    obtain ⟨L₀, m₀, rfl⟩ := Option.map_eq_some_iff.1 m
    have := e.logs L₀ m₀; simp [← hg, Log.landed] at this ⊢; omega
  have e₁ : CoordinatorIs ρ { A with log := o } { h with log := h.log.map g } :=
    ⟨e₀.group, e₀.whole, e₀.steps, e₀.round, e₀.done, e₀.ready, e₀.last, e₀.opened, ho, e₀.inquiry, e₀.found, e₀.noted, e₀.failed, e₀.parties, e₀.small,
      e₀.silent, e₀.fresh, e₀.begun, e₀.open', fun L m => by have := cm L m; simp [b]; omega, by simp [a]⟩
  have on := run_on_ref law e₁ b (some y) (by simp; omega) fun L m => (cm L m).2
  have ca : cargoAt h.job.task (h.opened - 1) y = M.b.cargo h.t M.m := by
    have st := e.steps
    cases q : A.steps <;> simp only [q] at st
    · cases st.symm.trans live
    rw [← ey, show h.opened - 1 = M.b.n by omega, st.2.2.1]
    split_ifs with u
    · simp only [cargoAt, Task.after_k, ne_eq, not_true, false_and, if_false]
      rw [if_neg (by omega), if_neg (by omega)]
    · rfl
  rw [Option.map_some] at on
  erw [ca] at on
  refine ref_bind on ?_
  rintro ⟨r, A'⟩ ⟨ok', h'⟩ ⟨e', ew, -, k⟩
  dsimp only at e' ew k
  simp only [uncurry_apply_pair]
  cases r with
  | Ok _ =>
    obtain ⟨rfl, et⟩ := k
    have e₂ : CoordinatorIs ρ { A' with readers := rd } h' := ⟨e'.group, e'.whole, e'.steps, e'.round, e'.done, e'.ready, e'.last, e'.opened, e'.log, e'.inquiry,
      e'.found, e'.noted, e'.failed, e'.parties, e'.small, e'.silent, e'.fresh, e'.begun, e'.open', e'.logs, e'.fields⟩
    simp only [if_true, show A.last = h.last from e.last]
    refine ref_pure ?_
    cases h.last
    · refine (spec_ok _).2 ⟨e₂, ⟨ew, et⟩, rs, rfl, .inr ⟨by simpa using congrArg List.length ers, r0, r1, ?_⟩⟩
      rw [if_neg nofun, ers, List.zip_map', ← List.map_take, ← r2, e₀.opened]
      exact List.map_congr_left fun j m => by rw [if_pos m]; rfl
    · exact (spec_ok _).2 ⟨e₂, ⟨ew, et⟩, _, rfl, .inl ⟨rfl, rfl⟩⟩
  | Err x =>
    obtain ⟨rfl, et, dead⟩ := k
    simp only [Bool.false_eq_true, if_false, ← et]
    exact fun l z rn cl => spec_mono (fail_ref e' dead x l z rn cl) fun r ⟨u, v, w, y, ey⟩ =>
      ⟨u, ⟨v.1.trans ew, .inl (v.2.trans et)⟩, by rw [w, ey]; exact ⟨_, rfl⟩⟩
end Refine.MoulinMajorityFull.Coordinator
