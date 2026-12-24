import Gyre.Async.Proof.Model.OutputInvAct

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Output

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

variable {c : Ctx K A P} {σ σ' : State P A}

theorem take_ok (hI : Inv c σ) {pid : ℕ} {x : Proc P A} (hx : σ.procs[pid]? = some x) {q : P} {m : Msg P A}
    (hm : c.cor q = true ∨ ∃ y ∈ σ.net, y.p = q ∧ y.x.2 = m) :
    ∀ f ∈ c.take Faults.none (c.auth σ) x q m, FactOk c σ x f := by
  intro f hf
  cases m with
  | frame fr =>
    rcases Basic.takeFrame_kinds f hf with ⟨H, rfl⟩ | rfl <;> trivial
  | give s j v =>
    obtain ⟨rfl, h1, h2⟩ := takeGive_mem hf
    simp only [Faults.none, Bool.false_or, decide_eq_true_eq] at h1 h2
    exact ⟨committee_of_task hI hx h2, j, h1.1, hm⟩
  | obj q' b => simp [Ctx.take] at hf

theorem valid_logOk {w : ℕ} {lg : Log P A} {e : Entry P A}
    (h : c.valid Faults.none (c.auth σ) w lg e = true) : LogOk c σ e := by
  cases e with
  | deal s b sts =>
    simp only [Ctx.valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  | fix s acks =>
    simp only [Ctx.valid, Ctx.fixOk, Faults.none, Bool.false_or, Bool.false_and, Bool.or_false, Bool.false_eq_true,
      if_false, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, Option.any_eq_true] at h
    obtain ⟨-, ⟨⟨hk, hs⟩, hl⟩, hall⟩ := h
    refine ⟨hk, hs, hl, fun a ha => ?_⟩
    obtain ⟨p, hp, hq⟩ := hall a ha
    exact ⟨p, hp, auth_spec hq⟩
  | _ => trivial

theorem inv_init : Inv c (State.init : State P A) := by
  refine ⟨fun q z hz => ?_, fun q z hz => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · simp [State.init] at hz
  · simp [State.init] at hz
  · simp [State.init] at hy
  · simp [State.init] at hy

theorem inv_step (h : Inv c σ) {a : Act P A} (hs : c.step Faults.none a σ = some σ') : Inv c σ' := by
  have hsig : ∀ p b, σ.SignedBy p b → σ'.SignedBy p b := fun _ _ k => Basic.signedBy_step hs k
  have hnet : ∀ y ∈ σ.net, y ∈ σ'.net := fun y hy => by
    obtain ⟨l, hl, -⟩ := Basic.net_origin hs
    rw [hl]
    exact List.mem_append_left _ hy
  have hlater : ∀ {pid : ℕ} {x x' : Proc P A}, σ.procs[pid]? = some x → σ'.procs[pid]? = some x' →
      Basic.Later x x' := fun hx hx' => by
    obtain ⟨x'', k1, k2⟩ := Basic.step_later hs hx
    rw [hx'] at k1
    cases k1
    exact k2
  have hloc : ∀ {pid : ℕ} {b : Local P A} {x : Proc P A} {r : Res P A}, a = .loc pid b → σ.running pid = some x →
      c.act Faults.none (c.auth σ) x b = some r →
      σ' = σ.add pid x r ∧ σ'.procs[pid]? = some (grown x r) ∧ ActOk c σ pid x r := fun e hx hr => by
    subst e
    obtain ⟨x0, r0, k1, k2, rfl⟩ := Basic.step_loc hs
    rw [hx] at k1
    cases k1
    rw [hr] at k2
    cases k2
    exact ⟨rfl, Basic.add_self _ hx, act_ok h (Basic.running_some.1 hx).1 hr⟩
  refine ⟨fun pid x' hx' w e he => ?_, fun pid x' hx' f hf => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · cases hx : σ.procs[pid]? with
    | none =>
      rw [(Basic.step_new hs hx hx').2.2.2.2.1 w] at he
      cases he
    | some x =>
      rcases Basic.logs_origin hs hx hx' he with k | ⟨-, -, k⟩
      · exact (h.logs pid x hx w e k).mono hsig
      · exact (valid_logOk (by simpa [Faults.none] using k)).mono hsig
  · rcases Basic.mem_origin hs hx' hf with ⟨x, hx, k⟩ | ⟨x, fs, hx, hA, k⟩
    · exact (h.facts pid x hx f k).mono hsig hnet (hlater hx hx')
    · have hx0 := (Basic.running_some.1 hx).1
      cases a with
      | approve a t =>
        obtain ⟨-, k1, rfl⟩ := hA
        rw [List.mem_singleton.1 k]
        exact (by simpa [Faults.none] using k1 : c.mayApprove t = true)
      | loc a b =>
        obtain ⟨rfl, r, hr, rfl⟩ := hA
        obtain ⟨e1, e2, hok⟩ := hloc rfl hx hr
        rw [hx'] at e2
        cases e2
        rw [e1]
        exact hok.1 f k
      | arrive a idx =>
        obtain ⟨-, m, hm, -, rfl⟩ := hA
        exact (take_ok h hx0 (Or.inr ⟨m, List.mem_of_getElem? hm, rfl, rfl⟩) f k).mono hsig hnet (hlater hx0 hx')
      | inject a q m =>
        obtain ⟨-, hq, rfl⟩ := hA
        exact (take_ok h hx0 (Or.inl (by simpa [Faults.none] using hq)) f k).mono hsig hnet (hlater hx0 hx')
      | _ => exact hA.elim
  · obtain ⟨l, hl, hnew⟩ := Basic.sigs_origin hs
    rw [hl] at hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨b, x, r, e, hx, hr, hp, hb⟩ := hnew y hy
      obtain ⟨-, e2, hok⟩ := hloc e hx hr
      exact ⟨_, e2, hp.symm, hok.2.1 _ hb⟩
    · obtain ⟨x, hx, hp, hok⟩ := h.sigs y hy
      obtain ⟨x', hx', hl⟩ := Basic.step_later hs hx
      exact ⟨x', hx', hl.party.trans hp, hok.mono hl⟩
  · obtain ⟨l, hl, hnew⟩ := Basic.net_origin hs
    rw [hl] at hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨x, hx, hp, hok⟩ := h.net y hy
      obtain ⟨x', hx', hl⟩ := Basic.step_later hs hx
      exact ⟨x', hx', hl.party.trans hp, hok.mono hl⟩
    · obtain ⟨b, x, r, e, hx, hr, hp, hb⟩ := hnew y hy
      obtain ⟨-, e2, hok⟩ := hloc e hx hr
      exact ⟨_, e2, hp.symm, hok.2.2 _ hb⟩

variable (c) in
theorem inv_reach (h : c.Reachable Faults.none σ) : Inv c σ :=
  Basic.reach_induct c Faults.none inv_init (fun _ _ _ _ hI hs => inv_step hI hs) σ h

end Output

end Gyre.Async
