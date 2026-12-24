import Gyre.Async.Proof.Runs.RunOutHold
import Gyre.Async.Proof.Signing.SignsDeal
import Gyre.Async.Witness.Keygen.RunB
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async
namespace JoinRun.Kg
section
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {σ0 : State ℕ A} {s : Sid ℕ A} {pids : ℕ → ℕ} {xs : ℕ → Proc ℕ A} {sh : ℕ → Share A}
theorem ready_one' (σ : State ℕ A) {q : ℕ} (hq : c.cor q = false) (q4 : q < 4) (hok : c.committeeOk r4 = true) (hr : s.committee = r4)
    (ht : s.hd.kind = .sign ∨ s.hd.target = r4)
    (hau : ∀ o, s.out = some o → c.auth σ 0 (.out o) = true ∧ c.auth σ 1 (.out o) = true) :
    ∃ τ x, Moves c 10 (fun _ => False) σ τ ∧ τ.running σ.procs.length = some x ∧ τ.procs.length = σ.procs.length + 1 ∧
      x.party = q ∧ x.life = σ.procs.length ∧ (∀ w, x.logs w = []) ∧ Clean x.mem ∧ x.approvesTask s = true ∧
      (∀ o, s.out = some o → x.has (.holds o) = true) ∧ ∀ y ∈ x.mem, Asked s y := by
  obtain ⟨σ1, m1, r1, l1⟩ := start_moves (c := c) σ hq q4
  obtain ⟨σ2, m2, r2, l2⟩ := approve_moves (c := c) (y := .committee r4) r1 hok
  obtain ⟨σ3, m3, r3, l3⟩ := approve_moves (c := c) (y := .task s.hd.kind s.hd.tag s.out r4 s.hd.target) r2 rfl
  set x3 := addMem [.ok (.task s.hd.kind s.hd.tag s.out r4 s.hd.target)] (addMem [.ok (.committee r4)]
    (newProc (A := A) q σ.procs.length)) with hx3
  have happ : ∀ ys, (addMem ys x3).approvesTask s = true := fun ys => by
    rcases ht with e | e <;> simp [Proc.approvesTask, Proc.has, hx3, addMem, hr, e]
  have hcl : Clean x3.mem := fun y hy => by
    simp only [hx3, addMem, newProc, List.append_nil, List.mem_append, List.mem_singleton] at hy
    rcases hy with rfl | rfl <;> exact .inl ⟨_, rfl⟩
  have hq3 : ∀ y ∈ x3.mem, Asked s y := fun y hy => by
    simp only [hx3, addMem, newProc, List.append_nil, List.mem_append, List.mem_singleton] at hy
    rcases hy with rfl | rfl
    exacts [⟨rfl, rfl⟩, trivial]
  have M := (m1.trans m2).trans m3
  have down : ∀ {n τ}, Moves c n (· = σ.procs.length) σ τ → Moves c n (fun _ => False) σ τ := fun m =>
    m.mono fun pid hp e => absurd e (by omega)
  rcases ho : s.out with _ | o
  · exact ⟨σ3, x3, (down M).le, r3, by omega, rfl, rfl, fun _ => rfl, hcl, happ [], by simp, hq3⟩
  · obtain ⟨m4, r4'⟩ := act_moves r3 (act_holdOut (o := o) (by simp [Proc.has, hx3, addMem])
      (M.steps.auth (hau o ho).1) (M.steps.auth (hau o ho).2)) (by simp [Soft, loud])
    refine ⟨_, _, (down (M.trans m4)).le, r4', by simp [State.add]; omega, rfl, rfl, fun _ => rfl, fun y hy => ?_,
      happ _, fun o' e => ?_, fun y hy => ?_⟩
    · rcases mem_layers hy with hy | hy
      · exact .inr ⟨o, List.mem_singleton.1 hy⟩
      · exact hcl y hy
    · cases e
      simp [Proc.has, addMem]
    · rcases mem_layers hy with hy | hy
      · rw [List.mem_singleton.1 hy]; trivial
      · exact hq3 y hy
theorem ready_four' (σ : State ℕ A) {sh : ℕ → Share A} (hcor : ∀ q < 4, c.cor q = false) (hok : c.committeeOk r4 = true)
    (h4 : Four s) (hr : s.committee = r4) (ht : s.hd.kind = .sign ∨ s.hd.target = r4)
    (hopen : Ctx.openOk Faults.none s = true) (hlife : ∀ k < 4, s.life (k + 1) = some (σ.procs.length + k))
    (hau : ∀ o, s.out = some o → c.auth σ 0 (.out o) = true ∧ c.auth σ 1 (.out o) = true)
    (hsh : ∀ k < 4, ∀ x : Proc ℕ A, x.party = k → (∀ o, s.out = some o → x.has (.holds o) = true) →
      c.shareFor Faults.none x s (k + 1) = some (sh k)) :
    ∃ τ xs, Moves c 100 (fun _ => False) σ τ ∧ Setting c τ s (σ.procs.length + ·) xs sh ∧
      τ.procs.length = σ.procs.length + 4 ∧ ∀ k < 4, ∀ y ∈ (xs k).mem, Asked s y := by
  have au : ∀ {n τ}, Moves c n (fun _ => False) σ τ →
      ∀ o, s.out = some o → c.auth τ 0 (.out o) = true ∧ c.auth τ 1 (.out o) = true := fun m o ho =>
    ⟨m.steps.auth (hau o ho).1, m.steps.auth (hau o ho).2⟩
  obtain ⟨σ1, x0, m1, r0, l1, k0⟩ := ready_one' σ (hcor 0 (by omega)) (by omega) hok hr ht hau
  obtain ⟨σ2, x1, m2, r1, l2, k1⟩ := ready_one' σ1 (hcor 1 (by omega)) (by omega) hok hr ht (au m1)
  obtain ⟨σ3, x2, m3, r2, l3, k2⟩ := ready_one' σ2 (hcor 2 (by omega)) (by omega) hok hr ht (au (m1.trans m2))
  obtain ⟨σ4, x3, m4, r3, l4, k3⟩ := ready_one' σ3 (hcor 3 (by omega)) (by omega) hok hr ht (au ((m1.trans m2).trans m3))
  set xs : ℕ → Proc ℕ A := fun k => if k = 0 then x0 else if k = 1 then x1 else if k = 2 then x2 else x3 with hxs
  have all : ∀ k < 4, σ4.running (σ.procs.length + k) = some (xs k) ∧ (xs k).party = k ∧
      (xs k).life = σ.procs.length + k ∧ (∀ w, (xs k).logs w = []) ∧ Clean (xs k).mem ∧ (xs k).approvesTask s = true ∧
      (∀ o, s.out = some o → (xs k).has (.holds o) = true) ∧ ∀ y ∈ (xs k).mem, Asked s y := by
    intro k hk
    interval_cases k
    · exact ⟨by rw [Nat.add_zero, ((m2.trans m3).trans m4).other _ (by omega) id]; exact r0, k0⟩
    · rw [← l1]
      exact ⟨by rw [(m3.trans m4).other _ (by omega) id]; exact r1, k1⟩
    · rw [show σ.procs.length + 2 = σ2.procs.length by omega]
      exact ⟨by rw [m4.other _ (by omega) id]; exact r2, k2⟩
    · rw [show σ.procs.length + 3 = σ3.procs.length by omega]
      exact ⟨r3, k3⟩
  exact ⟨σ4, xs, (((m1.trans m2).trans m3).trans m4).le, ⟨h4, hr, hopen, fun k hk => (all k hk).1,
    fun k _ k' _ e => by omega, fun k hk => (all k hk).2.1, fun k hk => by rw [hlife k hk, (all k hk).2.2.1],
    fun k hk => (all k hk).2.2.2.1 _, fun k hk => (all k hk).2.2.2.2.1, fun k hk => (all k hk).2.2.2.2.2.1,
    fun k hk => hsh k hk _ (all k hk).2.1 (all k hk).2.2.2.2.2.2.1⟩, by omega, fun k hk => (all k hk).2.2.2.2.2.2.2⟩
variable (hG : c.Good) (hr0 : c.committeeOk s.committee = true)
include hG hr0
theorem good_round' (hS : Setting c σ0 s pids xs sh) (v : A) {r : ℕ}
    (hr : r < 3) {σ : State ℕ A} (hrun : ∀ l ∈ positions4, σ.running (pids (l - 1)) = some (procE c s pids xs sh v r l)) :
    ∃ σ', Upto c Faults.none 100 σ σ' ∧ (∀ l ∈ positions4, σ'.running (pids (l - 1)) = some (procE c s pids xs sh v (r + 1) l)) ∧
      (∀ pid, (∀ j ∈ positions4, pid ≠ pids (j - 1)) → σ'.running pid = σ.running pid) ∧ σ'.sigs = σ.sigs ∧
      σ'.procs.length = σ.procs.length ∧ σ.net <+: σ'.net ∧ (c.NoLuck σ → c.NoLuck σ') := by
  have hinj : ∀ j ∈ positions4, ∀ k ∈ positions4, pids (j - 1) = pids (k - 1) → j = k := by
    intro j hj k hk e
    simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hj hk
    have := hS.inj (j - 1) (by omega) (k - 1) (by omega) e
    omega
  have hact : ∀ l ∈ positions4, c.act Faults.none (c.auth σ) (procE c s pids xs sh v r l)
      (.deal (.good s (dealerOf (r + 1) l) (hdOf c s (dealerOf (r + 1) l) v (sh (dealerOf (r + 1) l - 1))))) =
      some { facts := goodOf c s sh v (r + 1) l } := by
    intro l hl
    obtain ⟨hi, hil⟩ := dealerOf_mem (r := r + 1) (by omega) hl
    set i := dealerOf (r + 1) l with hi_def
    have hl' : l - 1 < 4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl; omega
    have hl1 : l - 1 + 1 = l := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl; omega
    have hlive : c.live (procE c s pids xs sh v r l) s = some (l, sh (l - 1)) := by
      have hnj : ∀ y ∈ (procE c s pids xs sh v r l).mem, y ∉ (xs (l - 1)).mem → ∀ s' j' sh', y = .joined s' j' sh' →
          s' = s ∧ j' = l ∧ sh' = sh (l - 1) := by
        intro y hy hny s' j' sh' e
        subst e
        rcases mem_procE.1 hy with h | h | h
        · obtain ⟨r', -, -, e | ⟨_, e⟩⟩ := mem_goodsUpTo h <;> cases e
        · rcases (mem_dealAdds hS v hl).1 h with ⟨j, -, -, e | e⟩ | ⟨_, -, -, e⟩ <;> cases e
        · rcases (mem_dealtProc).1 h with h | h | h | h
          · simp [dealFacts] at h
          · simp [helloGots] at h
          · cases h; exact ⟨rfl, hl1, rfl⟩
          · exact absurd h hny
      unfold procE
      rw [live_addMem (fun y hy s' j' sh' e => by
          subst e; obtain ⟨r', -, -, e | ⟨_, e⟩⟩ := mem_goodsUpTo hy <;> cases e),
        live_addMem (fun y hy s' j' sh' e => by
          subst e; rcases (mem_dealAdds hS v hl).1 hy with ⟨j, -, -, e | e⟩ | ⟨_, -, -, e⟩ <;> cases e)]
      unfold dealtProc
      rw [live_addMem (fun y hy s' j' sh' e => by subst e; simp [dealFacts] at hy), live_helloProc hS hl', hl1]
    have hfr : (procE c s pids xs sh v r l).frame s i (payD c s sh v i l).name = some (payD c s sh v i l) := by
      refine frame_of_unique ((mem_procE).2 (.inr (.inl ((mem_dealAdds hS v hl).2 (.inl ⟨i, hi, hil, .inr rfl⟩)))))
        fun pay' hp hn => ?_
      rcases mem_procE.1 hp with h | h | h
      · obtain ⟨r', -, -, e | ⟨_, e⟩⟩ := mem_goodsUpTo h <;> cases e
      · rcases (mem_dealAdds hS v hl).1 h with ⟨j, -, -, e | e⟩ | ⟨_, -, -, e⟩
        · cases e
        · cases e; rfl
        · cases e
      · have := got_dealtProc hS hl h
        subst this
        simp [payD, Pay.name] at hn
    have hgood : (procE c s pids xs sh v r l).goodOn s i (hdOf c s i v (sh (i - 1))) = none := by
      unfold Proc.goodOn
      rw [List.findSome?_eq_none_iff]
      intro y hy
      rcases mem_procE.1 hy with h | h | h
      · obtain ⟨r', hr1, hr2, rfl | ⟨_, rfl⟩⟩ := mem_goodsUpTo h
        · have hne : dealerOf r' l ≠ i := dealerOf_ne (by omega) (by omega) hl (by omega)
          simp [hne]
        · rfl
      · rcases (mem_dealAdds hS v hl).1 h with ⟨j, -, -, rfl | rfl⟩ | ⟨_, -, -, rfl⟩ <;> rfl
      · rcases (mem_dealtProc).1 h with h | h | h | h
        · simp only [dealFacts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at h
          rcases h with (rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩
          · rfl
          · rfl
          · simp [Ne.symm hil]
          · rfl
          · rfl
        · simp only [helloGots, List.mem_map, List.mem_reverse] at h
          obtain ⟨_, _, rfl⟩ := h
          rfl
        · subst h; rfl
        · rcases hS.clean _ hl' _ h with ⟨t, rfl⟩ | ⟨o, rfl⟩ <;> rfl
    have hpass := Dealing.honest_pass hG (honestWith hr0 hS v hi) (l := l) (by rw [hS.four.2.2]; exact hl) (Ne.symm hil)
    exact act_good hlive hfr hgood (hdOf_prev _ _ _ _) hpass
  obtain ⟨σ', h1, h2, h3, h4, h5, h6, h7⟩ := members_act (c := c) (p := fun j => pids (j - 1))
    (x := fun l => procE c s pids xs sh v r l) hinj hrun _ _ hact (fun _ _ => rfl)
  refine ⟨σ', h1, fun l hl => ?_, h3, h4, h5, h6, fun hL => h7 hL fun j hj y hy => ?_⟩
  · rw [h2 l hl]
    simp [procE, addMem_addMem, goodsUpTo]
  · simp only [goodOf, Ctx.goodFacts, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> rfl
theorem dealing_read' {σ : State ℕ A} (hS : Setting c σ s pids xs sh) (v : A) (hv : v = 0) :
    ∃ (st : ℕ → Stmt ℕ A) (σ' : State ℕ A), Upto c Faults.none 1000 σ σ' ∧ (∀ l ∈ positions4, StmtGood c s sh v l (st l)) ∧
      (∀ j ∈ positions4, σ'.running (pids (j - 1)) = some (procG c s pids xs sh v st j)) ∧
      (∀ pid, (∀ k < 4, pid ≠ pids k) → σ'.running pid = σ.running pid) ∧ (∀ y ∈ σ.sigs, y ∈ σ'.sigs) ∧
      (∀ y ∈ σ'.sigs, y ∈ σ.sigs ∨ ∃ st, y.x = .stmt st) ∧ σ'.procs.length = σ.procs.length ∧ σ.net <+: σ'.net ∧
      (c.NoLuck σ → c.NoLuck σ') := by
  have hoth : ∀ pid, (∀ k < 4, pid ≠ pids k) → ∀ j ∈ positions4, pid ≠ pids (j - 1) := fun pid h j hj =>
    h _ (position_facts j hj).1
  obtain ⟨σ1, s1, r1, o1, g1, l1, n1, L1⟩ := enter hS
  obtain ⟨σ2, s2, r2, o2, g2, l2, n2, L2⟩ := deal_round hS v hv r1
  obtain ⟨σ3, s3, r3, o3, g3, l3, n3, L3⟩ := deliverDeals_round hS v r2
  obtain ⟨σ4, s4, r4, o4, g4, l4, n4, L4⟩ := good_round' hG hr0 hS v (r := 0) (by norm_num) (σ := σ3)
    (fun l hl => by rw [r3 l hl]; simp [procE, goodsUpTo, addMem_nil])
  obtain ⟨σ5, s5, r5, o5, g5, l5, n5, L5⟩ := good_round' hG hr0 hS v (r := 1) (by norm_num) r4
  obtain ⟨σ6, s6, r6, o6, g6, l6, n6, L6⟩ := good_round' hG hr0 hS v (r := 2) (by norm_num) r5
  obtain ⟨st, σ7, s7, hg, r7, o7, g7, l7, n7, L7, g7a, g7b⟩ := state_all hS v r6
  obtain ⟨σ8, s8, r8, o8, g8, l8, n8, L8⟩ := read_all (c := c) (p := fun j => pids (j - 1))
    (y := fun j => procF c s pids xs sh v j (st j)) s.hd.sequencer (.deal s 1 (dealStmts st)) (pids_inj hS) r7
    (fun j hj => by
      have h : (procF c s pids xs sh v j (st j)).logs s.hd.sequencer = [.opn s] := lg_procE hS v (r := 3) hj
      rw [h]
      exact deal_valid hS v hg g7)
  refine ⟨st, σ8, (((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).mono, hg, r8,
    fun pid h => ?_, fun w hw => ?_, fun w hw => ?_, by rw [l8, l7, l6, l5, l4, l3, l2, l1],
    n1.trans (n2.trans (n3.trans (n4.trans (n5.trans (n6.trans (n7.trans n8)))))),
    L8 ∘ L7 ∘ L6 ∘ L5 ∘ L4 ∘ L3 ∘ L2 ∘ L1⟩
  · rw [o8 pid (hoth pid h), o7 pid (hoth pid h), o6 pid (hoth pid h), o5 pid (hoth pid h), o4 pid (hoth pid h),
      o3 pid (hoth pid h), o2 pid (hoth pid h), o1 pid h]
  · rw [g8]
    exact g7a w (by rw [g6, g5, g4, g3, g2, g1]; exact hw)
  · rw [g8] at hw
    rcases g7b w hw with h | h
    · exact .inl (by rwa [g6, g5, g4, g3, g2, g1] at h)
    · exact .inr h
theorem dealing' {σ : State ℕ A} (hS : Setting c σ s pids xs sh) (v : A) (hv : v = 0) :
    ∃ D σ', Upto c Faults.none 2000 σ σ' ∧ Dealt c σ' s D [pids 0, pids 1, pids 2, pids 3] ∧
      Ctx.counted Faults.none s 1 D = [1, 2, 3, 4].map (fun i => (i, hdOf c s i v (sh (i - 1)))) ∧
      D.map (·.1) = [1, 2, 3, 4] ∧
      (∀ k < 4, ∃ x, σ'.running (pids k) = some x ∧ After c s D k (xs k) (sh k) x ∧
        ∀ y ∈ x.mem, y ∈ (xs k).mem ∨ New v y) ∧
      (∀ pid, (∀ k < 4, pid ≠ pids k) → σ'.running pid = σ.running pid) ∧ (∀ y ∈ σ.sigs, y ∈ σ'.sigs) ∧
      (∀ y ∈ σ'.sigs, y ∈ σ.sigs ∨ ∃ st, y.x = .stmt st) ∧ σ'.procs.length = σ.procs.length ∧ σ.net <+: σ'.net ∧
      (c.NoLuck σ → c.NoLuck σ') := by
  obtain ⟨hn, hf, hm⟩ := hS.four
  have ht : s.t = 3 := by simp [Sid.t, hS.committee]
  obtain ⟨st, σ8, s8, hg, r8, o8, g8a, g8b, l8, n8, L8⟩ := dealing_read' hG hr0 hS v hv
  have hcnt := counted_stmts hS v hg
  have hnl := notLucky_stmts' hG hr0 hS v hg
  have hpre : ∀ j ∈ positions4, ∀ z ∈ (procG c s pids xs sh v st j).mem, PreFact z := fun j hj =>
    preFact_procF hS v hj (st j)
  obtain ⟨σ9, s9, G, r9, cG, o9, g9, l9, n9, L9⟩ := decide_round (c := c) (p := fun j => pids (j - 1))
    (y := procG c s pids xs sh v st) s (.deal 1) (.deal s 1 (dealStmts st)) (pids_inj hS) r8 hm (by omega)
    (fun j hj => ⟨_, live_procG hS v st hj⟩) (fun j hj => party_procG hS v st hj)
    (fun j hj => ⟨_, life_procG hS v st hj⟩) (fun j hj => by simp [lg_procG hS v st hj, Log.decision, Entry.dec])
    (fun _ _ _ h => by cases h) (fun j hj e' he' => (hpre j hj _ he').elim)
    (fun q hq => by
      rw [Proc.has, decide_eq_false_iff_not]
      exact fun h => hpre q.1 (mem_pairs4.1 hq).1 _ h)
    (fun q hq => frames_procG hS v st (mem_pairs4.1 hq).1 (mem_pairs4.1 hq).2.1 (Ne.symm (mem_pairs4.1 hq).2.2))
    (fun q hq => by
      rw [Proc.frame, List.find?_eq_none]
      intro pay hp
      obtain ⟨z, hz, hzp⟩ := List.mem_filterMap.1 hp
      have hz' := hpre q.2 (mem_pairs4.1 hq).2.1 z hz
      cases z <;> simp only [reduceCtorEq] at hzp
      split_ifs at hzp
      cases hzp
      cases pay <;> first | exact hz'.elim | simp [Pay.name])
    (fun j hj => by
      rw [Proc.heldDec, List.findSome?_eq_none_iff]
      intro z hz
      have hz' := hpre j hj z hz
      cases z <;> first | rfl | exact hz'.elim)
    (fun s' b sts e => by cases e; exact hnl)
  have hEnd := fun j (hj : j ∈ positions4) => dealtAt_end' hG hr0 hS v hg hj (cG j hj) rfl (by
    have h := r9 j hj
    simp only [State.running, Option.filter_eq_some_iff] at h
    exact h.2)
  have hpid : ∀ j ∈ positions4, [pids 0, pids 1, pids 2, pids 3][j - 1]? = some (pids (j - 1)) := by
    intro j hj
    simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> rfl
  refine ⟨dealStmts st, σ9, s8.trans s9, ⟨by simp [hn], fun j hj => ?_, by rw [hcnt, hm]; simp, hnl, fun d hd => ?_⟩,
    hcnt, rfl, fun k hk => ?_, fun pid h => ?_, fun w hw => by rw [g9]; exact g8a w hw,
    fun w hw => g8b w (by rwa [g9] at hw), l9.trans l8, n8.trans n9, L9 ∘ L8⟩
  · rw [hm] at hj
    exact ⟨_, _, hpid j hj, r9 j hj, (hEnd j hj).1⟩
  · rw [hcnt] at hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hd
    refine ⟨constKeys s v, fun pid x hp hx => ?_, fun l hl hli pid x hp hx => ?_⟩
    · rw [hpid i hi] at hp
      cases hp
      rw [r9 i hi] at hx
      cases hx
      exact (hEnd i hi).2.2.2.trans (dealtAt_procE hS v hi)
    · rw [hm] at hl
      rw [hpid l hl] at hp
      cases hp
      rw [r9 l hl] at hx
      cases hx
      have h := ((hEnd l hl).2.2.1 _ _).trans (goodOn_procE3 hS v hl hi)
      rw [if_neg (Ne.symm hli)] at h
      exact ⟨_, _, h, rfl⟩
  · have hj : k + 1 ∈ positions4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false]; omega
    have hF := procG_fields (c := c) (s := s) (pids := pids) (xs := xs) (sh := sh) v st (k + 1)
    have hE := hEnd _ hj
    have hR := r9 _ hj
    have hlg := lg_procG hS v st hj
    simp only [Nat.add_sub_cancel] at hF hE hR
    refine ⟨_, hR, ⟨hE.1, hF.1.trans (hS.party k hk), hF.2.1, hE.2.1, hlg, hF.2.2.1,
      fun w hw => List.mem_append_right _ (hF.2.2.2 w hw)⟩, fun w hw => ?_⟩
    rcases List.mem_append.1 hw with h | h
    · simp only [List.mem_cons, List.mem_append, echoFacts, toAll, List.mem_map] at h
      rcases h with rfl | h | rfl | ⟨l', -, rfl⟩
      · exact .inr trivial
      · rcases cG _ hj w h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact .inr trivial
      · exact .inr trivial
      · split <;> exact .inr trivial
    · simpa only [Nat.add_sub_cancel] using new_procF hS v hj (st (k + 1)) w h
  · rw [o9 pid (fun j hj => h _ (position_facts j hj).1), o8 pid h]
end
end JoinRun.Kg
end Gyre.Async
