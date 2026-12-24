import Gyre.Async.Proof.Runs.RunGoods

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {σ0 : State ℕ A} {s : Sid ℕ A} {pids : ℕ → ℕ} {xs : ℕ → Proc ℕ A} {sh : ℕ → Share A}

theorem dealtAt_procE (hS : Setting c σ0 s pids xs sh) (v : A) {r l : ℕ} (hl : l ∈ positions4) :
    (procE c s pids xs sh v r l).dealtAt s 1 = some (constKeys s v, hdOf c s l v (sh (l - 1))) := by
  have hl' : l - 1 < 4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl; omega
  unfold Proc.dealtAt
  refine findSome_only (y := .dealt s (constKeys s v) (hdOf c s l v (sh (l - 1))))
    (mem_procE.2 (.inr (.inr (mem_dealtProc.2 (.inl (by simp [dealFacts, hdOf])))))) (by simp) fun z hz b' hb' => ?_
  rcases mem_procE.1 hz with h | h | h
  · obtain ⟨r', -, -, rfl | ⟨_, rfl⟩⟩ := mem_goodsUpTo h <;> simp at hb'
  · rcases (mem_dealAdds hS v hl).1 h with ⟨j, -, -, rfl | rfl⟩ | ⟨_, -, -, rfl⟩ <;> simp at hb'
  · rcases (mem_dealtProc).1 h with h | h | h | h
    · simp only [dealFacts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at h
      rcases h with (rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩ <;> simp_all [hdOf]
    · simp only [helloGots, List.mem_map, List.mem_reverse] at h
      obtain ⟨_, _, rfl⟩ := h
      simp at hb'
    · subst h; simp at hb'
    · rcases hS.clean _ hl' _ h with ⟨t, rfl⟩ | ⟨o, rfl⟩ <;> simp at hb'

theorem lastSaid_procE (hS : Setting c σ0 s pids xs sh) (v : A) {r l : ℕ} (hl : l ∈ positions4) (b : ℕ) :
    (procE c s pids xs sh v r l).lastSaid s b = none := by
  have hl' : l - 1 < 4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl; omega
  unfold Proc.lastSaid
  rw [List.findSome?_eq_none_iff]
  intro z hz
  rcases mem_procE.1 hz with h | h | h
  · obtain ⟨r', -, -, rfl | ⟨_, rfl⟩⟩ := mem_goodsUpTo h <;> rfl
  · rcases (mem_dealAdds hS v hl).1 h with ⟨j, -, -, rfl | rfl⟩ | ⟨_, -, -, rfl⟩ <;> rfl
  · rcases (mem_dealtProc).1 h with h | h | h | h
    · simp only [dealFacts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at h
      rcases h with (rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩ <;> rfl
    · simp only [helloGots, List.mem_map, List.mem_reverse] at h
      obtain ⟨_, _, rfl⟩ := h
      rfl
    · subst h; rfl
    · rcases hS.clean _ hl' _ h with ⟨t, rfl⟩ | ⟨o, rfl⟩ <;> rfl

structure StmtGood (c : Ctx K A ℕ) (s : Sid ℕ A) (sh : ℕ → Share A) (v : A) (l : ℕ) (st : Stmt ℕ A) : Prop where
  sid : st.sid = s
  b : st.b = 1
  position : st.position = l
  life : st.life = (s.life l).getD 0
  good : ∀ i ∈ positions4, ∃ d, st.on i = some ⟨hdOf c s i v (sh (i - 1)), true, d⟩

def stateFacts (s : Sid ℕ A) (l : ℕ) (st : Stmt ℕ A) : List (Fact ℕ A) := .said st :: toAll s l fun _ => .stmt st

def procF (c : Ctx K A ℕ) (s : Sid ℕ A) (pids : ℕ → ℕ) (xs : ℕ → Proc ℕ A) (sh : ℕ → Share A) (v : A) (l : ℕ)
    (st : Stmt ℕ A) : Proc ℕ A :=
  addMem (stateFacts s l st) (procE c s pids xs sh v 3 l)

theorem state_one (hS : Setting c σ0 s pids xs sh) (v : A) {l : ℕ} (hl : l ∈ positions4) {σ : State ℕ A}
    (hx : σ.running (pids (l - 1)) = some (procE c s pids xs sh v 3 l)) :
    ∃ st σ', StmtGood c s sh v l st ∧ c.step Faults.none (.loc (pids (l - 1)) (.deal (.state s 1))) σ = some σ' ∧
      σ'.running (pids (l - 1)) = some (procF c s pids xs sh v l st) ∧
      (∀ pid, pid ≠ pids (l - 1) → σ'.running pid = σ.running pid) ∧
      σ'.sigs = ⟨pids (l - 1), l - 1, .stmt st⟩ :: σ.sigs ∧ σ'.procs.length = σ.procs.length ∧ σ.net <+: σ'.net ∧
      (c.NoLuck σ → c.NoLuck σ') := by
  have hl' : l - 1 < 4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl; omega
  have hdealt : ((procE c s pids xs sh v 3 l).dealtHd s 1).isSome = true := by
    simp [Proc.dealtHd, dealtAt_procE hS v hl]
  have hlog : ((procE c s pids xs sh v 3 l).lg s).decision s (.deal 1) = none := by
    rw [lg_procE hS v hl]
    simp [Log.decision, Entry.dec]
  have hsaid : (procE c s pids xs sh v 3 l).lastSaid s 1 = none := lastSaid_procE hS v hl 1
  have hact := act_state (c := c) (au := c.auth σ) (live_procE hS v hl) hdealt hlog hsaid
    (by rw [(hS.four).1]; norm_num)
  have hparty : (procE c s pids xs sh v 3 l).party = l - 1 := by
    simp [procE, addMem, dealtProc, helloProc, joinedProc, hS.party _ hl']
  refine ⟨_, _, ⟨rfl, rfl, rfl, rfl, fun i hi => ?_⟩, step_loc hx hact, by rw [running_add_self hx]; rfl,
    fun pid h => running_add_other h, by simp [State.add, hparty], by simp [State.add], by simp [State.add],
    fun hL => noLuck_add hx hL (fun y hy => by
      simp only [List.mem_cons, toAll, List.mem_map] at hy
      rcases hy with rfl | ⟨l', _, rfl⟩
      · rfl
      · split <;> rfl)⟩
  have hi' : i - 1 < 4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hi; omega
  have hi1 : 1 + 1 * (i - 1) = i := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hi; omega
  simp only [Stmt.on, Ctx.aboutNow, Sid.positions, (hS.four).1, List.getElem?_map, List.getElem?_range' hi', hi1,
    Option.map_some, Option.join_some, firstHd_procE hS v hl hi, saysGood_procE3 hS v hl hi, Faults.none,
    Bool.false_or]
  exact ⟨_, rfl⟩

def dealStmts (st : ℕ → Stmt ℕ A) : Stmts ℕ A := [(1, st 1), (2, st 2), (3, st 3), (4, st 4)]

theorem countedAt_stmts (hS : Setting c σ0 s pids xs sh) (v : A) {st : ℕ → Stmt ℕ A}
    (hg : ∀ l ∈ positions4, StmtGood c s sh v l (st l)) {i : ℕ} (hi : i ∈ positions4) :
    Ctx.countedAt Faults.none s 1 (dealStmts st) i = some (hdOf c s i v (sh (i - 1))) := by
  obtain ⟨d1, h1⟩ := (hg 1 (by decide)).good i hi
  obtain ⟨d2, h2⟩ := (hg 2 (by decide)).good i hi
  obtain ⟨d3, h3⟩ := (hg 3 (by decide)).good i hi
  obtain ⟨d4, h4⟩ := (hg 4 (by decide)).good i hi
  have hm := (hS.four).2.2
  simp [Ctx.countedAt, dealStmts, h1, h2, h3, h4, Ctx.sayers, hm, Stmt.goodOn, Header.b, Faults.none, Sid.m]

theorem counted_stmts (hS : Setting c σ0 s pids xs sh) (v : A) {st : ℕ → Stmt ℕ A}
    (hg : ∀ l ∈ positions4, StmtGood c s sh v l (st l)) :
    Ctx.counted Faults.none s 1 (dealStmts st) =
      [1, 2, 3, 4].map fun i => (i, hdOf c s i v (sh (i - 1))) := by
  have hm := (hS.four).2.2
  simp [Ctx.counted, hm, countedAt_stmts hS v hg (by decide : (1 : ℕ) ∈ positions4),
    countedAt_stmts hS v hg (by decide : (2 : ℕ) ∈ positions4), countedAt_stmts hS v hg (by decide : (3 : ℕ) ∈ positions4),
    countedAt_stmts hS v hg (by decide : (4 : ℕ) ∈ positions4)]

theorem deal_valid (hS : Setting c σ0 s pids xs sh) (v : A) {st : ℕ → Stmt ℕ A}
    (hg : ∀ l ∈ positions4, StmtGood c s sh v l (st l)) {σ : State ℕ A}
    (hsig : ∀ l ∈ positions4, ∃ y ∈ σ.sigs, y.p = l - 1 ∧ y.x = .stmt (st l)) :
    c.valid Faults.none (c.auth σ) s.hd.sequencer [.opn s] (.deal s 1 (dealStmts st)) = true := by
  obtain ⟨hn, hf, hm⟩ := hS.four
  have hp : ∀ l, s.party l = (⟨[0, 1, 2, 3], 1, 3⟩ : Committee ℕ).party l := fun l => by rw [Sid.party, hS.committee]
  have ht : s.t = 3 := by simp [Sid.t, hS.committee]
  have hok : ∀ l ∈ positions4, Ctx.stmtOk Faults.none (c.auth σ) s 1 l (st l) = true := by
    intro l hl
    have hl' : l - 1 < 4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl; omega
    have hl1 : l - 1 + 1 = l := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl; omega
    have hlife := hS.life _ hl'
    rw [hl1] at hlife
    obtain ⟨y, hy, hyp, hyx⟩ := hsig l hl
    have hau : c.auth σ (l - 1) (.stmt (st l)) = true := by
      simp only [Ctx.auth, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
      exact .inr ⟨y, hy, hyp, hyx⟩
    have hpl : s.party l = some (l - 1) := by
      rw [hp]
      simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> rfl
    simp [Ctx.stmtOk, (hg l hl).sid, (hg l hl).position, (hg l hl).life, (hg l hl).b, hlife, hpl, hau, Faults.none]
  have hc : (Ctx.counted Faults.none s 1 [(1, st 1), (2, st 2), (3, st 3), (4, st 4)]).length = 4 := by
    have := counted_stmts hS v hg
    simp only [dealStmts] at this
    rw [this]
    rfl
  simp [Ctx.valid, Log.isOpen, Log.certified, Log.decision, Entry.dec, Faults.none, memberSet, dealStmts, hm, hc, ht, hok 1 (by decide), hok 2 (by decide), hok 3 (by decide), hok 4 (by decide)]

theorem noLuck_add_deal {σ : State ℕ A} {pid : ℕ} {x : Proc ℕ A} {r : Res ℕ A} (hx : σ.running pid = some x)
    (hL : c.NoLuck σ) (hr : ∀ y ∈ r.facts, loud y = false ∨ ∃ e, y = .echoed e ∧ ∀ s' b sts, e = .deal s' b sts →
      ∀ d ∈ Ctx.counted Faults.none s' b sts, ¬ c.Lucky s' d.1 d.2) : c.NoLuck (σ.add pid x r) := by
  refine ⟨fun s' b sts h => ?_, fun dg h => ?_, fun s' st j pf h => ?_, fun s' st j k Ds pf xs' h => ?_⟩
  · rcases had_add_inv hx h with h | h
    · rcases hr _ h with h' | ⟨e', e, hn⟩
      · simp [loud] at h'
      · cases e; exact hn _ _ _ rfl
    · exact hL.1 s' b sts h
  · rcases had_add_inv hx h with h | h
    · rcases hr _ h with h' | ⟨_, e, _⟩
      · simp [loud] at h'
      · cases e
    · exact hL.2.1 dg h
  · rcases had_add_inv hx h with h | h
    · rcases hr _ h with h' | ⟨_, e, _⟩
      · simp [loud] at h'
      · cases e
    · exact hL.2.2.1 s' st j pf h
  · rcases had_add_inv hx h with h | h
    · rcases hr _ h with h' | ⟨_, e, _⟩
      · simp [loud] at h'
      · cases e
    · exact hL.2.2.2 s' st j k Ds pf xs' h

end JoinRun
end Gyre.Async
