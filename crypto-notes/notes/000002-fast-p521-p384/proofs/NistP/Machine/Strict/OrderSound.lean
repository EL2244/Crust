import NistP.Machine.Strict.Sound
import NistP.Machine.Strict.OrderCheck
/-! # The order of instructions: the proof of the check, from the run of Strict's checker -/
namespace Isa.Strict
open Isa.Core X86
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- The instructions along the checker's path of `k` steps. -/
def pcsAlong (C : Cfg) : Nat → St → List Nat
  | 0, _ => []
  | k + 1, S => S.pc :: (match step C S with | some S' => pcsAlong C k S' | none => [])

theorem runPcs_run (C : Cfg) : ∀ (fuel : Nat) (S Sf : St) (ps : List Nat), runPcs C fuel S = some (Sf, ps) →
    run C fuel S = some Sf
  | 0, S, Sf, ps, h => by simp only [runPcs, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
  | fuel + 1, S, Sf, ps, h => by
    unfold runPcs at h
    unfold run
    by_cases hd : S.done = true
    · rw [if_pos hd] at h ⊢; simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [h.1]
    · rw [if_neg hd] at h ⊢
      cases hs : step C S with
      | none => rw [hs] at h; cases h
      | some S' =>
        rw [hs] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨Sf', ps'⟩, h1, h2⟩ := h
        simp only [Prod.mk.injEq] at h2
        obtain ⟨rfl, -⟩ := h2
        simp only [Option.bind_some]
        exact runPcs_run C fuel S' Sf' ps' h1


theorem runPcs_path (C : Cfg) : ∀ (fuel : Nat) (S Sf : St) (ps : List Nat), runPcs C fuel S = some (Sf, ps) →
    Sf.done = true → iter C ps.length S = some Sf ∧ ps = pcsAlong C ps.length S ∧
      ∀ k, k < ps.length → ∃ Sk, iter C k S = some Sk ∧ Sk.done = false
  | 0, S, Sf, ps, h, _ => by
    simp only [runPcs, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | fuel + 1, S, Sf, ps, h, hd => by
    unfold runPcs at h
    by_cases hS : S.done = true
    · rw [if_pos hS] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    · rw [if_neg hS] at h
      cases hs : step C S with
      | none => rw [hs] at h; cases h
      | some S' =>
        rw [hs] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨Sf', ps'⟩, h1, h2⟩ := h
        simp only [Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        obtain ⟨i1, i2, i3⟩ := runPcs_path C fuel S' Sf' ps' h1 hd
        refine ⟨by simp only [List.length_cons, iter, hs, Option.bind_some]; exact i1, ?_, fun k hk => ?_⟩
        · simp only [List.length_cons, pcsAlong, hs]; rw [← i2]
        · cases k with
          | zero => exact ⟨S, rfl, by simpa using hS⟩
          | succ k =>
            obtain ⟨Sk, e1, e2⟩ := i3 k (by simp at hk; omega)
            exact ⟨Sk, by simp only [iter, hs, Option.bind_some]; exact e1, e2⟩

/-- Along the check's path, the plain run executes the instructions that the check visits. -/
theorem sim_rips {R : Run} {C : Cfg} (RO : R.Ok) (FC : Fits C R) (K : C.Ok R.X) :
    ∀ (k : Nat) (S Sk : St) (P H : State) (w : Watch) (u : Nat → Loc → W) (P' : State) (tr : List Event),
      Inv R C S P H w → iter C k S = some Sk → Fut C R.T Sk → Isa.Core.run R.env k u P = some (P', tr) →
      tr.map Event.rip = (pcsAlong C k S).map (fun pc => R.env.sym (.code pc)) ∧
      ∀ pc ∈ pcsAlong C k S, ∃ i, C.code[pc]? = some i
  | 0, S, Sk, P, H, w, u, P', tr, I, hi, _, hr => by
    simp only [Isa.Core.run, Option.some.injEq, Prod.mk.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr
    simp [pcsAlong]
  | k + 1, S, Sk, P, H, w, u, P', tr, I, hi, hF, hr => by
    simp only [iter, Option.bind_eq_some_iff] at hi
    obtain ⟨S1, e1, e2⟩ := hi
    cases hps : Isa.Core.step R.env (u 0) P with
    | none => simp only [Isa.Core.run, hps] at hr; cases hr
    | some q =>
      obtain ⟨P1, e⟩ := q
      cases hrs : Isa.Core.run R.env k (fun t => u (t + 1)) P1 with
      | none => simp only [Isa.Core.run, hps, hrs] at hr; cases hr
      | some q2 =>
        obtain ⟨P'', es⟩ := q2
        simp only [Isa.Core.run, hps, hrs, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨m, Sf, hm, hT⟩ := hF
        have hmf : iter C (k + m) S1 = some Sf := iter_add C k m S1 Sk Sf e2 hm
        have hT1 := fut_marks hmf hT
        have hmk : S1.wrote = true → S.wrote = false → ∀ y, R.mark y ≤ S.t + 1 := by
          intro hw _
          apply mark_le
          intro i a o ha hin
          rw [fut_frozen hmf hT hw i a o (by rw [FC.g]; exact ha) hin]
          have := (step_marks e1).2.2.2.2 I.mle i o
          rw [(step_marks e1).1] at this; exact this
        obtain ⟨H1, w1, -, I1⟩ := step_sound RO FC K I e1 hT1 hmk hps
        obtain ⟨r1, r2⟩ := sim_rips RO FC K k S1 Sk P1 H1 w1 (fun t => u (t + 1)) P'' es I1 e2 ⟨m, Sf, hm, hT⟩ hrs
        obtain ⟨i, μ, sp, r, hc, -, -, hnd, -⟩ := step_spec e1
        have hrip : e.rip = R.env.sym (.code S.pc) := by rw [event_rip hps]; exact (I.live hnd).1
        refine ⟨?_, ?_⟩
        · simp only [List.map_cons, pcsAlong, e1, r1, hrip]
        · intro pc hpc
          simp only [pcsAlong, e1, List.mem_cons] at hpc
          rcases hpc with rfl | h
          · exact ⟨i, hc⟩
          · exact r2 pc h

theorem instrs_of {R : Run} {C : Cfg} (FC : Fits C R) {tr : List Event} {ps : List Nat}
    (h1 : tr.map Event.rip = ps.map (fun pc => R.env.sym (.code pc))) (h2 : ∀ pc ∈ ps, ∃ i, C.code[pc]? = some i) :
    instrsOf R.env tr = ps.filterMap (C.code[·]?) := by
  induction ps generalizing tr with
  | nil => simp at h1; subst h1; rfl
  | cons pc ps ih =>
    cases tr with
    | nil => simp at h1
    | cons e tr =>
      simp only [List.map_cons, List.cons.injEq] at h1
      obtain ⟨i, hi⟩ := h2 pc (List.mem_cons_self ..)
      have hc : R.p.code[pc]? = some i := by rw [FC.code] at hi; simpa using hi
      have hL := FC.loaded pc i hc
      simp only [instrsOf, List.filterMap_cons, h1.1, hL, Option.map_some, hi] at ih ⊢
      rw [ih h1.2 (fun q hq => h2 q (List.mem_cons_of_mem _ hq))]


theorem ordered_of_check {isF : Instr → Bool} {env : Env} {p : Program} {g : Sig}
    {spec : List (List Byte) → W → List (List Byte) → Prop} (hl : Loaded env p) (hS : SysV env p g spec) {m fuel : Nat}
    {loads : Bool} (hc : checkOrder isF p g m fuel loads = true) : Ordered isF env p g spec loads := by
  obtain ⟨trace, regs, stack, hsv⟩ := hS
  refine ⟨trace, regs, stack, hsv, fun s hP hret => ?_⟩
  have u : Nat → Loc → W := fun _ _ => 0
  let a : Writes := fun _ _ => none
  unfold checkOrder at hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨⟨hm16, hm0⟩, h6⟩, hst⟩, hall⟩ := hc
  obtain ⟨r, hr⟩ : ∃ r, r = (g.floor s.reg).toNat % m := ⟨_, rfl⟩
  have hroom := hP.stackRoom
  have hF : (g.floor s.reg).toNat + g.stack = (s.reg Isa.rsp).toNat := by
    show (s.reg Isa.rsp - BitVec.ofNat 64 g.stack).toNat + g.stack = _
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.stack < 2 ^ 64)]; omega
  have h16 : (r + g.stack) % 16 = 8 := by
    have d : 16 ∣ m := Nat.dvd_of_mod_eq_zero hm16
    rw [hr, Nat.add_mod, Nat.mod_mod_of_dvd _ d, ← Nat.add_mod, hF]; exact hP.align
  have hca := (hall r (by rw [hr]; exact Nat.mod_lt _ hm0)).resolve_left (by omega)
  unfold checkOrderAt at hca
  obtain ⟨C, hC⟩ : ∃ C, C = Cfg.of p g m r := ⟨_, rfl⟩
  rw [← hC] at hca
  dsimp only at hca
  have hCg : C.g = g := by rw [hC]; rfl
  rw [← hCg] at hca
  cases hrun : runPcs C fuel (C.start C.g.entry) with
  | none => rw [hrun] at hca; cases hca
  | some q =>
    obtain ⟨Sf, ps⟩ := q
    rw [hrun] at hca
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hca
    obtain ⟨⟨hfin, hfo⟩, hlo⟩ := hca
    obtain ⟨fd, fc, fw, fr, fs⟩ := final_facts hfin
    obtain ⟨hN, hps, hpre⟩ := runPcs_path C fuel _ Sf ps hrun fd
    obtain ⟨N, hNdef⟩ : ∃ N, N = ps.length := ⟨_, rfl⟩
    rw [← hNdef] at hN hpre hps
    obtain ⟨R, hR⟩ : ∃ R : Run, R = ⟨env, p, g, s, a, Sf.marks⟩ := ⟨_, rfl⟩
    subst hR
    have RO := run_ok hP hret a Sf.marks
    have FC : Fits C ⟨env, p, g, s, a, Sf.marks⟩ := by rw [hC]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl⟩
    have K := cfg_ok RO FC (by rw [hC]; exact hr.symm)
    have hm' : (⟨env, p, g, s, a, Sf.marks⟩ : Run).m = s.mem := by
      funext x; unfold Run.m; exact seen_const _ (k := _) (fun τ _ h => h.2 rfl) _ (Nat.le_refl _)
    have hP0 := pre_m RO hP
    have cs := call_sound RO FC K hP hst hN hpre rfl u
    obtain ⟨n, s', hr1, hpost, hspec, hsafe, hclr⟩ := hsv _ u hP0
    have hNn := cs.1 n s' _ hr1 hpost
    -- the same call with another return address and no writes of others
    obtain ⟨m0, hm0⟩ : ∃ m0 : Mem, m0 = (⟨env, p, g, s, a, Sf.marks⟩ : Run).m := ⟨_, rfl⟩
    obtain ⟨s2, hs2⟩ : ∃ s2 : State, s2 = { s with mem := fun x => if x = s.reg Isa.rsp then m0 x + 1 else m0 x } := ⟨_, rfl⟩
    have hP2 : g.Pre env p s2 := by
      rw [hs2]
      refine ⟨hP0.rip, hP0.align, hP0.mxcsr, hP0.stackRoom, fun j d hd => ?_, hP0.args⟩
      obtain ⟨d1, d2, d3, d4, d5⟩ := hP0.data j d hd
      refine ⟨d1, d2, fun o ho => ?_, d4, d5⟩
      have d2' : (env.sym (.data j)).toNat + d.size ≤ 2 ^ 64 := d2
      have hne : env.sym (.data j) + BitVec.ofNat 64 o ≠ s.reg Isa.rsp := by
        intro he
        have ht : (env.sym (.data j) + BitVec.ofNat 64 o).toNat = (env.sym (.data j)).toNat + o := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o < 2 ^ 64)]; omega
        apply hret (env.sym (.data j) + BitVec.ofNat 64 o) (by rw [he]; unfold Within; omega)
        exact ⟨j, d, hd, by unfold Within; omega⟩
      show (if _ = _ then _ else _) = _
      rw [if_neg hne, hm0]; exact d3 o ho
    have hret2 : ∀ x, Within x (s2.reg Isa.rsp) 8 → ¬ InData env p x := by rw [hs2]; exact hret
    have RO2 := run_ok hP2 hret2 (fun _ _ => none) Sf.marks
    have FC2 : Fits C ⟨env, p, g, s2, fun _ _ => none, Sf.marks⟩ := by rw [hC]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl⟩
    have hfl : g.floor s2.reg = g.floor s.reg := by rw [hs2]
    have K2 := cfg_ok RO2 FC2 (by rw [hC]; show (g.floor s2.reg).toNat % m = r; rw [hfl]; exact hr.symm)
    have hm2 : (⟨env, p, g, s2, fun _ _ => none, Sf.marks⟩ : Run).m = s2.mem := by
      funext x
      unfold Run.m
      exact seen_const _ (k := _) (fun τ _ h => h.2 rfl) _ (Nat.le_refl _)
    have cs2 := call_sound RO2 FC2 K2 hP2 hst hN hpre rfl u
    rw [hm2] at cs2
    have hs2' : ({ s2 with mem := s2.mem } : State) = s2 := rfl
    rw [hs2'] at cs2
    obtain ⟨n2, s2', hr2, hpost2, -⟩ := hsv s2 u hP2
    have hreg2 : s2.reg = s.reg := by rw [hs2]
    rw [hreg2] at hr2
    -- both calls have the same trace, so the same length
    have hl1 := run_length' hr1
    have hl2 := run_length' hr2
    have hnn : n2 = n := by rw [← hl1, ← hl2]
    subst hnn
    have hNn2 := cs2.1 _ _ _ hr2 hpost2
    -- the trace cannot go on past the return
    have heq : n2 = N := by
      apply Nat.le_antisymm _ hNn
      apply Nat.le_of_not_lt
      intro hlt
      obtain ⟨sN, e1, r1, t1, rip1⟩ := run_next N hlt hr1
      obtain ⟨sN2, e2, r2, t2, rip2⟩ := run_next N hlt hr2
      obtain ⟨h1, w1, _, I1⟩ := cs.2 sN _ r1
      obtain ⟨h2, w2, _, I2⟩ := cs2.2 sN2 _ r2
      have f1 := (I1.fin fd).1
      have f2 := (I2.fin fd).1
      rw [t1] at t2
      cases t2
      rw [f1] at rip1; rw [f2] at rip2
      have rip3 := rip1.symm.trans rip2
      -- the two return addresses differ in their lowest byte
      have hb := congrArg (fun w => byteOf [w] 0) rip3
      simp only [Run.X, word_byte0] at hb
      rw [hs2] at hb
      simp only [if_true] at hb
      have hm : m0 (s.reg Isa.rsp) = s.mem (s.reg Isa.rsp) := by
        rw [hm0]; apply m_closed
        intro hsh; apply hsh.1
        unfold Run.OnStk Within
        have := RO.hrsp
        have e4 : (s.reg Isa.rsp).toNat = (⟨env, p, g, s, a, Sf.marks⟩ : Run).F.toNat + g.stack := by
            rw [this]; exact Run.at_toNat _ RO (by omega)
        show (⟨env, p, g, s, a, Sf.marks⟩ : Run).F.toNat ≤ (s.reg Isa.rsp).toNat ∧
          (s.reg Isa.rsp).toNat < (⟨env, p, g, s, a, Sf.marks⟩ : Run).F.toNat + (g.stack + 8)
        omega
      rw [hm] at hb
      exact absurd hb.symm (by bv_omega)
    subst heq
    obtain ⟨h, w, -, I⟩ := cs.2 s' _ hr1
    have hT0 : C.once = false → ∀ i o, ((Sf.marks).getD i #[]).getD o 0 = 0 := fun h i o => by
      rw [← fut_once h hN rfl]; exact start_marks C i o
    have I0 := start_inv (R := ⟨env, p, g, s, a, Sf.marks⟩) RO FC hP hT0 hst
    obtain ⟨r1, r2⟩ := sim_rips RO FC K _ _ Sf _ _ _ u s' _ I0 hN ⟨0, Sf, rfl, rfl⟩ hr1
    have hi := instrs_of FC r1 r2
    rw [← hps] at hi
    have htr : trace (g.addrs s.reg) = trace (g.addrs ({ s with mem := (⟨env, p, g, s, a, Sf.marks⟩ : Run).m } : State).reg) := rfl
    rw [htr]
    refine ⟨?_, fun hl' => ?_⟩
    · unfold FencesOrdered; rw [show env = (⟨env, p, g, s, a, Sf.marks⟩ : Run).env from rfl, hi]; exact hfo
    · unfold LoadsFenced; rw [show env = (⟨env, p, g, s, a, Sf.marks⟩ : Run).env from rfl, hi]
      rcases hlo with h | h
      · rw [hl'] at h; cases h
      · exact h


theorem check_of_checkOrder {isF : Instr → Bool} {p : Program} {g : Sig} {m fuel : Nat} {loads : Bool}
    (h : checkOrder isF p g m fuel loads = true) : check p g m fuel = true := by
  unfold checkOrder at h
  unfold check
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h ⊢
  refine ⟨h.1, fun r hr => ?_⟩
  rcases h.2 r hr with h1 | h1
  · exact .inl h1
  · right
    unfold checkOrderAt at h1
    unfold checkAt
    dsimp only at h1 ⊢
    cases hr2 : runPcs (Cfg.of p g m r) fuel ((Cfg.of p g m r).start g.entry) with
    | none => rw [hr2] at h1; cases h1
    | some q =>
      obtain ⟨S, ps⟩ := q
      rw [hr2] at h1
      simp only [Bool.and_eq_true] at h1
      rw [runPcs_run _ _ _ _ _ hr2]
      exact h1.1.1

end Isa.Strict
