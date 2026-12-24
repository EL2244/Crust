import NistP.Machine.Strict.OnceSound
/-! # The check proves `Strict` -/
namespace Isa.Strict
open Isa.Core X86
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## The run of the check -/

theorem run_path (C : Cfg) : ∀ (fuel : Nat) (S Sf : St), run C fuel S = some Sf → Sf.done = true → S.done = false →
    ∃ N, iter C N S = some Sf ∧ ∀ k, k < N → ∃ Sk, iter C k S = some Sk ∧ Sk.done = false
  | 0, S, Sf, h, hd, hn => by simp only [run, Option.some.injEq] at h; subst h; rw [hd] at hn; cases hn
  | fuel + 1, S, Sf, h, hd, hn => by
    simp only [run, hn, Bool.false_eq_true, if_false, Option.bind_eq_some_iff] at h
    obtain ⟨S1, e1, e2⟩ := h
    by_cases h1 : S1.done = true
    · -- the run stops at S1
      have : Sf = S1 := by
        cases fuel with
        | zero => simp only [run, Option.some.injEq] at e2; exact e2.symm
        | succ f => simp only [run, h1, if_true, Option.some.injEq] at e2; exact e2.symm
      subst this
      refine ⟨1, by simp [iter, e1], fun k hk => ⟨S, by rw [show k = 0 by omega]; rfl, hn⟩⟩
    · obtain ⟨N, h2, h3⟩ := run_path C fuel S1 Sf e2 hd (by simpa using h1)
      refine ⟨N + 1, by simp only [iter, e1, Option.bind_some]; exact h2, fun k hk => ?_⟩
      cases k with
      | zero => exact ⟨S, rfl, hn⟩
      | succ k =>
        obtain ⟨Sk, e3, e4⟩ := h3 k (by omega)
        exact ⟨Sk, by simp only [iter, e1, Option.bind_some]; exact e3, e4⟩

theorem iter_split (C : Cfg) : ∀ (a b : Nat) (S Y : St), iter C (a + b) S = some Y →
    ∃ X, iter C a S = some X ∧ iter C b X = some Y
  | 0, b, S, Y, h => ⟨S, rfl, by simpa using h⟩
  | a + 1, b, S, Y, h => by
    rw [show a + 1 + b = (a + b) + 1 by omega] at h
    simp only [iter, Option.bind_eq_some_iff] at h
    obtain ⟨S1, e1, e2⟩ := h
    obtain ⟨X, h1, h2⟩ := iter_split C a b S1 Y e2
    exact ⟨X, by simp only [iter, e1, Option.bind_some]; exact h1, h2⟩


/-! ## The start -/

theorem run_ok {env : Env} {p : Program} {g : Sig} {s : State} (hP : g.Pre env p s)
    (hret : ∀ x, Within x (s.reg rsp) 8 → ¬ InData env p x) (a : Writes) (T : Array (Array Nat)) :
    (Run.mk env p g s a T).Ok := by
  have h1 := hP.stackRoom
  have hF : (Run.mk env p g s a T).F.toNat = (s.reg rsp).toNat - g.stack := by
    show (s.reg rsp - BitVec.ofNat 64 g.stack).toNat = _
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.stack < 2 ^ 64)]; omega
  refine ⟨?_, ?_, fun i a ha => ?_, fun j d hd => ?_, fun i j a b ha hb hij hout hb' => ?_, hret⟩
  · show (Run.mk env p g s a T).F.toNat + g.stack + 8 ≤ 2 ^ 64
    rw [hF]; omega
  · apply BitVec.eq_of_toNat_eq
    show (s.reg rsp).toNat = (s.reg rsp - BitVec.ofNat 64 g.stack + BitVec.ofNat 64 g.stack).toNat
    rw [BitVec.sub_add_cancel]
  · obtain ⟨e1, e2, -⟩ := hP.args i a ha; exact ⟨e1, e2⟩
  · obtain ⟨-, e1, -, e2, e3⟩ := hP.data j d hd; exact ⟨e1, e2, e3⟩
  · exact (hP.args i a ha).2.2 j b hb hij hout hb'

theorem getReg_set!' (regs : Array V) (l l' : Loc) (v : V) :
    getReg (regs.set! l v) l' = if l = l' ∧ l' < regs.size then v else getReg regs l' := by
  unfold getReg; rw [getD_set!]

theorem RegsR.set {X : Ctx} {regs : Array V} {r : Loc → W} (h : RegsR X regs r r) {l : Loc} {v : V}
    (hv : V.R X v (r l) (r l)) : RegsR X (regs.set! l v) r r := by
  intro l'
  rw [getReg_set!']
  split
  · rename_i e; rw [← e.1]; exact hv
  · exact h l'

theorem regsR_replicate (X : Ctx) (n : Nat) (r : Loc → W) : RegsR X (Array.replicate n V.same) r r := by
  intro l; unfold getReg; rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl

theorem start_regs {R : Run} {C : Cfg} (RO : R.Ok) (FC : Fits C R) (hP : R.g.Pre R.env R.p R.s) :
    RegsR R.X (C.start R.g.entry).regs R.s.reg R.s.reg ∧ (C.start R.g.entry).regs.size = Loc.count := by
  have hg := FC.g
  unfold Cfg.start
  simp only [hg]
  generalize Loc.count = N
  have base : RegsR R.X ((Array.replicate N V.same).set! Isa.rsp (.p .stk (BitVec.ofNat 64 R.g.stack))) R.s.reg R.s.reg :=
    RegsR.set (regsR_replicate _ _ _) ⟨RO.hrsp, rfl⟩
  have args : ∀ n, RegsR R.X ((List.range n).foldl (fun a i => a.set! (argReg i) (.p (.arg i) 0))
      ((Array.replicate N V.same).set! Isa.rsp (.p .stk (BitVec.ofNat 64 R.g.stack)))) R.s.reg R.s.reg := by
    intro n
    induction n with
    | zero => exact base
    | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      exact ih.set (v := .p (.arg n) 0) ⟨(BitVec.add_zero _).symm, rfl⟩
  have sz : ∀ n, ((List.range n).foldl (fun a i => a.set! (argReg i) (.p (.arg i) 0))
      ((Array.replicate N V.same).set! Isa.rsp (.p .stk (BitVec.ofNat 64 R.g.stack)))).size = N := by
    intro n
    induction n with
    | zero => simp only [List.range_zero, List.foldl_nil, Array.size_set!, Array.size_replicate]
    | succ n ih => rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil, Array.size_set!, ih]
  cases hmx : R.g.mx with
  | none => exact ⟨args _, sz _⟩
  | some v =>
    exact ⟨(args _).set ⟨(hP.mxcsr.2 v hmx).1, (hP.mxcsr.2 v hmx).1⟩, by simp only [Array.size_set!, sz]⟩


theorem argReg_ne_rsp (i : Nat) : argReg i ≠ Isa.rsp := by
  unfold argReg Isa.rsp
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | n + 6 => simp [List.getD_eq_getElem?_getD]

theorem start_sp {C : Cfg} (h : C.g.stack < 2 ^ 64) : (C.start C.g.entry).sp = some C.g.stack := by
  unfold Cfg.start St.sp
  have hN : Isa.rsp < Loc.count := by decide
  generalize Loc.count = N at hN ⊢
  have e1 : ∀ n, getReg ((List.range n).foldl (fun a i => a.set! (argReg i) (.p (.arg i) 0))
      ((Array.replicate N V.same).set! Isa.rsp (.p .stk (BitVec.ofNat 64 C.g.stack)))) Isa.rsp =
      getReg ((Array.replicate N V.same).set! Isa.rsp (.p .stk (BitVec.ofNat 64 C.g.stack))) Isa.rsp := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
      rw [getReg_set!', if_neg (fun h => argReg_ne_rsp n h.1), ih]
  have e2 : getReg ((Array.replicate N V.same).set! Isa.rsp (.p .stk (BitVec.ofNat 64 C.g.stack))) Isa.rsp =
      if Isa.rsp < N then .p .stk (BitVec.ofNat 64 C.g.stack) else .same := by
    rw [getReg_set!']
    by_cases hl : Isa.rsp < N
    · rw [if_pos ⟨rfl, by simpa using hl⟩, if_pos hl]
    · rw [if_neg (fun h => hl (by simpa using h.2)), if_neg hl]
      unfold getReg; rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, if_neg (by simpa using hl)]; rfl
  have e3 : getReg ((List.range C.g.args.length).foldl (fun a i => a.set! (argReg i) (.p (.arg i) 0))
      ((Array.replicate N V.same).set! Isa.rsp (.p .stk (BitVec.ofNat 64 C.g.stack)))) Isa.rsp =
      .p .stk (BitVec.ofNat 64 C.g.stack) := by rw [e1, e2, if_pos hN]
  have hof : (BitVec.ofNat 64 C.g.stack).toNat = C.g.stack := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  cases hmx : C.g.mx with
  | none => simp only [hmx, e3, hof]
  | some v =>
    simp only [hmx]
    rw [getReg_set!', if_neg (fun h => by cases h.1), e3]
    simp only [hof]


theorem start_stk (C : Cfg) (o : Nat) :
    (C.start C.g.entry).stk.getD o .junk =
      if o < C.g.stack then (if o + redZone < C.g.stack then .stale else .same)
      else if o < C.g.stack + 8 then .part .ret 0 (o - C.g.stack) else .junk := by
  simp only [Cfg.start]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_append]
  by_cases h1 : o < C.g.stack
  · simp [h1]
  · by_cases h2 : o < C.g.stack + 8
    · simp [h1, h2]; rw [List.getElem?_range (by omega)]; simp
    · simp [h1, h2]; rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem start_fields (C : Cfg) :
    (C.start C.g.entry).pc = C.g.entry ∧ (C.start C.g.entry).t = 0 ∧ (C.start C.g.entry).wrote = !C.once ∧
    (C.start C.g.entry).calls = [] ∧ (C.start C.g.entry).low = C.g.stack ∧ (C.start C.g.entry).wide = false ∧
    (C.start C.g.entry).flags = false ∧ (C.start C.g.entry).done = false ∧
    (C.start C.g.entry).marks = C.g.args.toArray.map (fun a => Array.replicate a.size 0) ∧
    (C.start C.g.entry).stk.size = C.g.stack + 8 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [Cfg.start]⟩

theorem word_eight (m : Mem) (a : W) : m.word a 8 0 = BitVec.ofNat 64 (m.readNat a 8) := by
  simp [Mem.word]

theorem start_marks (C : Cfg) (i o : Nat) : ((C.start C.g.entry).marks.getD i #[]).getD o 0 = 0 := by
  rw [(start_fields C).2.2.2.2.2.2.2.2.1]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, List.getElem?_toArray]
  cases C.g.args[i]? with
  | none => simp
  | some a => simp [Array.getElem?_replicate]; split <;> rfl

theorem m_closed {R : Run} {x : W} (h : ¬ R.Sh x) : R.m x = R.s.mem x := by
  unfold Run.m
  exact seen_const R (k := R.mark x) (fun τ _ hh => h hh.1) _ (Nat.le_refl _)

theorem start_inv {R : Run} {C : Cfg} (RO : R.Ok) (FC : Fits C R) (hP : R.g.Pre R.env R.p R.s)
    (hT0 : C.once = false → ∀ i o, (R.T.getD i #[]).getD o 0 = 0) (hst : R.g.stack < 2 ^ 32) :
    Inv R C (C.start C.g.entry) { R.s with mem := R.m } R.s (Watch.start R.s) := by
  have hg := FC.g
  have room := RO.room
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := start_fields C
  obtain ⟨hregs, hsize⟩ := start_regs RO FC hP
  rw [← hg] at hregs hsize
  have hret : R.X.ret = R.s.mem.word (R.s.reg Isa.rsp) 8 0 := rfl
  -- the plain memory at the call
  have mclosed : ∀ x, ¬ R.Sh x → R.m x = R.s.mem x := fun x h => m_closed h
  have monce : C.once = false → ∀ x, R.m x = R.s.mem x := by
    intro hon x
    unfold Run.m
    have : R.mark x = 0 := Nat.le_zero.1 (mark_le (fun i a o _ _ => by rw [hT0 hon]; exact Nat.le_refl 0) x)
    rw [this]; rfl
  refine ⟨hsize, hregs, ⟨by rw [f10, hg], fun o ho => ?_, fun hw x hx => ?_, fun hw x hx => ?_, fun j d hd o ho => ?_⟩,
    fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- cells of the stack
    rw [start_stk, hg]
    have hon : ¬ R.Sh (R.at_ o) := fun h => h.1 (R.onStk_at RO ho)
    show Cell.R R.X _ (R.m (R.at_ o)) (R.s.mem (R.at_ o)) False
    rw [mclosed _ hon]
    by_cases h1 : o < R.g.stack
    · rw [if_pos h1]; split
      · exact fun _ => rfl
      · exact rfl
    · rw [if_neg h1, if_pos ho]
      refine ⟨?_, rfl⟩
      show R.s.mem (R.at_ o) = byteOf [R.X.ret + 0] (o - R.g.stack)
      have ez : R.X.ret + (0 : W) = R.X.ret := by simp
      rw [ez, hret, RO.hrsp]
      have e1 : R.at_ o = R.at_ R.g.stack + BitVec.ofNat 64 (o - R.g.stack) := by
        unfold Run.at_; rw [Abi.add_ofNat, show R.g.stack + (o - R.g.stack) = o by omega]
      rw [e1, word_eight, byte_of_word _ _ _ (by omega)]
  · -- outside the stack before the first store to an output
    rw [f3] at hw
    refine ⟨?_, rfl, ?_⟩
    · rw [f2]; rfl
    · rw [f2]; exact ⟨fun h => h.elim, fun ⟨τ, hτ, _⟩ => absurd hτ (Nat.not_lt_zero _)⟩
  · rw [f3] at hw
    have hon : C.once = false := by simpa using hw
    exact ⟨fun _ => (monce hon x).symm, fun h => h.elim⟩
  · obtain ⟨n1, n2⟩ := data_outside RO hd ho
    show R.m _ = _
    rw [mclosed _ n2]
    exact (hP.data j d hd).2.2.1 o ho
  · rw [start_stk, hg, if_neg (by omega), if_pos (by omega), show R.g.stack + j - R.g.stack = j by omega]
  · rw [f8]; rfl
  · rw [f5, hg]
    show (R.s.reg Isa.rsp).toNat = _
    rw [RO.hrsp, R.at_toNat RO (by omega)]
  · rw [f5, hg]; exact Nat.le_refl _
  · rw [f6]; rfl
  · rw [f7]; rfl
  · intro hon; rw [f3, hon]; rfl
  · intro i a ha
    rw [f9]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, List.getElem?_toArray, Array.size_map, List.size_toArray]
    rw [hg, ha]
    simp only [Option.map_some, Option.getD_some, Array.size_replicate, and_true]
    exact (List.getElem?_eq_some_iff.1 ha).1
  · intro i o; rw [start_marks, f2]; exact Nat.le_refl 0
  · intro _
    refine ⟨?_, rfl, R.g.stack, ?_, Nat.le_refl _, fun o ho => ?_⟩
    · rw [f1, hg]; exact hP.rip
    · rw [← hg]; exact start_sp (by rw [hg]; omega)
    · rw [start_stk, hg, if_pos (by unfold redZone at ho; omega), if_pos ho]; rfl
  · intro h; rw [f8] at h; cases h


/-! ## Runs of the machine -/

theorem run_split (env : Env) : ∀ (a b : Nat) (u : Nat → Loc → W) (s s' : State) (tr : List Event),
    Isa.Core.run env (a + b) u s = some (s', tr) →
    ∃ s1 t1 t2, Isa.Core.run env a u s = some (s1, t1) ∧ Isa.Core.run env b (fun t => u (t + a)) s1 = some (s', t2) ∧ tr = t1 ++ t2
  | 0, b, u, s, s', tr, h => ⟨s, [], tr, rfl, by simpa using h, rfl⟩
  | a + 1, b, u, s, s', tr, h => by
    rw [show a + 1 + b = (a + b) + 1 by omega] at h
    cases hs : Isa.Core.step env (u 0) s with
    | none => simp only [Isa.Core.run, hs] at h; cases h
    | some q =>
      obtain ⟨s0, e⟩ := q
      cases hr : Isa.Core.run env (a + b) (fun t => u (t + 1)) s0 with
      | none => simp only [Isa.Core.run, hs, hr] at h; cases h
      | some q2 =>
        obtain ⟨s2, es⟩ := q2
        simp only [Isa.Core.run, hs, hr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨s1, t1, t2, h1, h2, rfl⟩ := run_split env a b (fun t => u (t + 1)) s0 s2 es hr
        refine ⟨s1, e :: t1, t2, (by simp [Isa.Core.run, hs, h1]), ?_, rfl⟩
        have : (fun t => u (t + (a + 1))) = (fun t => (fun t => u (t + 1)) (t + a)) := by
          funext t; show u (t + (a + 1)) = u (t + a + 1); rw [Nat.add_assoc]
        rw [this]; exact h2

theorem event_rip {env : Env} {u : Loc → W} {s s' : State} {e : Event} (h : Isa.Core.step env u s = some (s', e)) : e.rip = s.rip := by
  unfold Isa.Core.step at h
  split at h
  · cases h
  · split at h
    · cases h
    · rw [Sym.micro_step_eq] at h
      dsimp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        cases ‹Micro›.acc <;> rfl
      · cases h

theorem run_length' {env : Env} : ∀ {n : Nat} {u : Nat → Loc → W} {s s' : State} {t : List Event},
    Isa.Core.run env n u s = some (s', t) → t.length = n
  | 0, u, s, s', t, h => by simp only [Isa.Core.run, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; rfl
  | n + 1, u, s, s', t, h => by
    cases hs : Isa.Core.step env (u 0) s with
    | none => simp only [Isa.Core.run, hs] at h; cases h
    | some q =>
      obtain ⟨s0, e⟩ := q
      cases hr : Isa.Core.run env n (fun t => u (t + 1)) s0 with
      | none => simp only [Isa.Core.run, hs, hr] at h; cases h
      | some q2 =>
        obtain ⟨s2, es⟩ := q2
        simp only [Isa.Core.run, hs, hr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp [run_length' hr]

theorem run_next {env : Env} {n : Nat} {u : Nat → Loc → W} {s s' : State} {tr : List Event} (N : Nat) (hn : N < n)
    (h : Isa.Core.run env n u s = some (s', tr)) : ∃ sN e, Isa.Core.run env N u s = some (sN, tr.take N) ∧ tr[N]? = some e ∧ e.rip = sN.rip := by
  obtain ⟨s1, t1, t2, h1, h2, rfl⟩ := run_split env N (n - N) u s s' tr (by rw [show N + (n - N) = n by omega]; exact h)
  have hl := run_length' h1
  obtain ⟨k, hk⟩ : ∃ k, n - N = k + 1 := ⟨n - N - 1, by omega⟩
  rw [hk] at h2
  cases hs : Isa.Core.step env (u (0 + N)) s1 with
  | none => simp only [Isa.Core.run, hs] at h2; cases h2
  | some q =>
    obtain ⟨s2, e⟩ := q
    cases hr : Isa.Core.run env k (fun t => u (t + 1 + N)) s2 with
    | none => simp only [Isa.Core.run, hs, hr] at h2; cases h2
    | some q2 =>
      obtain ⟨s3, es⟩ := q2
      simp only [Isa.Core.run, hs, hr, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨-, rfl⟩ := h2
      refine ⟨s1, e, by rw [List.take_left' hl]; exact h1, ?_, event_rip hs⟩
      rw [List.getElem?_append_right (by omega), hl, Nat.sub_self]; rfl

theorem seen_cases (R : Run) (x : W) : ∀ v, R.seen v x = R.s.mem x ∨ (R.Sh x ∧ ∃ τ, τ < v ∧ R.a τ x = some (R.seen v x))
  | 0 => .inl rfl
  | v + 1 => by
    rw [seen_succ]
    by_cases h : R.Sh x ∧ R.a v x ≠ none
    · rw [if_pos h]
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h.2
      exact .inr ⟨h.1, v, by omega, by rw [hb]; rfl⟩
    · rw [if_neg h]
      rcases seen_cases R x v with e | ⟨hs, τ, hτ, e⟩
      · exact .inl e
      · exact .inr ⟨hs, τ, by omega, e⟩


/-! ## One call -/

theorem cfg_ok {R : Run} {C : Cfg} (RO : R.Ok) (FC : Fits C R) (hr : R.F.toNat % C.m = C.r) : C.Ok R.X := by
  refine ⟨fun b o h => ?_, hr⟩
  have room := RO.room
  cases b with
  | stk =>
    simp only [Cfg.within, FC.g, decide_eq_true_eq] at h
    show R.F.toNat + o.toNat < 2 ^ 64
    omega
  | arg i =>
    simp only [Cfg.within, FC.g, decide_eq_true_eq] at h
    cases ha : R.g.args[i]? with
    | none => rw [ha] at h; cases h
    | some a =>
      rw [ha] at h; simp only [decide_eq_true_eq] at h
      have := (RO.args i a ha).1
      show (R.s.reg (argReg i)).toNat + o.toNat < 2 ^ 64
      omega
  | dat j =>
    simp only [Cfg.within] at h
    rw [data_fits FC] at h
    cases hd : R.p.data[j]? with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h; simp only [decide_eq_true_eq] at h
      have := (RO.data j d hd).1
      show (R.env.sym (.data j)).toNat + o.toNat < 2 ^ 64
      omega
  | code i => simp [Cfg.within] at h
  | ret => simp [Cfg.within] at h

theorem pre_m {R : Run} (RO : R.Ok) (hP : R.g.Pre R.env R.p R.s) : R.g.Pre R.env R.p { R.s with mem := R.m } := by
  refine ⟨hP.rip, hP.align, hP.mxcsr, hP.stackRoom, fun j d hd => ?_, hP.args⟩
  obtain ⟨d1, d2, d3, d4, d5⟩ := hP.data j d hd
  refine ⟨d1, d2, fun o ho => ?_, d4, d5⟩
  show R.m _ = _
  rw [m_closed (data_outside RO hd ho).2]; exact d3 o ho

/-- What a call does, if the check went through on its path. -/
theorem call_sound {R : Run} {C : Cfg} (RO : R.Ok) (FC : Fits C R) (K : C.Ok R.X) (hP : R.g.Pre R.env R.p R.s)
    (hst : R.g.stack < 2 ^ 32) {N : Nat} {Sf : St} (hN : iter C N (C.start C.g.entry) = some Sf)
    (hpre : ∀ k, k < N → ∃ Sk, iter C k (C.start C.g.entry) = some Sk ∧ Sk.done = false)
    (hT : Sf.marks = R.T) (u : Nat → Loc → W) :
    (∀ n s' tr, Isa.Core.run R.env n u { R.s with mem := R.m } = some (s', tr) → R.g.Post { R.s with mem := R.m } s' → N ≤ n) ∧
    (∀ sN trN, Isa.Core.run R.env N u { R.s with mem := R.m } = some (sN, trN) →
      ∃ h w, watched R.env R.p R.g R.s.reg N u R.a R.s (Watch.start R.s) = some (h, trN, w) ∧ Inv R C Sf sN h w) := by
  have hT0 : C.once = false → ∀ i o, (R.T.getD i #[]).getD o 0 = 0 := fun hon i o => by
    rw [← hT, ← fut_once hon hN rfl]; exact start_marks C i o
  have I0 := start_inv RO FC hP hT0 hst
  have wa : (fun j => R.a ((C.start C.g.entry).t + j)) = R.a := by
    funext j; rw [(start_fields C).2.1, Nat.zero_add]
  refine ⟨fun n s' tr hr hpost => ?_, fun sN trN hr => ?_⟩
  · apply Nat.le_of_not_lt
    intro hn
    obtain ⟨Sn, hSn, hnd⟩ := hpre n hn
    obtain ⟨X, hX1, hX2⟩ := iter_split C n (N - n) _ Sf (by rw [show n + (N - n) = N by omega]; exact hN)
    rw [hSn] at hX1; cases hX1
    obtain ⟨h, w, -, In⟩ := sim RO FC K n _ Sn _ _ _ u s' tr I0 hSn ⟨N - n, Sf, hX2, hT⟩ hr
    obtain ⟨-, -, sp, hsp, hspl, -⟩ := In.live hnd
    obtain ⟨e1, -⟩ := sp_reg In.regs hsp
    have e2 := hpost.rsp
    rw [e1] at e2
    have room := RO.room
    have hF : (R.F + BitVec.ofNat 64 sp).toNat = R.F.toNat + sp := R.at_toNat RO (by omega)
    have hR : ({ R.s with mem := R.m } : State).reg Isa.rsp = R.at_ R.g.stack := RO.hrsp
    rw [hR] at e2
    have e3 := congrArg BitVec.toNat e2
    rw [hF, BitVec.toNat_add, R.at_toNat RO (by omega)] at e3
    have h8 : (8 : W).toNat = 8 := rfl
    rw [h8] at e3
    by_cases hw : R.F.toNat + R.g.stack + 8 < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hw] at e3; omega
    · have : R.F.toNat + R.g.stack + 8 = 2 ^ 64 := by omega
      rw [this, Nat.mod_self] at e3; omega
  · obtain ⟨h, w, hw, I⟩ := sim RO FC K N _ Sf _ _ _ u sN trN I0 hN ⟨0, Sf, rfl, hT⟩ hr
    rw [wa] at hw
    exact ⟨h, w, hw, I⟩


/-! ## The statement -/

theorem final_facts {C : Cfg} {S : St} (h : S.final C = true) :
    S.done = true ∧ S.calls = [] ∧ (C.g.clears = true → S.wide = false ∧ S.flags = false) ∧
    (∀ l, (getReg S.regs l).isJunk = false) ∧
    (∀ o, o < S.stk.size → S.stk.getD o .junk ≠ .junk) := by
  unfold St.final at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true, Bool.not_eq_true', Array.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hd, hc⟩, hw⟩, hr⟩, hs⟩ := h
  refine ⟨hd, hc, fun hcl => ?_, fun l => ?_, fun o ho => ?_⟩
  · rcases hw with h | h
    · rw [hcl] at h; cases h
    · simpa using h
  · unfold getReg
    rw [Array.getD_eq_getD_getElem?]
    cases he : S.regs[l]? with
    | none => rfl
    | some v =>
      obtain ⟨hl, rfl⟩ := Array.getElem?_eq_some_iff.1 he
      simpa using hr l hl
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ho, Option.getD_some]
    exact hs o ho


theorem iter_t {C : Cfg} : ∀ {n : Nat} {S X : St}, iter C n S = some X → X.t = S.t + n
  | 0, S, X, h => by simp only [iter, Option.some.injEq] at h; subst h; rfl
  | n + 1, S, X, h => by
    simp only [iter, Option.bind_eq_some_iff] at h
    obtain ⟨S1, e1, e2⟩ := h
    rw [iter_t e2, (step_marks e1).1]; omega

theorem holders_of_mark {R : Run} {x : W} (h : R.mark x ≠ 0) : 1 ≤ R.g.holders R.s.reg false x := by
  unfold Run.mark at h
  split at h
  · rename_i e he
    have hp := List.find?_some he
    have hm := List.mem_of_find?_eq_some he
    rw [List.mem_zipIdx_iff_getElem?] at hm
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hp
    unfold Sig.holders
    exact countP_zipIdx_one _ _ 0 e.2 e.1 hm (by simp [hp.1, hp.2])
  · exact absurd rfl h

theorem word_byte0 (m : Mem) (a : W) : byteOf [m.word a 8 0] 0 = m a := by
  rw [word_eight, byte_of_word _ _ _ (by decide)]; simp

theorem mem_final {R : Run} {C : Cfg} (RO : R.Ok) {S : St} {P H : State} {w : Watch} (I : Inv R C S P H w)
    (hs : ∀ o, o < S.stk.size → S.stk.getD o .junk ≠ .junk) (hmk : ∀ y, R.mark y ≤ S.t) :
    ∀ x, ¬ w.theirs x → H.mem x = P.mem x := by
  intro x hx
  by_cases hon : R.OnStk x
  · obtain ⟨o, ho, rfl⟩ := R.onStk_cases RO hon
    have hc := I.mem.stk o ho
    have hne := hs o (by rw [I.mem.ssize]; exact ho)
    generalize S.stk.getD o .junk = c at hc hne
    cases c with
    | same => exact hc
    | stale => exact hc hx
    | junk => exact absurd rfl hne
    | byte b => exact hc.2.trans hc.1.symm
    | part b o' k => exact hc.2
  · cases hw : S.wrote
    · obtain ⟨e1, e2, e3⟩ := I.mem.out1 hw x hon
      have none : ∀ τ, τ < S.t → ¬ (R.Sh x ∧ R.a τ x ≠ none) := fun τ hτ h => hx (e3.2 ⟨τ, hτ, h⟩)
      rw [e1, e2, Run.m, seen_const R none _ (Nat.le_refl _), seen_const R none _ (hmk x)]
    · exact (I.mem.out2 hw x hon).1 hx

theorem strict_of_check {env : Env} {p : Program} {g : Sig} {spec : List (List Byte) → W → List (List Byte) → Prop}
    (hl : Loaded env p) (hS : SysV env p g spec) {m fuel : Nat} (hc : check p g m fuel = true) : Strict env p g spec := by
  obtain ⟨trace, regs, stack, hsv⟩ := hS
  refine ⟨trace, regs, stack, hsv, fun s u a hP hret => ?_⟩
  unfold check at hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨⟨hm16, hm0⟩, h6⟩, hst⟩, hall⟩ := hc
  -- the floor of the stack of this call
  obtain ⟨r, hr⟩ : ∃ r, r = (g.floor s.reg).toNat % m := ⟨_, rfl⟩
  have hroom := hP.stackRoom
  have hF : (g.floor s.reg).toNat + g.stack = (s.reg Isa.rsp).toNat := by
    show (s.reg Isa.rsp - BitVec.ofNat 64 g.stack).toNat + g.stack = _
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.stack < 2 ^ 64)]; omega
  have h16 : (r + g.stack) % 16 = 8 := by
    have d : 16 ∣ m := Nat.dvd_of_mod_eq_zero hm16
    rw [hr, Nat.add_mod, Nat.mod_mod_of_dvd _ d, ← Nat.add_mod, hF]; exact hP.align
  have hca : checkAt p g m r fuel = true := (hall r (by rw [hr]; exact Nat.mod_lt _ hm0)).resolve_left (by omega)
  unfold checkAt at hca
  obtain ⟨C, hC⟩ : ∃ C, C = Cfg.of p g m r := ⟨_, rfl⟩
  rw [← hC] at hca
  dsimp only at hca
  have hCg : C.g = g := by rw [hC]; rfl
  rw [← hCg] at hca
  cases hrun : run C fuel (C.start C.g.entry) with
  | none => rw [hrun] at hca; cases hca
  | some Sf =>
    rw [hrun] at hca
    simp only at hca
    obtain ⟨fd, fc, fw, fr, fs⟩ := final_facts hca
    have hst0 := (start_fields C).2.2.2.2.2.2.2.1
    obtain ⟨N, hN, hpre⟩ := run_path C fuel _ Sf hrun fd hst0
    -- the call as run with the writes of others
    obtain ⟨R, hR⟩ : ∃ R : Run, R = ⟨env, p, g, s, a, Sf.marks⟩ := ⟨_, rfl⟩
    subst hR
    have RO := run_ok hP hret a Sf.marks
    have FC : Fits C ⟨env, p, g, s, a, Sf.marks⟩ := by rw [hC]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl⟩
    have K := cfg_ok RO FC (by rw [hC]; exact hr.symm)
    have hP0 := pre_m RO hP
    have cs := call_sound RO FC K hP hst hN hpre rfl u
    obtain ⟨n, s', hr1, hpost, hspec, hsafe, hclr⟩ := hsv _ u hP0
    have hNn := cs.1 n s' _ hr1 hpost
    have htN : Sf.t = N := by rw [iter_t hN, (start_fields C).2.1, Nat.zero_add]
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
    obtain ⟨h, w, hw, I⟩ := cs.2 s' _ hr1
    have hT : ∀ i a' o, g.args[i]? = some a' → a'.out = false → (Sf.marks.getD i #[]).getD o 0 ≤ Sf.t :=
      fun i a' o _ _ => I.mle i o
    refine ⟨m0, n2, s', h, w, fun x => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm0]
      unfold Run.m
      rcases seen_cases _ x ((⟨env, p, g, s, a, Sf.marks⟩ : Run).mark x) with e | ⟨hsh, τ, hτ, e⟩
      · exact .inl e
      · refine .inr ⟨hsh.2, ?_, τ, ?_, e⟩
        · have h1 := hsh.2.2.2.1
          have h2 := holders_of_mark (R := ⟨env, p, g, s, a, Sf.marks⟩) (x := x) (by omega)
          exact Nat.le_antisymm h1 h2
        · have := mark_le (R := ⟨env, p, g, s, a, Sf.marks⟩) (k := Sf.t) hT x
          rw [htN] at this; omega
    · rw [hm0]; exact ⟨hr1, hpost, hspec, hsafe, hclr⟩
    · exact hw
    · obtain ⟨f1, f2, -⟩ := I.fin fd; rw [f1, f2]
    · funext l
      exact (I.regs l).eq (fr l)
    · exact mem_final RO I fs (fun y => mark_le hT y)
    · rw [I.calls, fd, fc]; rfl
    · refine ⟨fun hcl => ?_, fun hal => ?_⟩
      · obtain ⟨e1, e2⟩ := fw (by rw [hCg]; exact hcl)
        exact ⟨by rw [I.wide, e1], by rw [I.flags, e2]⟩
      · intro x out hd hx
        have hon : C.once = true := by rw [hC]; exact hal
        have hT0 : C.once = false → ∀ i o, ((Sf.marks).getD i #[]).getD o 0 = 0 := fun h => by rw [hon] at h; cases h
        have I0 := start_inv (R := ⟨env, p, g, s, a, Sf.marks⟩) RO FC hP hT0 hst
        have c := sim_count RO FC K hon (x := x) hx hd out _ _ Sf _ _ _ u s' _ I0 hN ⟨0, Sf, rfl, rfl⟩ hr1
        have z : (⟨env, p, g, s, a, Sf.marks⟩ : Run).marked (C.start C.g.entry) out x = 0 := by
          unfold Run.marked
          rw [List.countP_eq_zero]
          intro e _
          rw [start_marks]
          simp
        rw [z, Nat.zero_add] at c
        rw [← c]
        unfold Run.marked Sig.holders
        apply List.countP_mono_left
        intro e _ h
        simp only [Bool.and_eq_true] at h ⊢
        exact h.1

end Isa.Strict
