import NistP.Machine.Strict.RunSound
/-! # Buffers touched once: the marks of the check count the accesses -/
namespace Isa.Strict
open Isa.Core X86
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- The buffers of kind `out` whose mark at `x` is set. -/
def Run.marked (R : Run) (S : St) (out : Bool) (x : W) : Nat :=
  R.g.args.zipIdx.countP fun e => e.1.out == out && decide (Within x (R.s.reg (argReg e.2)) e.1.size) &&
    ((S.marks.getD e.2 #[]).getD (x - R.s.reg (argReg e.2)).toNat 0 != 0)

/-- Two predicates on an indexed list that differ at index i alone. -/
theorem countP_zipIdx_change {α} (p p' : α × Nat → Bool) (i : Nat) (a : α) (h : ∀ b j, j ≠ i → p' (b, j) = p (b, j)) :
    ∀ (l : List α) (k : Nat), k ≤ i → l[i - k]? = some a →
      (l.zipIdx k).countP p' + (if p (a, i) then 1 else 0) = (l.zipIdx k).countP p + (if p' (a, i) then 1 else 0)
  | [], k, _, hl => by simp at hl
  | b :: l, k, hk, hl => by
    rw [List.zipIdx_cons, List.countP_cons, List.countP_cons]
    by_cases e : k = i
    · subst e
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hl
      subst hl
      have rest : (l.zipIdx (k + 1)).countP p' = (l.zipIdx (k + 1)).countP p := by
        apply List.countP_congr
        intro q hq
        obtain ⟨q1, q2⟩ := q
        have := (List.mem_zipIdx hq).1
        rw [h q1 q2 (by omega)]
      rw [rest]; omega
    · rw [h b k e]
      have ih := countP_zipIdx_change p p' i a h l (k + 1) (by omega)
        (by rw [show i - k = (i - (k + 1)) + 1 by omega, List.getElem?_cons_succ] at hl; exact hl)
      omega


theorem markAll_getD' (ms : Array (Array Nat)) (i o size v i' q : Nat) :
    ((markAll ms i o size v).getD i' #[]).getD q 0 =
      if i' = i ∧ i < ms.size ∧ o ≤ q ∧ q < o + size ∧ q < (ms.getD i #[]).size then v else (ms.getD i' #[]).getD q 0 := by
  unfold markAll
  rw [getD_modify]
  by_cases e : i = i' ∧ i' < ms.size
  · rw [if_pos e]; obtain ⟨rfl, h2⟩ := e
    rw [foldl_set_getD' (fun _ => v)]
    by_cases h3 : o ≤ q ∧ q < o + size ∧ q < (ms.getD i #[]).size
    · rw [if_pos h3, if_pos ⟨rfl, h2, h3⟩]
    · rw [if_neg h3, if_neg (fun h => h3 h.2.2)]
  · rw [if_neg e, if_neg (fun h => e ⟨h.1.symm, by rw [h.1]; exact h.2.1⟩)]

theorem allZero_zero {ms : Array (Array Nat)} {i o size : Nat} (hz : allZero ms i o size = true) {q : Nat} (h1 : o ≤ q)
    (h2 : q < o + size) : (ms.getD i #[]).getD q 0 = 0 ∧ q < (ms.getD i #[]).size ∧ i < ms.size := by
  unfold allZero at hz
  have := List.all_eq_true.1 hz (q - o) (List.mem_range.2 (by omega))
  simp only [beq_iff_eq, show o + (q - o) = q by omega] at this
  have hq : q < (ms.getD i #[]).size := by
    rcases Nat.lt_or_ge q (ms.getD i #[]).size with h | h
    · exact h
    · exfalso
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h, Option.getD_none] at this
      exact absurd this (by decide)
  refine ⟨by rw [getD_in _ _ 0 1 hq]; exact this, hq, ?_⟩
  rcases Nat.lt_or_ge i ms.size with h | h
  · exact h
  · exfalso
    have e : ms.getD i #[] = #[] := by rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h, Option.getD_none]
    rw [e] at hq; exact absurd hq (Nat.not_lt_zero _)


/-- The event of a step of the plain run, and the access of the check. -/
theorem step_event {R : Run} {C : Cfg} (FC : Fits C R) {S S' : St} {P H : State} {w : Watch} (I : Inv R C S P H w)
    (hs : step C S = some S') {u : Loc → W} {P' : State} {e : Event} (hp : Isa.Core.step R.env u P = some (P', e)) :
    ∃ (ins : Instr) (μ : Micro) (sp : Nat) (ld : Array V) (r : Out), access C S sp ins μ.acc = some (ld, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1) ∧ S'.marks = r.2.2.1 ∧
      ∃ lk, e = Sym.accEvent P.rip (Sym.accAddr R.env.sym (R.env.sym (.code (S.pc + 1))) P μ.acc) lk μ.acc := by
  obtain ⟨i, μ, sp, r, hc, hsm, hsp, hnd, hspl, hlowc, hcore, haft⟩ := step_spec hs
  obtain ⟨ld, regs1, hacc, -⟩ := stepCore_spec hcore
  obtain ⟨-, -, -, a4, -⟩ := after_spec haft
  obtain ⟨hrip, -⟩ := I.live hnd
  have hcode : R.p.code[S.pc]? = some i := by rw [FC.code] at hc; simpa using hc
  have hsem : sem i = some μ := by
    rw [FC.sems] at hsm; simp only [Array.getElem?_map, List.getElem?_toArray, hcode, Option.map_some, Option.some.injEq] at hsm
    exact hsm
  have hL := FC.loaded S.pc i hcode
  simp only [Isa.Core.step, hrip, hL, hsem] at hp
  rw [Sym.micro_step_eq] at hp
  dsimp only at hp
  split at hp
  · simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    exact ⟨i, μ, sp, ld, r, hacc, a4, _, rfl⟩
  · cases hp

theorem accEvent_touch {rip A : W} {lk : List W} {x : Access} {y : W} :
    ((Sym.accEvent rip A lk (some x)).isStore = true ∧ (Sym.accEvent rip A lk (some x)).touches y = true) ↔
      (x.store.isEmpty = false ∧ (y - A).toNat < x.size) := by
  simp only [Sym.accEvent, Event.touches, Bool.not_eq_true', Bool.not_eq_eq_eq_not, Bool.not_true]
  exact ⟨fun h => ⟨h.1, of_decide_eq_true h.2⟩, fun h => ⟨h.1, decide_eq_true h.2⟩⟩


theorem touch_iff {rip A : W} {lk : List W} {x : Access} {y : W} :
    (Sym.accEvent rip A lk (some x)).touches y = true ↔ (y - A).toNat < x.size := by
  simp only [Sym.accEvent, Event.touches]
  exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem sub_parts (x B o : W) : (x - (B + o)).toNat = ((x - B).toNat + (2 ^ 64 - o.toNat)) % 2 ^ 64 := by
  rw [show x - (B + o) = (x - B) - o by bv_omega, BitVec.toNat_sub]; omega

theorem step_count {R : Run} {C : Cfg} (RO : R.Ok) (FC : Fits C R) (K : C.Ok R.X) {S S' : St} {P H : State} {w : Watch}
    (I : Inv R C S P H w) (hs : step C S = some S') (hon : C.once = true) {u : Loc → W} {P' : State} {e : Event}
    (hp : Isa.Core.step R.env u P = some (P', e)) {x : W} (hx : ¬ R.OnStk x) (hd : ¬ InData R.env R.p x) (out : Bool) :
    R.marked S' out x = R.marked S out x + (if e.isStore = out ∧ e.touches x = true then 1 else 0) := by
  obtain ⟨ins, μ, sp, ld, r, hacc, hm, lk, rfl⟩ := step_event FC I hs hp
  have room := RO.room
  unfold Run.marked
  rw [hm]
  cases hμ : μ.acc with
  | none =>
    rw [hμ] at hacc
    simp only [access, Option.some.injEq, Prod.mk.injEq] at hacc
    rw [← hacc.2.2.1]
    simp [Sym.accEvent, Event.touches]
  | some xa =>
    rw [hμ] at hacc
    simp only [access] at hacc
    have hA : Sym.accAddr R.env.sym (R.env.sym (.code (S.pc + 1))) P (some xa) =
        xa.addr.eval R.X.env.sym (R.X.env.sym (.code (S.pc + 1))) P.reg (fun _ => 0) := rfl
    split at hacc
    · -- the stack
      rename_i o hv
      have ha := (addr_of K I.regs hv).1
      unfold accStk at hacc
      by_cases hc : o.toNat + xa.size ≤ (if xa.store.isEmpty then C.g.stack + 8 else C.g.stack) ∧ o.toNat < C.g.stack + 8 ∧
          redLine sp ≤ o.toNat ∧ (0 < xa.size → o.toNat < C.g.stack → S.low ≤ o.toNat + pageSize)
      · rw [if_pos hc] at hacc
        simp only [Option.some.injEq, Prod.mk.injEq] at hacc
        rw [← hacc.2.2.1]
        have hs8 : o.toNat + xa.size ≤ R.g.stack + 8 := by
          have := hc.1; rw [FC.g] at this; split at this <;> omega
        rw [if_neg]; · rfl
        intro ht
        rw [hA, ha] at ht
        have h2 := touch_iff.1 ht.2
        apply hx
        have e1 : R.X.β .stk + o = R.at_ o.toNat := by
          show R.F + o = R.F + BitVec.ofNat 64 o.toNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [e1] at h2
        exact touch_stack RO hs8 h2
      · rw [if_neg hc] at hacc; cases hacc
    · -- constant data
      rename_i j o hv
      have ha := (addr_of K I.regs hv).1
      unfold accDat at hacc
      rw [data_fits FC] at hacc
      cases hdj : R.p.data[j]? with
      | none => rw [hdj] at hacc; cases hacc
      | some d =>
        rw [hdj] at hacc
        simp only at hacc
        by_cases hc : xa.store = [] ∧ xa.load = true ∧ o.toNat + xa.size ≤ d.size
        · rw [if_pos hc] at hacc
          simp only [Option.some.injEq, Prod.mk.injEq] at hacc
          rw [← hacc.2.2.1]
          rw [if_neg]; · rfl
          intro ht
          rw [hA, ha] at ht
          have h2 := touch_iff.1 ht.2
          apply hd
          obtain ⟨d1, -, -⟩ := RO.data j d hdj
          refine ⟨j, d, hdj, ?_⟩
          have e2 : (x - (R.env.sym (.data j) + o)).toNat = ((x - R.env.sym (.data j)).toNat + (2 ^ 64 - o.toNat)) % 2 ^ 64 :=
            sub_parts _ _ _
          have e3 : R.X.β (.dat j) + o = R.env.sym (.data j) + o := rfl
          rw [e3, e2] at h2
          unfold Within
          have e4 : (x - R.env.sym (.data j)).toNat = (x.toNat + (2 ^ 64 - (R.env.sym (.data j)).toNat)) % 2 ^ 64 := by
            rw [BitVec.toNat_sub]; omega
          have := x.isLt
          have := o.isLt
          have := (R.env.sym (.data j)).isLt
          rw [e4] at h2
          omega
        · rw [if_neg hc] at hacc; cases hacc
    · -- an argument
      rename_i i o hv
      have ha := (addr_of K I.regs hv).1
      unfold accArg at hacc
      rw [args_fits FC] at hacc
      cases hai : R.g.args[i]? with
      | none => rw [hai] at hacc; cases hacc
      | some a =>
        rw [hai] at hacc
        simp only at hacc
        by_cases hc : o.toNat + xa.size ≤ a.size ∧ 0 < xa.size
        · rw [if_pos hc, if_neg (by rw [hon]; decide)] at hacc
          obtain ⟨aw, ap⟩ := RO.args i a hai
          -- the byte of x in the argument, and whether the access touches it
          have hAx : Sym.accAddr R.env.sym (R.env.sym (.code (S.pc + 1))) P (some xa) = R.s.reg (argReg i) + o := by
            rw [hA, ha]; rfl
          obtain ⟨v, hv0, hmk, hst⟩ : ∃ v, v ≠ 0 ∧ r.2.2.1 = markAll S.marks i o.toNat xa.size v ∧
              allZero S.marks i o.toNat xa.size = true ∧ (xa.store.isEmpty = false ↔ a.out = true) := by
            by_cases hout : a.out = true
            · rw [if_pos hout] at hacc
              by_cases hc3 : xa.store ≠ [] ∧ xa.load = false ∧ (storesV C S xa #[]).all (!·.isJunk) = true ∧
                  allZero S.marks i o.toNat xa.size = true
              · rw [if_pos hc3] at hacc
                simp only [Option.some.injEq, Prod.mk.injEq] at hacc
                exact ⟨1, by decide, hacc.2.2.1.symm, hc3.2.2.2, by simp [hout, hc3.1]⟩
              · rw [if_neg hc3] at hacc; cases hacc
            · rw [if_neg hout] at hacc
              by_cases hc4 : xa.store = [] ∧ xa.load = true ∧ S.wrote = false ∧ allZero S.marks i o.toNat xa.size = true
              · rw [if_pos hc4] at hacc
                simp only [Option.some.injEq, Prod.mk.injEq] at hacc
                exact ⟨S.t + 1, by omega, hacc.2.2.1.symm, hc4.2.2.2, by simp [hc4.1, hout]⟩
              · rw [if_neg hc4] at hacc; cases hacc
          rw [hmk, hAx]
          -- the predicates before and after
          have hch := countP_zipIdx_change
            (fun e => e.1.out == out && decide (Within x (R.s.reg (argReg e.2)) e.1.size) &&
              ((S.marks.getD e.2 #[]).getD (x - R.s.reg (argReg e.2)).toNat 0 != 0))
            (fun e => e.1.out == out && decide (Within x (R.s.reg (argReg e.2)) e.1.size) &&
              (((markAll S.marks i o.toNat xa.size v).getD e.2 #[]).getD (x - R.s.reg (argReg e.2)).toNat 0 != 0))
            i a (fun b j hj => by simp only [markAll_getD', hj, false_and, if_false]) R.g.args 0 (Nat.zero_le _)
            (by simpa using hai)
          simp only at hch
          obtain ⟨q, hq⟩ : ∃ q, q = (x - R.s.reg (argReg i)).toNat := ⟨_, rfl⟩
          rw [← hq] at hch
          have e2 : (x - (R.s.reg (argReg i) + o)).toNat = (q + (2 ^ 64 - o.toNat)) % 2 ^ 64 := by rw [hq]; exact sub_parts _ _ _
          have hol := o.isLt
          by_cases ht : (x - (R.s.reg (argReg i) + o)).toNat < xa.size
          · -- the access touches x
            rw [e2] at ht
            have hqo : o.toNat ≤ q ∧ q < o.toNat + xa.size := by
              rcases Nat.lt_or_ge q o.toNat with h | h
              · rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
              · rw [show q + (2 ^ 64 - o.toNat) = (q - o.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by have := (x - R.s.reg (argReg i)).isLt; omega)] at ht; omega
            obtain ⟨z0, zq, zi⟩ := allZero_zero hst.1 hqo.1 hqo.2
            have hw : Within x (R.s.reg (argReg i)) a.size := by
              unfold Within
              have e5 : q = (x.toNat + (2 ^ 64 - (R.s.reg (argReg i)).toNat)) % 2 ^ 64 := by rw [hq, BitVec.toNat_sub]; omega
              have := x.isLt
              have := (R.s.reg (argReg i)).isLt
              omega
            have hv' : ((markAll S.marks i o.toNat xa.size v).getD i #[]).getD q 0 = v := by
              rw [markAll_getD', if_pos ⟨rfl, zi, hqo.1, hqo.2, zq⟩]
            rw [z0, hv'] at hch
            have hv1 : (v != 0) = true := by simpa using hv0
            simp only [decide_eq_true hw, Bool.and_true, hv1, bne_self_eq_false, Bool.and_false, Bool.false_eq_true,
              if_false, Nat.add_zero] at hch
            have hs : (Sym.accEvent P.rip (R.s.reg (argReg i) + o) lk (some xa)).isStore = a.out := by
              simp only [Sym.accEvent]; cases h : xa.store.isEmpty <;> cases h' : a.out <;> simp_all
            have ht' : (Sym.accEvent P.rip (R.s.reg (argReg i) + o) lk (some xa)).touches x = true := by
              rw [touch_iff, e2]; exact ht
            rw [hs, ht']
            cases hao : a.out <;> cases out <;> simp_all
          · -- it does not
            have same : ((markAll S.marks i o.toNat xa.size v).getD i #[]).getD q 0 = (S.marks.getD i #[]).getD q 0 := by
              rw [markAll_getD']
              rw [if_neg]
              rintro ⟨-, -, h1, h2, -⟩
              apply ht
              rw [e2, show q + (2 ^ 64 - o.toNat) = (q - o.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by have := (x - R.s.reg (argReg i)).isLt; omega)]
              omega
            rw [same] at hch
            have ht' : (Sym.accEvent P.rip (R.s.reg (argReg i) + o) lk (some xa)).touches x = false := by
              cases h : (Sym.accEvent P.rip (R.s.reg (argReg i) + o) lk (some xa)).touches x
              · rfl
              · exact absurd (touch_iff.1 h) ht
            rw [ht']
            simp only [Bool.false_eq_true, and_false, if_false, Nat.add_zero]
            omega
        · rw [if_neg hc] at hacc; cases hacc
    · cases hacc


theorem sim_count {R : Run} {C : Cfg} (RO : R.Ok) (FC : Fits C R) (K : C.Ok R.X) (hon : C.once = true) {x : W}
    (hx : ¬ R.OnStk x) (hd : ¬ InData R.env R.p x) (out : Bool) :
    ∀ (k : Nat) (S Sk : St) (P H : State) (w : Watch) (u : Nat → Loc → W) (P' : State) (tr : List Event),
      Inv R C S P H w → iter C k S = some Sk → Fut C R.T Sk → Isa.Core.run R.env k u P = some (P', tr) →
      R.marked Sk out x = R.marked S out x + tr.countP (fun e => e.isStore == out && e.touches x)
  | 0, S, Sk, P, H, w, u, P', tr, I, hi, _, hr => by
    simp only [iter, Option.some.injEq] at hi; subst hi
    simp only [Isa.Core.run, Option.some.injEq, Prod.mk.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr
    simp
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
        have c1 := step_count RO FC K I e1 hon hps hx hd out
        have c2 := sim_count RO FC K hon hx hd out k S1 Sk P1 H1 w1 (fun t => u (t + 1)) P'' es I1 e2 ⟨m, Sf, hm, hT⟩ hrs
        rw [c2, c1, List.countP_cons]
        have : (if e.isStore = out ∧ e.touches x = true then 1 else 0) = (if (e.isStore == out && e.touches x) = true then 1 else 0) := by
          cases e.isStore <;> cases out <;> cases e.touches x <;> rfl
        rw [this]; omega

end Isa.Strict
