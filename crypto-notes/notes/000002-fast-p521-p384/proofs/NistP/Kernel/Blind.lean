import NistP.Kernel.Quick
import NistP.Kernel.FlatRun
import NistP.Machine.Strict.Coarse
/-! # The checker of `Strict` on tables, which forgets constants where arithmetic reads them -/
namespace NistP.Kernel.Flat
open Isa.Kernel
open Isa Isa.Core Isa.X86 Isa.Sym Isa.Strict

variable {p : Program} {g : Sig} {m r : Nat}

def Solid (S : T) : Prop := ∀ l, (S.regs.get l).isJunk = false

theorem le_arr {α : Type} {q : α → α → Prop} {f f' : Nat → α} {n} (h : ∀ i < n, q (f i) (f' i)) : LeA q (arr f n) (arr f' n) :=
  ⟨by simp, fun i x y a b => by
    obtain ⟨l, rfl⟩ := Array.getElem?_eq_some_iff.1 a
    obtain ⟨_, rfl⟩ := Array.getElem?_eq_some_iff.1 b
    rw [getElem_arr, getElem_arr]; exact h i (by simpa using l)⟩

theorem forget_le {l S n sp stack} (h : Solid S) (k : bit l.reads Isa.rsp = false) (rd : Ready stack sp S) :
    Le (S.st n) ((forget l S).st n) ∧ Solid (forget l S) ∧ Ready stack sp (forget l S) ∧ (forget l S).pc = S.pc := by
  have e (j) : Regs.get { S.regs with busy := clear S.regs.busy l.reads } j = if l.reads.testBit j then .same else S.regs.get j := by
    simp only [Regs.get, bit_eq, bit_clear]; cases l.reads.testBit j <;> simp
  have a (j) : LeV (S.regs.get j) (Regs.get { S.regs with busy := clear S.regs.busy l.reads } j) := by
    rw [e]; split; exacts [.same (h j), .inl rfl]
  have b (K) : Solid { S with regs := { S.regs with busy := clear S.regs.busy l.reads }, stk := K } := fun j => by
    dsimp only; rw [e]; split; exacts [rfl, h j]
  have c (K) : Ready stack sp { S with regs := { S.regs with busy := clear S.regs.busy l.reads }, stk := K } :=
    ⟨by rw [← rd.1]; simp only [T.sp, reg, e, ← bit_eq, k]; rfl, rd.2⟩
  have d : Le (S.st n) (T.st { S with regs := { S.regs with busy := clear S.regs.busy l.reads } } n) := ⟨le_arr fun j _ => a j, .refl (fun _ => .inl rfl) _, rfl⟩
  simp only [forget, force_eq]
  repeat' split
  any_goals exact ⟨d, b _, c _, rfl⟩
  generalize span _ _ = s
  cases !_ || _
  case true => exact ⟨d, b _, c _, rfl⟩
  cases q : Nat.beq (Nat.land (Nat.land S.stk.busy s) _) 0
  · exact ⟨d, b _, c _, rfl⟩
  refine ⟨⟨le_arr fun j _ => a j, le_arr fun j _ => ?_, rfl⟩, b _, c _, rfl⟩
  have q := apart q j
  have x : (Nat.xor S.stk.busy (Nat.land S.stk.busy s)).testBit j = (S.stk.busy.testBit j && !s.testBit j) := bit_clear ..
  rw [bit_or, show (Nat.land S.stk.busy s).testBit j = (S.stk.busy.testBit j && s.testBit j) from Nat.testBit_and ..] at q
  simp only [cond_false, cond_true, Stack.get, bit_eq, x]
  revert q
  cases S.stk.busy.testBit j <;> cases s.testBit j <;> cases S.stk.junk.testBit j <;> cases S.stk.stale.testBit j <;> simp [LeC]
  have f : ∀ y, (stored y).firm = true := fun y => by rcases y with _ | y; rfl; cases y <;> rfl
  first | exact .inr (f _) | exact f _

theorem before_le {C : Strict.Cfg} {S U o} (h : Solid U) (le : Le S (U.st (C.g.stack + 8))) (t : Top C S) :
    Le S ((before C.g.stack U o).st (C.g.stack + 8)) ∧ Solid (before C.g.stack U o) ∧ (before C.g.stack U o).pc = U.pc ∧ (before C.g.stack U o).done = U.done := by
  unfold before
  split
  · exact ⟨le, h, rfl, rfl⟩
  · refine ⟨⟨le.1, ?_, le.2.2⟩, h, rfl, rfl⟩
    simp only [T.st, ← store_eq, storeStk]
    rw [range_arr (k := fun j _ => cellOf ([V.p .ret 0].getD (j / 8) (.c 0)) (j % 8)) fun _ _ => set_arr ..]
    refine ⟨le.2.1.1.trans (by simp [T.st]), fun i x y a b => ?_⟩
    obtain ⟨l, rfl⟩ := Array.getElem?_eq_some_iff.1 b
    rw [getElem_arr]
    split
    · rename_i c
      have := t (i - C.g.stack) (by omega)
      rw [Nat.add_sub_cancel' c.1, a] at this
      cases this
      rw [show (i - C.g.stack) / 8 = 0 by omega, show (i - C.g.stack) % 8 = i - C.g.stack by omega]; exact .inl rfl
    · exact le.2.1.2 i x _ a (by simp only [T.st]; rw [Array.getElem?_eq_getElem (by simpa using l), getElem_arr])
  · rename_i k _
    have e (j) : Regs.get { U.regs with busy := clear U.regs.busy k } j = if k.testBit j then .same else U.regs.get j := by
      simp only [Regs.get, bit_eq, bit_clear]; cases k.testBit j <;> simp
    have n (a b j : Nat) : (Nat.land a b).testBit j = (a.testBit j && b.testBit j) := Nat.testBit_and ..
    simp only [force_eq]
    refine ⟨le.trans ⟨le_arr fun j _ => ?_, le_arr fun j _ => .inl (by simp only [Stack.get, bit_eq, n]; cases U.stk.busy.testBit j <;> simp), rfl⟩, fun j => ?_, trivial, trivial⟩ <;> dsimp only <;> rw [e] <;> split
    exacts [.same (h j), .inl rfl, rfl, h j]

theorem sets_other {C i R ld j} : ∀ {l : List (Loc × E)} {o q}, setsT C i R ld l o = some q → j ∉ l.map (·.1) → q.get j = o.get j
  | [], _, _, e, _ => by cases e; rfl
  | (a, x) :: l, o, _, e, h => by
    rw [setsT] at e
    split at e
    · rw [sets_other e fun m => h (.tail _ m), Regs.get_set]; exact if_neg fun (c : j = a) => h (c ▸ .head _)
    · cases e

theorem undef_other {j} : ∀ {l : List Loc} {o q}, undefT l o = some q → q.get j = o.get j ∨ q.get j = .same
  | [], _, _, e => by cases e; exact .inl rfl
  | a :: l, o, _, e => by
    rw [undefT] at e
    split at e
    · rcases undef_other (j := j) e with k | k
      · rw [k, Regs.get_set]; dsimp only; split; exacts [.inr rfl, .inl rfl]
      · exact .inr k
    · cases e

theorem slow_solid {code ms D C isF x y mn μ} (h : stepX code ms D C isF true x = some y) (hm : ms.get x.1.pc = some (mn, μ)) (s : Solid x.1)
    (k : μ.sets.all (fun e => !(y.1.regs.get e.1).isJunk) = true) : Solid y.1 := fun j => by
  by_cases c : j ∈ μ.sets.map (·.1)
  · obtain ⟨e, m, rfl⟩ := List.mem_map.1 c
    simpa using List.all_eq_true.1 k e m
  simp only [stepX, force_eq, hm] at h
  split at h <;> try cases h
  rename_i e _
  cases e
  split at h <;> try cases h
  split at h <;> cases h
  rename_i h1 _ _
  obtain ⟨o, e1, e2⟩ := Option.bind_eq_some_iff.1 h1
  have : ∀ {i sp S}, afterT C x.1 i μ sp o = some S → S.regs = o.1 := fun e => by
    unfold afterT at e
    repeat' split at e
    all_goals cases e <;> rfl
  dsimp only
  rw [this e2]
  unfold coreT at e1
  repeat' split at e1
  all_goals try cases e1
  obtain ⟨q, u, rfl⟩ := Option.map_eq_some_iff.1 e1
  rcases undef_other (j := j) u with k | k <;> rw [k]
  · rw [sets_other ‹_› c]; exact s j
  · rfl

theorem row_solid {stack sp l x y} (h : stepL stack true sp l x = some y) (s : Solid x.1) (k : l.others.all (!·.2.isJunk) = true) : Solid y.1 := by
  have all : ∀ (o : List (Loc × V)) (R : Regs), o.all (!·.2.isJunk) = true → (∀ j, (R.get j).isJunk = false) → ∀ j, ((setAll o R).get j).isJunk = false := by
    intro o; induction o with
    | nil => exact fun _ _ h => h
    | cons e o ih =>
      intro R a b
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at a
      exact ih _ a.2 fun j => by rw [Regs.get_set]; dsimp only; split; exacts [a.1, b j]
  simp only [stepL, force_eq, forceB_eq] at h
  generalize (_ && _ : Bool) = t at h
  cases t <;> try cases h
  simp only [cond_true] at h
  split at h <;> cases h
  refine all _ _ k fun j => ?_
  have := s j
  simp only [Regs.get, bit_eq, bit_or, bit_clear] at this ⊢
  revert this
  cases x.1.regs.busy.testBit j <;> cases x.1.regs.zero.testBit j <;> cases l.writes.testBit j <;> cases l.zeroed.testBit j <;> simp [V.isJunk]

theorem quick {stack sp l x y n} (h : stepQ stack sp l x = some y) (z : l.zeros = 0) (s : Solid (forget l x.1)) (k : l.others.all (!·.2.isJunk) = true)
    (hz : clear l.zeroed l.writes = 0) (ho : l.others.all (bit l.writes ·.1) = true) :
    ∃ y', stepL stack true sp l (forget l x.1, x.2) = some y' ∧ Le (y'.1.st n) (y.1.st n) ∧ y'.2 = y.2 ∧ Solid y.1 ∧ y.1.pc = y'.1.pc ∧ y.1.done = y'.1.done ∧ y.1.low = y'.1.low ∧
      ∀ j, l.writes.testBit j = false → y.1.regs.get j = (forget l x.1).regs.get j := by
  obtain ⟨⟨⟨b, zz, t⟩, ⟨busy, junk, stale, u, whole, v⟩, pc, c, marks, wrote, calls, low, wide, flags, dn⟩, f, m⟩ := x
  simp only [stepQ, force_eq, forceB_eq] at h
  split at h <;> cases h
  rename_i busy' low' f1 f2 m' e1 e2 e3
  have n' (a b j : Nat) : (Nat.land a b).testBit j = (a.testBit j && b.testBit j) := Nat.testBit_and ..
  obtain ⟨c0, e, e4⟩ : ∃ c0, forget l ⟨⟨b, zz, t⟩, ⟨busy, junk, stale, u, whole, v⟩, pc, c, marks, wrote, calls, low, wide, flags, dn⟩ =
      ⟨⟨clear b l.reads, zz, t⟩, ⟨c0, junk, stale, u, whole, v⟩, pc, c, marks, wrote, calls, low, wide, flags, dn⟩ ∧
      memL stack ⟨⟨clear b l.reads, zz, t⟩, ⟨c0, junk, stale, u, whole, v⟩, pc, c, marks, wrote, calls, low, wide, flags, dn⟩ sp l.mem = some (⟨busy', junk, stale, u, whole, v⟩, low') := by
    simp only [forget, force_eq]
    generalize l.mem = a at e1
    rcases a with _ | ⟨addr, size, load, store, lowers⟩
    · cases e1; exact ⟨_, rfl, rfl⟩
    simp only [memQ, memL, force_eq] at e1 ⊢
    split at e1
    case h_2 => cases e1
    rename_i w hw
    simp only [hw]
    generalize (_ && _ && _ && Nat.ble low _ : Bool) = q at e1 ⊢
    cases q; cases e1
    cases p1 : !load || free busy w.toNat size <;> simp only [p1, cond_true, cond_false] at e1 ⊢
    · cases p2 : Nat.beq (Nat.land (Nat.land busy (span w.toNat size)) (Nat.lor junk stale)) 0 <;> simp only [p2, cond_true, cond_false] at e1 ⊢ <;> cases e1
      have a : Nat.land (Nat.xor busy (Nat.land busy (span w.toNat size))) (span w.toNat size) = 0 := Nat.eq_of_testBit_eq fun j => by
        rw [n', show (Nat.xor busy (Nat.land busy (span w.toNat size))).testBit j = _ from bit_clear ..]; simp
      refine ⟨_, rfl, ?_⟩
      simp only [free_eq, wipe_eq, clear, a, Nat.beq_refl, Bool.or_true, Bool.and_self, cond_true]
      cases store <;> simp [show ∀ x, Nat.xor x 0 = x from Nat.xor_zero]
    · cases e1; refine ⟨_, rfl, ?_⟩
      simp only [p1, Bool.and_self, cond_true]; cases store <;> rfl
  rw [e] at s ⊢
  have a : Nat.land (clear b l.reads) l.reads = 0 := Nat.eq_of_testBit_eq fun j => by rw [n', bit_clear]; simp
  have run : stepL stack true sp l (⟨⟨clear b l.reads, zz, t⟩, ⟨c0, junk, stale, u, whole, v⟩, pc, c, marks, wrote, calls, low, wide, flags, dn⟩, f, m) = some (⟨setAll l.others ⟨Nat.lor (clear (clear b l.reads) l.writes) l.zeroed, Nat.lor zz l.zeroed, t⟩, ⟨busy', junk, stale, u, whole, v⟩, pc + 1, c + 1, marks, wrote, calls, low',
      l.keepsWide && (wide || l.wide), !l.zeroes && (flags || l.flags), false⟩, (f1, f2), m') := by
    simp only [stepL, z, a, e4, e2, e3, force_eq, forceB_eq, show Nat.land zz 0 = 0 from Nat.and_zero zz, Nat.beq_refl, Bool.and_self, cond_true]
  have so := row_solid run s k
  have g (j) : Regs.get ⟨clear (clear b l.reads) l.writes, zz, t⟩ j = if l.writes.testBit j then .same else Regs.get ⟨clear b l.reads, zz, t⟩ j := by
    simp only [Regs.get, bit_eq, bit_clear]; cases l.writes.testBit j <;> simp
  refine ⟨_, run, ⟨le_arr fun j _ => ?_, .refl (fun _ => .inl rfl) _, rfl⟩, rfl, fun j => ?_, rfl, rfl, rfl, fun j c => by rw [g, c]; rfl⟩
  · dsimp only; rw [g]; split
    · exact .same (so j)
    rename_i c
    have all : ∀ (o : List (Loc × V)) (R : Regs), o.all (bit l.writes ·.1) = true → (setAll o R).get j = R.get j := by
      intro o; induction o with
      | nil => exact fun _ _ => rfl
      | cons e o ih =>
        intro R a
        simp only [List.all_cons, Bool.and_eq_true, bit_eq] at a
        rw [setAll, ih _ (by simpa only [bit_eq] using a.2), Regs.get_set]; exact if_neg fun (q : j = e.1) => c (q ▸ a.1)
    have d := congrArg (·.testBit j) hz
    simp only [bit_clear, Nat.zero_testBit, c] at d
    left; rw [all _ _ ho]
    simp only [Regs.get, bit_eq, bit_or, bit_clear, c, show l.zeroed.testBit j = false by simpa using d]; simp
  · dsimp only; rw [g]; split; exacts [rfl, s j]

def RowsB (code : Trie Instr) (D : Trie (Trie W)) (C : Strict.Cfg) (isF : Instr → Bool) : Nat → List (Bool × Line) → Prop
  | _, [] => True
  | pc, l :: r => (∃ i mn μ k, code.get pc = some i ∧ code.meanings.get pc = some (mn, μ) ∧ lineOf C D (isF i) pc k i μ = some l.2) ∧
      (l.2.others.all (!·.2.isJunk) && !bit l.2.reads Isa.rsp && (!l.1 || Nat.beq l.2.zeros 0 && !bit l.2.writes Isa.rsp && Nat.beq (clear l.2.zeroed l.2.writes) 0 && l.2.others.all (bit l.2.writes ·.1))) = true ∧ RowsB code D C isF (pc + 1) r

theorem good_rows {code D C isF} : ∀ (ps : List (Nat × Nat × Bool)) (L : Trie (List (Bool × Line))), (∀ pc, RowsB code D C isF pc ((L.get pc).getD [])) →
    ∀ pc, RowsB code D C isF pc (((ps.foldl (addB code code.meanings D C isF) L).get pc).getD [])
  | [], _, h => h
  | e :: ps, L, h => good_rows ps _ fun pc => by
    unfold addB
    split
    · rename_i i mn μ a b
      split
      · rename_i k c
        cases d : (k.others.all (!·.2.isJunk) && !bit k.reads Isa.rsp && (!e.2.2 || Nat.beq k.zeros 0 && !bit k.writes Isa.rsp && Nat.beq (clear k.zeroed k.writes) 0 && k.others.all (bit k.writes ·.1)))
        · exact h pc
        rw [cond_true, Trie.get_set]
        split
        · rename_i q; subst q; exact ⟨⟨i, mn, μ, e.2.1, a, b, c⟩, d, h _⟩
        · exact h pc
      · exact h pc
    · exact h pc

def FitB (code : Trie Instr) (D : Trie (Trie W)) (C : Strict.Cfg) (isF : Instr → Bool) (z : Z) : Prop :=
  Solid z.1.1 ∧ RowsB code D C isF z.1.1.pc z.2.2 ∧ (z.2.2 ≠ [] → Ready C.g.stack z.2.1 z.1.1)

theorem stepB_sound {isF H L z w S} (hL : ∀ pc, RowsB (Trie.ofList p.code) (wordsOf p.data) (light p.data g m r) isF pc ((Trie.get L pc).getD []))
    (hz : FitB (Trie.ofList p.code) (wordsOf p.data) (light p.data g m r) isF z) (le : Le S (z.1.1.st (g.stack + 8))) (t : Top (Cfg.of p g m r) S)
    (h : stepB H L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g m r) isF z = some w) :
    FitB (Trie.ofList p.code) (wordsOf p.data) (light p.data g m r) isF w ∧ z.1.1.done = false ∧
      (∃ S', Strict.step (Cfg.of p g m r) S = some S' ∧ Le S' (w.1.1.st (g.stack + 8))) ∧ ∃ i, p.code.toArray[z.1.1.pc]? = some i ∧
      fenceStep isF z.1.2.1 i = some w.1.2.1 ∧ byLoadRow z.1.2.2 (loadRow isF i) = some w.1.2.2 := by
  have slow (h : slowB H L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g m r) isF z.1 = some w) :
      FitB (Trie.ofList p.code) (wordsOf p.data) (light p.data g m r) isF w ∧ z.1.1.done = false ∧
      (∃ S', Strict.step (Cfg.of p g m r) S = some S' ∧ Le S' (w.1.1.st (g.stack + 8))) ∧ ∃ i, p.code.toArray[z.1.1.pc]? = some i ∧
      fenceStep isF z.1.2.1 i = some w.1.2.1 ∧ byLoadRow z.1.2.2 (loadRow isF i) = some w.1.2.2 := by
    unfold slowB at h
    split at h <;> try cases h
    rename_i y mn μ e hm
    cases k : μ.sets.all fun e => !(y.1.regs.get e.1).isJunk <;> rw [k] at h <;> cases h
    obtain ⟨le, s, pc, dn⟩ := before_le (C := Cfg.of p g m r) (o := H.get z.1.1.pc) hz.1 le t
    have s := slow_solid e ((congrArg _ pc).trans hm) s k
    obtain ⟨a, b, i, c, d, f⟩ := stepX_sound e
    replace a := dn.symm.trans a
    replace c := (congrArg (p.code.toArray[·]?) pc).symm.trans c
    have : (enterB L (light p.data g m r).g.stack y).1 = y ∧ FitB (Trie.ofList p.code) (wordsOf p.data) (light p.data g m r) isF (enterB L (light p.data g m r).g.stack y) := by
      unfold enterB
      split
      · rename_i sp e
        cases c : !y.1.done && Nat.ble sp (light p.data g m r).g.stack && Nat.ble y.1.low (sp + 4096)
        · exact ⟨rfl, s, trivial, fun n => absurd rfl n⟩
        · simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at c
          rw [cond_true, force_eq]
          exact ⟨rfl, s, hL _, fun _ => ⟨e, c.1.1, c.1.2, c.2⟩⟩
      · exact ⟨rfl, s, trivial, fun n => absurd rfl n⟩
    refine ⟨this.2, a, ?_⟩
    rw [this.1]; exact ⟨step_le le b, i, c, d, f rfl⟩
  obtain ⟨x, sp, ls⟩ := z
  unfold stepB at h
  split at h
  case h_2 => exact slow h
  rename_i l rest q
  cases q
  split at h
  case h_2 => exact slow h
  rename_i y hs
  cases h
  obtain ⟨⟨i, mn, μ, k, a, b, c⟩, o, d⟩ := hz.2.1
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at o
  have rd := hz.2.2 nofun
  obtain ⟨u, v, hs, u1, u2, u3, u4, u5, v1, v2, v3, v4, v5, v6, v7⟩ : ∃ u v : X, stepL g.stack true sp l.2 u = some v ∧ Le (x.1.st (g.stack + 8)) (u.1.st (g.stack + 8)) ∧ Solid u.1 ∧
      Ready g.stack sp u.1 ∧ u.1.pc = x.1.pc ∧ u.2 = x.2 ∧ Le (v.1.st (g.stack + 8)) (y.1.st (g.stack + 8)) ∧ v.2 = y.2 ∧ Solid y.1 ∧ y.1.pc = v.1.pc ∧ y.1.done = v.1.done ∧
      y.1.low = v.1.low ∧ (v.1.sp = some sp → y.1.sp = some sp) := by
    cases q : l.1 <;> rw [q] at hs o
    · exact ⟨x, y, hs, .refl _, hz.1, rd, rfl, rfl, .refl _, rfl, row_solid hs hz.1 o.1.1, rfl, rfl, rfl, id⟩
    · have := forget_le (n := g.stack + 8) hz.1 o.1.2 rd
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', bit_eq, reduceCtorEq, false_or] at o
      obtain ⟨v, a, b, c, d, e, f, k, w⟩ := quick (n := g.stack + 8) hs o.2.1.1.1 this.2.1 o.1.1 o.2.1.2 (by simpa only [bit_eq] using o.2.2)
      exact ⟨_, v, a, this.1, this.2.1, this.2.2.1, this.2.2.2, rfl, b, c, d, e, f, k, fun _ => by rw [← this.2.2.1.1]; simp only [T.sp, reg, w _ o.2.1.1.2]⟩
  dsimp only at a b c d le ⊢
  rw [← u4] at a b c d ⊢
  obtain ⟨⟨y', e, e1, e2, e3⟩, f1, f2, f3⟩ := stepL_sound a b c hs u3
  have e1 : y'.1.st (g.stack + 8) = v.1.st (g.stack + 8) := e1
  obtain ⟨-, s, j, s1, s2, s3⟩ := stepX_sound e
  obtain ⟨S', s, le'⟩ := step_le (le.trans u1) s
  refine ⟨⟨v3, (v4.trans f1) ▸ d, fun _ => ⟨v7 ?_, v5.trans f2, u3.2.2.1, v6 ▸ Nat.le_trans f3 u3.2.2.2⟩⟩, rd.2.1, ⟨S', s, le'.trans (e1 ▸ v1)⟩, j, s1, ?_⟩
  · rw [← sp_eq _ (g.stack + 8), ← e1, sp_eq]; exact e3
  · rw [← u5, ← v2, ← e2]; exact ⟨s2, s3 rfl⟩

theorem iterB_sound {isF H L} (hL : ∀ pc, RowsB (Trie.ofList p.code) (wordsOf p.data) (light p.data g m r) isF pc ((Trie.get L pc).getD [])) : ∀ {n fuel x y S},
    FitB (Trie.ofList p.code) (wordsOf p.data) (light p.data g m r) isF x → Le S (x.1.1.st (g.stack + 8)) → Top (Cfg.of p g m r) S →
    iter (stepB H L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g m r) isF) n x = some y →
    y.1.1.done = true → n ≤ fuel → ∃ S' ps, runPcs (Cfg.of p g m r) fuel S = some (S', ps) ∧ Le S' (y.1.1.st (g.stack + 8)) ∧
      (ps.filterMap (p.code.toArray[·]?)).foldlM (fenceStep isF) x.1.2.1 = some y.1.2.1 ∧
      ((ps.filterMap (p.code.toArray[·]?)).map (loadRow isF)).foldlM byLoadRow x.1.2.2 = some y.1.2.2 := by
  intro n
  induction n with
  | zero =>
    intro fuel x y S _ le _ h hd _
    cases h
    refine ⟨S, [], ?_, le, rfl, rfl⟩
    cases fuel with
    | zero => rfl
    | succ k => exact if_pos ((congrArg St.done le.2.2).trans hd)
  | succ n ih =>
    intro fuel x y S hx le t h hd hn
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    rw [iter] at h
    cases hz : stepB H L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g m r) isF x <;> rw [hz] at h
    · cases h
    obtain ⟨k, a, ⟨U, b, le'⟩, i, hi, c, d⟩ := stepB_sound hL hx le t hz
    obtain ⟨S', ps, e1, e0, e2, e3⟩ := ih k le' (step_top b t) h hd (Nat.le_of_succ_le_succ hn)
    have pc : S.pc = x.1.1.pc := congrArg St.pc le.2.2
    have dn : S.done = x.1.1.done := congrArg St.done le.2.2
    refine ⟨S', x.1.1.pc :: ps, ?_, e0, ?_, ?_⟩
    · rw [runPcs, if_neg (by simp [dn, a]), b]; simp only [e1, pc]; rfl
    · simp only [List.filterMap_cons, hi, List.foldlM_cons, c]; exact e2
    · simp only [List.filterMap_cons, hi, List.map_cons, List.foldlM_cons, d]; exact e3

theorem blind_of {isF fuel} {y : X} (h0 : g.mx.isNone = true) (hf : finalT g y.1 = true)
    (h : Solid (startT g) → Le ((startT g).st (g.stack + 8)) ((startB g).st (g.stack + 8)) → Top (Cfg.of p g m r) ((startT g).st (g.stack + 8)) →
      ∃ S' ps, runPcs (Cfg.of p g m r) fuel ((startT g).st (g.stack + 8)) = some (S', ps) ∧ Le S' (y.1.st (g.stack + 8)) ∧
        (ps.filterMap (p.code.toArray[·]?)).foldlM (fenceStep isF) (true, false) = some y.2.1 ∧ ((ps.filterMap (p.code.toArray[·]?)).map (loadRow isF)).foldlM byLoadRow 0 = some y.2.2) :
    checkOrderAt isF p g m r fuel true = true := by
  simp only [finalT, Bool.and_eq_true] at hf
  have s : Solid (startT g) := by
    have set (R : Regs) (l b o) (h : ∀ j, (R.get j).isJunk = false) (j) : ((R.set l (.p b o)).get j).isJunk = false := by
      rw [Regs.get_set]; dsimp only; split; exacts [rfl, h j]
    simp only [Solid, startT, Option.isNone_iff_eq_none.1 h0]
    generalize List.range g.args.length = l
    have : ∀ j, (((⟨0, 0, .nil⟩ : Regs).set Isa.rsp (.p .stk (BitVec.ofNat 64 g.stack))).get j).isJunk = false := set _ _ _ _ fun j => by simp [Regs.get, bit_eq, V.isJunk]
    generalize Regs.set _ _ _ = R at this
    induction l generalizing R with
    | nil => exact this
    | cons a l ih => exact ih _ (set _ _ _ _ this)
  have t : Top (Cfg.of p g m r) ((startT g).st (g.stack + 8)) := fun j hj => by
    rw [start_eq (p := p) (m := m) (r := r)]
    simp [Cfg.start, Cfg.of, Array.getElem?_append, hj]
  have le : Le ((startT g).st (g.stack + 8)) ((startB g).st (g.stack + 8)) := ⟨.refl (fun _ => .inl rfl) _, le_arr fun j l => by
    by_cases c : g.stack ≤ j
    · have := t (j - g.stack) (by omega)
      rw [show (Cfg.of p g m r).g.stack + (j - g.stack) = j from Nat.add_sub_cancel' c] at this
      simp only [T.st] at this
      rw [Array.getElem?_eq_getElem (by simpa using l), getElem_arr, Option.some.injEq] at this
      rw [this]; simp [startB, Stack.get, bit_eq, bit_clear, bit_span, c, l, LeC, Cell.firm]
    · simp [startB, Stack.get, bit_eq, bit_clear, bit_span, c, LeC], rfl⟩
  obtain ⟨S', ps, e1, le, e2, e3⟩ := h s le t
  rw [start_eq (p := p) (m := m) (r := r)] at e1
  simp only [checkOrderAt, e1, Bool.and_eq_true]
  refine ⟨⟨final_le le ?_, Option.isSome_iff_exists.2 ⟨_, e2⟩⟩, ?_⟩
  · simp only [Strict.St.final, Bool.and_eq_true]
    refine ⟨⟨⟨hf.1.1.1, hf.1.1.2⟩, all_arr fun i hi => List.all_eq_true.1 hf.1.2 i (List.mem_range.2 hi)⟩, all_arr fun i _ => ?_⟩
    have a := apart hf.2 i
    simp only [Stack.get, bit_eq]
    revert a
    cases y.1.stk.busy.testBit i <;> cases y.1.stk.junk.testBit i <;> cases y.1.stk.stale.testBit i <;> simp [stored_ne]
  · have := foldlM_loads isF (ps.filterMap (p.code.toArray[·]?)) 0
    rw [e3, show Nat.testBit 0 = fun _ => false from funext Nat.zero_testBit] at this
    exact this.symm

theorem blind_rule {isF p g m r fuel n code ms D S H L y} {ps : List (Nat × Nat × Bool)} (hn : Nat.ble n fuel = true)
    (hc : Trie.ofList p.code = code) (hm : code.meanings = ms) (hw : wordsOf p.data = D) (hs : startB g = S)
    (hl : ps.foldl (addB code ms D (light p.data g m r) isF) .nil = L) (h0 : g.mx.isNone = true)
    (h : iter (stepB H L code ms D (light p.data g m r) isF) n ((S, (true, false), 0), 0, []) = some y) (hf : finalT g y.1.1 = true) :
    checkOrderAt isF p g m r fuel true = true := by
  subst hc hm hw hs hl
  refine blind_of h0 hf fun s le t => ?_
  simp only [finalT, Bool.and_eq_true] at hf
  exact iterB_sound (good_rows ps .nil fun _ => trivial) (x := ((startB g, (true, false), 0), 0, [])) ⟨s, trivial, fun n => absurd rfl n⟩ le t h hf.1.1.1.1 (Nat.le_of_ble_eq_true hn)

open Lean in
run_meta do      -- a second name, whose copy gets closed alternatives
  let d ← getConstInfoDefn ``stepQ
  addDecl <| .defnDecl { d with name := `NistP.Kernel.Flat.stepQ0, all := [`NistP.Kernel.Flat.stepQ0] }

kernelize stepQ0
close_matches stepQ0.k
noncomputable def stepQ.k := @stepQ0.k.c
theorem stepQ.k_eq : @stepQ.k = @stepQ := stepQ0.k.c_eq.trans stepQ0.k_eq

kernelize stepB
kernelize addB
kernelize startB

end NistP.Kernel.Flat
