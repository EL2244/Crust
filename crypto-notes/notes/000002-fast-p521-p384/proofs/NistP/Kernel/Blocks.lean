import NistP.Kernel.Blind
/-! # Blocks of quick rows do what their rows do -/
namespace NistP.Kernel.Flat
open Isa.Kernel
open Isa Isa.Core Isa.X86 Isa.Sym Isa.Strict

theorem bit_and (a b j : Nat) : (Nat.land a b).testBit j = (a.testBit j && b.testBit j) := Nat.testBit_and ..
theorem bit_shift (a o j : Nat) : (Nat.shiftLeft a o).testBit j = (decide (o ≤ j) && a.testBit (j - o)) := Nat.testBit_shiftLeft ..
theorem none_of {a : Nat} (h : ∀ j, a.testBit j = false) : Nat.beq a 0 = true := by
  rw [Nat.beq_eq]; exact Nat.eq_of_testBit_eq fun j => by rw [h j, Nat.zero_testBit]

def Fixed (m : Nat) (gs : List Group) : Prop := ∀ G ∈ gs, ∀ j, (addrRegs G.addr).testBit j = true → m.testBit j = true

theorem place_clear {b z t k} {a : Addr} (h : ∀ j, (addrRegs a).testBit j = true → k.testBit j = false) : place ⟨clear b k, z, t⟩ a = place ⟨b, z, t⟩ a := by
  have e (l) (hl : (addrRegs a).testBit l = true) : reg ⟨clear b k, z, t⟩ l = reg ⟨b, z, t⟩ l := by
    simp only [reg, Regs.get, bit_eq, bit_clear, h l hl]; simp
  obtain ⟨x, d, _ | y⟩ := a
  · simp only [place, e x (by simp [addrRegs, bit_one])]
  · simp only [place, e x (by simp [addrRegs, bit_one, bit_or]), e y.1 (by simp [addrRegs, bit_one, bit_or])]

theorem place_add {R} {a b : Addr} {w} (h1 : a.1 = b.1) (h2 : a.2.2 = b.2.2) (h : place R a = some w) : place R b = some (w + (b.2.1 - a.2.1)) := by
  obtain ⟨x, d, i⟩ := a; obtain ⟨y, e, k⟩ := b
  cases h1; cases h2
  unfold place at h ⊢
  dsimp only at h ⊢
  split at h
  · split at h
    · cases h; congr 1; rw [BitVec.add_assoc]; congr 1; rw [BitVec.add_comm, BitVec.sub_add_cancel]
    · split at h
      · cases h; congr 1; rw [BitVec.add_assoc, BitVec.add_assoc]; congr 2; rw [BitVec.add_comm, BitVec.sub_add_cancel]
      · cases h
  · cases h

theorem gather_low {stack sp R low} : ∀ {gs n t l}, gather stack sp R low gs = some (n, t, l) → l ≤ low
  | [], _, _, _, h => by cases h; exact Nat.le_refl _
  | G :: r, _, _, _, h => by
    simp only [gather, force_eq] at h
    split at h
    · rename_i e
      have := gather_low e
      rw [Bool.cond_eq_ite] at h
      split at h <;> cases h
      omega
    · cases h

theorem gather_put {stack sp R low a} (hs : stack < 4294967296) : ∀ {gs gs' n' t' l'}, putMem a gs = some gs' → gather stack sp R low gs' = some (n', t', l') →
    ∃ n t l w G, G ∈ gs ∧ addrRegs G.addr = addrRegs a.addr ∧ gather stack sp R low gs = some (n, t, l) ∧ place R a.addr = some w ∧ w.toNat + a.size < stack ∧ sp - 128 ≤ w.toNat ∧ low ≤ 4096 + w.toNat ∧
      (∀ j, t'.testBit j = (t.testBit j || (a.load || a.store) && (span w.toNat a.size).testBit j)) ∧ l' = (bif a.lowers then min l w.toNat else l) ∧
      (∀ j, n.testBit j = true → n'.testBit j = true) ∧ ∀ j, a.load = true → (span w.toNat a.size).testBit j = true → t.testBit j = true ∨ n'.testBit j = true
  | [], _, _, _, _, h, _ => by cases h
  | G :: r, gs', n', t', l', h, k => by
    unfold putMem at h
    split at h
    · rename_i c
      cases h
      generalize hd : (a.addr.2.1 - G.addr.2.1).toNat = d at k c
      simp only [gather, force_eq, Group.add] at k
      split at k
      case h_2 => cases k
      rename_i w n t l e1 e2
      rw [Bool.cond_eq_ite] at k
      split at k <;> cases k
      rename_i q
      simp only [Bool.and_eq_true, Nat.ble_eq] at q
      have o : (w + (a.addr.2.1 - G.addr.2.1)).toNat = w.toNat + d := by rw [BitVec.toNat_add, hd]; apply Nat.mod_eq_of_lt; omega
      have s (j) : (span (w.toNat + d) a.size).testBit j = (decide (w.toNat ≤ j) && (span d a.size).testBit (j - w.toNat)) := by
        rw [Bool.eq_iff_iff]; simp [bit_span]; omega
      refine ⟨Nat.lor n (Nat.shiftLeft G.need w.toNat), Nat.lor t (Nat.shiftLeft G.touch w.toNat), min l (w.toNat + G.lower), _, G, List.mem_cons_self .., ?_, ?_, place_add c.1 c.2.1 e1, ?_⟩
      · simp only [addrRegs, c.1, c.2.1]
      · simp only [gather, force_eq, e1, e2]
        rw [show (Nat.ble (w.toNat + G.top) stack && Nat.ble (sp - 128) w.toNat && Nat.ble low (4096 + w.toNat)) = true by simp only [Bool.and_eq_true, Nat.ble_eq]; omega]; rfl
      · rw [o]
        refine ⟨by omega, by omega, by omega, fun j => ?_, ?_, fun j => ?_, fun j hl => ?_⟩
        · rw [s]; cases a.load <;> cases a.store <;> simp [bit_or, bit_shift, Bool.and_or_distrib_left, Bool.or_assoc]
        · cases a.lowers <;> simp only [cond_true, cond_false] <;> omega
        · cases a.load <;> simp only [bit_or, bit_shift, cond_true, cond_false] <;> cases n.testBit j <;> cases decide (w.toNat ≤ j) <;> cases G.need.testBit (j - w.toNat) <;> simp
        · rw [s, hl]; simp only [bit_or, bit_shift, bit_clear, cond_true]
          cases decide (w.toNat ≤ j) <;> cases G.touch.testBit (j - w.toNat) <;> cases (span d a.size).testBit (j - w.toNat) <;> simp
    · obtain ⟨r', e, rfl⟩ := Option.map_eq_some_iff.1 h
      simp only [gather, force_eq] at k
      split at k
      case h_2 => cases k
      rename_i w n1 t1 l1 e1 e2
      rw [Bool.cond_eq_ite] at k
      split at k <;> cases k
      rename_i q
      obtain ⟨n, t, l, v, F, m, f, g, p, b1, b2, b3, c1, c2, c3, c4⟩ := gather_put hs e e2
      refine ⟨Nat.lor n (Nat.shiftLeft G.need w.toNat), Nat.lor t (Nat.shiftLeft G.touch w.toNat), min l (w.toNat + G.lower), v, F, List.mem_cons_of_mem _ m, f, ?_, p, b1, b2, b3, fun j => ?_, ?_, fun j => ?_, fun j hl hj => ?_⟩
      · simp only [gather, force_eq, e1, g, q]; rfl
      · simp only [bit_or, c1, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
      · rw [c2]; cases a.lowers <;> simp only [cond_true, cond_false] <;> omega
      · simp only [bit_or, Bool.or_eq_true]; exact Or.imp_left (c3 j)
      · simp only [bit_or, Bool.or_eq_true]; rcases c4 j hl hj with h | h; exacts [.inl (.inl h), .inr (.inl h)]

theorem fixed_put {a m} : ∀ {gs gs'}, putMem a gs = some gs' → Fixed m gs → Fixed m gs'
  | [], _, h, _ => by cases h
  | G :: r, _, h, f => by
    unfold putMem at h
    split at h
    · cases h; exact List.forall_mem_cons.2 ⟨f G (List.mem_cons_self ..), fun x hx => f x (List.mem_cons_of_mem _ hx)⟩
    · obtain ⟨r', e, rfl⟩ := Option.map_eq_some_iff.1 h
      exact List.forall_mem_cons.2 ⟨f G (List.mem_cons_self ..), fixed_put e fun x hx => f x (List.mem_cons_of_mem _ hx)⟩

/-- Marks that the tests do not see stay, but where they are set anew. -/
theorem groups_more {m s x : Nat} : ∀ (l : List (Nat × Bool × Nat)) (a x : Nat), (∀ j, (unions l).2.testBit j = true → m.testBit j = s.testBit j) →
    ∀ j, (putGroups m l (Nat.lor x a)).testBit j = (x.testBit j && !(unions l).1.testBit j || (putGroups s l a).testBit j)
  | [], a, x, _, j => by simp [putGroups, unions, bit_or]
  | (w, b, k) :: r, a, x, h, j => by
    have e : Nat.land m k = Nat.land s k := Nat.eq_of_testBit_eq fun i => by
      rw [bit_and, bit_and]; cases c : k.testBit i; simp; rw [h i (by simp [unions, bit_or, c])]
    have h' (i) (c : (unions r).2.testBit i = true) := h i (by simp [unions, bit_or, c])
    simp only [putGroups, force_eq, e, unions, bit_or]
    cases b || !Nat.beq (Nat.land s k) 0
    · rw [cond_false, cond_false, show clear (Nat.lor x a) w = Nat.lor (clear x w) (clear a w) from Nat.eq_of_testBit_eq fun i => by
        simp only [bit_clear, bit_or]; cases x.testBit i <;> cases a.testBit i <;> simp, groups_more (x := x) r _ _ h', bit_clear]
      cases x.testBit j <;> cases w.testBit j <;> simp
    · rw [cond_true, cond_true, show Nat.lor (Nat.lor x a) w = Nat.lor (clear x w) (Nat.lor a w) from Nat.eq_of_testBit_eq fun i => by
        simp only [bit_clear, bit_or]; cases x.testBit i <;> cases a.testBit i <;> cases w.testBit i <;> rfl, groups_more (x := x) r _ _ h', bit_clear]
      cases x.testBit j <;> cases w.testBit j <;> simp

def Block.Ok (B : Block) : Prop := Fixed B.fixed B.groups ∧ ∀ j, B.fixed.testBit j = true → B.regs.testBit j = false

theorem add_run {stack sp B B' r x y} (ok : B.Ok) (h : Block.add B r = some B') (k : B'.run stack sp x = some y) :
    B'.Ok ∧ B'.k = B.k + 1 ∧ ∃ u, B.run stack sp x = some u ∧ stepQ stack sp r u = some y := by
  obtain ⟨⟨⟨b, z, t⟩, ⟨busy, junk, stale, u, whole, v⟩, pc, n, marks, wrote, calls, low, wide, flags, dn⟩, ⟨f1, f2⟩, m⟩ := x
  unfold Block.add at h
  rw [Bool.cond_eq_ite] at h
  split at h
  case isFalse => cases h
  rename_i c
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at c
  split at h
  case h_2 => cases h
  rename_i gs s eg es
  simp only [force_eq, forceB_eq] at h
  cases h
  have ap := apart c.2
  simp only [bit_or] at ap
  simp only [Block.run, force_eq, forceB_eq] at k
  split at k
  case h_2 => cases k
  rename_i n' t' l' g'
  rw [Bool.cond_eq_ite] at k
  split at k <;> cases k
  rename_i q
  simp only [Bool.and_eq_true, Nat.blt_eq] at q
  have q1 := apart q.1.1.1
  have q3 := apart q.1.2
  simp only [bit_or, bit_and] at q1 q3
  refine ⟨⟨?_, fun j hj => ?_⟩, rfl, ?_⟩
  · cases e : r.mem <;> rw [e] at eg
    · cases eg; exact ok.1
    · exact fixed_put eg ok.1
  · have := ap j; have := ok.2 j hj; simp_all [bit_or]
  have fence : fenceL r (f1, B.readsMx || f2) = some (f1, (B.readsMx || r.readsMx) || f2) := by
    have := q.1.1.2; unfold fenceL; rw [c.1.1, c.1.2]; revert this
    cases B.readsMx <;> cases r.readsMx <;> cases f1 <;> cases f2 <;> simp
  have mk : marksL r (Nat.lor (clear m B.sets) B.marks) = some (Nat.lor (clear m (Nat.lor B.sets (Nat.lor (unions r.marks).1 r.undef))) s) := by
    unfold marksL at es ⊢
    rw [c.1.1, cond_false, force_eq] at es ⊢
    cases e : Nat.beq (Nat.land B.marks r.addr) 0 <;> rw [e] at es
    · cases es
    cases es
    have e := apart e
    rw [none_of fun j => by
      have x1 := e j; have x2 := q3 j; simp only [bit_and, bit_or, bit_clear]; revert x1 x2
      cases m.testBit j <;> cases r.addr.testBit j <;> cases B.marks.testBit j <;> simp, cond_true]
    congr 1
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [bit_clear, groups_more (x := 0) (s := B.marks) _ _ _ fun i hi => by have := q3 i; simp only [bit_or, bit_clear]; revert this; rw [hi]; cases m.testBit i <;> simp]
    simp only [bit_or, bit_clear]
    cases m.testBit j <;> cases B.sets.testBit j <;> cases (unions r.marks).1.testBit j <;> cases r.undef.testBit j <;> simp
  have cond (n : Nat) (sub : ∀ j, n.testBit j = true → n'.testBit j = true) :
      (Nat.beq (Nat.land (Nat.land busy (Nat.lor junk stale)) n) 0 && (!B.readsMx || f1) && Nat.beq (Nat.land m B.tests) 0 && Nat.blt stack 4294967296) = true := by
    simp only [Bool.and_eq_true, Nat.blt_eq]
    refine ⟨⟨⟨none_of fun j => ?_, ?_⟩, none_of fun j => ?_⟩, q.2⟩
    · have := q1 j; have := sub j; simp only [bit_and, bit_or]; cases c : n.testBit j <;> simp_all
    · have := q.1.1.2; revert this; cases B.readsMx <;> cases r.readsMx <;> simp
    · have := q3 j; simp only [bit_and]; revert this; cases m.testBit j <;> cases B.tests.testBit j <;> simp
  have regs : clear (clear (clear b B.regs) r.reads) r.writes = clear b (Nat.lor B.regs (Nat.lor r.reads r.writes)) := Nat.eq_of_testBit_eq fun j => by
    simp only [bit_clear, bit_or]; cases b.testBit j <;> cases B.regs.testBit j <;> cases r.reads.testBit j <;> simp
  cases e : r.mem with
  | none =>
    rw [e] at eg; cases eg
    refine ⟨_, by simp only [Block.run, force_eq, forceB_eq, g', cond n' fun _ => id, cond_true]; rfl, ?_⟩
    simp only [stepQ, force_eq, forceB_eq, e, memQ, fence, mk, regs, Nat.add_assoc]
    cases wide <;> cases flags <;> rfl
  | some a =>
    rw [e] at eg
    obtain ⟨n0, t0, l0, w, G, hG, same, g, p, b1, b2, b3, c1, c2, c3, c4⟩ := gather_put q.2 eg g'
    have le := gather_low g
    refine ⟨_, by simp only [Block.run, force_eq, forceB_eq, g, cond n0 c3, cond_true]; rfl, ?_⟩
    have pl : place ⟨clear (clear b B.regs) r.reads, z, t⟩ a.addr = some w := by
      have f (j) (hj : (addrRegs a.addr).testBit j = true) := ok.1 G hG j (same ▸ hj)
      rw [place_clear fun j hj => by have := ap j; rw [f j hj] at this; revert this; cases r.reads.testBit j <;> simp, place_clear fun j hj => ok.2 j (f j hj), p]
    have mem : memQ stack sp ⟨clear (clear b B.regs) r.reads, z, t⟩ (clear busy t0) (Nat.lor junk stale) l0 (some a) = some (clear busy t', l') := by
      obtain ⟨ad, size, load, store, lowers⟩ := a
      simp only [memQ, pl, force_eq]
      dsimp only at b1 c1 c2 c4
      rw [show (Nat.ble (w.toNat + size) (bif store then stack else stack + 8) && Nat.blt w.toNat (stack + 8) && Nat.ble (sp - 128) w.toNat && Nat.ble l0 (4096 + w.toNat)) = true by
        cases store <;> simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, cond_true, cond_false] <;> omega, cond_true,
        show Nat.blt w.toNat stack = true by rw [Nat.blt_eq]; omega, Bool.and_true, ← c2, free_eq, wipe_eq]
      cases load
      · rw [Bool.not_false, Bool.true_or, cond_true]; congr 2
        refine Nat.eq_of_testBit_eq fun j => ?_
        cases store <;> simp [bit_clear, c1, Bool.and_assoc]
      · rw [Bool.not_true, Bool.false_or]
        cases fr : Nat.beq (Nat.land (clear busy t0) (span w.toNat size)) 0
        · rw [cond_false, none_of fun j => by
            have x1 := q1 j; have x2 := c4 j rfl; simp only [bit_and, bit_or, bit_clear]; revert x1 x2
            cases (span w.toNat size).testBit j <;> cases t0.testBit j <;> cases n'.testBit j <;> cases busy.testBit j <;> cases junk.testBit j <;> cases stale.testBit j <;> simp, cond_true]
          congr 2
          exact Nat.eq_of_testBit_eq fun j => (bit_clear ..).trans (by simp [bit_clear, c1, Bool.and_assoc])
        · rw [cond_true]; congr 2
          refine Nat.eq_of_testBit_eq fun j => ?_
          have := apart fr j
          revert this
          cases store <;> simp only [bit_clear, c1, cond_true, cond_false] <;> cases busy.testBit j <;> cases t0.testBit j <;> cases (span w.toNat size).testBit j <;> simp
    simp only [stepQ, force_eq, forceB_eq, e, mem, fence, mk, regs, Nat.add_assoc]
    cases wide <;> cases flags <;> rfl

variable {H L code ms D C isF}

theorem start_ok (as : List Addr) : (Block.start as).Ok := by
  refine ⟨fun G hG j hj => ?_, fun j _ => Nat.zero_testBit j⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hG
  simp only [Block.start] at hj ⊢
  clear hG
  induction as with
  | nil => cases ha
  | cons x r ih =>
    rw [List.foldr_cons, bit_or]
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [hj]; rfl
    · rw [ih ha]; exact Bool.or_true _

theorem add_ok {B B1 : Block} {a} (ok : B.Ok) (e : B.add a = some B1) : B1.Ok ∧ B1.k = B.k + 1 := by
  unfold Block.add at e
  rw [Bool.cond_eq_ite] at e
  split at e
  case isFalse => cases e
  rename_i c
  simp only [Bool.and_eq_true] at c
  split at e
  case h_2 => cases e
  rename_i gs s eg es
  simp only [force_eq, forceB_eq] at e
  cases e
  refine ⟨⟨?_, fun j hj => ?_⟩, rfl⟩
  · cases e : a.mem <;> rw [e] at eg
    · cases eg; exact ok.1
    · exact fixed_put eg ok.1
  · have := apart c.2 j; have := ok.2 j hj; simp_all [bit_or]

/-- What a block that grows by k rows does, single steps do from where the block stood. -/
theorem take_run {sp x y rest} : ∀ {k B l B'}, B.Ok → Block.take k B l = some (B', rest) → B'.run C.g.stack sp x = some y →
    B'.k = B.k + k ∧ ∃ u, B.run C.g.stack sp x = some u ∧ iter (stepB H L code ms D C isF) k (u, sp, l) = some (y, sp, rest)
  | 0, _, _, _, _, h, r => by cases h; exact ⟨rfl, _, r, rfl⟩
  | k + 1, B, (true, a) :: l, B', ok, h, r => by
    unfold Block.take at h
    split at h
    case h_2 => cases h
    rename_i B1 e
    have o := add_ok ok e
    obtain ⟨n, u, e1, e2⟩ := take_run o.1 h r
    obtain ⟨-, -, v, f1, f2⟩ := add_run ok e e1
    refine ⟨by omega, v, f1, ?_⟩
    simp only [iter, stepB, cond_true, f2]; exact e2
  | _ + 1, _, [], _, _, h, _ | _ + 1, _, (false, _) :: _, _, _, h, _ => by cases h

theorem start_run {stack sp as r x u} (h : (Block.start as).run stack sp x = some u) : stepQ stack sp r u = stepQ stack sp r x ∧ u.1.pc = x.1.pc := by
  obtain ⟨⟨⟨b, z, t⟩, ⟨busy, junk, stale, u, whole, v⟩, pc, n, marks, wrote, calls, low, wide, flags, dn⟩, ⟨f1, f2⟩, m⟩ := x
  have g : ∀ {as : List Addr} {n s l}, gather stack sp ⟨b, z, t⟩ low (as.map fun a => ⟨a, 0, 0, 0, 4096⟩) = some (n, s, l) → s = 0 ∧ l = low := fun {as} => by
    induction as with
    | nil => rintro _ _ _ ⟨⟩; exact ⟨rfl, rfl⟩
    | cons a r ih =>
      intro _ _ _ h
      simp only [List.map_cons, gather, force_eq] at h
      split at h
      case h_2 => cases h
      rename_i e
      obtain ⟨rfl, rfl⟩ := ih e
      rw [Bool.cond_eq_ite] at h
      split at h <;> cases h
      rename_i q
      simp only [Bool.and_eq_true, Nat.ble_eq] at q
      exact ⟨Nat.eq_of_testBit_eq fun j => by simp only [bit_or, bit_shift, Nat.zero_testBit, Bool.and_false, Bool.or_false], by omega⟩
  simp only [Block.run, Block.start, force_eq, forceB_eq] at h
  split at h
  case h_2 => cases h
  rename_i e
  obtain ⟨rfl, rfl⟩ := g e
  rw [Bool.cond_eq_ite] at h
  split at h <;> cases h
  have c (x) : clear x 0 = x := Nat.eq_of_testBit_eq fun j => by simp [bit_clear]
  have o (x) : Nat.lor x 0 = x := Nat.or_zero x
  refine ⟨?_, rfl⟩
  simp only [c, o, Nat.add_zero, Bool.false_or]
  cases wide <;> cases flags <;> rfl

def Made (L : Trie (List (Bool × Line))) (K : Blocks) : Prop := ∀ pc x, K.get pc = some x → ∃ k as, Block.take (k + 1) (.start as) ((L.get pc).getD []) = some x

theorem made : ∀ (bs : List (Nat × Nat × List Addr)) (K : Blocks), Made L K → Made L (bs.foldl (addBlock L) K)
  | [], _, h => h
  | e :: r, K, h => made r _ fun pc x hx => by
    unfold addBlock at hx
    split at hx
    · rw [Trie.get_set] at hx
      split at hx
      · rename_i q c; cases hx; cases c; exact ⟨_, _, q⟩
      · exact h pc x hx
    · exact h pc x hx

theorem block_steps {sp x y l k as B rest} (h : Block.take (k + 1) (.start as) l = some (B, rest)) (r : B.run C.g.stack sp x = some y) :
    iter (stepB H L code ms D C isF) B.k (x, sp, l) = some (y, sp, rest) := by
  obtain ⟨n, -⟩ := take_run (H := H) (L := L) (code := code) (ms := ms) (D := D) (isF := isF) (start_ok as) h r
  obtain _ | ⟨⟨_ | _, a⟩, l⟩ := l
  · cases h
  · cases h
  unfold Block.take at h
  split at h
  case h_2 => cases h
  rename_i B1 e
  have o := add_ok (start_ok as) e
  obtain ⟨-, u1, e1, e2⟩ := take_run (H := H) (L := L) (code := code) (ms := ms) (D := D) (isF := isF) o.1 h r
  obtain ⟨-, -, v, f1, f2⟩ := add_run (start_ok as) e e1
  rw [n, show (Block.start as).k + (k + 1) = k + 1 from Nat.zero_add _]
  simp only [iter, stepB, cond_true, ← (start_run (r := a) f1).1, f2]; exact e2

variable {p : Program} {g : Sig} {m r : Nat}

/-- From x on, runs end at y with so much fuel. -/
def Ends (p : Program) (g : Sig) (m r : Nat) (isF : Instr → Bool) (y : X) (fuel : Nat) (x : X) : Prop :=
  ∀ S, Le S (x.1.st (g.stack + 8)) → Top (Cfg.of p g m r) S → ∃ S' ps, runPcs (Cfg.of p g m r) fuel S = some (S', ps) ∧ Le S' (y.1.st (g.stack + 8)) ∧
    (ps.filterMap (p.code.toArray[·]?)).foldlM (fenceStep isF) x.2.1 = some y.2.1 ∧ ((ps.filterMap (p.code.toArray[·]?)).map (loadRow isF)).foldlM byLoadRow x.2.2 = some y.2.2

/-- What is known of a state that a run reaches, and what follows backwards. -/
theorem back (hL : ∀ pc, RowsB (Trie.ofList p.code) (wordsOf p.data) (light p.data g m r) isF pc ((Trie.get L pc).getD [])) {y} : ∀ {n x w S fuel},
    FitB (Trie.ofList p.code) (wordsOf p.data) (light p.data g m r) isF x → Le S (x.1.1.st (g.stack + 8)) → Top (Cfg.of p g m r) S →
    iter (stepB H L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g m r) isF) n x = some w →
    (FitB (Trie.ofList p.code) (wordsOf p.data) (light p.data g m r) isF w → Ends p g m r isF y fuel w.1) →
    ∃ S' ps, runPcs (Cfg.of p g m r) (fuel + n) S = some (S', ps) ∧ Le S' (y.1.st (g.stack + 8)) ∧
      (ps.filterMap (p.code.toArray[·]?)).foldlM (fenceStep isF) x.1.2.1 = some y.2.1 ∧ ((ps.filterMap (p.code.toArray[·]?)).map (loadRow isF)).foldlM byLoadRow x.1.2.2 = some y.2.2
  | 0, _, _, S, _, hx, le, t, h, e => by cases h; exact e hx S le t
  | n + 1, x, w, S, fuel, hx, le, t, h, e => by
    rw [iter] at h
    cases hz : stepB H L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g m r) isF x <;> rw [hz] at h
    · cases h
    obtain ⟨k, a, ⟨U, b, le'⟩, i, hi, c, d⟩ := stepB_sound hL hx le t hz
    obtain ⟨S', ps, e1, e0, e2, e3⟩ := back hL k le' (step_top b t) h e
    have pc : S.pc = x.1.1.pc := congrArg St.pc le.2.2
    have dn : S.done = x.1.1.done := congrArg St.done le.2.2
    refine ⟨S', x.1.1.pc :: ps, ?_, e0, ?_, ?_⟩
    · rw [← Nat.add_assoc, runPcs, if_neg (by simp [dn, a]), b]; simp only [e1, pc]; rfl
    · simp only [List.filterMap_cons, hi, List.foldlM_cons, c]; exact e2
    · simp only [List.filterMap_cons, hi, List.map_cons, List.foldlM_cons, d]; exact e3

theorem iterC_sound {K} (hL : ∀ pc, RowsB (Trie.ofList p.code) (wordsOf p.data) (light p.data g m r) isF pc ((Trie.get L pc).getD [])) (hK : Made L K) {y : Z × Nat} {fuel} (hd : y.1.1.1.done = true) (hf : y.2 ≤ fuel) :
    ∀ {n x}, FitB (Trie.ofList p.code) (wordsOf p.data) (light p.data g m r) isF x.1 →
    iter (stepC K H L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g m r) isF) n x = some y → x.2 ≤ y.2 ∧ Ends p g m r isF y.1.1 (fuel - x.2) x.1.1
  | 0, _, _, h => by
    cases h
    refine ⟨Nat.le_refl _, fun S le _ => ⟨S, [], ?_, le, rfl, rfl⟩⟩
    cases fuel - y.2 with
    | zero => rfl
    | succ k => exact if_pos ((congrArg St.done le.2.2).trans hd)
  | n + 1, x, hx, h => by
    rw [iter] at h
    cases hz : stepC K H L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g m r) isF x <;> rw [hz] at h
    · cases h
    rename_i w
    obtain ⟨l, k, fit, e, c⟩ : ∃ l k, FitB (Trie.ofList p.code) (wordsOf p.data) (light p.data g m r) isF (x.1.1, x.1.2.1, l) ∧
        iter (stepB H L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g m r) isF) k (x.1.1, x.1.2.1, l) = some w.1 ∧ w.2 = x.2 + k := by
      have single (h : (match stepB H L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g m r) isF x.1 with
          | some z => force (x.2 + 1) fun n => some (z, n) | none => none) = some w) : ∃ l k, FitB (Trie.ofList p.code) (wordsOf p.data) (light p.data g m r) isF (x.1.1, x.1.2.1, l) ∧
          iter (stepB H L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g m r) isF) k (x.1.1, x.1.2.1, l) = some w.1 ∧ w.2 = x.2 + k := by
        split at h
        · rename_i z e; rw [force_eq] at h; cases h; exact ⟨x.1.2.2, 1, hx, by simp only [iter]; rw [show (x.1.1, x.1.2.1, x.1.2.2) = x.1 from rfl, e], rfl⟩
        · cases h
      simp only [stepC] at hz
      split at hz
      case h_2 => exact single hz
      rename_i ne
      split at hz
      case h_2 => exact single hz
      rename_i B rest e
      split at hz
      case h_2 => exact single hz
      rename_i u run
      rw [force_eq] at hz; cases hz
      obtain ⟨k, as, t⟩ := hK _ _ e
      exact ⟨(L.get x.1.1.1.pc).getD [], B.k, ⟨hx.1, hL _, fun _ => hx.2.2 (by rw [ne]; exact nofun)⟩, block_steps t run, rfl⟩
    have le : w.2 ≤ y.2 := by
      clear hz e
      have mono : ∀ {n a}, iter (stepC K H L (Trie.ofList p.code) (Trie.ofList p.code).meanings (wordsOf p.data) (light p.data g m r) isF) n a = some y → a.2 ≤ y.2 := fun {n} => by
        induction n with
        | zero => rintro _ ⟨⟩; exact Nat.le_refl _
        | succ n ih =>
          intro a h
          rw [iter] at h
          split at h
          case h_2 => cases h
          rename_i b e
          refine Nat.le_trans ?_ (ih h)
          simp only [stepC, force_eq] at e
          repeat' split at e
          all_goals cases e
          all_goals exact Nat.le_add_right ..
      exact mono h
    refine ⟨by omega, fun S lS t => ?_⟩
    rw [show fuel - x.2 = fuel - w.2 + k by omega]
    exact back (x := (x.1.1, x.1.2.1, l)) hL fit lS t e fun f => (iterC_sound hL hK hd hf f h).2

theorem blocks_rule {fuel n code ms D S K y} {ps : List (Nat × Nat × Bool)} {bs}
    (hc : Trie.ofList p.code = code) (hm : code.meanings = ms) (hw : wordsOf p.data = D) (hs : startB g = S)
    (hl : ps.foldl (addB code ms D (light p.data g m r) isF) .nil = L) (hk : List.foldl (addBlock L) .nil bs = K) (h0 : g.mx.isNone = true)
    (h : iter (stepC K H L code ms D (light p.data g m r) isF) n (((S, (true, false), 0), 0, []), 0) = some y) (hn : Nat.ble y.2 fuel = true) (hf : finalT g y.1.1.1 = true) :
    checkOrderAt isF p g m r fuel true = true := by
  subst hc hm hw hs hl hk
  refine blind_of h0 hf fun s le t => ?_
  simp only [finalT, Bool.and_eq_true] at hf
  exact (iterC_sound (good_rows ps .nil fun _ => trivial) (made bs .nil nofun) hf.1.1.1.1 (Nat.le_of_ble_eq_true hn) (x := (((startB g, (true, false), 0), 0, []), 0)) ⟨s, trivial, fun n => absurd rfl n⟩ h).2 _ le t

kernelize Block.run
kernelize stepC
kernelize addBlock

end NistP.Kernel.Flat
