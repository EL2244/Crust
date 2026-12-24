import Small.X64
import Small.Bridge.KitRel
import Small.Bridge.KitMem
import Small.Bridge.KitLanes
/-! The vector instructions of x86-64 do their operations. -/
namespace Small.X64
open Bridge
open Isa Isa.Core X86 X86.Vec

theorem adr_eval {V : Core.State} {s : State} (h : Rel view s V) {m a} (e : adr m = some a) (y nx ld) :
    (m.addr.eval y nx V.reg ld).toNat = a.at s ∧ m.bcast = false := by
  obtain ⟨base, index, sym, disp, size, bc, rel⟩ := m
  unfold adr at e
  dsimp only at e
  split at e
  · split at e <;> cases e
    next k => exact ⟨by simp [MemOp.addr, E.add, E.op2, E.reg, E.c, E.eval, Src.eval, Op.eval, Adr.at, h.low k, BitVec.toNat_add], rfl⟩
  · split at e <;> cases e
    next b x k c =>
    obtain ⟨c1, c2, c3⟩ := c
    refine ⟨?_, rfl⟩
    have := (V.reg x).isLt
    rcases c3 with rfl | rfl | rfl | rfl <;>
      simp [MemOp.addr, E.add, E.op2, E.reg, E.c, E.nat, E.eval, Src.eval, Op.eval, Adr.at, h.low c1, h.low c2, BitVec.toNat_add,
        BitVec.toNat_mul, Nat.shiftLeft_eq, show Nat.log2 1 = 0 by decide, show Nat.log2 2 = 1 by decide, show Nat.log2 4 = 2 by decide, show Nat.log2 8 = 3 by decide] <;> omega
  · cases e
theorem adr_plain {m a} (e : adr m = some a) : m.bcast = false := by
  unfold adr at e
  split at e <;> first | assumption | cases e

def quiet (m : VMn) : Bool :=
  !([.prefetcht0, .prefetcht1, .prefetcht2, .prefetchnta, .prefetchw].contains m || [.vpexpandq, .vpcompressb, .vpcompressw, .vpcompressd].contains m)
theorem sem_quiet {i : Instr} {mn μ} (h0 : i.mn = .v mn) (hm : i.mask = 0) (q : quiet mn = true) (e : semV mn i = some μ)
    (n : μ.next = .fall) (p : μ.sets = [] ∨ μ.acc.toList.flatMap (·.store) = []) : sem (i.seenBy Machine.observer) = some μ := by
  have a : Instr.effect (i.seenBy Machine.observer) = some μ := by
    obtain ⟨m, ops, k, z, f, ev, vx, sees⟩ := i
    cases h0
    rw [← e]; cases mn <;> rfl
  have b : (i.seenBy Machine.observer).shown μ = [] := by
    obtain ⟨m, ops, k, z, f, ev, vx, sees⟩ := i
    cases h0; cases hm
    simp only [quiet, Bool.not_eq_true', Bool.or_eq_false_iff] at q
    have c : Shows.pushed μ = [] := by unfold Shows.pushed; rcases p with p | p <;> simp [p]
    simp [Instr.shown, LeakRule.all, Instr.seenBy, Machine.observer, LeakRule.shows, c, Shows.prefetch, Shows.bitMask, Shows.accessMask, Shows.predicate,
      Shows.stringStore, Shows.division, Shows.urshr, Shows.dot, Shows.fmov, Shows.shiftCount, Shows.highHalves, Shows.branch, n, q.1, q.2, -List.contains_cons, -List.contains_eq_mem]
    exact ⟨fun z => absurd z (by decide), fun z => absurd z (by decide)⟩
  rw [sem, a, Option.map_some, b, List.append_nil]

theorem rel_wide {s : State} {σ : Core.State} (h : Rel view s σ) {d : Nat} (hd : d < 16) (x y nx : W) :
    let τ : Core.State := ⟨setAll σ.reg [(.v d 0, x), (.v d 1, y)], σ.mem, nx⟩
    Rel view (s.set (32 + d) (x.toNat + 2 ^ 64 * y.toNat)) τ ∧ view.T.keeps σ τ = true := by
  intro τ
  have c : Changes [.v d 0, .v d 1] σ.reg τ.reg := setAll_changes [(.v d 0, x), (.v d 1, y)] σ.reg
  have w : Small.Bridge.wide τ.reg d = x.toNat + 2 ^ 64 * y.toNat := by simp [Small.Bridge.wide, τ, setAll, Loc.v]
  have r := regs_wide (t := s.set (32 + d) (x.toNat + 2 ^ 64 * y.toNat)) h hd c fun r _ => by rw [reg_set h.size.1 (by omega), w]
  exact ⟨⟨⟨(size_set ..).trans h.size.1, h.size.2⟩, r.1, h.mem, flag_kept (s := s) h c (by simp [Loc.v]; loc_omega), Nat.mod_one _⟩, r.2⟩
theorem sp_wide {s : State} (h : s.r.size = 64) {d : Nat} (hd : d < 16) (v : Nat) : (s.set (32 + d) v).reg view.sp = s.reg view.sp := by
  rw [reg_set h (by omega), if_neg (by show ¬ 4 = _; omega)]

/-- An operation that writes the vector register d and shows nothing. -/
theorem does_lanes {i : Instr} {m : Mop} {d : Nat} (hd : d < 16) {e0 e1 : E}
    (e : sem (i.seenBy Machine.observer) = some { sets := [(.v d 0, e0), (.v d 1, e1)] })
    (k : ∀ R s σ nx, Rel view s σ → m.run R s s.flag = some (s.set (32 + d) ((e0.eval (fun _ => 0) nx σ.reg fun _ => 0).toNat +
      2 ^ 64 * (e1.eval (fun _ => 0) nx σ.reg fun _ => 0).toNat), []))
    (z : ∀ ip, m.shows ip [] = [ip, 0, 0, 0]) : Does view i m := fun R s σ nx t l u h w ip r g => by
  rw [k R s σ nx h] at r
  cases r
  have a := rel_wide h hd (e0.eval (fun _ => 0) nx σ.reg fun _ => 0) (e1.eval (fun _ => 0) nx σ.reg fun _ => 0) nx
  exact ⟨_, _, _, e, rfl, a.1, ip, (z _).symm, allow_none (.inl (sp_wide h.size.1 hd _).symm), a.2⟩
/-- A load of n bytes into the vector register d. -/
theorem does_load {i : Instr} {mo : MemOp} {a : Adr} (ha : adr mo = some a) {d n : Nat} (hd : d < 16) {e1 : E}
    (e : sem (i.seenBy Machine.observer) =
      some { acc := some { addr := mo.addr, size := n, align := 1, load := true }, sets := [(.v d 0, .m 0), (.v d 1, e1)] })
    (k : n = 8 ∧ e1 = zero ∨ n = 16 ∧ e1 = .m 1) : Does view i (.get n (32 + d) (.mem a)) := fun R s σ nx t l u h w ip r g => by
  have p := (adr_eval h ha (fun _ => 0) nx fun _ => 0).1
  generalize hx : mo.addr.eval (fun _ => 0) nx σ.reg (fun _ => 0) = x at p
  simp only [Mop.run, Src.val, ← p] at r
  split at r
  · next c =>
    cases r
    have b := w.read c
    have v : load s.mem x.toNat n = (σ.mem.word x n 0).toNat + 2 ^ 64 * (e1.eval (fun _ => 0) nx σ.reg (σ.mem.word x n)).toNat := by
      rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← h.holds.word (Nat.le_refl _) b, show (zero.eval _ _ _ _).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero]
      · rw [← h.holds.word16 b]; rfl
    have a := rel_wide h hd (σ.mem.word x n 0) (e1.eval (fun _ => 0) nx σ.reg (σ.mem.word x n)) nx
    rw [v]
    refine ⟨_, _, ⟨σ.rip, x, n, false, []⟩, e, ?_, a.1, ip, rfl, allow_load (.inl (sp_wide h.size.1 hd _).symm) c, a.2⟩
    subst hx; simp only [Micro.step, Nat.mod_one]; rfl
  · cases r

variable {i : Instr} {d r : Nat}
theorem does_store {mo a} (ha : adr mo = some a) (hr : r < 16)
    (e : sem (i.seenBy Machine.observer) =
      some { acc := some { addr := mo.addr, size := 16, align := 1, store := [.reg (.v r 0), .reg (.v r 1)] } }) :
    Does view i (.put 16 a (32 + r)) := fun R s σ nx t l u h w ip run g => by
  have p := (adr_eval h ha (fun _ => 0) nx fun _ => 0).1
  generalize hx : mo.addr.eval (fun _ => 0) nx σ.reg (fun _ => 0) = x at p
  simp only [Mop.run, ← p] at run
  split at run
  case isFalse => cases run
  next c =>
  have st := h.holds.store16 (x := σ.reg (.v r 0)) (y := σ.reg (.v r 1)) h.size.2 (w.write c) ((h.wide hr).trans (by rw [Small.Bridge.wide]))
  have sz := size_store (s.reg (32 + r)) 16 s.mem x.toNat
  generalize Small.store s.mem x.toNat (s.reg (32 + r)) 16 = M at st sz run
  cases run
  have rel : Rel view { s with mem := M } ⟨σ.reg, σ.mem.write x 16 [σ.reg (.v r 0), σ.reg (.v r 1)], nx⟩ :=
    ⟨⟨h.size.1, sz ▸ h.size.2⟩, h.reg, st, h.flag, h.align⟩
  refine ⟨_, _, ⟨σ.rip, x, 16, true, []⟩, e, ?_, rel, ip, rfl,
    allow_store (.inl rfl) c, keeps_of (S := []) (fun _ _ => rfl) nofun⟩
  subst hx; simp only [Micro.step, Nat.mod_one]; rfl
theorem does_down (hd : d < 16) (hr : r < 16) (e : sem (i.seenBy Machine.observer) = some { sets := [(d, .reg (.v r 0))] }) :
    Does view i (.get 8 d (.reg (32 + r))) := fun R s σ nx t l u h w ip run g => by
  have v : s.reg (32 + r) % 2 ^ (8 * 8) = (σ.reg (.v r 0)).toNat := by
    have := (σ.reg (.v r 0)).isLt
    rw [h.wide hr, Small.Bridge.wide]; omega
  simp only [Mop.run, Src.val, v] at run
  cases run
  let τ : Core.State := ⟨setAll σ.reg [(d, σ.reg (.v r 0))], σ.mem, nx⟩
  have c : Changes [d] σ.reg τ.reg := setAll_changes [(d, σ.reg (.v r 0))] σ.reg
  have q := regs_low (t := s.set d (σ.reg (.v r 0)).toNat) h [d] (by simpa using hd) (c.mono fun l m => List.mem_append_left _ m) fun x _ => by
    rw [reg_set h.size.1 (by omega)]; by_cases z : x = d <;> simp [z, τ, setAll]
  exact ⟨_, τ, _, e, rfl, ⟨⟨(size_set ..).trans h.size.1, h.size.2⟩, q.1, h.mem, flag_kept (s := s) h c (by simp; loc_omega), Nat.mod_one _⟩, ip, rfl,
    allow_none g.up, q.2⟩

/-- Element by element. -/
theorem does_map {w : Nat} (hw : Elem w) {op : Alu} (ho : op matches .add | .sub | .mul) (hd : d < 16) (hr : r < 16) {f : E → E → E}
    (e : sem (i.seenBy Machine.observer) = some { sets := [(.v d 0, pack w (fun j => f (el (.v d 128) w j) (el (.v r 128) w j)) 0),
      (.v d 1, pack w (fun j => f (el (.v d 128) w j) (el (.v r 128) w j)) 1)] })
    (k : ∀ a b y nx ρ ld, (b.eval y nx ρ ld).toNat < 2 ^ w →
      ((f a b).eval y nx ρ ld).toNat % 2 ^ w = op.eval w (a.eval y nx ρ ld).toNat (b.eval y nx ρ ld).toNat) :
    Does view i (.vec op w (32 + d) (32 + d) (.reg (32 + r))) :=
  does_lanes hd e (fun R s σ nx h => by
    rw [Mop.run, h.wide hd, h.wide hr, pack_eval, pack_eval, lanes_pack hw (f := op.eval w) (fun x y a b => eval_lt (by cases op <;> simp_all) a (.inr b))]
    intro j hj
    rw [k, el_eval, el_eval, elW_toNat hw _ _ hj, elW_toNat hw _ _ hj]
    rw [el_eval, elW_toNat hw _ _ hj]; exact Nat.mod_lt _ (Nat.two_pow_pos w)) fun _ => rfl
theorem does_shift {w c : Nat} (hw : Elem w) (hc : c < w) {op : Alu} {o : Op} (ho : op = .shl ∧ o = .shl ∨ op = .shr ∧ o = .shr) (hd : d < 16)
    (e : sem (i.seenBy Machine.observer) = some { sets := [(.v d 0, pack w (fun j => .op2 o (el (.v d 128) w j) (.nat c)) 0),
      (.v d 1, pack w (fun j => .op2 o (el (.v d 128) w j) (.nat c)) 1)] }) :
    Does view i (.vec op w (32 + d) (32 + d) (.imm c)) :=
  does_lanes hd e (fun R s σ nx h => by
    have le : w ≤ 64 := by rcases hw with e | e | e | e <;> omega
    rw [Mop.run, h.wide hd, pack_eval, pack_eval, lanes_pack hw (f := fun x _ => op.eval w x c) (b := 0)
      (fun x y a b => by rcases ho with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact eval_lt rfl a (.inl rfl))]
    intro j hj
    rw [← elW_toNat hw _ _ hj, ← el_eval (fun _ => 0) nx σ.reg (fun _ => 0) d 128]
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact elem_shl le hc ..
    · exact elem_shr le hc _ _ (by rw [el_eval, elW_toNat hw _ _ hj]; exact Nat.mod_lt _ (Nat.two_pow_pos w))) fun _ => rfl
theorem does_bits {op : Alu} (hd : d < 16) (hr : r < 16) {e0 e1 : E}
    (e : sem (i.seenBy Machine.observer) = some { sets := [(.v d 0, e0), (.v d 1, e1)] })
    (k : ∀ y nx ρ ld, (e0.eval y nx ρ ld).toNat = op.eval 64 (ρ (.v d 0)).toNat (ρ (.v r 0)).toNat ∧
      (e1.eval y nx ρ ld).toNat = op.eval 64 (ρ (.v d 1)).toNat (ρ (.v r 1)).toNat) :
    Does view i (.vec op 64 (32 + d) (32 + d) (.reg (32 + r))) :=
  does_lanes hd e (fun R s σ nx h => by rw [Mop.run, h.wide hd, h.wide hr, lanes_two, (k ..).1, (k ..).2]) fun _ => rfl
theorem does_dup {w : Nat} (hw : Elem w) (hd : d < 16) (hr : r < 16) {f : Nat → E}
    (e : sem (i.seenBy Machine.observer) = some { sets := [(.v d 0, pack w f 0), (.v d 1, pack w f 1)] })
    (k : ∀ j < 128 / w, f j = el (.v r 128) w 0) : Does view i (.dup w (32 + d) (32 + r)) :=
  does_lanes hd e (fun R s σ nx h => by
    rw [Mop.run, h.wide hr, pack_eval, pack_eval, splat_pack hw]
    intro j hj
    rw [k j hj, el_eval, elW_toNat hw _ _ (by omega)]; simp) fun _ => rfl

theorem vector_does {i : Instr} {m mn} (h0 : i.mn = .v mn) (hm : i.mask = 0 ∧ i.zero = false) (h : vector mn i.ops = some m) : Does view i m := by
  have S {μ} := @sem_quiet i mn μ h0 hm.1
  obtain ⟨_, ops, k, z, f', ev, vx, sees⟩ := i
  cases h0
  obtain ⟨rfl, rfl⟩ : k = 0 ∧ z = false := hm
  dsimp only at h
  unfold vector at h
  split at h
  · split at h
    · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
      have b := adr_plain ha
      exact does_load ha ‹_› (S rfl (by simp [semV, sseMove, same, Vec.load, memOf, lane, b]) rfl (.inr rfl)) (.inr ⟨rfl, rfl⟩)
    · cases h
  · split at h
    · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
      have b := adr_plain ha
      exact does_store ha ‹_› (S rfl (by simp [semV, sseMove, Vec.store, b]; rfl) rfl (.inl rfl))
    · cases h
  · split at h <;> cases h
    next d r c =>
    exact does_lanes c.1 (S rfl (by simp [semV, sseMove, same, Vec.load, memOf, show r < 32 by omega]; exact ⟨rfl, rfl⟩) rfl (.inr rfl))
      (fun R s σ nx h => by rw [Mop.run, Src.val, h.wide c.2, Nat.mod_eq_of_lt (wide_lt ..)]; rfl) fun _ => rfl
  · split at h <;> cases h
    next d r c =>
    exact does_lanes c.1 (S rfl (by simp [semV, movScalar, Vec.scalar, Vec.load, memOf, c.2]; exact ⟨rfl, rfl⟩) rfl (.inr rfl))
      (fun R s σ nx h => by rw [Mop.run, Src.val, h.low c.2, Nat.mod_eq_of_lt (BitVec.isLt _)]; rfl) fun _ => rfl
  · split at h
    · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
      have b := adr_plain ha
      exact does_load ha ‹_› (S rfl (by simp [semV, movScalar, Vec.scalar, Vec.load, memOf, b]) rfl (.inr rfl)) (.inl ⟨rfl, rfl⟩)
    · cases h
  · split at h <;> cases h
    next d r c => exact does_down c.1 c.2 (S rfl rfl rfl (.inr rfl))
  · split at h <;> cases h
    next d r v c =>
    obtain ⟨c1, c2, rfl⟩ := c
    refine does_dup (by simp [Elem]) c1 c2 (f := fun j => el (.v r 128) 32 (j / 4 * 4 + (imm8 0 >>> (2 * (j % 4))) % 4)) (S rfl ?_ rfl (.inr rfl)) fun j hj => ?_
    · simp [semV, sse, isBcast, memOf, shuf4, unI, same, vec, setLanes, Vec.load, List.range_succ, c1, c2, show d < 32 by omega, show r < 32 by omega]
    · rw [Nat.div_eq_of_lt (show j < 4 from hj)]; simp [imm8]
  · split at h <;> cases h
    next d r c =>
    obtain ⟨c1, rfl⟩ := c
    refine does_lanes c1 (e0 := .reg (.v r 0)) (e1 := .reg (.v r 0)) (S rfl ?_ rfl (.inr rfl)) (fun R s σ nx h => ?_) fun _ => rfl
    · simp [semV, sse, isBcast, memOf, unpack, bin, same, vec, setLanes, Vec.load, List.range_succ, c1, show r < 32 by omega, pack, el, lane]
    · have := (σ.reg (.v r 0)).isLt
      rw [Mop.run, h.wide c1, show Small.Bridge.wide σ.reg r % 2 ^ 64 = (σ.reg (.v r 0)).toNat by rw [Small.Bridge.wide]; omega]
      simp only [show 128 / 64 = 2 from rfl, splat, Nat.mul_zero, Nat.add_zero]; rfl
  · split at h
    · next d r _ _ c =>
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      have e {w f} : sse ⟨.v mn, [.v d 128, .v r 128], 0, false, f', ev, vx, sees⟩ true (map2 · w f) = some { sets :=
          [(.v d 0, pack w (fun j => f (el (.v d 128) w j) (el (.v r 128) w j)) 0), (.v d 1, pack w (fun j => f (el (.v d 128) w j) (el (.v r 128) w j)) 1)] } := by
        simp [sse, isBcast, memOf, map2, bin, same, vec, setLanes, Vec.load, List.range_succ, c.1, c.2, show d < 32 by omega, show r < 32 by omega]
      have e2 (o f) : sse2 ⟨.v mn, [.v d 128, .v r 128], 0, false, f', ev, vx, sees⟩ o f = some { sets :=
          [(.v d 0, o.elim id (fun z x => if r = d then z else x) (f (.reg (.v d 0)) (.reg (.v r 0)))),
           (.v d 1, o.elim id (fun z x => if r = d then z else x) (f (.reg (.v d 1)) (.reg (.v r 1))))] } := by
        cases o <;> simp [sse2, same, Vec.load, memOf, lane, show r < 32 by omega]
      unfold packed at hx
      split at hx <;> cases hx
      iterate 3 exact does_map (by simp [Elem]) rfl c.1 c.2 (S rfl e rfl (.inr rfl)) fun _ _ _ _ _ _ _ => elem_add (by decide) ..
      iterate 3 exact does_map (by simp [Elem]) rfl c.1 c.2 (S rfl e rfl (.inr rfl)) fun _ _ _ _ _ _ => elem_sub (by simp [Elem]) _ _
      · exact does_map (by simp [Elem]) rfl c.1 c.2 (S rfl e rfl (.inr rfl)) fun _ _ _ _ _ _ _ => elem_mul (by decide) ..
      · exact does_bits c.1 c.2 (S rfl (e2 none .and) rfl (.inr rfl)) fun _ _ _ _ => ⟨BitVec.toNat_and .., BitVec.toNat_and ..⟩
      · exact does_bits c.1 c.2 (S rfl (e2 none .or) rfl (.inr rfl)) fun _ _ _ _ => ⟨BitVec.toNat_or .., BitVec.toNat_or ..⟩
      · refine does_bits c.1 c.2 (S rfl (e2 (some zero) .xor) rfl (.inr rfl)) fun _ _ _ _ => ?_
        simp only [Option.elim]
        split
        · next z => rw [z]; exact ⟨(Nat.xor_self _).symm, (Nat.xor_self _).symm⟩
        · exact ⟨BitVec.toNat_xor .., BitVec.toNat_xor ..⟩
    · cases h
  · next d v =>
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    split at h <;> cases h
    next c =>
    have e {w o} (hw : v.toNat < 256) (ho : o ≠ .sar) : sse ⟨.v mn, [.v d 128, .imm v], 0, false, f', ev, vx, sees⟩ true (Vec.shift · w o) = some { sets :=
        [(.v d 0, pack w (fun j => .op2 o (el (.v d 128) w j) (.nat v.toNat)) 0), (.v d 1, pack w (fun j => .op2 o (el (.v d 128) w j) (.nat v.toNat)) 1)] } := by
      simp [sse, isBcast, memOf, Vec.shift, same, vec, setLanes, Vec.load, List.range_succ, c.1, show d < 32 by omega, imm8, Nat.mod_eq_of_lt hw, ho]
    unfold moved at hx
    split at hx <;> cases hx
    iterate 3 exact does_shift (by simp [Elem]) c.2 (.inl ⟨rfl, rfl⟩) c.1 (S rfl (e (by have := c.2; omega) nofun) rfl (.inr rfl))
    iterate 3 exact does_shift (by simp [Elem]) c.2 (.inr ⟨rfl, rfl⟩) c.1 (S rfl (e (by have := c.2; omega) nofun) rfl (.inr rfl))
  · cases h

end Small.X64
