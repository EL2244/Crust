import Small.WalkCtl
/-! Calls: the steps around the callee. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
attribute [local irreducible] load store
variable {x : Scope} {y : World}

/-- The operations that move the frame pointer. -/
theorem shifts_sound (ok : x.Ok) {want k pc : Nat} {l : List (Mop × Nat)} {m : State} (hc : Chain x.c x.m0 pc l)
    (e : shifts x.F want l = some k) (hs : Sized m) (hf : Fixed x.c x.m0 m) (ip : m.ip = x.c.P.code + pc) :
    ∃ ls : List (List Nat), ∃ m', k ≤ 2 ∧ Steps x.N k m (ls.map .leak) m' ∧ m'.ip = x.c.P.code + (adv pc k l).1 ∧ m'.mem = m.mem ∧ m'.done = m.done ∧ Sized m' ∧
      m'.reg x.c.T.fp = (m.reg x.c.T.fp + want) % 2 ^ 64 ∧ (∀ r, r ≠ x.c.T.fp → m'.reg r = m.reg r) ∧
      ∀ ex j, Turns (plain pc k l (x.site ex) j) [] (ls.map .leak) (j ()) := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := ok.T.regs
  have one : ∀ {pc n j c} {m : State}, Dec x.c x.m0 pc (.lea x.c.T.fp ⟨x.c.T.fp, none, j, c⟩) n → Sized m → Fixed x.c x.m0 m →
      m.ip = x.c.P.code + pc → ∃ m', Steps x.N 1 m [.leak [x.c.P.code + pc]] m' ∧ m'.ip = x.c.P.code + (pc + n) ∧ m'.mem = m.mem ∧
        m'.done = m.done ∧ Sized m' ∧ ∀ r, m'.reg r = if r = x.c.T.fp then (m.reg x.c.T.fp + c) % 2 ^ 64 else m.reg r :=
    fun {pc n j c m} d hs hf ip => by
      have g := fun r => reg_set (m := m) (d := x.c.T.fp) (v := (m.reg x.c.T.fp + c) % 2 ^ 64) (r := r) hs.1 (by omega)
      exact ⟨{ m.set x.c.T.fp ((m.reg x.c.T.fp + c) % 2 ^ 64) with ip := x.c.P.code + (pc + n) },
        d.step ok.covers ip hf (w := []) (by simp only [Mop.run, Adr.at, Option.elim_none, Nat.zero_shiftLeft, Nat.add_zero]; rfl)
          (.inl ((g _).trans (if_neg t1)).symm), rfl, rfl, rfl, hs.set (low_fits (Nat.mod_lt _ (by decide))), g⟩
  have fp := hs.2 x.c.T.fp
  rw [if_pos (by omega)] at fp
  unfold shifts at e
  split at e
  · cases e
    exact ⟨[], m, by decide, .refl _, ip, rfl, rfl, hs, by omega, fun _ _ => rfl, fun _ _ => .refl _⟩
  · split at e
    · split at e
      · rename_i j
        obtain ⟨rfl, rfl⟩ := j
        obtain ⟨m1, a1, a2, a3, a4, a5, a6⟩ := one hc.1 hs hf ip
        split at e
        · cases e
          exact ⟨[_], m1, by decide, a1, by rw [a2]; simp only [adv, force_eq], a3, a4, a5, by rw [a6, if_pos rfl]; omega,
            fun r g => by rw [a6, if_neg g], fun _ _ => .put_one _ _⟩
        · split at e
          · split at e <;> cases e
            rename_i j
            obtain ⟨rfl, rfl, j⟩ := j
            obtain ⟨m2, b1, b2, b3, b4, b5, b6⟩ := one hc.2.1 a5 (fun a g => a3 ▸ hf a g) a2
            exact ⟨[_, _], m2, by decide, a1.trans b1, by rw [b2]; simp only [adv, force_eq], b3.trans a3, b4.trans a4, b5,
              by rw [b6, if_pos rfl, a6, if_pos rfl]; omega, fun r g => by rw [b6, if_neg g, a6, if_neg g], fun _ _ => .put _ (.put_one _ _)⟩
          · cases e
      · cases e
    · cases e
theorem out_keeps {E : Env} {k : Nat} {vs : List Nat} {s : Ir.St} {r : Events × Bool × Ir.St} (e : out E k vs s = some r) :
    r.2.2.var = s.var ∧ r.2.2.read = s.read ∧ r.2.2.write = s.write := by
  simp only [out, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, -, a, -, e⟩ := e
  split at e
  · cases e; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨b, -, e⟩ := Option.bind_eq_some_iff.1 e
  (repeat' split at e) <;> cases e <;> exact ⟨rfl, rfl, rfl⟩
theorem hook_keeps {E : Env} {d : Dom} {k : Nat} {vs : List Nat} {s : Ir.St} {r : Events × Bool × Ir.St} (e : hook E d k vs s = some r) :
    r.2.2.var = s.var ∧ r.2.2.read = s.read ∧ r.2.2.write = s.write := by
  simp only [hook, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, -, a, -, e⟩ := e
  cases e; exact ⟨rfl, rfl, rfl⟩
/-- The state m1 at the first instruction of the callee g: after the move of the frame pointer and the call. -/
structure Called (x : Scope) (g : Info) (ra : Nat) (m m1 : State) : Prop where
  ip : m1.ip = x.c.P.code + g.at_
  regs : Sized m1 ∧ m1.reg x.c.T.fp = x.fp + x.frame ∧ m1.reg x.c.T.sp = x.spb - x.c.over
  others : ∀ r, r ∉ x.c.T.free ++ x.c.T.own → r ≠ x.c.T.sp → r ≠ x.c.T.fp → m1.reg r = m.reg r
  back : (if x.c.T.pushes then load m1.mem (x.spb - x.c.over) 8 else m1.reg 30) = ra ∧ ra < 2 ^ 64
  room : x.c.over ≤ x.spb
  mem : m1.done = m.done ∧ m1.mem.size = m.mem.size ∧ ∀ a, ¬(x.c.rights.stack.1 ≤ a ∧ a < x.spb) → rd m1.mem a = rd m.mem a
theorem Called.enters (ok : x.Ok) {g : Info} {ra : Nat} {E : Num} {s s1 : Ir.St} {m m1 : State} {args : List Opd} (h : Inv x E s m)
    (hc : Called x g ra m m1) (hl : args.length ≤ 32) (ha : args.zipIdx.all (fun (o, j) => same (fget E.B (64 + j)) (E.opd o)) = true)
    (hv : (args.map (·.val s)).all (· < 2 ^ 64) = true) (hr : x.frame + g.room ≤ x.me.room)
    (hd : over x.c.T + g.deep + (16 - 2 * over x.c.T) ≤ x.me.deep)
    (hs : s1.mem = s.mem ∧ s1.read = s.read ∧ s1.write = s.write ∧ s1.done = s.done) :
    Enters x.c x.m0 g (x.fp + x.frame) (x.spb - x.c.over) ra (args.map (·.val s)) s1 m1 ∧
      load m1.mem (x.spb - x.c.over + x.c.over) 8 = x.ra ∧ x.spb - x.c.over + 16 ≤ x.c.top + x.c.over := by
  obtain ⟨b, val, y⟩ := h
  have fr := ok.frame
  have sp := ok.spb
  have st := ok.stack
  have out : ∀ a, inside (x.c.rights.read ++ x.c.rights.write) a 1 = true → rd m1.mem a = rd m.mem a := fun a k =>
    hc.mem.2.2 a fun j => ok.lay.st j.1 (by omega) k
  refine ⟨⟨hc.ip, hc.regs, fun r i j k => (hc.others r i j k).trans (b.others r i j k), hc.back, ?_, by omega, ?_, hs.2.1.trans b.read,
    fun r k => ?_, ⟨by rw [hs.1, hc.mem.2.1, b.agree.1], by rw [hs.2.2.2, hc.mem.1, b.agree.2.1], fun a k => ?_⟩, hc.mem.2.1.trans b.size,
    fun a k => by rw [out a (inside_left k), b.fixed a k]⟩, ?_, by omega⟩
  · refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    have hj : j < args.length := by simpa using h1
    obtain ⟨p, q⟩ := same_iff.1 (List.all_eq_true.1 ha (args[j], j) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hj)))
    have z := (y.loc (64 + j) (p ▸ q)).1
    rw [Scope.loc, if_neg (by omega), p, ← y.opd q, Scope.word, if_pos (by omega), Nat.add_sub_cancel_left] at z
    simp only [List.getElem_map, List.getElem_range, ← z]
    exact load_same fun i u v => congrArg (· % 256) (out i (inside_right (inside_work (by omega) (by omega)))).symm
  · refine ⟨by omega, by omega, by omega, fun j => ?_⟩
    have := st.2.2.2.1 j
    have : x.c.over = 0 := by simp [Call.over, j]
    omega
  · rcases b.write.1 r (hs.2.2.1 ▸ k) with j | j
    · exact (ok.write0 r j).imp id fun j => by omega
    · exact .inr (by omega)
  · rw [hs.2.1, hs.2.2.1] at k
    rw [hs.1, out a (b.readable ok k).1]; exact b.agree.2.2 a k
  · rw [show x.spb - x.c.over + x.c.over = x.spb by omega, ← b.back]
    exact load_same fun i u v => congrArg (· % 256) (hc.mem.2.2 i (by omega))
theorem Val.clear {val : Nat → Nat} {E : Num} {s s' : Ir.St} {m m' : State} (y : Val x val E s m) (hv : s'.var = s.var)
    (hm : ∀ a, x.fp ≤ a → a < x.fp + x.gap → rd m'.mem a = rd m.mem a) : Val x val E.clear s' m' := by
  have a : E.clear.A = E.A := by simp only [Num.clear]
  have n : E.clear.n = E.n := by simp only [Num.clear]
  have b : ∀ l, fget E.clear.B l = if l < 96 then 0 else fget E.B l := fun l => by simp only [Num.clear]; exact fget_clear
  generalize E.clear = E' at a n b
  refine ⟨fun v k => by rw [a] at k ⊢; rw [hv]; exact y.var v k, fun l => ?_, n ▸ y.n,
    fun v => by unfold Num.Has; rw [a, n]; exact y.hasA v, fun l => ?_⟩
  · rw [b]
    split
    · exact fun k => absurd rfl k
    · refine fun k => ⟨?_, (y.loc l k).2⟩
      have := y.loc l k
      rw [← this.1, Scope.loc, Scope.loc, if_neg (by omega), if_neg (by omega), Scope.word, if_neg (by omega)]
      exact load_same fun i u v => congrArg (· % 256) (hm i (by omega) (by omega))
  · unfold Num.Has
    rw [b, n]
    split
    · exact y.has_zero
    · exact y.hasB l
/-- After the callee has returned and the frame pointer is back. -/
theorem Called.back_inv (ok : x.Ok) {g : Info} {ra : Nat} {E : Num} {s s1 u s' : Ir.St} {m m1 m2 m3 : State} (h : Inv x E s m)
    (hc : Called x g ra m m1) (hs : s1.read = s.read ∧ s1.write = s.write)
    (hl : Leaves x.c (x.fp + x.frame) (x.spb - x.c.over) ra s1 u m1 m2)
    (h3 : m3.mem = m2.mem ∧ m3.done = m2.done ∧ Sized m3 ∧ m3.reg x.c.T.fp = x.fp ∧ ∀ r, r ≠ x.c.T.fp → m3.reg r = m2.reg r)
    (hu : s'.var = s.var ∧ s'.read = s.read ∧ s'.write = s.write ∧ s'.mem = u.mem ∧ s'.done = u.done) :
    Inv x E.clear s' m3 := by
  obtain ⟨b, val, y⟩ := h
  have fr := ok.frame
  have sp := ok.spb
  have t1 := ok.T.regs.1
  have rm := hc.room
  have keep : ∀ a, inside s.write a 1 = false → ¬(x.fp + x.frame ≤ a ∧ a < x.c.P.work + x.c.work) →
      ¬(x.c.rights.stack.1 ≤ a ∧ a < x.spb) → x.c.foreign a = false → rd m3.mem a = rd m.mem a := fun a i j k f => by
    rw [h3.1, hl.frame a (hs.2 ▸ i) j (by omega) f, hc.mem.2.2 a k]
  have hid : ∀ a, (x.fp ≤ a ∧ a < x.fp + x.gap) ∨ (x.spb ≤ a ∧ a < x.spb + 8) → rd m3.mem a = rd m.mem a := fun a k => by
    have w : ¬(x.c.rights.stack.1 ≤ a ∧ a < x.c.top + x.c.over ∧ x.c.P.work ≤ a ∧ a < x.c.P.work + x.c.work) :=
      fun ⟨i, j, u, v⟩ => ok.lay.st i j (inside_right (inside_work u (by omega)))
    refine keep a (Bool.eq_false_iff.2 fun j => ?_) (by omega) (by omega)
      (k.elim (fun _ => own_rw (inside_right (inside_work (by omega) (by omega)))) fun _ => ok.lay.own (by omega) (by omega))
    have := b.hidden ok (inside_right j); omega
  refine ⟨⟨⟨h3.2.2.1, h3.2.2.2.1, by rw [h3.2.2.2.2 _ t1, hl.regs.2.1]; omega⟩,
    fun r i j k => by rw [h3.2.2.2.2 r k, hl.regs.2.2 r i j k, hc.others r i j k, b.others r i j k], ?_,
    by rw [h3.1, hl.size, hc.mem.2.1, b.size], hu.2.1.trans b.read, hu.2.2.1 ▸ b.write,
    ⟨by rw [hu.2.2.2.1, h3.1]; exact hl.agree.1, by rw [hu.2.2.2.2, h3.2.1]; exact hl.agree.2.1, fun a k => ?_⟩, fun a k => ?_,
    fun a i j k f => ?_⟩, val, y.clear hu.1 fun a u v => hid a (.inl ⟨u, v⟩)⟩
  · rw [← b.back]; exact load_same fun i u v => congrArg (· % 256) (hid i (.inr ⟨u, v⟩))
  · rw [hu.2.2.2.1, h3.1]; exact hl.agree.2.2 a (by rw [hu.2.1, hu.2.2.1, ← hs.1, ← hs.2] at k; exact k)
  · rw [← b.fixed a k, keep a (Bool.eq_false_iff.2 fun j => ok.lay.rw k (b.writable ok j))
      (fun j => ok.lay.rw k (inside_work (by omega) (by omega))) (fun j => ok.lay.st j.1 (by omega) (inside_left k)) (own_rw (inside_left k))]
  · rw [← b.frame a i j k f]
    refine keep a (Bool.eq_false_iff.2 fun g => ?_) (by omega) (by omega) f
    obtain ⟨r, hr, u, v⟩ := inside_iff.1 g
    rcases b.write.1 r hr with w | w
    · rw [inside_iff.2 ⟨r, w, u, v⟩] at i; cases i
    · omega
/-- After the callee has returned for this function. -/
theorem Called.far (ok : x.Ok) {g : Info} {ra : Nat} {s u : Ir.St} {m m1 m2 : State} (b : Base x s m) (hc : Called x g ra m m1)
   
    (hl : Leaves x.c (x.fp + x.frame) (x.spb - x.c.over + 16 - x.c.over) x.ra s u m1 m2) : Leaves x.c x.fp x.sp x.ra x.s0 u x.mE m2 := by
  have fr := ok.frame
  have sp := ok.spb
  have rm := hc.room
  refine ⟨hl.ip, ⟨hl.regs.1, by rw [hl.regs.2.1]; omega,
    fun r i j k => by rw [hl.regs.2.2 r i j k, hc.others r i j k, b.others r i j k, ok.entry.2.2 r i j k]⟩,
    ⟨hl.agree.1, hl.agree.2.1, fun a k => hl.agree.2.2 a (inside_mono k fun r hr => ?_)⟩, by rw [hl.size, hc.mem.2.1, b.size, ok.entry.1],
    fun a i j k f => ?_⟩
  · rcases List.mem_append.1 hr with g | g
    · exact List.mem_append_left _ (b.read ▸ ok.entry.2.1 ▸ g)
    · exact List.mem_append_right _ (b.write.2 r g)
  · rw [← b.frame a i j k f, ← hc.mem.2.2 a (by omega)]
    refine hl.frame a (Bool.eq_false_iff.2 fun g => ?_) (by omega) (by omega) f
    obtain ⟨r, hr, u, v⟩ := inside_iff.1 g
    rcases b.write.1 r hr with w | w
    · rw [inside_iff.2 ⟨r, w, u, v⟩] at i; cases i
    · omega

end Small
