import Small.Bridge.X64Move
/-! Jumps, the stack, wide products and division. -/
namespace Small.X64
open Bridge
open Isa Isa.Core Isa.X86
attribute [local irreducible] store load

theorem nop_does : DoesS .nop [] (.jump none 0) := by
  intro R s σ nx t l u h wi ip e mv
  cases e
  refine ⟨{}, rfl, ?_⟩
  exact goal h (reads_none (n := 0) (b := .imm 0) nofun) [] nofun nofun nofun h.size.1 rfl
    (by rw [ip]; exact Nat.mod_eq_of_lt nx.isLt) mv.up rfl fun ρ e => ⟨fun _ _ => rfl, e ▸ h.flag⟩
theorem jmp_does (o : W) : DoesS .jmp [.rel o] (.jump none o.toNat) := by
  intro R s σ nx t l u h wi ip e mv
  cases e
  exact ⟨{ next := .jump (.add .next (.c o)) }, rfl, goal h (reads_none (n := 0) (b := .imm 0) nofun) [] nofun nofun nofun h.size.1 rfl
    (by rw [ip]; exact (BitVec.toNat_add ..).symm) mv.up rfl fun ρ e => ⟨fun _ _ => rfl, e ▸ h.flag⟩⟩
theorem jcc_does {c k} (hc : cond c = some k) (o : W) : DoesS (.jcc c) [.rel o] (.jump (some k) o.toNat) := by
  intro R s σ nx t l u h wi ip e mv
  simp only [Mop.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨⟨a, b⟩, f, e⟩ := e
  have z := holds h hc f none nx
  refine ⟨{ next := .branch c.holds (.add .next (.c o)) }, rfl, ?_⟩
  dsimp only at e
  cases q : k.holds a b <;> rw [q] at z e <;> cases e
  · exact goal h (reads_none (n := 0) (b := .imm 0) nofun) [] nofun nofun nofun h.size.1 rfl
      (by rw [goes, z]; exact ip) mv.up (congrArg (fun x => [(Op.eval .eqz x 0 0).toNat]) z) fun ρ e => ⟨fun _ _ => rfl, e ▸ h.flag⟩
  · exact goal h (reads_none (n := 0) (b := .imm 0) nofun) [] nofun nofun nofun h.size.1 rfl
      (by rw [goes, z, ip]; exact (BitVec.toNat_add ..).symm) mv.up (congrArg (fun x => [(Op.eval .eqz x 0 0).toNat]) z)
      fun ρ e => ⟨fun _ _ => rfl, e ▸ h.flag⟩

/-- rax and rdx are written, and the flags change. -/
theorem goal_two {R s σ nx u} (h : Rel view s σ) (ip : s.ip = nx.toNat) {x y fl ud lk rq a b l} (hx : (ev none nx σ x).toNat = a) (hy : (ev none nx σ y).toNat = b)
    (hf : ∀ x ∈ fl.map (·.1) ++ ud, x ∈ Machine.flags) (q : ∀ e ∈ rq, ev none nx σ e ≠ 0) (up : Up R (s.reg 4) (((s.set 0 a).set 2 b).reg 4))
    (hl : lk.map (fun e => (ev none nx σ e).toNat) = l) :
    Goal R ⟨none, (0, x) :: (2, y) :: fl, ud, lk, rq, .fall⟩ nx u s { (s.set 0 a).set 2 b with flag := none } σ (σ.rip.toNat :: 0 :: 0 :: 0 :: l) := by
  refine goal h (reads_none (n := 0) (b := .imm 0) nofun) [0, 2] (by decide) ?_ q ((size_set ..).trans ((size_set ..).trans h.size.1)) rfl ip up hl
    fun ρ e => ⟨fun r _ => ?_, nofun⟩
  · intro z m
    simp only [List.map_cons, List.cons_append, List.mem_cons] at m ⊢
    exact m.imp_right (·.imp_right (hf z))
  · have n (d : Nat) (k : d < 16) : d ∉ (fl.map (fun p : Loc × E => (p.1, ev none nx σ p.2)) ++ ud.map fun l => (l, u l)).map (·.1) := fun m => by
      have := flag_iff.1 (hf d (by simpa [Function.comp_def] using m)); omega
    refine (reg_set ((size_set ..).trans h.size.1) (by decide) b r).trans ?_
    rw [reg_set h.size.1 (by decide), e, List.map_cons, List.map_cons, List.cons_append, List.cons_append]
    by_cases r2 : r = 2
    · rw [r2, setAll, setAll_head (n 2 (by decide)), hy]; rfl
    · by_cases r0 : r = 0
      · rw [r0, setAll_head (List.not_mem_cons_of_ne_of_not_mem (show 0 ≠ 2 by decide) (n 0 (by decide))), hx]; rfl
      · simp [r0, r2]
theorem mul_does {b} (hb : b < 16) : DoesS .mul [.r b 64] (.mul2 2 0 b) := by
  intro R s σ nx t l u h wi ip e mv
  cases e
  have p : s.reg 0 * s.reg b / 2 ^ 64 < 2 ^ 64 := by
    rw [h.low hb, h.low (show 0 < 16 by decide)]
    exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' (BitVec.isLt _) (BitVec.isLt _))
  refine ⟨_, by open_sem; simp only [width_r hb (.inr rfl), read_r hb, Option.bind_eq_bind, Option.bind_some]; rfl, ?_⟩
  have : ∀ μ, extra .mul [.r b 64] μ = [(E.reg 0).shr 32, (E.reg b).shr 32] ++ Shows.pushed μ ++ Shows.branch μ := fun _ => by
    simp [extra, Shows.bitMask, Shows.stringStore, Shows.division, Shows.shiftCount, Shows.highHalves, width_r hb, read_r hb, Operand.read, X86.rax, E.trunc, hb]
  rw [this, pushed_load]
  refine goal_two h ip ?_ ?_ (by simp [Machine.flags]) nofun mv.up ?_
  · rw [h.low hb, h.low (show 0 < 16 by decide)]; exact BitVec.toNat_mul ..
  · rw [← nat_toNat p, h.low hb, h.low (show 0 < 16 by decide), ← Nat.shiftRight_eq_div_pow]; rfl
  · simp only [Shows.branch, List.append_nil, List.nil_append, List.map_cons, List.map_nil, ev_high, h.low hb, h.low (show 0 < 16 by decide)]; rfl
theorem div_does {b} (hb : b < 16) : DoesS .div [.r b 64] (.div2 2 0 b) := by
  intro R s σ nx t l u h wi ip e mv
  simp only [Mop.run] at e
  split at e <;> cases e
  next lt =>
  have e0 := h.low (show 0 < 16 by decide)
  have e2 := h.low (show 2 < 16 by decide)
  have eb := h.low hb
  have b0 := (σ.reg 0).isLt
  have bb := (σ.reg b).isLt
  have p : (s.reg 2 * 2 ^ 64 + s.reg 0) / s.reg b < 2 ^ 64 := by
    refine Nat.div_lt_of_lt_mul ?_
    have := Nat.mul_le_mul_right (2 ^ 64) (Nat.succ_le_of_lt lt)
    omega
  have p' : (s.reg 2 * 2 ^ 64 + s.reg 0) % s.reg b < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by omega)) (eb ▸ bb)
  refine ⟨_, by open_sem; simp only [width_r hb (.inr rfl), read_r hb, Option.bind_eq_bind, Option.bind_some]; rfl, ?_⟩
  have : ∀ μ, extra .div [.r b 64] μ = [E.reg 2, E.reg 0, E.reg b] ++ Shows.pushed μ ++ Shows.branch μ := fun _ => by
    simp [extra, Shows.bitMask, Shows.stringStore, Shows.division, Shows.shiftCount, Shows.highHalves, width_r hb, read_r hb, X86.rax, X86.rdx, E.trunc]
  rw [this, pushed_load]
  refine goal_two (fl := []) h ip ?_ ?_ (by simp [Machine.flags]) ?_ mv.up ?_
  · rw [← nat_toNat p, e0, e2, eb]; rfl
  · rw [← nat_toNat p', e0, e2, eb]; rfl
  · intro x m
    rw [List.mem_singleton.1 m]
    show W.ofBool (decide ((σ.reg 2).toNat < (σ.reg b).toNat)) ≠ 0
    rw [← e2, ← eb, decide_eq_true lt]; decide
  · show [(σ.reg 2).toNat, (σ.reg 0).toNat, (σ.reg b).toNat] = [(s.reg 2 * 2 ^ 64 + s.reg 0) / 2 ^ 64, (s.reg 2 * 2 ^ 64 + s.reg 0) % 2 ^ 64, s.reg b]
    rw [e0, e2, eb]; congr 1; omega; congr 1; omega

theorem step_write (a n x sets leaks next nx u σ) :
    Micro.step ⟨some ⟨a, n, 1, false, [x]⟩, sets, [], leaks, [], next⟩ (fun _ => 0) nx u σ =
      some (⟨setAll σ.reg (sets.map (fun p => (p.1, ev none nx σ p.2)) ++ []), σ.mem.write (ev none nx σ a) n [ev none nx σ x], goes none nx σ next⟩,
        ⟨σ.rip, ev none nx σ a, n, true, leaks.map (ev none nx σ)⟩) :=
  (if_pos (by simp [Nat.mod_one])).trans (by cases next <;> rfl)
theorem aligned (t : State) : t.reg view.sp % view.align = 0 := Nat.mod_one _
/-- A word is pushed. -/
theorem goal_push {R s σ nx u t l} (h : Rel view s σ) (wi : Within R s.mem.size) {x : E} {v next ip} (e : pushed R s 4 8 v 8 = some (t, l))
    (hx : (ev none nx σ x).toNat = v) (hn : ip = (goes none nx σ next).toNat) (nb : Shows.branch (pushWord x next) = []) :
    Goal R { pushWord x next with leaks := [] ++ (Shows.pushed (pushWord x next) ++ Shows.branch (pushWord x next)) } nx u s { t with ip := ip } σ
      [σ.rip.toNat, l.headD 0, 8, 1, l.getD 1 0] := by
  unfold pushed at e
  dsimp only at e
  split at e <;> cases e
  next k =>
  have e4 := h.low (show 4 < 16 by decide)
  have p : (σ.reg 4 - 8).toNat = s.reg 4 - 8 := by
    have := (σ.reg 4).isLt
    rw [BitVec.toNat_sub, ← e4] at *; show (2 ^ 64 - 8 + _) % _ = _; omega
  have c : Changes [4] σ.reg (setAll σ.reg [(4, σ.reg 4 - 8)]) := setAll_changes [(4, σ.reg 4 - 8)] _
  have r4 := reg_set h.size.1 (show 4 < 64 by decide) (s.reg 4 - 8)
  have z := regs_low (t := s.set 4 (s.reg 4 - 8)) (τ := ⟨setAll σ.reg [(4, σ.reg 4 - 8)], σ.mem.write (σ.reg 4 - 8) 8 [ev none nx σ x], goes none nx σ next⟩) h [4] (by decide)
    (c.mono fun _ => List.mem_append_left _) fun r _ => by
      rw [r4]; simp only [List.mem_singleton]; split
      · next q => rw [q, ← p]; rfl
      · rfl
  rw [nb, show Shows.pushed (pushWord x next) = [x] from rfl]
  refine ⟨⟨setAll σ.reg [(4, σ.reg 4 - 8)], σ.mem.write (σ.reg 4 - 8) 8 [ev none nx σ x], goes none nx σ next⟩,
    ⟨σ.rip, σ.reg 4 - 8, 8, true, [ev none nx σ x]⟩, step_write ..,
    ⟨⟨(size_set ..).trans h.size.1, by rw [size_store]; exact h.size.2⟩, z.1, ?_,
      flag_kept (s := s) (τ := ⟨_, σ.mem, 0⟩) h c (by decide), aligned _⟩, hn, ?_, ?_, z.2⟩
  · have := h.holds.store8 (p := σ.reg 4 - 8) (x := ev none nx σ x) (v := v) h.size.2 (Nat.le_refl 8) (p ▸ wi.stack k.2) (by rw [hx])
    rwa [p] at this
  · simp only [Machine.words, p, List.map_cons, hx]; rfl
  · show R.allow _ ((s.set 4 (s.reg 4 - 8)).reg 4) _ = true
    rw [r4, if_pos rfl]; exact allow_push p k.1 (by decide) (by decide) k.2
theorem push_does {r} (hr : r < 16) : DoesS .push [.r r 64] (.push 4 8 r) := by
  intro R s σ nx t l u h wi ip e mv
  simp only [Mop.run, show r < 32 by omega, if_true] at e
  refine ⟨pushWord (.reg r) .fall, if_pos hr, ?_⟩
  have : t.ip = s.ip := by unfold pushed at e; dsimp only at e; split at e <;> cases e; rfl
  simp only [Mop.shows, show r < 32 by omega, if_true]
  exact goal_push (ip := t.ip) h wi e (h.low hr).symm (this.trans ip) rfl
theorem call_rel (o : W) : DoesS .call [.rel o] (.call (some 4) (.imm o.toNat)) := by
  intro R s σ nx t l u h wi ip e mv
  simp only [Mop.run, Src.val, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at e
  obtain ⟨⟨t', l'⟩, e, z⟩ := e
  cases z
  exact ⟨pushWord .next (.jump (.add .next (.c o))), rfl, goal_push h wi e ip.symm
    (by rw [ip, Nat.mod_eq_of_lt o.isLt]; exact (BitVec.toNat_add ..).symm) rfl⟩
theorem call_reg {r} (hr : r < 16) : DoesS .call [.r r 64] (.call (some 4) (.reg r)) := by
  intro R s σ nx t l u h wi ip e mv
  simp only [Mop.run, Src.val, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at e
  obtain ⟨⟨t', l'⟩, e, z⟩ := e
  cases z
  exact ⟨pushWord .next (.jump (.reg r)), by open_sem; simp [jumpTarget, hr], goal_push h wi e ip.symm
    (by rw [h.low hr]; exact Nat.mod_eq_of_lt (BitVec.isLt _)) rfl⟩

/-- A word is popped; sets writes it to a register or not. -/
theorem goal_pop {R s σ nx u t} (h : Rel view s σ) (k : inside [R.stack] (s.reg 4) 8 = true) {D : List Nat} {sets next} (hD : ∀ d ∈ 4 :: D, d < 16)
    (hs : sets.map (·.1) = D) (size : t.r.size = 64) (mem : t.mem = s.mem) (fl : t.flag = s.flag) (sp : t.reg 4 = s.reg 4 + 8)
    (ip : t.ip = (goes (some ⟨.reg 4, 8, 1, true, []⟩) nx σ next).toNat)
    (e : ∀ r : Nat, r < 64 → t.reg r = if r ∈ 4 :: D then (setAll σ.reg ((4, σ.reg 4 + 8) :: sets.map fun p : Loc × E =>
      (p.1, ev (some ⟨.reg 4, 8, 1, true, []⟩) nx σ p.2)) r).toNat else s.reg r) :
    Goal R ⟨some ⟨.reg 4, 8, 1, true, []⟩, (4, .add (.reg 4) (.c 8)) :: sets, [], [], [], next⟩ nx u s t σ [σ.rip.toNat, s.reg 4, 8, 0] := by
  have e4 := h.low (show 4 < 16 by decide)
  have c := setAll_changes ((4, σ.reg 4 + 8) :: sets.map fun p : Loc × E => (p.1, ev (some ⟨.reg 4, 8, 1, true, []⟩) nx σ p.2)) σ.reg
  replace c := c.mono (S' := 4 :: D) (by rw [← hs]; simp [Function.comp_def])
  have z := regs_low (τ := ⟨_, σ.mem, goes (some ⟨.reg 4, 8, 1, true, []⟩) nx σ next⟩) h _ hD (c.mono fun _ => List.mem_append_left _) e
  refine ⟨_, _, step_read (fun x k => by obtain rfl := Option.some.inj k; exact ⟨rfl, rfl⟩) _ _ _ _ _ _ _ _ nofun, ?_, ip, by rw [e4]; rfl, ?_, ?_⟩
  · rw [List.map_nil, List.append_nil]
    exact ⟨⟨size, mem ▸ h.size.2⟩, z.1, mem ▸ h.mem, fl ▸ flag_kept (s := s) (τ := ⟨_, σ.mem, 0⟩) h c fun l m => .inl (hD l m), Nat.mod_one _⟩
  · rw [sp]; exact allow_pop e4.symm (by decide) k
  · rw [List.map_nil, List.append_nil]; exact z.2
theorem top {R s σ} (h : Rel view s σ) (wi : Within R s.mem.size) (k : inside [R.stack] (s.reg 4) 8 = true) (nx) :
    (σ.reg 4 + 8).toNat = s.reg 4 + 8 ∧ (ev (some ⟨.reg 4, 8, 1, true, []⟩) nx σ (.m 0)).toNat = load s.mem (s.reg 4) 8 := by
  have e4 := h.low (show 4 < 16 by decide)
  have a := wi.stack k
  have b := h.size.2
  refine ⟨by rw [BitVec.toNat_add, ← e4]; exact Nat.mod_eq_of_lt (by show _ + 8 < _; omega), ?_⟩
  rw [e4] at a ⊢
  exact h.holds.word (Nat.le_refl 8) a
theorem pop_does {r} (hr : r < 16) (h4 : r ≠ 4) : DoesS .pop [.r r 64] (.pop 4 8 r) := by
  intro R s σ nx t l u h wi ip e mv
  simp only [Mop.run, popped, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at e
  obtain ⟨_, ⟨k, z⟩, e⟩ := e
  cases z; cases e
  obtain ⟨a, b⟩ := top h wi k nx
  have sz := (size_set s 4 (s.reg 4 + 8)).trans h.size.1
  have g (x) := (reg_set sz (show r < 64 by omega) (load s.mem (s.reg 4) 8) x).trans (congrArg _ (reg_set h.size.1 (by decide) _ x))
  refine ⟨_, if_neg (by omega), goal_pop (D := [r]) (sets := [(r, .m 0)]) h k (by simp [hr]) rfl ((size_set ..).trans sz) rfl rfl
    (by rw [g, if_neg h4.symm, if_pos rfl]) ip fun x _ => ?_⟩
  rw [g]
  by_cases p : x = r
  · simp [p, setAll, b]
  · by_cases q : x = 4 <;> simp [p, q, setAll, h4.symm, ← a]
theorem ret_does : DoesS .ret [] (.ret (some 4)) := by
  intro R s σ nx t l u h wi ip e mv
  simp only [Mop.run, popped, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at e
  obtain ⟨_, ⟨k, z⟩, e⟩ := e
  cases z; cases e
  obtain ⟨a, b⟩ := top h wi k nx
  have g := reg_set h.size.1 (show 4 < 64 by decide) (s.reg 4 + 8)
  refine ⟨_, rfl, goal_pop (D := []) (sets := []) h k (by decide) rfl ((size_set ..).trans h.size.1) rfl rfl ((g 4).trans (if_pos rfl)) ?_ fun x _ => (g x).trans ?_⟩
  · rw [← b]; rfl
  · by_cases q : x = 4 <;> simp [q, setAll, ← a]

end Small.X64
