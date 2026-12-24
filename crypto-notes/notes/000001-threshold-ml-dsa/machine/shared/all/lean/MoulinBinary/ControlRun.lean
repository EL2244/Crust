import Processor.Stmt
import Processor.Run
import Small.X64Fast
/-! Runs of a call with registers and memory as two numbers, which the kernel evaluates fast. No theorem on security uses them. -/
namespace Threshold.Processor.Control
open Lang hiding W
open Isa Isa.Core
open Small.X64 (nat bits nat_eq bits_eq)

/-- Cell i of w bits of the number n, low cell first. -/
def cell (w n i : Nat) : BitVec w := .ofNat w (n >>> (w * i))
def put (w n i : Nat) (v : BitVec w) : Nat := n ^^^ (cell w n i ^^^ v).toNat <<< (w * i)
theorem cell_put (w n i j : Nat) (v : BitVec w) : cell w (put w n i v) j = if j = i then v else cell w n j := by
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  have e : (cell w (put w n i v) j).getLsbD k = ((cell w n j).getLsbD k ^^ (decide (w * i ≤ w * j + k) && (cell w n i ^^^ v).getLsbD (w * j + k - w * i))) := by
    simp only [cell, put, BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_shiftLeft, BitVec.testBit_toNat]
  rw [e]
  split
  · subst j; simp
  · next z =>
    rcases Nat.lt_or_gt_of_ne z with y | y
    · have := Nat.mul_le_mul_left w (show j + 1 ≤ i from y)
      rw [decide_eq_false (by rw [Nat.mul_succ] at this; omega)]; simp
    · have := Nat.mul_le_mul_left w (show i + 1 ≤ j from y)
      rw [BitVec.getLsbD_of_ge (cell w n i ^^^ v) _ (by rw [Nat.mul_succ] at this; omega)]; simp
/-- The number n above a check sum of 64 bits. The kernel hashes a number by its low bits, and finds terms faster if these differ. -/
def pack (n : Nat) : Nat := n <<< 64 + n % (2 ^ 61 - 1)
def slot (w n i : Nat) : BitVec w := .ofNat w (n >>> (64 + w * i))
def up (R M ip : Nat) : State := ⟨slot 64 R, fun a => slot 8 M a.toNat, .ofNat 64 ip⟩
theorem slot_eq (w n i : Nat) : slot w n i = cell w (n >>> 64) i := by rw [slot, Nat.shiftRight_add]; rfl
theorem slot_pack (w n i : Nat) : slot w (pack n) i = cell w n i := by
  rw [slot_eq, pack, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; congr 1; omega

section
variable {α : Type}
/-- k on the number n with the values f in the cells l. -/
def puts (w : Nat) (f : Nat → BitVec w) : List Nat → Nat → (Nat → α) → α
  | [], n, k => k n
  | i :: l, n, k => nat (pack (put w (n >>> 64) i (f i))) fun n => puts w f l n k
def nats : List Nat → (List Nat → α) → α
  | [], k => k []
  | x :: l, k => nat x fun x => nats l fun l => k (x :: l)
def octets : List Byte → (List Byte → α) → α
  | [], k => k []
  | x :: l, k => bits x fun x => octets l fun l => k (x :: l)
def leaks : Events → (Events → α) → α
  | [.leak l], k => nats l fun l => k [.leak l]
  | l, k => k l
theorem puts_eq {w f} (k : Nat → α) : ∀ l n, ∃ m, puts w f l n k = k m ∧ ∀ j, slot w m j = if j ∈ l then f j else slot w n j
  | [], n => ⟨n, rfl, by simp⟩
  | i :: l, n => by
    obtain ⟨m, a, b⟩ := puts_eq k l (pack (put w (n >>> 64) i (f i)))
    refine ⟨m, by rw [puts, nat_eq, a], fun j => ?_⟩
    rw [b, slot_pack, cell_put, slot_eq]
    by_cases x : j ∈ l <;> by_cases y : j = i <;> simp [x, y]
theorem nats_eq : ∀ l (k : List Nat → α), nats l k = k l
  | [], _ => rfl
  | x :: l, k => by rw [nats, nat_eq, nats_eq l]
theorem octets_eq : ∀ l (k : List Byte → α), octets l k = k l
  | [], _ => rfl
  | x :: l, k => by rw [octets, bits_eq, octets_eq l]
theorem leaks_eq (l) (k : Events → α) : leaks l k = k l := by unfold leaks; split <;> simp only [nats_eq]
/-- k on the numbers of the state t, which differs from up R M in the registers rs and at the addresses ms only. -/
def down (R M : Nat) (t : State) (rs ms : List Nat) (k : Nat → Nat → Nat → α) : α :=
  puts 64 t.reg rs R fun R => puts 8 (fun a => t.mem (.ofNat 64 a)) ms M fun M => nat t.rip.toNat (k R M)
def Near (s t : State) (rs ms : List Nat) : Prop := (∀ l ∉ rs, t.reg l = s.reg l) ∧ ∀ a : W, a.toNat ∉ ms → t.mem a = s.mem a
theorem down_eq {R M ip t rs ms} (h : Near (up R M ip) t rs ms) (k : Nat → Nat → Nat → α) : ∃ R' M' ip', down R M t rs ms k = k R' M' ip' ∧ up R' M' ip' = t := by
  obtain ⟨R', a, b⟩ := puts_eq (w := 64) (f := t.reg) (fun R => puts 8 (fun a => t.mem (.ofNat 64 a)) ms M fun M => nat t.rip.toNat (k R M)) rs R
  obtain ⟨M', c, d⟩ := puts_eq (w := 8) (f := fun a => t.mem (.ofNat 64 a)) (fun M => nat t.rip.toNat (k R' M)) ms M
  refine ⟨R', M', _, by rw [down, a, c, nat_eq], ?_⟩
  cases t
  simp only [up, BitVec.ofNat_toNat, BitVec.setWidth_eq, State.mk.injEq, and_true]
  refine ⟨funext fun l => ?_, funext fun x => ?_⟩
  · rw [b]; split
    · rfl
    · exact (h.1 l ‹_›).symm
  · rw [d]; split
    · simp
    · exact (h.2 x ‹_›).symm
end

/-! The decoders, with the bytes evaluated first. -/
def x64 (m : Mem) : Env := ⟨fun a => octets (m.bytes a 15) fun b =>
  ((List.range' 1 15).findSome? fun n => octets (b.take n) fun l => (Small.X64.lookF l).filter fun y => y.2 == n && n ≤ b.length).map
    fun x => (x.1, a + BitVec.ofNat 64 x.2), fun _ => 0⟩
def a64 (m : Mem) : Env := ⟨fun a => if a.toNat % 4 = 0 then
  bits (m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a) fun w => (A64.decode w).map (·, a + 4) else none, fun _ => 0⟩
theorem x64_eq : x64 = Machine.x64.fetch := by
  funext m; simp only [x64, octets_eq, Small.X64.lookF_eq]; rfl
theorem a64_eq : a64 = Machine.a64.fetch := by
  funext m; simp only [a64, bits_eq]; rfl

theorem setAll_not {l : Loc} : ∀ (p : List (Loc × W)) (r : Loc → W), l ∉ p.map (·.1) → setAll r p l = r l
  | [], _, _ => rfl
  | (k, v) :: p, r, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [setAll, setAll_not p _ h.2, if_neg h.1]
def stored (e : Event) : List Nat := if e.isStore then (List.range e.size).map fun k => (e.addr + .ofNat 64 k).toNat else []
theorem near_step {μ : Micro} {y nx u s t e} (h : μ.step y nx u s = some (t, e)) : Near s t (μ.sets.map (·.1) ++ μ.undef) (stored e) := by
  unfold Micro.step at h
  dsimp only at h
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨-, h⟩ := h
  cases h
  refine ⟨fun l k => setAll_not _ _ (by simpa [Function.comp_def] using k), fun a k => ?_⟩
  revert k
  cases μ.acc with
  | none => exact fun _ => rfl
  | some x =>
    intro k
    dsimp only [stored] at k ⊢
    split
    · rfl
    · next z =>
      refine if_neg fun v => k ?_
      rw [if_pos (by simpa using z)]
      exact List.mem_map.2 ⟨_, List.mem_range.2 v, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

variable (c : Call) (f : Mem → Env) (O : Oracle)
/-- As Call.step, with the registers and addresses that may change. -/
def step (s : State) : Option (Events × State × List Nat × List Nat) := do
  let (i, nx) ← (f s.mem).code s.rip
  let μ ← sem (i.seenBy Machine.observer)
  let (t, e) ← μ.step (f s.mem).sym nx (c.junk s).reg s
  let rs := μ.sets.map (·.1) ++ μ.undef
  guard ((Machine.listed i ∧ Machine.plain i (load s.mem s.rip.toNat 4)) ∧
    inside [(c.P.code, c.I.bytes.length)] s.rip.toNat (nx - s.rip).toNat ∧ c.rights.allow (val s c.T.sp) (val t c.T.sp) e ∧
    ∀ l ∈ rs, t.reg l = s.reg l ∨ l ∈ c.T.seen ∨ l ∈ c.T.upper ∧ t.reg l = 0)
  pure ([.leak (Machine.words e)], { t with reg := fun l => if l = Machine.parity then Machine.shadow i e (c.junk s).reg s else t.reg l },
    Machine.parity :: rs, stored e)
def move (s : State) : Option (Events × State × List Nat × List Nat) :=
  match (c.P.caller.drop 1).idxOf? s.rip.toNat with
  | some k => (c.out (k + 1) s).map fun x => (x.1, x.2, c.T.sp :: c.T.res :: .range Loc.count, [])
  | none => step c f s
/-- The events of a run of less than n moves. -/
def go : Nat → Nat → Nat → Nat → Option Events
  | 0, _, _, _ => none
  | n + 1, R, M, ip => if (up R M ip).rip.toNat = c.P.back then some (c.last (up R M ip)) else
    match move c f (up R M ip) with
    | some (l, t, rs, ms) => leaks l fun l => down R M t rs ms fun R M ip => (go n R M ip).map (l ++ ·)
    | none => if (c.move O (up R M ip)).isNone then some [.fault] else none

variable {c f O} {s t : State} {u : Events} {rs ms : List Nat}
theorem of_guard {p : Prop} [Decidable p] {a} (h : (guard p : Option Unit) = some a) : p := by
  unfold guard at h; split at h
  · assumption
  · cases h
theorem step_eq (hf : f = c.T.fetch) (h : step c f s = some (u, t, rs, ms)) : c.step s = some (u, t) ∧ Near s t rs ms := by
  subst hf
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨⟨i, nx⟩, a, μ, b, ⟨t, e⟩, d, _, g, k⟩ := h
  cases k
  have n := near_step d
  obtain ⟨g0, g1, g2, g3⟩ := of_guard g
  refine ⟨?_, fun l m => (if_neg fun e : l = _ => m (e ▸ List.mem_cons_self)).trans (n.1 l fun k => m (List.mem_cons_of_mem _ k)), n.2⟩
  have z : stepM c.T.fetch Machine.observer (c.junk s).reg s = some (t, e) := by
    simp only [stepM, Isa.Core.step, Env.seenBy, a, Option.map_some, b]; exact d
  have y : c.T.keeps s t = true := decide_eq_true fun l _ => by
    by_cases m : l ∈ μ.sets.map (·.1) ++ μ.undef
    · exact (g3 l m).elim (.inr ∘ .inl) (·.imp_right .inr)
    · exact .inr (.inl (n.1 l m))
  simp only [Call.step, Machine.Target.step, a, z, guard, if_pos (And.intro g0 (And.intro g1 (And.intro g2 y))), Option.bind_eq_bind, Option.bind_some, Option.pure_def]
/-- Leftovers lie in registers of the model only. -/
def Plain (junk : State → State) : Prop := ∀ s, (junk s).mem = s.mem ∧ ∀ l, Loc.count ≤ l → (junk s).reg l = s.reg l
theorem near_out {k} (hj : Plain c.junk) (h : c.out k s = some (u, t)) : Near s t (c.T.sp :: c.T.res :: .range Loc.count) [] := by
  have v : ∀ {t}, c.leave s c.T.held c.foreign = some t → Near s t (c.T.sp :: c.T.res :: .range Loc.count) [] := fun h => by
    have r : ∀ l ∉ c.T.sp :: c.T.res :: .range Loc.count, (if l ∈ c.T.held then s.reg l else (c.junk s).reg l) = s.reg l := fun l m => by
      rw [(hj s).2 l (by simp at m; omega), ite_self]
    simp only [Call.leave, (hj s).1, ite_self] at h
    split at h
    · cases h; exact ⟨r, fun _ _ => rfl⟩
    · split at h <;> cases h
      exact ⟨fun l m => (if_neg fun e : l = c.T.sp => m (e ▸ List.mem_cons_self)).trans (r l m), fun _ _ => rfl⟩
  simp only [Call.out, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨_, -, _, -, t', b, h⟩ := h
  split at h
  · cases h; exact v b
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h <;> cases h
    · exact v b
    · exact ⟨fun l m => (if_neg fun e => m (by simp [e])).trans ((v b).1 l m), (v b).2⟩
theorem move_eq (hf : f = c.T.fetch) (hj : Plain c.junk) (hi : c.ideal = false) (h : move c f s = some (u, t, rs, ms)) :
    c.move O s = some (u, t) ∧ Near s t rs ms := by
  unfold move at h; unfold Call.move
  split at h
  · next e =>
    obtain ⟨x, a, b⟩ := Option.map_eq_some_iff.1 h
    cases b; rw [e]; exact ⟨a, near_out hj a⟩
  · next e =>
    rw [e]
    refine ⟨?_, (step_eq hf h).2⟩
    cases c.I.hooks.lookup (s.rip.toNat - c.P.code) <;> simp only [hi, Bool.false_eq_true, false_and, if_false, (step_eq hf h).1]
theorem go_ends (hf : f = c.T.fetch) (hj : Plain c.junk) (hi : c.ideal = false) : ∀ n R M ip u, go c f O n R M ip = some u → c.Ends (c.move O) (up R M ip) u
  | n + 1, R, M, ip, u, h => by
    rw [go] at h
    split at h
    · next a => cases h; exact .back a
    · next a =>
      split at h
      · next e =>
        obtain ⟨b, d⟩ := move_eq (O := O) hf hj hi e
        obtain ⟨R', M', ip', x, rfl⟩ := down_eq d fun R M ip => (go c f O n R M ip).map (_ ++ ·)
        rw [leaks_eq, x] at h
        obtain ⟨r, y, rfl⟩ := Option.map_eq_some_iff.1 h
        exact .step a b (go_ends hf hj hi n _ _ _ r y)
      · split at h <;> cases h
        exact .stuck a (Option.isNone_iff_eq_none.1 ‹_›)
/-- The events of the run from s, whose memory is M, if it has less than 1000 moves. -/
def eval (c : Call) (f : Mem → Env) (M : Nat) (s : State) : Option Events :=
  nat (pack M) fun M => down 0 M s (.range Loc.count) [] (go c f (fun _ _ => 0) 1000)
theorem eval_eq {M} (hf : f = c.T.fetch) (hj : Plain c.junk) (hi : c.ideal = false) (hr : ∀ l, Loc.count ≤ l → s.reg l = 0)
    (hm : s.mem = fun a => cell 8 M a.toNat) (h : eval c f M s = some u) : c.events (fun _ _ => 0) s = u := by
  obtain ⟨R, M', ip, a, rfl⟩ := down_eq (R := 0) (M := pack M) (ip := 0) (t := s) (rs := .range Loc.count) (ms := [])
    ⟨fun l m => (hr l (by simpa using m)).trans (by simp [up, slot]), fun _ _ => by rw [hm]; exact (slot_pack ..).symm⟩ (go c f (fun _ _ => 0) 1000)
  rw [eval, nat_eq, a] at h
  exact (go_ends hf hj hi _ _ _ _ _ h).result

instance (r q : Nat × Nat) : Decidable (apart r q) := by unfold apart; infer_instance
instance (c : Call) (s ins) : Decidable (c.Ready s ins) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, d, e, f, g, h, i, j, k⟩ => ⟨a, b, d, e, f, g, h, i, j, k⟩,
    fun r => ⟨r.1, r.2, r.3, r.4, r.5, r.6, r.7, r.8, r.9, r.10⟩⟩

end Threshold.Processor.Control
