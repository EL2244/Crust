import Processor.Call
/-! What an instruction shows, the bytes that it may touch and the registers that it may change. -/
namespace MlDsa.Processor.Control
open Isa Isa.Core Machine

variable {c : Call} {s t : State} {e : List Ev} {w : List Nat}
theorem inside_iff {l a n} : inside l a n = true ↔ ∃ r ∈ l, r.1 ≤ a ∧ a + n ≤ r.1 + r.2 := by simp [inside]
theorem step_some {T : Target} {R code u} (h : T.step R code u s = some (w, t)) : ∃ i next x t₀, (T.fetch s.mem).code s.rip = some (i, next) ∧
    stepM T.fetch observer u s = some (t₀, x) ∧ w = words x ∧ t = { t₀ with reg := fun l => if l = parity then shadow i x u s else t₀.reg l } ∧
    (listed i = true ∧ plain i (load s.mem s.rip.toNat 4) = true) ∧ inside [code] s.rip.toNat (next - s.rip).toNat = true ∧
    R.allow (val s T.sp) (val t₀ T.sp) x = true ∧ T.keeps s t₀ = true := by
  unfold Target.step at h
  obtain ⟨⟨i, next⟩, a, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨t', x⟩, b, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, g, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  unfold guard at g
  split at g
  · next k => exact ⟨i, next, x, t', a, b, rfl, rfl, k⟩
  · cases g
theorem call_step (h : c.step s = some (e, t)) :
    ∃ w, e = [.leak w] ∧ c.T.step c.rights (c.P.code, c.I.bytes.length) (c.junk s).reg s = some (w, t) := by
  unfold Call.step at h
  obtain ⟨⟨w, t'⟩, a, h⟩ := Option.bind_eq_some_iff.1 h
  cases h; exact ⟨w, rfl, a⟩
theorem seen (o : Observer) (i : Instr) : Instr.effect (i.seenBy o) = Instr.effect i := by
  obtain ⟨mn, ops, k, z, p, e, v, s⟩ := i
  cases mn with
  | v m => cases m <;> rfl
  | _ => rfl
theorem micro {f o u x i next} (a : (f s.mem).code s.rip = some (i, next)) (h : stepM f o u s = some (t, x)) :
    ∃ μ, Instr.effect i = some μ ∧ Micro.step { μ with leaks := μ.leaks ++ (i.seenBy o).shown μ } (f s.mem).sym next u s = some (t, x) := by
  have m := seen o i
  simp only [stepM, step, Env.seenBy, a, Option.map_some, sem, m] at h
  cases b : Instr.effect i with
  | none => simp [b] at h
  | some μ => exact ⟨μ, rfl, by simpa [b] using h⟩
theorem rip_eq {μ : Micro} {sym next u x} (h : μ.step sym next u s = some (t, x)) : x.rip = s.rip := by
  unfold Micro.step at h
  obtain ⟨_, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h; cases μ.acc <;> rfl

theorem stepped (h : c.step s = some (e, t)) :
    ∃ i next x t₀, (c.T.fetch s.mem).code s.rip = some (i, next) ∧ stepM c.T.fetch observer (c.junk s).reg s = some (t₀, x) ∧
    (t.mem = t₀.mem ∧ t.rip = t₀.rip ∧ ∀ l, l ≠ 21 → t.reg l = t₀.reg l) ∧ (listed i ∧ (i.mn = .a .nop → load s.mem s.rip.toNat 4 = 0xd503245f)) ∧
    ((∀ a < 16, ∀ b < 16, i.mn = .s .cmp → i.ops = [.r a 64, .r b 64] → val t 21 = val s a % 256 + 256 * (val s b % 256)) ∧
      (∀ a < 16, ∀ k, i.mn = .s .cmp → i.ops = [.r a 64, .imm k] → val t 21 = val s a % 256 + 256 * (k.toNat % 256)) ∧
      (∀ m ∈ [X86.SMn.add, .sub, .and, .or, .xor, .mul, .imul, .div, .shl, .shr, .rol], i.mn = .s m → t.reg 21 = (c.junk s).reg 21) ∧
      ∀ m ∈ [X86.SMn.mov, .movzx, .lea, .not, .jmp, .push, .pop, .call, .ret], i.mn = .s m → t.reg 21 = s.reg 21) ∧
    let (a, b, p, n) := (val s c.T.sp, val t₀ c.T.sp, x.addr.toNat, x.size)
      let within (l : List (Nat × Nat)) := ∃ r ∈ l, r.1 ≤ p ∧ p + n ≤ r.1 + r.2
      e = [.leak (s.rip.toNat :: p :: n :: (if x.isStore then 1 else 0) :: x.leaks.map (·.toNat))] ∧
      c.P.code ≤ s.rip.toNat ∧ s.rip.toNat + (next - s.rip).toNat ≤ c.P.code + c.I.bytes.length ∧
      (b < a → x.isStore ∧ p = b ∧ c.top - c.I.stack ≤ b ∧ (8 ≤ n ∧ b + n ≤ a ∧ a ≤ b + 16) ∧ a ≤ c.top - c.I.stack + c.I.stack + c.over) ∧
      (a < b → b ≤ c.top - c.I.stack + c.I.stack + c.over) ∧
      (a ≤ b → n ≠ 0 → if x.isStore then within [(c.P.work, c.work)] else
        within (c.rights.read ++ [(c.P.work, c.work)]) ∨ p = a ∧ (n ≤ 8 ∧ a + n ≤ b) ∧ c.top - c.I.stack ≤ a) ∧
      ∀ l < 288, l ∉ c.T.seen → t₀.reg l = s.reg l ∨ l ∈ c.T.upper ∧ t₀.reg l = 0 := by
  obtain ⟨w, rfl, h'⟩ := call_step h
  obtain ⟨i, next, x, t₀, a, b, rfl, rfl, li, k, al, kp⟩ := step_some h'
  obtain ⟨μ, -, m⟩ := micro a b
  refine ⟨i, next, x, t₀, a, b, ⟨rfl, rfl, fun l y => if_neg y⟩, ⟨li.1, fun y => by simpa [plain, y] using li.2⟩, ?_, ?_, ?_⟩
  · have z : ∀ y : W, (fun l : Loc => if l = parity then y else t₀.reg l) 21 = y := fun _ => rfl
    simp only [val, z]
    refine ⟨fun a ha b hb e1 e2 => ?_, fun a ha k e1 e2 => ?_, fun m hm e1 => ?_, fun m hm e1 => ?_⟩
    · simp [shadow, e1, e2, Operand.read, ha, hb, E.trunc, E.reg, E.eval, Src.eval]; omega
    · simp [shadow, e1, e2, Operand.read, ha, E.trunc, E.reg, E.c, E.eval, Src.eval, W.ext]; omega
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      unfold shadow
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [e1] <;> rfl
  · rw [words, rip_eq m]; cases x.isStore <;> rfl
  simp only [inside_iff, List.mem_singleton, exists_eq_left] at k
  simp only [Target.keeps, decide_eq_true_eq] at kp
  simp only [Rights.allow, Call.rights] at al
  refine ⟨k.1, k.2, fun g => ?_, fun g => ?_, fun g z => ?_, fun l y z => (kp l y).resolve_left z⟩
  · rw [if_pos g] at al
    simp only [decide_eq_true_eq, inside_iff, List.mem_singleton, exists_eq_left] at al
    refine ⟨al.1, al.2.1, ?_⟩; omega
  · rw [if_neg (by omega)] at al
    replace al := of_decide_eq_true al
    omega
  · rw [if_neg (by omega)] at al
    replace al := of_decide_eq_true al
    have q := al.2.resolve_left z
    split
    · next y => rw [if_pos y] at q; exact inside_iff.1 q
    · next y =>
      rw [if_neg y] at q
      refine (of_decide_eq_true q).imp inside_iff.1 fun q => ?_
      simp only [inside_iff, List.mem_singleton, exists_eq_left] at q
      omega
open A64 in
theorem named :
    (∀ r < 16, r ∈ x64.seen ∧ Loc.v r 0 ∈ x64.seen ∧ Loc.v r 1 ∈ x64.seen ∧ (r ∈ x64.held ↔ r ∈ [3, 4, 5, 12, 13, 14, 15])) ∧
    (∀ r < 31, (xLoc r ∈ a64.seen ↔ r ≠ 18) ∧ (xLoc r ∈ a64.held ↔ 19 ≤ r ∧ r ≤ 29)) ∧
    (∀ r < 32, Loc.v r 0 ∈ a64.seen ∧ (Loc.v r 1 ∈ a64.seen ↔ r / 8 ≠ 1) ∧ (Loc.v r 0 ∈ a64.held ↔ r / 8 = 1)) ∧
    (∀ T ∈ [x64, a64], (∀ l ∈ [Loc.cf, .zf, .sf, .of], l ∈ T.free) ∧ (∀ l ∈ T.free, l ∉ T.held) ∧
      ∀ l ∈ T.upper, ∃ r < 32, l = .v r 2 ∨ l = .v r 3) ∧
    21 ∈ x64.free ∧ (x64.seen.length, x64.held.length, x64.sp, x64.link, x64.upper, x64.equal, x64.args) = (53, 7, 4, none, [], [.zf], [7, 6, 2, 1, 8, 9]) ∧
    (a64.seen.length, a64.held.length, a64.sp, a64.link, a64.equal, a64.args) =
      (91, 20, spLoc, some (xLoc 30), [zLoc, cLoc], [0, 1, 2, 3, 4, 5, 6, 7].map xLoc) := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, rfl, rfl⟩
  simp only [List.forall_mem_cons]
  exact ⟨by decide, by decide, nofun⟩
theorem unlisted : (∀ m ∈ [X86.VMn.psllw, .pslld, .psllq, .psrlw, .psrld, .psrlq], ∀ d r, ¬ listed { mn := .v m, ops := [.v d 128, .v r 128] }) ∧
  (∀ i : Instr, listed i → i.mask = 0 ∧ (∀ m ∈ [X86.VMn.vpmuludq, .vpmulld, .vpsllvd, .vpshufb, .vmulpd, .aesenc], i.mn ≠ .v m) ∧
    (∀ m ∈ [X86.SMn.adc, .sbb, .pdep, .repStosq], i.mn ≠ .s m) ∧ ∀ r d n m, (∀ op ∈ [A64.V3.ushl, .sshl, .mla, .sqdmulh, .fmul], i.mn ≠ .a (.v3 op r d n m)) ∧
      (i.mn = .a (.v3 .mul r d n m) → r.esize = 16) ∧ ∀ op u, i.mn ≠ .a (.vlong op u r d n m)) ∧
  listed { mn := .v .pslld, ops := [.v 0 128, .imm 1] } ∧ listed { mn := .a (.v3 .mul ⟨16, 8⟩ 0 1 2) } := by
  refine ⟨fun m h d r => ?_, fun ⟨mn, ops, k, _, _, _, _, _⟩ h => ⟨?_, fun m a e => ?_, fun m a e => ?_, fun r d n m => ⟨fun op a e => ?_, fun e => ?_, fun op u e => ?_⟩⟩, rfl, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Bool.false_ne_true
  · exact beq_iff_eq.1 (Bool.and_eq_true_iff.1 h).1
  all_goals cases e; replace h := (Bool.and_eq_true_iff.1 h).2
  iterate 3 (simp only [List.mem_cons, List.not_mem_nil, or_false] at a; rcases a with rfl | rfl | rfl | rfl | a <;> first | cases h | (rcases a with rfl | rfl <;> cases h) | (cases a; cases h))
  · dsimp only at h; split at h <;> simp_all
  · cases h

/-! ### Operands -/
theorem rules (r : LeakRule) : r ∈ observer ↔ r ≠ .reload ∧ r ≠ .vectorMul := by cases r <;> decide
/-- The words that a micro-operation loads. -/
def loaded (μ : Micro) (sym : Sym → W) (next : W) (s : State) : Nat → W := match μ.acc with
  | some x => if x.load then s.mem.word (x.addr.eval sym next s.reg fun _ => 0) x.size else fun _ => 0
  | none => fun _ => 0
theorem parts {μ : Micro} {sym next u x} (h : μ.step sym next u s = some (t, x)) : let ev := E.eval sym next s.reg (loaded μ sym next s)
    x.leaks = μ.leaks.map ev ∧ t.reg = setAll s.reg (μ.sets.map (fun p => (p.1, ev p.2)) ++ μ.undef.map fun l => (l, u l)) ∧
    match μ.acc with
    | none => t.mem = s.mem ∧ x.size = 0 ∧ x.isStore = false
    | some a => x.addr = a.addr.eval sym next s.reg (fun _ => 0) ∧ x.size = a.size ∧ x.isStore = !a.store.isEmpty ∧
      t.mem = if a.store.isEmpty then s.mem else s.mem.write x.addr a.size (a.store.map ev) := by
  unfold Micro.step at h
  obtain ⟨_, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  unfold loaded
  cases μ.acc <;> exact ⟨rfl, rfl, by simp⟩
theorem rule {f u x i next} (a : (f s.mem).code s.rip = some (i, next)) (h : stepM f observer u s = some (t, x)) :
    ∃ μ, Instr.effect i = some μ ∧ ∃ ld, ∀ r ∈ observer, ∀ y ∈ r.shows i μ, (y.eval (f s.mem).sym next s.reg ld).toNat ∈ x.leaks.map (·.toNat) := by
  obtain ⟨μ, m, h⟩ := micro a h
  refine ⟨μ, m, loaded μ (f s.mem).sym next s, fun r k y z => List.mem_map_of_mem ?_⟩
  rw [(parts h).1]
  refine List.mem_map_of_mem (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, by cases r <;> decide, ?_⟩))
  rw [if_pos (show (i.seenBy observer).sees.contains r = true from List.contains_iff_mem.2 k)]
  cases r <;> exact z
theorem setAll_ne {ρ : Loc → W} {l : Loc} : ∀ {p : List (Loc × W)} {σ : Loc → W}, σ l = ρ l → setAll σ p l ≠ ρ l → ∃ v, (l, v) ∈ p ∧ v ≠ ρ l
  | [], _, a, h => absurd a h
  | (k, v) :: p, σ, a, h => by
    by_cases y : l = k ∧ v ≠ ρ l
    · exact ⟨v, y.1 ▸ List.mem_cons_self, y.2⟩
    · obtain ⟨v', m, z⟩ := setAll_ne (p := p) (σ := fun x => if x = k then v else σ x) (by
        split
        · next g => exact Decidable.not_not.1 fun q => y ⟨g, q⟩
        · exact a) h
      exact ⟨v', List.mem_cons_of_mem _ m, z⟩
theorem ext_nat (x : W) {n : Nat} (h : n ≤ 64) : (W.ext x 0 n).toNat = x.toNat % 2 ^ n := by
  have : x.toNat % 2 ^ n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le ..) x.isLt
  simp only [W.ext, Nat.shiftRight_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
theorem high (x : W) : (Op.eval .shr x (BitVec.ofNat 64 32) 0).toNat = x.toNat / 2 ^ 32 := by
  simp [Op.eval, Nat.shiftRight_eq_div_pow]
theorem whole (x : W) : x.toNat % 2 ^ 64 = x.toNat := Nat.mod_eq_of_lt x.isLt

theorem operands {i next} (h : c.step s = some ([.leak w], t)) (a : (c.T.fetch s.mem).code s.rip = some (i, next)) :
    let (r, x, shown) := (val s, fun n => val s (A64.xLoc n), w.drop 4)
    (∀ n < 16, (i.mn = .s .div → i.ops = [.r n 64] → r 2 ∈ shown ∧ r 0 ∈ shown ∧ r n ∈ shown) ∧
      (∀ m ∈ [X86.SMn.shl, .shr, .sar, .rol, .ror], ∀ v ∈ [32, 64], i.mn = .s m → i.ops = [.r n v, .r 1 8] → r 1 % v ∈ shown) ∧
      (i.mn = .s .mul → i.ops = [.r n 64] → r 0 / 2 ^ 32 ∈ shown ∧ r n / 2 ^ 32 ∈ shown) ∧
      (∀ d < 16, i.mn = .s .imul → i.ops = [.r d 64, .r n 64] → r d / 2 ^ 32 ∈ shown ∧ r n / 2 ^ 32 ∈ shown) ∧
      ∀ d k, i.mn = .s .imul → i.ops = [.r d 64, .r n 64, .imm k] → d < 16 → r n / 2 ^ 32 ∈ shown) ∧
    (∀ n < 31, ∀ m < 31, ∀ d wide, let v := if wide = true then 64 else 32
      (i.mn = .a (.udiv wide d n m) → x n % 2 ^ v ∈ shown ∧ x m % 2 ^ v ∈ shown) ∧ (∀ k, i.mn = .a (.shiftv k wide d n m) → x m % v ∈ shown) ∧
      ((∃ b, i.mn = .a (.madd wide true d n m b)) ∨ i.mn = .a (.mulh wide d n m) → x n / 2 ^ 32 ∈ shown ∧ x m / 2 ^ 32 ∈ shown)) ∧
    (i.mn = .s (.jcc .e) ∨ i.mn = .a (.bcond .eq) → (if r .zf = 0 then 1 else 0) ∈ shown) ∧
    (c.T = x64 ∨ c.T = a64 → (c.junk s).reg c.T.sp = s.reg c.T.sp → val t c.T.sp < val s c.T.sp →
      ∃ ws, t.mem = s.mem.write (t.reg c.T.sp) (w.getD 2 0) ws ∧ ∀ y ∈ ws, y.toNat ∈ shown) := by
  obtain ⟨w', e, h'⟩ := call_step h
  cases e
  obtain ⟨i', next', x, t, a', b, rfl, rfl, -, k, al, kp⟩ := step_some h'
  rw [a] at a'; cases a'
  obtain ⟨μ, m, ld, sh⟩ := rule a b
  show _ ∧ _
  simp only [words, List.drop_succ_cons, List.drop_zero]
  obtain ⟨mn, ops, f1, f2, f3, f4, f5, f6⟩ := i
  refine ⟨fun n hn => ⟨?_, ?_, ?_, ?_, ?_⟩, fun n hn m' hm d wide => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro rfl rfl
    have z := sh .division (by decide)
    simp [LeakRule.shows, Shows.division, Operand.width, Operand.read, hn, X86.okWidth, E.trunc, E.reg, E.eval, Src.eval, X86.rdx, X86.rax] at z
    simpa [val] using z
  · rintro m hm v hv rfl rfl
    have z := sh .shiftCount (by decide) ((E.reg 1).ext 0 (X86.countBits v)) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm hv
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl <;>
        simp [LeakRule.shows, Shows.shiftCount, Operand.width, hn, X86.okWidth])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> (rw [show E.eval _ _ _ _ _ = W.ext (s.reg 1) 0 _ from rfl, ext_nat _ (by decide)] at z; exact z)
  · rintro rfl rfl
    have z := sh .highHalves (by decide)
    simp only [val, ← high]
    exact ⟨z ((E.reg 0).shr 32) (by simp [LeakRule.shows, Shows.highHalves, Operand.width, Operand.read, hn, X86.okWidth, E.trunc, X86.rax]),
      z ((E.reg n).shr 32) (by simp [LeakRule.shows, Shows.highHalves, Operand.width, Operand.read, hn, X86.okWidth, E.trunc, X86.rax])⟩
  · rintro d hd rfl rfl
    have z := sh .highHalves (by decide)
    simp only [val, ← high]
    exact ⟨z ((E.reg d).shr 32) (by simp [LeakRule.shows, Shows.highHalves, Operand.width, Operand.read, hn, hd, X86.okWidth, E.trunc]),
      z ((E.reg n).shr 32) (by simp [LeakRule.shows, Shows.highHalves, Operand.width, Operand.read, hn, hd, X86.okWidth, E.trunc])⟩
  · rintro d k rfl rfl hd
    simp only [val, ← high]
    exact sh .highHalves (by decide) ((E.reg n).shr 32)
      (by simp [LeakRule.shows, Shows.highHalves, Operand.width, Operand.read, hn, hd, X86.okWidth, E.trunc])
  · rintro rfl
    have z := sh .division (by decide)
    have k : ∀ j < 31, (E.eval (c.T.fetch s.mem).sym next s.reg ld ((E.reg (A64.xLoc j)).trunc (A64.width wide))).toNat =
        val s (A64.xLoc j) % 2 ^ (if wide = true then 64 else 32) := fun j _ => by
      cases wide
      · exact ext_nat _ (by decide)
      · exact (whole _).symm
    have q : ∀ j < 31, Shows.x (A64.width wide) j = [(E.reg (A64.xLoc j)).trunc (A64.width wide)] := fun j y => by
      simp [Shows.x, A64.rd, y, Nat.ne_of_lt y, Nat.ne_of_lt (Nat.lt_succ_of_lt y)]
    rw [← k n hn, ← k m' hm]
    exact ⟨z _ (by simp [LeakRule.shows, Shows.division, q, hn, hm]), z _ (by simp [LeakRule.shows, Shows.division, q, hn, hm])⟩
  · rintro k rfl
    have z := sh .shiftCount (by decide) ((E.reg (A64.xLoc m')).ext 0 (if wide then 6 else 5)) (by
      simp [LeakRule.shows, Shows.shiftCount, Shows.x, A64.rd, hm, Nat.ne_of_lt hm, Nat.ne_of_lt (Nat.lt_succ_of_lt hm), E.trunc])
    cases wide <;> (rw [show E.eval _ _ _ _ _ = W.ext (s.reg (A64.xLoc m')) 0 _ from rfl, ext_nat _ (by decide)] at z; exact z)
  · have z := sh .highHalves (by decide)
    have q : ∀ j < 31, Shows.x 64 j = [E.reg (A64.xLoc j)] := fun j y => by
      simp [Shows.x, A64.rd, y, Nat.ne_of_lt y, Nat.ne_of_lt (Nat.lt_succ_of_lt y), E.trunc]
    simp only [val, ← high]
    rintro (⟨b, rfl⟩ | rfl) <;>
      exact ⟨z ((E.reg (A64.xLoc n)).shr 32) (by simp [LeakRule.shows, Shows.highHalves, q, hn, hm]),
        z ((E.reg (A64.xLoc m')).shr 32) (by simp [LeakRule.shows, Shows.highHalves, q, hn, hm])⟩
  · intro y
    have n : ∃ g, μ.next = .branch (.reg .zf) g := by
      rcases y with rfl | rfl
      · match ops, m with
        | [g], m =>
          obtain ⟨g', -, m⟩ := Option.bind_eq_some_iff.1 m
          cases m; exact ⟨_, rfl⟩
      · match ops, m with
        | [g], m =>
          obtain ⟨g', -, m⟩ := Option.bind_eq_some_iff.1 m
          cases m; exact ⟨_, rfl⟩
    obtain ⟨g, n⟩ := n
    have z := sh .branch (by decide) (.op1 .eqz (.reg .zf)) (by simp [LeakRule.shows, Shows.branch, n])
    rw [show E.eval _ _ _ _ _ = W.ofBool (s.reg .zf = 0) from rfl] at z
    by_cases q : s.reg .zf = 0
    · rw [if_pos (show val s .zf = 0 by rw [val, q]; rfl)]; simpa [q, W.ofBool] using z
    · rw [if_neg fun y : val s .zf = 0 => q (BitVec.eq_of_toNat_eq y)]; rwa [decide_eq_false q] at z
  · intro hT hu low
    have np : c.T.sp ≠ parity := by rcases hT with g | g <;> rw [g] <;> decide
    simp only [val, if_neg np] at low ⊢
    replace low : val t c.T.sp < val s c.T.sp := low
    obtain ⟨μ', m', st⟩ := micro a b
    rw [m] at m'; cases m'
    obtain ⟨p1, p2, p3⟩ := parts st
    rw [Rights.allow, if_pos low] at al
    replace al := of_decide_eq_true al
    obtain ⟨v, mem, ne⟩ := setAll_ne (ρ := s.reg) (l := c.T.sp) rfl fun y => by rw [val, val, p2, y] at low; omega
    have set : μ.sets.any (fun p => p.1 == X86.rsp || p.1 == A64.spLoc) = true := by
      rcases List.mem_append.1 mem with y | y
      · obtain ⟨p, y, z⟩ := List.mem_map.1 y
        refine List.any_eq_true.2 ⟨p, y, ?_⟩
        rw [show p.1 = c.T.sp from (Prod.mk.inj z).1]
        rcases hT with g | g <;> rw [g] <;> rfl
      · obtain ⟨l, -, z⟩ := List.mem_map.1 y
        obtain ⟨y, z⟩ := Prod.mk.inj z
        rw [← z, y] at ne; exact absurd hu ne
    dsimp only at p3
    split at p3
    · rw [p3.2.2] at al; cases al.1
    · next acc g =>
      have ne : acc.store.isEmpty = false := by simpa [p3.2.2.1] using al.1
      rw [ne, if_neg Bool.false_ne_true, ← p3.2.1, show x.addr = t.reg c.T.sp from BitVec.eq_of_toNat_eq al.2.1] at p3
      refine ⟨_, p3.2.2.2, fun y k => List.mem_map_of_mem ?_⟩
      obtain ⟨z, kz, rfl⟩ := List.mem_map.1 k
      rw [p1]
      refine List.mem_map_of_mem (List.mem_append_right _ (List.mem_flatMap.2 ⟨.pushed, by decide, ?_⟩))
      rw [if_pos (by rfl)]
      simp [LeakRule.shows, Shows.pushed, set, g, kz]

/-! ### Memory -/
theorem readNat_same {m m' : Mem} : ∀ n a, (∀ k < n, m' (a + .ofNat 64 k) = m (a + .ofNat 64 k)) → m'.readNat a n = m.readNat a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    rw [Mem.readNat, Mem.readNat, show m' a = m a by simpa using h 0 (by omega), readNat_same (m := m) (m' := m') n (a + 1) fun k y => by
      have := h (k + 1) (by omega)
      rwa [BitVec.ofNat_add, BitVec.add_comm (.ofNat 64 k), ← BitVec.add_assoc] at this]
theorem offset (a : W) (k : Nat) : (a + .ofNat 64 k - a).toNat ≤ k := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; exact Nat.mod_le ..
theorem word_same {m m' : Mem} {a : W} {n : Nat} (h : ∀ y, (y - a).toNat < n → m' y = m y) : m'.word a n = m.word a n := funext fun i => by
  rw [Mem.word, Mem.word, readNat_same _ _ fun k y => h _ ?_]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have := offset a (8 * i + k); omega
theorem fetch_same {T : Target} (hT : T = x64 ∨ T = a64) {m m' : Mem} {a : W} (h : ∀ y, (y - a).toNat < 15 → m' y = m y) :
    (T.fetch m').code a = (T.fetch m).code a ∧ (T.fetch m').sym = (T.fetch m).sym := by
  have k : ∀ j < 15, m' (a + .ofNat 64 j) = m (a + .ofNat 64 j) := fun j y => h _ (Nat.lt_of_le_of_lt (offset a j) y)
  rcases hT with rfl | rfl
  · refine ⟨?_, rfl⟩
    show (X86.decode (m'.bytes a 15)).map _ = (X86.decode (m.bytes a 15)).map _
    rw [show m'.bytes a 15 = m.bytes a 15 from List.map_congr_left fun j y => k j (List.mem_range.1 y)]
  · refine ⟨?_, rfl⟩
    have k0 : m' a = m a := by simpa using k 0 (by decide)
    simp only [a64, A64.fetch, k0, show m' (a + 1) = m (a + 1) from k 1 (by decide), show m' (a + 2) = m (a + 2) from k 2 (by decide),
      show m' (a + 3) = m (a + 3) from k 3 (by decide)]
theorem touches {T : Target} {R code u} (hT : T = x64 ∨ T = a64) (h : T.step R code u s = some (w, t)) :
    let (p, n) : W × Nat := (.ofNat 64 (w.getD 1 0), w.getD 2 0)
    (∀ a, t.mem a ≠ s.mem a → (a - p).toNat < n ∧ w.getD 3 0 = 1 ∧ inside (R.stack :: R.write) p.toNat n = true) ∧
    ∀ mem, (∀ a, (a - s.rip).toNat < 15 ∨ (a - p).toNat < n → mem a = s.mem a) →
      ∃ mem', T.step R code u { s with mem := mem } = some (w, { t with mem := mem' }) := by
  obtain ⟨i, next, x, t, a, b, rfl, rfl, li, k, al, kp⟩ := step_some h
  obtain ⟨μ, m, st⟩ := micro a b
  obtain ⟨-, -, p3⟩ := parts st
  simp only [words, List.getD_cons_succ, List.getD_cons_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨fun y ne => ?_, fun mem same => ?_⟩
  · dsimp only at p3
    split at p3
    · exact absurd (congrFun p3.1 y) ne
    · next acc g =>
      rw [p3.2.2.2] at ne
      split at ne
      · exact absurd rfl ne
      · next q =>
        have z : (y - x.addr).toNat < x.size := Decidable.not_not.1 fun z => ne (by rw [Mem.write, if_neg (p3.2.1 ▸ z)])
        have st : x.isStore = true := by simpa [p3.2.2.1] using q
        refine ⟨z, by rw [st]; rfl, ?_⟩
        simp only [Rights.allow, st] at al
        split at al <;> replace al := of_decide_eq_true al
        · simp only [inside_iff, List.mem_singleton, exists_eq_left] at al
          exact inside_iff.2 ⟨_, List.mem_cons_self, by omega⟩
        · obtain ⟨r, y, z⟩ := inside_iff.1 (by simpa using al.2.resolve_left (by omega))
          exact inside_iff.2 ⟨r, List.mem_cons_of_mem _ y, z⟩
  · obtain ⟨f1, f2⟩ := fetch_same hT (m := s.mem) (m' := mem) (a := s.rip) fun y z => same y (.inl z)
    have : ∃ mem', stepM T.fetch observer u { s with mem := mem } = some ({ t with mem := mem' }, x) := by
      have mm := (seen observer i).trans m
      simp only [stepM, step, Env.seenBy, f1, f2, a, Option.map_some, sem, mm]
      generalize μ.leaks ++ _ = lk at st ⊢
      obtain ⟨acc, sets, undef, leaks, req, nx⟩ := μ
      unfold Micro.step at st ⊢
      cases acc with
      | none =>
        obtain ⟨g, st⟩ := Option.ite_none_right_eq_some.1 st
        cases st; exact ⟨_, if_pos g⟩
      | some acc =>
        dsimp only at st p3 ⊢
        rw [word_same (m := s.mem) (m' := mem) fun y z => same y (.inr (by rw [p3.1, p3.2.1]; exact z))]
        obtain ⟨g, st⟩ := Option.ite_none_right_eq_some.1 st
        cases st; exact ⟨_, if_pos g⟩
    obtain ⟨mem', q⟩ := this
    refine ⟨mem', ?_⟩
    unfold Target.step
    simp only [f1, a, q, Option.bind_eq_bind, Option.bind_some, guard]
    have pl : load mem s.rip.toNat 4 = load s.mem s.rip.toNat 4 := by
      simp only [load, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact readNat_same _ _ fun j y => same _ (.inl (Nat.lt_of_le_of_lt (offset _ j) (by omega)))
    have sd : shadow i x u { s with mem := mem } = shadow i x u s := by
      unfold shadow; dsimp only; rw [word_same (m := s.mem) (m' := mem) fun y z => same y (.inr z)]
    rw [if_pos ⟨pl ▸ li, k, al, kp⟩, Option.pure_def, Option.bind_some, sd]; rfl

end MlDsa.Processor.Control
