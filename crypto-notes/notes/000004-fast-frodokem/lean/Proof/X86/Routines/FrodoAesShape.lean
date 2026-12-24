import Proof.X86.Routines.FrodoAesForm

/-!
# The lists `frodo_*_shape` of the routines `frodo_aes_*`

Such a list sets four registers from `r9`, which is twice the dimension. `shape_ok` runs it at
one dimension, and `shaped` is the field `shape` of `aes_form`.
-/

namespace FrodoAsm.X86

open Frodo Wide

/-- The list has no event, writes four registers alone, which `r9` decides, and leaves `a`, zero,
`b` and `d` in them at the dimension `n`. -/
def shape_ok (is : List instruction) (n a b d : Nat) : Bool :=
  let w := wide_run is ⟨fun _ => BitVec.ofNat 64 (2 * n), fun _ => 0, none, fun _ => 0, []⟩
  (known_list is ⟨[9#4], false⟩).any (fun T => [5#4, 10#4, 11#4, 12#4].all T.regs.contains) &&
    w.ev.isEmpty && decide (w.regs 5#4 = BitVec.ofNat 64 a ∧ w.regs 10#4 = 0#64 ∧
      w.regs 11#4 = BitVec.ofNat 64 b ∧ w.regs 12#4 = BitVec.ofNat 64 d) &&
    decide (∀ r, r ∉ [5#4, 10#4, 11#4, 12#4] → (is.all fun i => (wide_op i).keeps_gpr r) = true)

/-- The field `shape` of `aes_form`, with `pos passes` as `last` and `pos 1` as `first`. -/
abbrev shaped (c : aes_call) (is : List instruction) (steps last first : Nat) : Prop :=
  ∀ v : wide_state, v.regs 9#4 = BitVec.ofNat 64 (2 * c.n) →
    reaches c.site c.rr [] (.run is) v fun w =>
      w.regs 5#4 = BitVec.ofNat 64 ((steps - 1) / 5) ∧ w.regs 10#4 = 0#64 ∧
      w.regs 11#4 = BitVec.ofNat 64 last ∧ w.regs 12#4 = BitVec.ofNat 64 first ∧
      ∀ r, r ∉ [5#4, 10#4, 11#4, 12#4] → w.regs r = v.regs r

theorem shaped_of_ok {c : aes_call} {is : List instruction} {steps last first : Nat}
    (h : shape_ok is c.n ((steps - 1) / 5) last first = true) : shaped c is steps last first := by
  intro v h9
  simp only [shape_ok, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true, List.all_cons,
    List.all_nil, List.contains_iff_mem, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨T, hT, h5, h10, h11, h12, -⟩, hev⟩, e5, e10, e11, e12⟩, hk⟩ := h
  obtain ⟨evs, h1, h2, ha, -⟩ := known_list_sound hT (v := v)
    (v' := ⟨fun _ => BitVec.ofNat 64 (2 * c.n), fun _ => 0, none, fun _ => 0, []⟩)
    ⟨fun r hr => List.mem_singleton.1 hr ▸ h9, nofun⟩
  obtain rfl : evs = [] := (List.append_nil evs).symm.trans (h2.symm.trans hev)
  exact reaches_run [] h1 (trace_within_nil _ _) nofun fun _ =>
    ⟨(ha _ h5).trans e5, (ha _ h10).trans e10, (ha _ h11).trans e11, (ha _ h12).trans e12,
      fun r hr => wide_run_keeps_gpr (hk r hr) v⟩

/-- The check at the three dimensions gives the run, for steps of `2 ^ log`. -/
theorem shaped_of_checks {c : aes_call} (hc : c.ok) {is : List instruction} (log : Nat)
    (last first : Nat → Nat)
    (h : ∀ n ∈ [640, 976, 1344],
      shape_ok is n ((2 * n / 2 ^ log - 1) / 5) (last n) (first n) = true)
    {steps : Nat} (hs : steps * 2 ^ log = 2 * c.n) : shaped c is steps (last c.n) (first c.n) := by
  obtain rfl : steps = 2 * c.n / 2 ^ log := by
    rw [← hs, Nat.mul_div_cancel _ (Nat.two_pow_pos log)]
  refine shaped_of_ok (h _ ?_)
  rcases hc.size with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> decide

/-- `frodo_as_vnni_shape` and `frodo_as_wino_shape`. -/
def aes_shape_as : List instruction := [
  MOV (R 5) (R 9), SUB (R 5) (Imm8 1), SHR (R 5) (Imm8 4), MOV (E 10) (Imm32 13108),
  IMUL (R 5) (R 10), SHR (R 5) (Imm8 16), XOR (E 10) (E 10), MOV (R 11) (R 9), SHL (R 11) (Imm8 3),
  MOV (E 12) (Imm32 128)]

/-- `frodo_sa_vnni_shape`. -/
def aes_shape_sa : List instruction := [
  MOV (R 5) (R 9), SUB (R 5) (Imm8 1), SHR (R 5) (Imm8 2), MOV (E 10) (Imm32 13108),
  IMUL (R 5) (R 10), SHR (R 5) (Imm8 16), XOR (E 10) (E 10), MOV (R 11) (R 9), MOV (R 12) (R 9),
  SUB (R 12) (Imm8 1), AND (R 12) (Imm8 63), ADD (R 12) (Imm8 1)]

/-- `frodo_sa_wino_shape` and `frodo_sa_vl_shape`. -/
def aes_shape_sa_wino : List instruction := [
  MOV (R 5) (R 9), SUB (R 5) (Imm8 1), SHR (R 5) (Imm8 3), MOV (E 10) (Imm32 13108),
  IMUL (R 5) (R 10), SHR (R 5) (Imm8 16), XOR (E 10) (E 10), MOV (R 11) (R 9),
  MOV (E 12) (Imm32 32)]

section
variable {c : aes_call} (hc : c.ok) {steps : Nat}
include hc

/-- The shape of the variants with AES-NI, and of `frodo_aes_as_vl`. -/
theorem aesni_shaped (hs : steps * 2 ^ 4 = 2 * c.n) :
    shaped c frodo_aesni_shape steps (16 * c.n) 64 :=
  shaped_of_checks hc 4 (16 * ·) (fun _ => 64) (by decide +kernel) hs

/-- The shape of `frodo_aes_as_vaes` and `frodo_aes_sa_vaes`. -/
theorem vaes_shaped (hs : steps * 2 ^ 5 = 2 * c.n) :
    shaped c frodo_vaes_shape steps (16 * c.n) 64 :=
  shaped_of_checks hc 5 (16 * ·) (fun _ => 64) (by decide +kernel) hs

/-- The shape of the variants of `A S` in 512 bits. -/
theorem as_shaped (hs : steps * 2 ^ 4 = 2 * c.n) : shaped c aes_shape_as steps (16 * c.n) 128 :=
  shaped_of_checks hc 4 (16 * ·) (fun _ => 128) (by decide +kernel) hs

/-- The shape of `frodo_aes_sa_vnni`. -/
theorem sa_shaped (hs : steps * 2 ^ 2 = 2 * c.n) :
    shaped c aes_shape_sa steps (2 * c.n) ((2 * c.n - 1) % 64 + 1) :=
  shaped_of_checks hc 2 (2 * ·) (fun n => (2 * n - 1) % 64 + 1) (by decide +kernel) hs

/-- The shape of `frodo_aes_sa_wino` and `frodo_aes_sa_vl`. -/
theorem sa_wino_shaped (hs : steps * 2 ^ 3 = 2 * c.n) :
    shaped c aes_shape_sa_wino steps (2 * c.n) 32 :=
  shaped_of_checks hc 3 (2 * ·) (fun _ => 32) (by decide +kernel) hs

end

end FrodoAsm.X86
