import Rust.Challenge.Join
import Rust.Proof.Basic
import Rust.Proof.Calls
import Proof.Model.Memory

/-! A step of the machine meets its contract. -/

namespace FrodoAsm

open Isa hiding Contract Slice
open Isa.Core Keccak Verus

/-- The `_CONTRACT` claims of x86-64. -/
def X86.Claims : Prop := open FrodoAsm.Challenge in
  X86.FRODO_SAMPLE_SUBROUTINE_CONTRACT ∧ X86.FRODO_AES_AS_AESNI_SUBROUTINE_CONTRACT ∧
  X86.FRODO_AES_AS_VAES_SUBROUTINE_CONTRACT ∧ X86.FRODO_AES_AS_VL_SUBROUTINE_CONTRACT ∧
  X86.FRODO_AES_AS_VNNI_SUBROUTINE_CONTRACT ∧ X86.FRODO_AES_AS_WINO_SUBROUTINE_CONTRACT ∧
  X86.FRODO_AES_SA_AESNI_SUBROUTINE_CONTRACT ∧ X86.FRODO_AES_SA_VAES_SUBROUTINE_CONTRACT ∧
  X86.FRODO_AES_SA_VL_SUBROUTINE_CONTRACT ∧ X86.FRODO_AES_SA_VNNI_SUBROUTINE_CONTRACT ∧
  X86.FRODO_AES_SA_WINO_SUBROUTINE_CONTRACT ∧ X86.FRODO_ROWS_AS_AVX2_SUBROUTINE_CONTRACT ∧
  X86.FRODO_ROWS_AS_VL_SUBROUTINE_CONTRACT ∧ X86.FRODO_ROWS_AS_VNNI_SUBROUTINE_CONTRACT ∧
  X86.FRODO_ROWS_SA_AVX2_SUBROUTINE_CONTRACT ∧ X86.FRODO_ROWS_SA_VL_SUBROUTINE_CONTRACT ∧
  X86.FRODO_ROWS_SA_VNNI_SUBROUTINE_CONTRACT ∧ X86.FRODO_SHAKE_ROWS4_AVX2_SUBROUTINE_CONTRACT ∧
  X86.FRODO_SHAKE_ROWS4_VL_SUBROUTINE_CONTRACT ∧ X86.FRODO_SHAKE_ROWS8_SUBROUTINE_CONTRACT ∧
  X86.FRODO_SPONGE2_SUBROUTINE_CONTRACT ∧ X86.SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_CONTRACT ∧
  X86.SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_CONTRACT ∧ X86.SHA3_KECCAK_F1600_X2_AVX2_SUBROUTINE_CONTRACT

/-- The `_CONTRACT` claims of aarch64. -/
def Arm.Claims : Prop := open FrodoAsm.Challenge in
  Arm.FRODO_SAMPLE_SUBROUTINE_CONTRACT ∧ Arm.FRODO_PREP_DOT_SUBROUTINE_CONTRACT ∧
  Arm.FRODO_PREP_MLA_SUBROUTINE_CONTRACT ∧ Arm.FRODO_SA_DOT_SUBROUTINE_CONTRACT ∧
  Arm.FRODO_SA_MLA_SUBROUTINE_CONTRACT ∧ Arm.FRODO_AS_DOT_SUBROUTINE_CONTRACT ∧
  Arm.FRODO_AS_MLA_SUBROUTINE_CONTRACT ∧ Arm.FRODO_ROWS_AS_DOT_SUBROUTINE_CONTRACT ∧
  Arm.FRODO_ROWS_AS_MLA_SUBROUTINE_CONTRACT ∧ Arm.FRODO_ROWS_SA_DOT_SUBROUTINE_CONTRACT ∧
  Arm.FRODO_ROWS_SA_MLA_SUBROUTINE_CONTRACT ∧ Arm.FRODO_SQUEEZE2_SUBROUTINE_CONTRACT ∧
  Arm.FRODO_SQUEEZE3_SUBROUTINE_CONTRACT ∧ Arm.FRODO_SQUEEZE4_SUBROUTINE_CONTRACT ∧
  Arm.SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_CONTRACT ∧ Arm.SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_CONTRACT

theorem runM_succ {f o n u s t es} (h : runM f o (n + 1) u s = some (t, es)) :
    ∃ v e fs, stepM f o (u 0) s = some (v, e) ∧ runM f o n (fun i => u (i + 1)) v = some (t, fs) ∧
      es = e :: fs ∧ e.rip = s.rip := by
  simp only [runM] at h
  split at h; · cases h
  next v e hv =>
  split at h; · cases h
  next hr =>
  cases h
  refine ⟨v, e, _, hv, hr, rfl, ?_⟩
  simp only [stepM, step, Micro.step] at hv
  repeat' split at hv
  all_goals cases hv
  all_goals rfl

/-- Two runs to the first arrival at an address end in one state. -/
theorem first_arrival {f o ra} {n k u s t t' es es'} (h : runM f o n u s = some (t, es))
    (h' : runM f o k u s = some (t', es')) (a : ∀ e ∈ es, e.rip ≠ ra) (a' : ∀ e ∈ es', e.rip ≠ ra)
    (b : t.rip = ra) (b' : t'.rip = ra) : t = t' := by
  induction n generalizing k u s es es' with
  | zero =>
    cases h
    cases k with
    | zero => cases h'; rfl
    | succ k => obtain ⟨_, e, _, -, -, rfl, r⟩ := runM_succ h'; exact absurd (r.trans b) (a' e List.mem_cons_self)
  | succ n ih =>
    obtain ⟨v, e, _, hv, hr, rfl, r⟩ := runM_succ h
    cases k with
    | zero => cases h'; exact absurd (r.trans b') (a e List.mem_cons_self)
    | succ k =>
      obtain ⟨_, _, _, hv', hr', rfl, -⟩ := runM_succ h'
      cases hv.symm.trans hv'
      exact ih hr hr' (fun e h => a e (List.mem_cons_of_mem _ h)) fun e h => a' e (List.mem_cons_of_mem _ h)

theorem Ran.sound {cv mc frame tables c args other m m'} (h : meets cv mc frame tables c args)
    (r : Ran cv mc frame tables c args other m m') (q : c.requires m) :
    c.ensures m m' ∧ ∀ x ∈ other, ∀ i < x.2, m' (x.1 + BitVec.ofNat 64 i) = m (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨s, t, u, n, es, ⟨-, tb, pw, ap⟩, rfl, code, al, st, ar, out, run, first, ret, rfl⟩ := r
  obtain ⟨k, t', es', run', inside, ret', -, -, kept, post⟩ :=
    (h s.rip _ _ s.mem ⟨q, tb, pw, fun w hw r hr => ap w hw r (by
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hr ⊢; tauto)⟩).1 s u code al st rfl rfl rfl ar rfl
  cases first_arrival run run' first (fun e he h => by have := inside e he; rw [h] at this; omega) ret ret'
  refine ⟨post, fun x hx i hi => kept _ fun w hw a ha b hb e => ap w hw x (by simp [hx]) i hi b hb ?_⟩
  obtain rfl : a = 0 := Nat.lt_one_iff.1 ha
  exact (BitVec.add_zero _).symm.trans e

variable [Unspecified]

theorem index_words (a : W) (k : Nat) (m : Memory) {i : Int} (h0 : 0 ≤ i) (h : i < k) :
    Seq.index (u64.view ⟨a, k⟩ m) i = load64 (a + BitVec.ofNat 64 (8 * i.toNat)) m := by
  rw [Seq.index_lt _ h0 (by simp [u64.view, memory_words]; omega)]; simp [u64.view, memory_words_def]

theorem len_words (x : Slice) (m : Memory) : Seq.len (u64.view x m) = x.len := by
  simp [u64.view, memory_words, Seq.len]

theorem len_bytes (x : Slice) (m : Memory) : Seq.len (u8.view x m) = x.len := by
  simp [u8.view, Mem.bytes, Seq.len]

theorem group_words (a : W) (m : Memory) (j : Nat) (hj : j < 2) :
    group (u64.view ⟨a, 50⟩ m) j = u64.view ⟨a + BitVec.ofNat 64 (200 * j), 25⟩ m := by
  have l : Seq.len (u64.view ⟨a, 50⟩ m) = 50 := len_words ..
  have hl := Seq.len_subrange (u64.view ⟨a, 50⟩ m) (25 * j) (25 * j + 25) (by omega) (by omega) (by simp only [l]; omega)
  have e : group (u64.view ⟨a, 50⟩ m) j = Seq.subrange (u64.view ⟨a, 50⟩ m) (25 * j) (25 * j + 25) := rfl
  rw [e]
  refine Seq.ext (by simp only [len_words]; omega) fun i h0 h => ?_
  rw [Seq.index_subrange _ (by omega) (by omega) (by simp only [l]; omega) h0 (by omega),
    index_words _ _ _ (by omega) (by omega), index_words _ _ _ h0 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 4; omega

theorem words_kept {a : W} {m m' : Memory} (h : ∀ i < 200, m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) :
    u64.view ⟨a, 25⟩ m' = u64.view ⟨a, 25⟩ m := by
  simp only [u64.view, memory_words_def]
  refine List.map_congr_left fun j hj => congrArg (BitVec.ofNat 64) (load_nat_congr _ _ _ _ fun i hi => ?_)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by have : j < 25 := List.mem_range.1 hj; omega)

theorem X86.sound (h : X86.Claims) (c m m') (s : X86.Step c m m') (q : c.requires m) : c.ensures m m' := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23⟩ := h
  cases s with
  | sample r => exact (r.sound (by apply x0) q).1
  | @aes_as form _ _ _ _ _ _ _ _ _ _ r =>
    cases form
    exacts [(r.sound (by apply x4) q).1, (r.sound (by apply x5) q).1, (r.sound (by apply x3) q).1, (r.sound (by apply x2) q).1, (r.sound (by apply x1) q).1]
  | @aes_sa form _ _ _ _ _ _ _ _ _ _ r =>
    cases form
    exacts [(r.sound (by apply x9) q).1, (r.sound (by apply x10) q).1, (r.sound (by apply x8) q).1, (r.sound (by apply x7) q).1, (r.sound (by apply x6) q).1]
  | sponge2 r => exact (r.sound (by apply x20) q).1
  | @shake_rows form _ _ _ _ _ _ _ _ r =>
    cases form
    exacts [(r.sound (by apply x19) q).1, (r.sound (by apply x18) q).1, (r.sound (by apply x17) q).1]
  | @rows_as form _ _ _ _ _ _ _ _ r =>
    cases form
    exacts [(r.sound (by apply x13) q).1, (r.sound (by apply x12) q).1, (r.sound (by apply x11) q).1]
  | @rows_sa form _ _ _ _ _ _ _ _ r =>
    cases form
    exacts [(r.sound (by apply x16) q).1, (r.sound (by apply x15) q).1, (r.sound (by apply x14) q).1]
  | permute_scalar r => exact (r.sound (by apply x22) q).1
  | permute_avx512 r => exact (r.sound (by apply x21) q).1
  | permute_pair r => exact (r.sound (by apply x23) q).1

theorem Arm.sound (h : Arm.Claims) (c m m') (s : Arm.Step c m m') (q : c.requires m) : c.ensures m m' := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := h
  have one {a other m m'} (p : Arm.Permuted a other m m') : (kernel_permute a).ensures m m' ∧
      ∀ x ∈ other, ∀ i < x.2, m' (x.1 + BitVec.ofNat 64 i) = m (x.1 + BitVec.ofNat 64 i) := p.elim fun _ r => r.elim
    (·.sound (by apply a14) (len_words ..)) (·.sound (by apply a15) (len_words ..))
  cases s with
  | sample r => exact (r.sound (by apply a0) q).1
  | @prepare layout _ _ _ _ _ _ _ r =>
    cases layout
    exacts [(r.sound (by apply a2) q).1, (r.sound (by apply a1) q).1]
  | @sa_tile layout _ _ _ _ _ _ _ _ _ _ r =>
    cases layout
    exacts [(r.sound (by apply a4) q).1, (r.sound (by apply a3) q).1]
  | @as_tile layout _ _ _ _ _ _ _ _ _ _ r =>
    cases layout
    exacts [(r.sound (by apply a6) q).1, (r.sound (by apply a5) q).1]
  | @table_rows_as layout _ _ _ _ _ _ _ _ r =>
    cases layout
    exacts [(r.sound (by apply a8) q).1, (r.sound (by apply a7) q).1]
  | @table_rows_sa layout _ _ _ _ _ _ _ _ _ _ r =>
    cases layout
    exacts [(r.sound (by apply a10) q).1, (r.sound (by apply a9) q).1]
  | @squeeze_rows form _ _ _ _ _ _ _ r =>
    cases form
    exacts [(r.sound (by apply a11) q).1, (r.sound (by apply a12) q).1, (r.sound (by apply a13) q).1]
  | permute p => exact (one p).1
  | @permute_pair a m m₁ m₂ m' p e p' =>
    have g₀ (m) : group (u64.view ⟨a, 50⟩ m) 0 = u64.view ⟨a, 25⟩ m := by simpa using group_words a m 0 (by omega)
    have g₁ (m) : group (u64.view ⟨a, 50⟩ m) 1 = u64.view ⟨a + 200, 25⟩ m := group_words a m 1 (by omega)
    have k := words_kept ((one p).2 _ List.mem_cons_self)
    have k' := words_kept ((one p').2 _ List.mem_cons_self)
    refine ⟨?_, ?_⟩
    · rw [g₀, g₀, k', ← g₀, e, g₀]; exact (one p).1
    · rw [g₁, g₁, ← k, ← g₁ m₁, ← e, g₁]; exact (one p').1

end FrodoAsm
