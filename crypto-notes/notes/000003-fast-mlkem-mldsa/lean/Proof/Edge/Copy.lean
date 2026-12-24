import Proof.Edge.CopyLoop
import Proof.Edge.Steps
import Proof.Code.EdgeX86
import Proof.Code.EdgeA64
/-! # The functions that copy secrets -/
namespace PQ.Edge
open Isa Isa.Sym PQ.Code
open Isa.Core
open Isa.X86

steps cx edge_x86 "fastpq_edge_copy_avx2" 11
steps ca edge_a64 "fastpq_edge_copy_neon" 11

theorem tail_at {n : Nat} (h : 32 ≤ n) : BitVec.ofNat 64 n - 32#64 = BitVec.ofNat 64 (n - 32) := by
  rw [show n = n - 32 + 32 by omega, BitVec.ofNat_add]; exact BitVec.add_sub_cancel ..

/-- Runs the named steps: the state and the events are left as terms. -/
macro "go " N:ident hl:ident r:term:max ss:num* : tactic => do
  let name (x : String) (j : Lean.TSyntax `num) := Lean.mkIdent (N.getId ++ .mkSimple s!"{x}{j.getNat}")
  let mut t ← `(run_zero)
  for (s, i) in ss.zipIdx.reverse do t ← `(run_step ($(name "step" s) $hl $(← if i == 0 then pure r else `(rfl))) $t)
  let μs ← ss.mapM fun s => `(Lean.Parser.Tactic.simpLemma| $(name "μ" s):ident)
  `(tactic| (refine ⟨_, _, Eq.trans $t (congrArg (fun tr => some (_, tr)) ?_), ?_⟩ <;>
    simp [$μs,*, after, seen, place, value, E.eval, Src.eval, Op.eval, setAll, ev, block, off, W.ext, Sig.sp, Sig.saved, Sig.fixed, A64.link,
      A64.xLoc, A64.spLoc, A64.fpcrLoc, A64.ditLoc, Loc.v, Loc.mxcsr, Isa.rsp, List.range_succ, *]))

theorem partsX {env} (hl : Loaded env edge_x86) : Parts env false cx.at (cx.at + 4) (cx.at + 9)
    (fun t f n i V s => s.reg 7 = t ∧ s.reg 6 = f ∧ s.reg 2 = BitVec.ofNat 64 (n - 32) ∧ s.reg 0 = BitVec.ofNat 64 (32 * i) ∧
      [s.reg 40, s.reg 41, s.reg 42, s.reg 43] = V)
    (fun t n V s => s.reg 7 = t ∧ s.reg 2 = BitVec.ofNat 64 (n - 32) ∧ [s.reg 40, s.reg 41, s.reg 42, s.reg 43] = V)
    (fun f n => [ev env cx.at, ev env (cx.at + 1) (off f (n - 32)) 32, ev env (cx.at + 2), ev env (cx.at + 3)])
    (fun t f i => [ev env (cx.at + 4) (off f (32 * i)) 32, ev env (cx.at + 5) (off t (32 * i)) 32 true, ev env (cx.at + 6),
      ev env (cx.at + 7), ev env (cx.at + 8)])
    (fun t n sp => [ev env (cx.at + 9) (off t (n - 32)) 32 true, ev env (cx.at + 10) sp 8]) { a64 := false, params := [], mx := false } where
  head s u t f n r a0 a1 a2 h := by
    simp only [Sig.arg, argReg, Bool.false_eq_true, ite_false, List.getD_cons_zero, List.getD_cons_succ] at a0 a1 a2
    have e := tail_at h
    have e' : BitVec.ofNat 64 n + (f + 18446744073709551584#64) = f + BitVec.ofNat 64 (n - 32) := by rw [← e]; bv_omega
    go cx hl r 0 1 2 3
  body s u t f n i V r a h lt := by
    obtain ⟨a0, a1, a2, a3, rfl⟩ := a
    have c := BitVec.add_comm (BitVec.ofNat 64 (32 * i))
    have e : 32#64 + BitVec.ofNat 64 (32 * i) = BitVec.ofNat 64 (32 * (i + 1)) := (c _).symm.trans (BitVec.ofNat_add ..).symm
    go cx hl r 4 5 6 7 8
    split
    · rw [decide_eq_true (by omega)]; exact fun c => absurd c (by decide)
    · rw [decide_eq_false (by omega)]; exact fun c => absurd rfl c
  tail s u t n m a sp r e hs h := by
    obtain ⟨a0, a1, a2⟩ := e
    have c := BitVec.add_comm (BitVec.ofNat 64 (n - 32)) t
    have hs : s.reg 4 = sp := hs
    go cx hl r 9 10
  headSafe := by simp [ev]
  bodySafe := by simp [ev]
  tailSafe := by simp [ev]

theorem copy_avx2 : Copies edge_x86 "fastpq_edge_copy_avx2" false :=
  copies (by decide +kernel) fun _ hl => ⟨_, _, _, _, _, _, _, partsX hl⟩

theorem partsA {env} (hl : Loaded env edge_a64) : Parts env true ca.at (ca.at + 4) (ca.at + 9)
    (fun t f n i V s => s.reg 39 = off t (32 * i) ∧ s.reg 47 = off f (32 * i) ∧ s.reg 55 = BitVec.ofNat 64 (n - 32 * i) ∧
      s.reg 63 = off t n ∧ [s.reg 32, s.reg 33, s.reg 40, s.reg 41] = V)
    (fun t n V s => s.reg 63 = off t n ∧ [s.reg 32, s.reg 33, s.reg 40, s.reg 41] = V)
    (fun f n => [ev env ca.at, ev env (ca.at + 1), ev env (ca.at + 2) (off f (n - 32)) 32, ev env (ca.at + 3)])
    (fun t f i => [ev env (ca.at + 4) (off f (32 * i)) 32, ev env (ca.at + 5), ev env (ca.at + 6) (off t (32 * i)) 32 true,
      ev env (ca.at + 7), ev env (ca.at + 8)])
    (fun t n _ => [ev env (ca.at + 9) (off t (n - 32)) 32 true, ev env (ca.at + 10)]) { a64 := true, params := [], mx := false } where
  head s u t f n r a0 a1 a2 h := by
    have a0 : s.reg 39 = t := a0
    have a1 : s.reg 47 = f := a1
    have a2 : s.reg 55 = _ := a2
    have e' : f + BitVec.ofNat 64 n + 18446744073709551584#64 = f + BitVec.ofNat 64 (n - 32) := by rw [← tail_at h]; bv_omega
    go ca hl r 0 1 2 3
  body s u t f n i V r a h lt := by
    obtain ⟨a0, a1, a2, a3, rfl⟩ := a
    have e : ∀ a : W, a + BitVec.ofNat 64 (32 * i) + 32#64 = a + BitVec.ofNat 64 (32 * (i + 1)) := fun a => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    have e' : BitVec.ofNat 64 (n - 32 * i) - 32#64 = BitVec.ofNat 64 (n - 32 * (i + 1)) := tail_at (by omega)
    go ca hl r 4 5 6 7 8
    have z : BitVec.ofNat 64 (n - 32 * (i + 1)) - 32#64 = 0#64 ↔ n - 32 * (i + 1) = 32 := by bv_omega
    simp only [z]
    split
    · rw [decide_eq_false (p := _ < 32) (by omega), decide_eq_false (p := _ = 32) (by omega)]; exact fun c => absurd c (by decide)
    · by_cases c : n - 32 * (i + 1) = 32
      · rw [c]; exact fun c => absurd (by decide) c
      · rw [decide_eq_true (p := _ < 32) (by omega), decide_eq_false c]; exact fun c => absurd (by decide) c
  tail s u t n m a sp r e hs h := by
    obtain ⟨a0, a2⟩ := e
    have hs : s.reg 285 = sp := hs
    have e' : t + BitVec.ofNat 64 n + 18446744073709551584#64 = t + BitVec.ofNat 64 (n - 32) := by rw [← tail_at h]; bv_omega
    go ca hl r 9 10
  headSafe := by simp [ev]
  bodySafe := by simp [ev]
  tailSafe := by simp [ev]

theorem copy_neon : Copies edge_a64 "fastpq_edge_copy_neon" true :=
  copies (by decide +kernel) fun _ hl => ⟨_, _, _, _, _, _, _, partsA hl⟩

end PQ.Edge
