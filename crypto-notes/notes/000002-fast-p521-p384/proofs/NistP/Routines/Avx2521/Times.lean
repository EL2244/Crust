-- Split by tools-kernel/intree.py.
import NistP.Routines.Avx2521.Glue
import NistP.Models.P521Avx2.MulAt
import NistP.Cert.Field.Cores521
import NistP.Routines.Avx2521.TimesData
import NistP.Routines.Avx2521.Timesx0
import NistP.Routines.Avx2521.Timesx1
import NistP.Routines.Avx2521.Timesx2
import NistP.Routines.Avx2521.Timesx3
import NistP.Routines.Avx2521.Timesx4
/-! # P-521, AVX2: the variable-base core -/
namespace NistP.Routines.Avx2521
open Isa Isa.Sym NistP.Arith NistP.Halves NistP.Models.P521Avx2 NistP.Cores NistP.Cores.P521Avx2.Mul

theorem linked : ∀ f e, pickCheckAt (pickCodeAt (Glue.pickId 0 5) net.steps net.res (progsOf 1 items) f e) f e = true := by
  cert_decide

theorem core_mul : CoreScaled P521 fmt521 (code.A_2.fn.eval calls) := by
  rw [entry_eq]
  intro x hx
  obtain ⟨r, h⟩ := net.meets stages_meet x hx
  refine ⟨r, fun P hP => ?_⟩
  obtain ⟨k, a, b, c, h0, hk, e⟩ := inputs hx
  have n := items_short
  have v : ((k : Nat) : Fp).val = k := ZMod.val_cast_of_lt (hk.trans (by decide +kernel))
  have e' : (scaledIn P521.p P521.n fmt521).res P521.p x = _ := e
  rw [e'] at hP ⊢
  rw [e] at h
  obtain ⟨X, Y, Z, q, j⟩ := mulAt_rel linked (R := Glue.withPick (relOf 1 (fun _ => ScalarRel) items)) (progs_sound (by omega)) h0 hk
    (fun b h => (show b = (P521Avx2.Mul.digits ((k : Nat) : Fp).val).map Nat.cast from h).trans (by rw [v]; rfl))
    (fun a b l h => pickRel_five l (by rwa [Glue.withPick_pick (by decide)] at h)) hP h
  have q' : (looseOut 3 fmt521).res P521.p (core.eval calls x) = _ := q
  rw [q']
  show Rep.jac (((k : Nat) : Fp).val • P) X Y Z
  rwa [v]

theorem impl {i f} (h : table[i]? = some (some f)) : Impl calls i f :=
  ⟨fun x => (implements _ _ h x).1, fun x => (implements _ _ h x).2.1⟩

/-- STATUS: `fastp521avx2_times`, called by the System V convention with MXCSR 0x1fbf and a result that overlaps no input, touches only its buffers, its stack
and constant data, runs in constant time, and gives Jacobian coordinates of [k]P in loose limbs, for 1 ≤ k < n and a finite P in canonical Jacobian
coordinates.  It clears neither registers nor stack. -/
theorem layer : Layer prog "Lfastp521avx2_times" code.A.sig false Shell.P521.CoreMulScaled := by
  refine code.A.layer (F := calls) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun x => ((implements code.A_2.id _ rfl x).2.1 (pre_all _ x))) (Shell.P521.coreScaled core_mul) <;> exact impl rfl

end NistP.Routines.Avx2521
