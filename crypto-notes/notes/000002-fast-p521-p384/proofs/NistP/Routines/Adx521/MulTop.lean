-- Split by tools-kernel/intree.py.
import NistP.Routines.Adx521.Mul
import NistP.Routines.Adx521.MulDigits
import NistP.Routines.Adx521.MulLook
import NistP.Arith.NetFind
import NistP.Routines.Adx521.Rules
import NistP.Cores.Common.Scaled
import NistP.Cert.Field.Cores521
import NistP.Routines.Adx521.MulTopData
import NistP.Routines.Adx521.MulTopx0
import NistP.Routines.Adx521.MulTopx1
import NistP.Routines.Adx521.MulTopx2
/-! # [k]P on P-521 with MULX and ADX: the whole function -/
namespace NistP.Routines.Adx521.Mul
open NistP.Cores Isa Isa.Sym NistP.Arith NistP.Arith.Net NistP.Word Isa.Word NistP.Models.P521Adx NistP.Routines.Adx521

theorem impl {i f} (h : Mul.table[i]? = some (some f)) : Impl calls i f :=
  ⟨fun x => (implements i f h x).1, fun x => (implements i f h x).2.1⟩

theorem stages_meet : ∀ id i o, sides[id]? = some (i, o) → Meets params521.p i o (calls.fn id) (R id) := by
  have e : ∀ {i f}, Mul.table[i]? = some (some f) → calls.fn i = f.eval calls := fun h => funext fun x => (implements _ _ h x).1
  have z : ∀ f, Meets params521.p none'.1 none'.2 f fun _ _ => True := fun _ _ _ => ⟨⟨nothing, nothing, nothing, nothing⟩, trivial⟩
  intro id i o h
  match id, h with
  | 0, h | 2, h | 3, h | 4, h | 9, h | 10, h | 12, h => cases h; exact z _
  | 1, h => cases h; rw [e (f := code.table.fn) rfl]; exact (table.refines _).meets
  | 5, h => cases h; rw [e (f := code.start.fn) rfl]; exact (start.refines _).meets
  | 6, h => cases h; rw [e (f := code.double.fn) rfl]; exact (double.refines _).meets
  | 7, h => cases h; rw [e (f := code.add.fn) rfl]; exact (add.refines _).meets
  | 8, h => cases h; rw [e (f := code.fin.fn) rfl]; exact (fin.refines _).meets
  | 11, h => cases h; rw [e (f := dig) rfl]; exact digits_meets _
  | 13, h => cases h; rw [e (f := look) rfl]; exact look_meets
  | _ + 14, h => cases h

theorem joined_ok : sameFn (pickTable (fun i => i == 0 || 10 < i) Mul.table 0) 2 code.core_2.fn joined = true := by cert_decide

theorem net_ok : (checkFn params521.p sides «found».2.2 (scaledIn params521.p params521.n fmt521) (looseOut 3 fmt521)
    joined «found».1 «found».2.1 && «found».1.contains digitsStep && «found».1.contains lookStep) = true := by
  cert_decide

theorem model_ok : (model.progsOk && model.stepsOk steps «found».2.1 false && model.stepsOk steps «found».2.1 true) = true := by
  cert_decide

/-- STATUS: the word function of fastp521_times_adx gives Jacobian coordinates of [k]P, in loose limbs, for every
point P of P-521 in Jacobian coordinates and canonical limbs and 1 ≤ k < n. -/
theorem coreMul : CoreScaled P521 fmt521 (code.core_2.fn.eval calls) := by
  have n := net_ok
  have m := model_ok
  simp only [Bool.and_eq_true, List.contains_iff_mem] at n m
  rw [funext (sameFn_sound (Implements.inlines implements _) joined_ok)]
  refine (checkFn_sound n.1.1 stages_meet).mono ?_
  rintro a b ha - ⟨v, hv, hs, hb⟩ P hP
  have hd := hs _ n.1.2
  have hk : 0 < (v 0).val ∧ (v 0).val < params521.n := by
    have : Digits [(Lin.var 0).eval v] _ := hd
    simpa using this.1
  have a0 : a.getD 0 0 = v 0 := by rw [hv, show a.length = 4 from ha]; rfl
  refine Stages.sound (g := model) (R := fun id => if id = 13 then Pick else R id) m.1.1
    (fun τ => by cases τ; exacts [m.1.2, m.2])
    ⟨fun _ _ h => Eq.symm h, fun _ _ h => h, fun _ _ h => Eq.symm h, fun _ _ h => Eq.symm h, fun _ _ h => Eq.symm h, fun _ _ h => Eq.symm h⟩
    ha ⟨v, hv, fun s h => ?_, hb⟩ (a0 ▸ hk.1) (a0 ▸ hk.2) hP
  have o : ∀ s ∈ «found».1.filter fun s => s.id != 11 && s.id != 13, s.Holds (fun id => if id = 13 then Pick else R id) v :=
    fun s h => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 h
      simp only [Bool.and_eq_true, bne_iff_ne] at h2
      have := hs s h1
      unfold FStep.Holds at this ⊢
      simp only [h2.2, ite_false]
      exact this
  rcases List.mem_append.1 h with h | h
  · exact o s (List.mem_of_mem_take h)
  rcases List.mem_cons.1 h with rfl | h
  · exact pick_holds hd (hs _ n.2)
  · exact o s (List.mem_of_mem_drop h)

-- CERT Lfastp521_times_adx whole correct,constant-time,safe,abi NistP.Routines.Adx521.Mul.layer
/-- STATUS: Lfastp521_times_adx of times.S, called by the System V convention, touches only its buffers, constants and stack, runs in constant time,
and writes Jacobian coordinates of [k]P in loose limbs, for 1 ≤ k < n and P in canonical Jacobian coordinates. It leaves secrets in registers and on the stack. -/
theorem layer : Layer prog "Lfastp521_times_adx" sig false Shell.P521.CoreMulScaled :=
  (show code.core.sig = sig from rfl) ▸ code.core.layer (impl rfl) (impl rfl) (impl rfl) (impl rfl) (impl rfl) (impl rfl) (impl rfl) (impl rfl) (impl rfl)
    (pre 10 _ rfl) (Shell.P521.coreScaled coreMul)

end NistP.Routines.Adx521.Mul
