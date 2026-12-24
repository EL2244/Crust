-- Split by tools-kernel/intree.py.
import NistP.Routines.Doubles.LinkData
import NistP.Routines.Doubles.ChecksData
import NistP.Cert.Field.Cores384
import Isa.RealizableSound
import NistP.Routines.Doubles.Stage.TreeData
import NistP.Routines.Doubles.Stage.StartData
import NistP.Routines.Doubles.Stage.StepData
import NistP.Routines.Doubles.Stage.FinishData
import NistP.Routines.Doubles.Stage.WordsData
import NistP.Routines.Doubles.Stage.PointData
import NistP.Routines.Doubles.Stage.EnterData
import NistP.Routines.Doubles.Stage.DoubleData
import NistP.Routines.Doubles.Stage.TablesData
import NistP.Routines.Doubles.Stage.ColumnsData
import NistP.Kernel.Cert
/-! # P-384 in doubles: [k]G and [k]P for public numbers -/
set_option maxRecDepth 100000
namespace NistP.Routines.Doubles
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Arith NistP.Arith.Glue NistP.Word Isa.Word NistP.Cores NistP.Cores.P384Avx2 NistP.Shell

theorem either {env a b t f g} {h : List W → List W} {P} (k : both a b t f g = true) (ha : Valid env prog a h P) (hb : Valid env prog b h P) : Valid env prog t h P := by
  simp only [both, Bool.and_eq_true, beq_iff_eq] at k
  have one {c r} (k : fits c t r = true) (v : Valid env prog c h P) : ∃ T : (ℕ → W) → List W → List Event, ∀ β x s u, Layout env prog t β → t.Pre env prog β x s → P x →
      (β prog.data.length).toNat % 32 = r → ∃ n s', run env n u s = some (s', T β (t.pub.map (x.getD · 0))) ∧ t.Post env prog β x (h x) s s' ∧
        ∀ e ∈ T β (t.pub.map (x.getD · 0)), Event.Safe β (t.all prog) e := by
    simp only [fits, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at k
    obtain ⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e8⟩, e7⟩ := k
    obtain ⟨T, v⟩ := v.weaken e6
    obtain ⟨_, _, _, _, _, _, _⟩ := c
    obtain ⟨_, _, _, _, _, _, _⟩ := t
    cases e1; cases e2; cases e3; cases e4; cases e7
    refine ⟨T, fun β x s u L p q r => ?_⟩
    obtain ⟨n, s', a1, a2, a3⟩ := v β x s u ⟨L.data, L.nowrap, fun a m => List.mem_singleton.1 m ▸ r, L.sep⟩ ⟨p.rip, p.data, fun e m => p.places e (e5 e m)⟩ q
    refine ⟨n, s', a1, ⟨a2.rip, fun e m => a2.places e (List.mem_cons_of_mem _ m), fun l h => ?_, fun a => (a2.mem a).imp_right ?_⟩, a3⟩
    · by_cases c : l = Loc.mxcsr
      · exact c ▸ (a2.places mode List.mem_cons_self).trans (p.places mode e8).symm
      · exact a2.regs l fun v m => (List.mem_cons.1 m).elim (fun e => c (Place.reg.inj (congrArg Prod.fst e))) (h v)
    · rintro ⟨r, b1, b2, o, b3, b4, v, m⟩
      exact ⟨r, b1, b2, o, b3, b4, v, (List.mem_cons.1 m).resolve_left nofun⟩
  obtain ⟨A, ha⟩ := one k.1.1.1 ha
  obtain ⟨B, hb⟩ := one k.1.1.2 hb
  refine ⟨fun β => if (β prog.data.length).toNat % 32 = 8 then A β else B β, fun β x s u L p q => ?_⟩
  have := L.align _ (k.1.2 ▸ List.mem_singleton_self _)
  beta_reduce
  split
  · exact ha β x s u L p q ‹_›
  · exact hb β x s u L p q (by simp only at this; omega)

/-- The function with this label meets the contract for all arguments, and computes a function of the words of its input buffers with the property Q. -/
def Open (name : String) (ins : List ℕ) (Q : (List W → List W) → Prop) : Prop :=
  (prog.labels.lookup name).isSome ∧ ∃ f, Q f ∧ ∀ env, Loaded env prog → Valid env prog (contract name ins) (fun x => f (x.take (ins.sum / 8))) fun _ => True

end NistP.Routines.Doubles
