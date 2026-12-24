import NistP.Cores.A64P384.Hand
import NistP.Cores.A64P384.Follow
import NistP.Cores.P384Adx.Follow
/-! # Parts and routines as stages of longer functions -/
namespace NistP.Cores.A64P384
open Isa NistP.Word Isa.Word NistP.Arith NistP.Arith.Net NistP.Cores.P384Adx

theorem ok_of_holds {F : Calls} {id f} {s : Spec} (e : Exact F id f) (h : s.Holds (f.eval F) (f.Pre F)) (hm : s.m = params384.p)
    (hl : s.inp.elems.length = s.prog.nIn) : Routine.Ok F ⟨s.inp, s.out, id, s.prog.chain⟩ := fun x hx => by
  have := h.refines x hx
  rw [hm] at this
  change s.out.InRange (F.fn id x) ∧ s.out.res _ (F.fn id x) = _
  rw [(e x).1, this.2.2, Slp.chain_eval _ _ ((Side.length_res ..).trans hl)]
  exact ⟨this.2.1, rfl⟩

theorem meets_same {F : Calls} {t : Table} {p id f h i o R} (I : Implements F t) (e : t[id]? = some (some f))
    (s : sameFn (pickTable p t 0) 5 f h = true) (m : Meets params384.p i o (Fn.eval F h) R) :
    Meets params384.p i o (F.fn id) R := fun x hx => by
  rw [(I id f e x).1, sameFn_sound (I.inlines _) s]; exact m x hx

theorem meets_eval {F : Calls} {t : Table} {p d f h i o R} (I : Implements F t)
    (s : sameFn (pickTable p t 0) d f h = true) (m : Meets params384.p i o (Fn.eval F h) R) :
    Meets params384.p i o (f.eval F) R := fun x hx => by
  rw [sameFn_sound (I.inlines _) s]; exact m x hx

/-- Calls of routines are the sequence `h` of parts, which computes the chain. -/
theorem refines_flat {F : Calls} {t : Table} {id f h i o c c'} (I : Implements F t) (e : t[id]? = some (some f))
    (s : sameFn (pickTable (fun _ => true) t 0) 5 f h = true) (m : Refines params384.p i o (Fn.eval F h) (h.Pre F) (Chain.eval c)) (hc : c = c') :
    Refines params384.p i o (F.fn id) (fun _ => True) (Chain.eval c') := fun x hx => by
  rw [(I id f e x).1, sameFn_sound (I.inlines _) s, ← hc]; exact ⟨trivial, (m x hx).2⟩

theorem meets_call {F : Calls} {id f i o R} (e : Exact F id f) (m : Meets params384.p i o (Fn.eval F f) R) :
    Meets params384.p i o (F.fn id) R := fun x hx => by
  rw [(e x).1]; exact m x hx

end NistP.Cores.A64P384
