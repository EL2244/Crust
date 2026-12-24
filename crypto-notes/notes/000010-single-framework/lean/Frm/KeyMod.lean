import Frm.LssBase
import Frm.Prog
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
section mod
variable {K M : Type} [CommRing K] [Mod K M]
/-- a − b in a module over K. -/
def sub (K : Type) [CommRing K] {M : Type} [Mod K M] (a b : M) : M := a + Mod.smul (-1 : K) b
theorem add_zero (K : Type) [CommRing K] [Mod K M] (a : M) : a + 0 = a := by rw [Mod.add_comm (K := K), Mod.zero_add (K := K)]
theorem neg_add (a : M) : Mod.smul (-1 : K) a + a = 0 := by
  have h := Mod.add_smul (K := K) (-1) 1 a
  rw [Mod.one_smul, show (-1 : K) + 1 = 0 by grind, Mod.zero_smul] at h; exact h.symm
theorem sub_add (a b : M) : sub K a b + b = a := by
  unfold sub; rw [Mod.add_assoc (K := K), neg_add, add_zero K]
theorem add_sub (a b : M) : sub K (a + b) b = a := by
  unfold sub; rw [Mod.add_assoc (K := K), Mod.add_comm (K := K) b, neg_add, add_zero K]
theorem add_sub' (a b : M) : b + sub K a b = a := by rw [Mod.add_comm (K := K), sub_add]
theorem add_cancel (K : Type) [CommRing K] [Mod K M] {a b c : M} (h : a + c = b + c) : a = b := by
  rw [← add_sub (K := K) a c, h, add_sub]
theorem sub_sub (a b : M) : sub K a (sub K a b) = b :=
  add_cancel K (c := sub K a b) (by rw [sub_add, add_sub'])
end mod

variable {Pt Pb L X O σ : Type}
noncomputable def keepO (c : Cache Pb X) (g : Nat) : Option (Pb × X) → Option Pb × Cache Pb X
  | some x => ((c.keep g x g).map (·.1), c.keep g x) | none => (none, c)
theorem E_read1 (st : Step σ (Pt × Nat) (Option (Pb × X))) (c : Cache Pb X) (i : Pt) (g : Nat) (s : σ) (F) :
    ((read1 c i g).run st s).E F = (st s (i, g)).E fun r => F (keepO c g r.1, r.2) :=
  (E_ask _ _ _ _ _).trans (E_congr _ fun r => by obtain ⟨_ | x, s'⟩ := r <;> exact E_ret _ _ _ _)
theorem E_readAll_cons (st : Step σ (Pt × Nat) (Option (Pb × X))) (c : Cache Pb X) (i : Pt) (g : Nat) (l : List Nat) (s : σ) (F) :
    ((readAll i (g :: l) c).run st s).E F = (st s (i, g)).E fun r =>
      if (keepO c g r.1).1.isSome then ((readAll i l (keepO c g r.1).2).run st r.2).E F else F ((false, (keepO c g r.1).2), r.2) := by
  rw [readAll, E_run_bind, E_read1]
  refine E_congr _ fun r => ?_
  dsimp only; split
  · rfl
  · exact E_ret _ _ _ _
theorem keep_old {c : Cache Pb X} {g g' : Nat} (x : Pb × X) (h : (c g').isSome) : c.keep g x g' = c g' := by
  unfold Cache.keep; split
  · rfl
  · next n => unfold put; split
              · next e => exact absurd (e ▸ h) n
              · rfl

section on
variable {H B A C H' B' N D : Type} (π : Proto H' B' N D H B) (R : Res H B A C)
theorem adv_net (n : N) (s : π.τ × R.σ) (F : D × (π.τ × R.σ) → Rat) :
    ((inL (call n) : Prog (N ⊕ A) (D ⊕ C) D).run (π.on R).adv s).E F = (wrap π.net R.hon s n).E F :=
  (E_inL (st := (π.on R).adv) (s1 := wrap π.net R.hon) id (fun _ _ _ => E_map _ _ _) _ s F).trans (E_call _ _ _ _)
theorem adv_src (a : A) (t : π.τ) (s : R.σ) (F : C × (π.τ × R.σ) → Rat) :
    ((inR (call a) : Prog (N ⊕ A) (D ⊕ C) C).run (π.on R).adv (t, s)).E F = (R.adv s a).E fun r => F (r.1, (t, r.2)) :=
  (E_inR (st := (π.on R).adv) (s1 := R.adv) (fun s => (t, s)) (fun _ _ _ => E_map _ _ _) _ s F).trans (E_call _ _ _ _)
end on
section box
variable (B : BoxPar Pt X O) (st : Step σ (Pt × Nat) (Option (Pb × X))) (t : BSt Pt Pb L X O) (s : σ)
noncomputable def boxH : Step (BSt Pt Pb L X O × σ) (BH Pt L X O) (BB Pb O) := wrap (box B).hon st
noncomputable def boxN : Step (BSt Pt Pb L X O × σ) (BN Pt L X O) (BD Pt L X O) := wrap (box (Pb := Pb) B).net st
theorem box_info (i : Pt) (g : Nat) (F) : (boxH B st (t, s) (.info i g)).E F =
    ((read1 t.c i g).run st s).E fun x => F (.pub x.1.1, (⟨x.1.2, t.log, t.allowed⟩, x.2)) :=
  (E_wrap _ _ _ _ _ _).trans (E_run_map _ _ _ _ _)
theorem box_opn (i : Pt) (r : Req Pt L X O) (F) : (boxH B st (t, s) (.opn i r)).E F =
    if B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn then ((readAll i r.G t.c).run st s).E fun x =>
      F (.bit x.1.1, (⟨x.1.2, if x.1.1 then (i, r, r.fn (x.1.2.val B.x0)) :: t.log else t.log, t.allowed⟩, x.2))
    else F (.bit false, (t, s)) := by
  refine (E_wrap _ _ _ _ _ _).trans ?_
  simp only [box]; split
  · exact E_run_map _ _ _ _ _
  · exact E_ret _ _ _ _
theorem box_get (i : Pt) (r : Req Pt L X O) (F) : (boxH B st (t, s) (.get i r)).E F =
    F (.val (if (i, r) ∈ t.allowed then some (r.fn (t.c.val B.x0)) else none), (t, s)) :=
  (E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _)
theorem box_log (F) : (boxN B st (t, s) .log).E F = F (.log t.log, (t, s)) := (E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _)
theorem box_allow (i : Pt) (r : Req Pt L X O) (F) : (boxN B st (t, s) (.allow i r)).E F =
    if t.Asked i r ∧ ∀ j ∈ r.W, B.cor j = false → t.Asked j r then F (.bit true, (⟨t.c, t.log, (i, r) :: t.allowed⟩, s))
    else F (.bit false, (t, s)) := by
  refine (E_wrap _ _ _ _ _ _).trans ?_
  simp only [box]; split <;> exact E_ret _ _ _ _
end box
end Frm.Key
