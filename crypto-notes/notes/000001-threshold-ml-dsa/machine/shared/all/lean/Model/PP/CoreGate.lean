import Model.PP.CoreTg
import Model.PP.CoreGen
set_option linter.unusedSectionVars false
namespace E2E.PP
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay MM.Index
open Par (upE)
open E2E.PE (mem_hon)

noncomputable abbrev ptE (j : Id) : EP := XP.emb (ptP j)
noncomputable abbrev slE (g : Nat) : EP := XP.emb (slP g)
theorem P_sl (R : Par) (cs : List Common) : (R.lay cs).P.sl = slE := rfl
attribute [local irreducible] Par.task Par.lay Task.M1 Task.M2 Task.M
structure Lift (R : Par) (a : Nat → Nat → FP) (b : Nat → FP) (A B : Nat → EP → EP) : Prop where
  pA : ∀ n, n < nS R.task → IsPoly (R.task.fb + 1) (A n)
  pB : ∀ n, n < nW R.task → IsPoly (R.f + 1) (B n)
  sA : ∀ n g, n < nS R.task → g < R.kap → A n (slE g) = XP.emb (a n g)
  sB : ∀ n, n < nW R.task → B n 0 = XP.emb (b n)

theorem sepE {G : List Id} {κ : Nat} (s : Packed.Sep ptP slP G κ) : Packed.Sep ptE slE G κ :=
  ⟨XP.hom.distinct s.party, fun a ha b hb e => s.slot a ha b hb (XP.hom.inj e), fun i hi g hg e => s.cross i hi g hg (XP.hom.inj e)⟩

variable {R : Par} (h : R.Ok) (k : R.pk) {c0 : List Common}
include h k
theorem thru_at (a : Nat → Nat → FP) (n : Nat) {g : Nat} (hg : g < R.kap) : thru R a n (slE g) = XP.emb (a n g) :=
  interp_pt (Distinct.of_inj List.nodup_range fun x hx y hy e =>
    (sepE (sepP h k)).slot x (List.mem_range.1 hx) y (List.mem_range.1 hy) e) _ (List.mem_range.2 hg)
theorem κ_eq (cs : List Common) : (R.lay cs).P.κ = R.kap := (task_eq h k).2.2.1
theorem sepEC (cs : List Common) : Packed.Sep ptE (R.lay cs).P.sl R.cOld (R.lay cs).P.κ := by
  rw [P_sl, κ_eq h k]; exact sepE (sepC h k)
theorem cor_of {j : Id} (hj : j ∈ R.places) (hn : j ∉ R.hon R.places) : j ∈ R.cOld := by
  cases e : R.C j
  · exact absurd (mem_hon.2 ⟨hj, e⟩) hn
  · exact mem_cOld' h k hj e
theorem Lift.agree {a b A B} (l : Lift R a b A B) : Agree (R.lay c0).P (thru R a) (upE b) A B :=
  ⟨fun g hg n hn => by rw [κ_eq h k] at hg; rw [P_sl, l.sA n g hn hg, thru_at h k a n hg], l.sB⟩
theorem TrueOn.trueC {a b} (t : TrueOn R c0 a b) : TrueC (R.lay c0).P (thru R a) (upE b) :=
  ⟨fun x hx g hg => t.1 x hx g (κ_eq h k c0 ▸ hg), t.2⟩
theorem Tg.sameC {a b c a' b' c'} (T : Tg R c0 a b c a' b' c') : SameC (R.lay c0).P (R.lay c0).Φ (R.lay c0).ς (R.lay c0).γ
    (R.lay c0).γ1 (R.lay c0).γ2 (thru R a) (upE b) (thru R a') (upE b') :=
  ⟨fun g hg => congrArg Prod.fst (T.xy g (κ_eq h k c0 ▸ hg)), fun g hg => congrArg Prod.snd (T.xy g (κ_eq h k c0 ▸ hg)),
    congrArg Prod.fst T.xy', congrArg Prod.snd T.xy', fun j h1 h2 => T.f1 j h1 ((Φ_eq h k c0).1 ▸ h2),
    fun j h1 h2 => T.f2 j h1 ((Φ_eq h k c0).2 ▸ h2)⟩
variable {a a' : Nat → Nat → FP} {b b' : Nat → FP} {c c' : Nat → Fq} (T : Tg R c0 a b c a' b' c')
  {A B A' B' : Nat → EP → EP} (l : Lift R a b A B) (l' : Lift R a' b' A' B')
include T l l'
theorem lift_same : SameC (R.lay c0).P (R.lay c0).Φ (R.lay c0).ς (R.lay c0).γ (R.lay c0).γ1 (R.lay c0).γ2 A B A' B' :=
  (((l.agree h k).same (P_ok h k c0)).symm.trans (T.sameC h k)).trans ((l'.agree h k).same (P_ok h k c0))
theorem lift_z (tr : TrueOn R c0 a b) (hς : (R.lay c0).ς ≠ 0) (s1 s2 : Nat → EP) :
    (R.lay c0).P.lz (R.lay c0).Φ A' B' (R.lay c0).ς (R.lay c0).γ (R.lay c0).γ1 (R.lay c0).γ2 s1 s2 0
      = (R.lay c0).P.lz (R.lay c0).Φ A B (R.lay c0).ς (R.lay c0).γ (R.lay c0).γ1 (R.lay c0).γ2 s1 s2 0 :=
  have o := P_ok h k c0
  (Prog.lw_congr o A' (thru R a') (l'.agree h k).w _ _ _ _ s1 s2).2.2.trans
    (((T.sameC h k).z o hς (tr.trueC h k) (T.rel.trueC h k) s1 s2).trans
      (Prog.lw_congr o A (thru R a) (l.agree h k).w _ _ _ _ s1 s2).2.2.symm)

end E2E.PP
