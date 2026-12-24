import ServiceJoin.DerivedCacheTruth
import ServiceJoin.KeylessGlueCheck
import RecursiveNode.RowFrames
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Jn
open CompiledCircuits List LedgerRules.RecursiveRows Safe CachedHistory
variable {W : Type} [DecidableEq W] {o : Ops W} {D : List (Safe.Call W)} {v : Vars W U Bool} {P : Par} {E : Nat → W4} {d dp : Nat} {cv : Bool} (hP : P.Ok) (hE : ∀ k ≤ 8, CachedHistory.cw (val o) E k = emp o k) (hn : Safe.NumInj o) (nc : NC o.H (zero o) D)
include hP in
theorem val_step {y q} (h : (valR P).Holds o v y q) (k : Jn.Der o P cv d 5 D (crA (val o) v 4)) (c : cr (v.w 4) (v.w 5) (v.w 6) ∈ D) (l : liftC o (lfL P o v (v.w 5) 1) ⊆ D)
    (u : ∀ j < 8, let s : CachedHistory.Un W := ⟨v.n (10 + 12 * j + 3), v.n (10 + 12 * j + 4), v.w (10 + 12 * j), false⟩; s.c o ∈ D ∧ CachedHistory.Ev o D (CachedHistory.hc o (s.c o)) (pth v (10 + 12 * j + 4) 8)) :
    q = [o.H DomainTagNumber.it [v.w 1, v.w 2], crA (val o) v 4, o.H 1041 (v.w 1 :: v.w 2 :: (val o).n (v.n 1) :: pws (val o) v)] ∧ Jn.Val o P cv d 5 D (v.w 2) (v.n 1) ((range 8).map (prow v)) := by
  have a := forall_mem_append.1 h.1; have b := forall_mem_cons.1 a.1
  refine ⟨h.2.2.symm, _, _, _, k, c, ⟨_, l, eq_of_beq (b := v.w 2) b.1 ▸ lf_ok hP _ _ b.2⟩, fun r m t => ?_⟩
  obtain ⟨j, z, rfl⟩ := mem_map.1 m
  have a := forall_mem_flatMap.1 a.2 j z; obtain ⟨u1, u2⟩ := u j (mem_range.1 z)
  simp only [poK, forall_mem_cons, Chk.ok, show v.b (10 + 12 * j) = true from t] at a
  rw [← show v.n (10 + 12 * j + 4) = v.n 1 from eq_of_beq a.2.1]
  exact ⟨_, show _ ≤ v.n (10 + 12 * j) by simpa [Alg.le, val] using a.2.2.1, u1, _, by simp [pth], eq_of_beq (b := v.w 6) a.1 ▸ u2.up⟩
include hP hE in
theorem hs_step {n y q} (h : (hsR P E false n).Holds o v y q) (k : CachedHistory.Kid o P cv d D (v.w 1) ((range 8).map (prow v)) false) (c : ChainCircuits.ancC o (v.n 1) (v.w 2) (v.w 1) (v.w 3) ∈ D)
    (l : liftC o (lfL P o v (v.w 4) n) ⊆ D) (u : ∀ j < 8, (CachedHistory.port o (v.n 1) false (prow v j)).c o ∈ D) (g : CachedHistory.Page o 5 D (hsF (val o) v false))
    (r : cr (v.w 4) (hsA (val o) P v) (CachedHistory.pad o (CachedHistory.full o (hsF (val o) v false) 3 0) 5) ∈ D) : ∃ r, q = [r, o.H 1040 (v.w 1 :: pws (val o) v)] ∧ Jn.Der o P cv d 5 D r := by
  have b := forall_mem_cons.1 h.1
  refine ⟨_, h.2.2.symm, ?_⟩
  rw [full_val, pad_val hE _ _ (Nat.le_refl _)]
  exact .hs0 k c ⟨_, l, show unlift o P (hsA (val o) P v) _ = _ from eq_of_beq (b := hsA (val o) P v) b.1 ▸ lf_ok hP _ _ b.2⟩ (fun j z => ⟨_, mem_map_of_mem (mem_range.2 z), u j z, rfl⟩) g r
include hn nc in
theorem val_tie {x : VPub W U Bool} {w : VWit W U Bool} (a : (1041, v.w 1 :: v.w 2 :: (val o).n (v.n 1) :: pws (val o) v) ∈ D) (b : (1041, x.D (val o) :: x.anc :: (val o).n w.e :: (wordsQuad (val o) w.hr (w.hist.take 8)).tail) ∈ D)
    (e : o.H 1041 (v.w 1 :: v.w 2 :: (val o).n (v.n 1) :: pws (val o) v) = o.H 1041 (x.D (val o) :: x.anc :: (val o).n w.e :: (wordsQuad (val o) w.hr (w.hist.take 8)).tail))
    (k : Jn.Val o P cv d dp D (v.w 2) (v.n 1) ((range 8).map (prow v))) : o.H DomainTagNumber.it [v.w 1, v.w 2] = itemV (val o) x ∧ Jn.Val o P cv d dp D x.anc w.e (w.hist.take 8) := by
  have q := (nc.args a b e).2; simp only [cons.injEq] at q
  obtain ⟨o0, o1, t, p1, p2, p3, p4⟩ := k
  refine ⟨by rw [q.1, q.2.1]; rfl, o0, o1, t, p1, p2, q.2.1 ▸ p3, fun r m z => ?_⟩
  obtain ⟨j, u, y⟩ := mem_map.1 (tie hn q.2.2.2 ▸ mem_map_of_mem m); simp only [Prod.mk.injEq] at y
  rw [← y.1, ← y.2.1, ← hn.n q.2.2.1]; exact p4 _ (mem_map_of_mem u) (y.2.2.trans z)
end LedgerRules.ChainCircuits.Jn
namespace CompiledCircuits
open TowerField RowChecker Leaf LedgerRules.ChainCircuits LedgerRules.RecursiveRows
def FreeJ (o : LedgerRules.Ops W4) (c : Cf) : Prop := ∀ k j, o.H 68 [decW k, decW j] = decW (cmpC c 32 10 k ⟨j.a, 0, 0, 0⟩ Z)
theorem homJ {ρ : Env} {o cv} (h : RealOn o ρ.c cv decW encW) (hx : ρ.x = extH o decW encW) (f : FreeJ o ρ.c) : Hom (evF ρ decW) (tmJ cv) (val o) :=
  { CompiledCircuits.hom h hx with
    H := fun t xs => by
      simp only [tmJ]; split
      · rename_i k j; exact (congrArg decW (v4_call ..)).trans (f (V4 ρ k) (V4 ρ j)).symm
      · exact hT h hx _ _ }
theorem freeJ (c : Cfg) (h) : FreeJ (c.instQ h c.chid QuadByteHash.p12).o realC := fun k j => (x_other _ (by decide) _).symm.trans ((freeQuad c h _ _).1 k j)
end CompiledCircuits
