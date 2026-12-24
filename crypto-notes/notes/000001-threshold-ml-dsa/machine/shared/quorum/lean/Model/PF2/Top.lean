import Model.PF2.TopNum
import Model.PW.Stmt
import Model.PF.Prod
namespace E2E
/-- **The forger** for callers of the functionality of the online phase. -/
noncomputable def koH : KoMap := fun H n A => ko2 H n fun E => PW.twoOf E (A E)
namespace PF2
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog Skel.U
attribute [local irreducible] unifT draws keyLaw matLaw xaLaw tab

theorem univY_ne : univ Y ≠ [] := fun h => by have := mem_univ (α := Y) fun _ => 0; rw [h] at this; cases this
theorem succFH_eq (E : Env) (n : Nat) (A : AdvH) : succFH E n A = fkey.E fun k => if k.pass then win (gameH E k n A) [] else 0 := by
  unfold succFH
  refine E_congr _ fun k => ?_
  split
  · simp only [Dist.Pr, Prog.out, sysH, E_map, E_bind, E_pure, id]; rfl
  · rfl
theorem two_bud (hB : PW.StBud) (E : Env) {A : AdvH} {a b : Nat} (ha : Budget QH.isHash A a) (hb : Budget QH.isMsg A b) :
    Budget Q2.isHash (PW.twoOf E A) a ∧ Budget Q2.isMsg (PW.twoOf E A) b :=
  ⟨(Budget.via (fun s x => (hB.1 E s x).1) ha _).bind (m := 0) fun _ => trivial,
   (Budget.via (fun s x => (hB.1 E s x).2) hb _).bind (m := 0) fun _ => trivial⟩
theorem play_bud (hB : PW.StBud) (E : Env) (k : FKey) (n : Nat) {A : AdvH} {a b : Nat} (ha : Budget QH.isHash A a) (hb : Budget QH.isMsg A b) :
    Budget isAsk (PW.play (PW.srcV PW.datOf) E k n A) (a + 101 * b + 3) ∧ Budget isTry (PW.play (PW.srcV PW.datOf) E k n A) (128 * b) :=
  ⟨(Budget.via (fun s x => (hB.2.1 _ E k n s x).1) (ha.add (hb.scale 101)) _).bind (m := 3) fun _ => (hB.2.2 ..).1,
   (Budget.via (fun s x => (hB.2.1 _ E k n s x).2) (hb.scale 128) _).bind (m := 0) fun _ => (hB.2.2 ..).2⟩
theorem δ2_nonneg (n qH qM : Nat) : 0 ≤ δ2 n qH qM :=
  Rat.add_nonneg (Rat.le_trans (Rat.mul_nonneg (by decide) (poolLoss_nonneg n qH qM)) (pool_le n qH qM))
  (div_nonneg' (Rat.pow_nonneg (Rat.add_nonneg (Rat.add_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)) (by decide)))
    (Rat.pow_nonneg (by decide)))
theorem ar1 {a b c d e f u v w : Rat} (h1 : a ≤ b) (h2 : b ≤ c + u) (h3 : c ≤ d) (h4 : d ≤ e + u) (h5 : e ≤ f + v) (h6 : 2 * u ≤ w) :
    a ≤ f + (w + v) := by grind
theorem front (h0 : PW.StFront) (h1 : PW.StMid) (h2 : PW.StBud) (h3 : PW.StRows) (h4 : StGood) (h5 : StCount) (h6 : StBlocks)
    (ht : StmtPoolT) (hp : StmtPool) (E : Env) (n qH qM : Nat) (A : AdvH) (a : Budget QH.isHash A qH) (b : Budget QH.isMsg A qM) :
    succFH E n A ≤ (fkey.E fun k => if k.pass then winF E k n (PW.twoOf E A) else 0) + δ2 n qH qM := by
  have L0 := δ2_nonneg n qH qM
  have pb := fun k => play_bud h2 E k n a b
  obtain ⟨a, b⟩ := two_bud h2 E a b
  rw [succFH_eq]
  refine Rat.le_trans (E_mono _ (g := fun k => (if k.pass then winF E k n (PW.twoOf E A) else 0) + δ2 n qH qM) fun k => ?_) ?_
  · split
    · obtain ⟨c1, c2, -⟩ := h5 E k n _ qH qM a b
      have s1 : win (gameH E k n A) [] ≤ win (PW.realV E k n A) [] := lazy_le_of_under univY_ne _ _ _ ind ind fun O _ => h0 E k n A O
      have s2 : win (PW.realV E k n A) [] ≤ win (PW.idealV PW.datOf E k n A) [] + poolLoss n qH qM :=
        ht _ _ _ _ _ _ _ (PW.rowPool n) (univ Y) _ _ _ nodup_univ mem_univ ⟨[]⟩ ⟨fun _ => 0⟩ (h3 n) _ _ _ (pb k).1 (pb k).2
          ind fun x => ⟨ind_nonneg x, ind_le_one x⟩
      have s3 : win (PW.idealV PW.datOf E k n A) [] ≤ win ((pool n).realGame (prog3 E k n (PW.twoOf E A))) [] :=
        lazy_le_of_under univY_ne _ _ _ ind ind fun O _ => h1 E k n A O
      have s4 := hp _ _ _ _ _ (pool n) (univ Y) _ _ _ nodup_univ mem_univ ⟨[]⟩ ⟨fun _ => 0⟩ (h4 n) (prog3 E k n _) (qH + 101 * qM + 3)
        (128 * qM) (c1.mono (by omega)) (c2.mono (by omega)) [] ind fun x => ⟨ind_nonneg x, ind_le_one x⟩
      rw [List.length_nil, Nat.add_zero] at s4
      exact ar1 s1 s2 s3 s4 (h6 E k n _ qH qM a b) (pool_le n qH qM)
    · rw [Rat.zero_add]; exact L0
  · rw [E_add, E_const]
    have := Rat.mul_le_mul_of_nonneg_right fkey.mass_le_one L0
    rw [Rat.one_mul] at this
    exact Rat.add_le_add_left.2 this
theorem ar2 {s x d e : Rat} (h1 : s ≤ x + e) (h2 : d + e ≤ s) : d ≤ x ∧ 0 ≤ s - (d + e) ∧ s - (d + e) ≤ x - d := by grind
theorem hopG_of (s0 : PW.StFront) (s1 : PW.StMid) (s2 : PW.StBud) (s3 : PW.StRows) (s4 : StGood) (s5 : StCount) (s6 : StBlocks)
    (s7 : StLow) (s8 : StmtPoolT) (s9 : StmtPool) : StmtG koH := by
  intro H hH n qH qM A h1 h2 hδ
  have L0 := δ2_nonneg n qH qM
  have a : envLaw.E (fun E => succFH E n (A E)) ≤
      (envLaw.E fun E => fkey.E fun k => if k.pass then winF E k n (PW.twoOf E (A E)) else 0) + δ2 n qH qM := by
    refine Rat.le_trans (E_mono _ fun E => front s0 s1 s2 s3 s4 s5 s6 s8 s9 E n qH qM (A E) (h1 E) (h2 E)) ?_
    rw [E_add, E_const]
    have := Rat.mul_le_mul_of_nonneg_right envLaw.mass_le_one L0
    rw [Rat.one_mul] at this
    exact Rat.add_le_add_left.2 this
  obtain ⟨b1, b2, b3⟩ := ar2 a hδ
  exact Rat.le_trans (pow_le_pow_left b2 b3 _) (s7 H hH n _ (fun E => PW.twoOf E (A E)) (fun E ρ t =>
    (s5 E ⟨fun _ => 0, fun _ => 0⟩ n _ qH qM (two_bud s2 E (h1 E) (h2 E)).1 (two_bud s2 E (h1 E) (h2 E)).2).2.2 ρ t) b1)

end PF2
end E2E
