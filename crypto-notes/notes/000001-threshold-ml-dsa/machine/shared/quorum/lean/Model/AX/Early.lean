import Model.AK.Stmt
import Model.SK.Early
import Model.SB.Den
/-! Tags that are tested before they are made, on the store with more calls. -/
namespace E2E.AX
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SK E2E.AK E2E.RO.ISt
variable {K : Kem1}

theorem stepX_q (bx : ISt K → BQ K → KP K (BA K × ISt K)) (nk cm : Nat) (s : ISt K × KX K) {x : BQ K}
    (h : ∀ sv tk i j p, x ≠ .enc sv tk i j p) (g : BAX K × (ISt K × KX K) → Rat) : ((boxX bx nk cm).step s (.q x)).E g =
      ((bx s.1 x).run (SB.kst K nk cm) s.2.1).E fun r => g (.a r.1.1, r.1.2, r.2, s.2.2) := by
  cases x <;> first | exact E_map _ _ _ | exact absurd rfl (h _ _ _ _ _)
theorem ite_zero {α β : Type} {p : Prop} {i j : Decidable p} {a : Dist α} {b : Dist β} {f g} (h : a.E f = b.E g) :
    (@ite _ p i .zero a).E f = (@ite _ p j .zero b).E g := by
  by_cases c : p
  · rw [if_pos c, if_pos c, E_zero_dist, E_zero_dist]
  · rw [if_neg c, if_neg c, h]
theorem three (cd : Codec) (nk cm : Nat) (s : ISt K × KX K) (q : BQX K) :
    Ea.Three (univ Big) (·.take 32) (BQX.cost BQ.isCheck 0) (fun (s : ISt K × KX K) e => (s.1.setE e, s.2))
      (boxX (boxI cd true) nk cm).step (boxX (early (boxI cd true)) nk cm).step s q := by
  have go : ∀ e (g : BAX K × (ISt K × KX K) → Rat) (A B : KP K (BA K × ISt K)), (A = B.map fun r => (r.1, r.2.setE e)) →
      ((A.run (kemX K nk cm) s.2).map fun r => (BAX.a r.1.1, r.1.2, r.2)).E g =
        ((B.run (kemX K nk cm) s.2).map fun r => (BAX.a r.1.1, r.1.2, r.2)).E fun r => g (r.1, r.2.1.setE e, r.2.2) := fun e g A B h => by
    rw [h, E_map, E_map, E_run_map]
  cases q with
  | q x =>
    by_cases en : ∃ sv tk i j p, x = .enc sv tk i j p
    · obtain ⟨sv, tk, i, j, p, rfl⟩ := en
      exact .inl fun e g => ite_zero (go e g _ _ (boxI_e cd true s.1 e (.enc sv tk i j p)))
    have ne : ∀ sv tk i j p, x ≠ .enc sv tk i j p := fun sv tk i j p z => en ⟨sv, tk, i, j, p, z⟩
    have same : (∀ e, early (boxI cd true) (s.1.setE e) x = boxI cd true (s.1.setE e) x) →
        Ea.Three (univ Big) (·.take 32) (BQX.cost BQ.isCheck 0) (fun (s : ISt K × KX K) e => (s.1.setE e, s.2))
          (boxX (boxI cd true) nk cm).step (boxX (early (boxI cd true)) nk cm).step s (.q x) := fun a => .inl fun e g => by
      refine (stepX_q _ nk cm _ ne g).trans (Eq.trans ?_ (stepX_q _ nk cm s ne _).symm)
      dsimp only
      rw [a, boxI_e, E_run_map]
    cases x with
    | check h c n t =>
      by_cases a : s.1.Unmade h c ∧ n = 32
      · have h2 : boxI cd true s.1 (.check h c n t) = .ret (.bit false, s.1) := by
          simp only [boxI]
          split
          · exact absurd ‹_› (a.1.2.1 _)
          · rw [a.1.2.2]
        refine .inr (.inl ⟨Nat.le_refl _, (s.1.name h, c), t, .a (.bit false), fun g => ?_, fun e g => ?_⟩)
        · refine (stepX_q _ nk cm s ne g).trans ?_
          rw [h2, run, E_pure]
        · refine (stepX_q _ nk cm _ ne g).trans ?_
          dsimp only
          rw [RO.early, if_pos (show (s.1.setE e).Unmade h c ∧ n = 32 from a), run, E_bind]
          exact E_congr _ fun r => by split; exact E_run_fail ..; exact E_pure ..
      · exact same fun e => if_neg a
    | eval h c =>
      by_cases a : s.1.Unmade h c
      · have h3 : boxI cd true s.1 (.eval h c) = s.1.under (s.1.name h) c fun s x => .ret (.big x, s) := by
          obtain ⟨nm, i, j, th, x, rfl⟩ := echo_of a.1
          have := a.2.1
          simp only [boxI]
        refine .inr (.inr ⟨(s.1.name h, c), fun v => .a (.big v),
          fun v => ({ s.1 with priv := ((s.1.name h, c), v) :: s.1.priv }, s.2), fun g => ?_, fun e g => ?_⟩)
        · refine (stepX_q _ nk cm s ne g).trans ?_
          simp only [h3, ISt.under, run, E_bind, E_pure]
          rw [E_lazy_none a.2.2]
        · refine (stepX_q _ nk cm _ ne g).trans ?_
          dsimp only
          rw [RO.early, if_pos (show (s.1.setE e).Unmade h c from a), run, E_bind]
          exact E_congr _ fun r => E_pure ..
      · exact same fun e => if_neg a
    | _ => exact same fun _ => rfl
  | pad => exact .inl fun e g => go e g _ _ rfl
  | give v => exact .inl fun e g => go e g _ _ rfl
  | dup h => exact .inl fun e g => go e g _ _ rfl
  | «open» h => exact .inl fun e g => go e g _ _ (expose_e (fun _ => rfl) _ s.1)
  | plant sv tk i j e m =>
    refine .inl fun e g => ite_zero ?_
    simp only [e_encs, e_name]
    split <;> exact go e g _ _ rfl
  | trees => exact .inl fun e g => by simp only [boxX, E_pure]; rfl
  | key p => exact .inl fun e g => by simp only [boxX, SB.E_withKey, E_pure]
  | log => exact .inl fun e g => by simp only [boxX, E_pure]

theorem hopEarlyX (K : Kem1) : StmtEarlyX K := by
  intro cd nk cm nc T hT
  have u : unif (univ Big) = unifT Big := by unfold unifT; rfl
  have w := SB.w_nonneg 256
  have r := Ea.run_le (u ▸ SB.big_mass) (fun t => u ▸ SB.take_point 32 (by decide) t) w (three cd nk cm) T nc hT ({}, {}, []) []
  rw [Ea.miss, E_pure] at r
  have o : ∀ bx, (T.out (boxX bx nk cm)).Pr id = (T.run (boxX bx nk cm).step ({}, {}, [])).E fun r => ind r.1 := fun bx => by
    unfold Dist.Pr Prog.out
    rw [E_map, E_bind]
    exact E_pure ..
  rw [o, o]
  refine Rat.le_trans r (Rat.add_le_add_left.2 (le_of_eq' ?_))
  simp only [List.length_nil, Rat.div_def, Rat.one_mul]
  grind

end E2E.AX
