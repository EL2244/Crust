import Model.PH.FitI
import Model.PH.FitS
import Model.PH.Ref
set_option exponentiation.threshold 400
/-! From the entries of the real processes to those of the ideal ones. -/
namespace E2E.SR.Ft
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SK
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K}

theorem loaded (H : RInv c s x σ z) {P : RProc K} (m : P ∈ s.procs) (k : P.hd.kind = .batch) :
    ∃ d ∈ s.disk P.p, some d.name = P.name ∧ P.hd.kh = some d.key := by
  have a := (H.procs P m).static
  have o : Old P := ⟨by rw [k]; nofun, by rw [a.idx, if_neg fun e => by rw [k] at e; exact nomatch e.1]; exact P.p.2.isLt⟩
  have l := a.load
  rw [if_pos o] at l
  obtain ⟨d, a1, a2, a3, -⟩ := l
  exact ⟨d, a1, a2, a3⟩
theorem run_of (H : RInv c s x σ z) {P : RProc K} (m : P ∈ s.procs) {rid : Y} (r : P.rid = some rid) (d : P.dead = false) (n : P.cs ≠ none) :
    ∃ name, RunAt c s σ z rid P.hd name := by
  have I := H.inv.toInv0
  have p := H.procs P m
  obtain ⟨P₀, _, ρ, co, e, ⟨Q, q1, -, q2, -, -, q3, -⟩, -, y⟩ := p.live rid r d (Bool.eq_false_iff.2 fun g => n (p.dead_t g))
  have eh : P.hd = P₀.hd := by
    rcases y with rfl | ⟨⟨-, -, -, -, _, -, -, y⟩, -⟩
    · rfl
    · rw [y]
  rw [eh, ← q2]
  exact ⟨_, (I.eng Q rid ⟨q1, q3.trans (e ▸ (I.says co).rid.1)⟩).1⟩
theorem rfit (H : RInv c s x σ z) {o : List (Nat × Nat × Vec)} (t : Told σ o) (f : FitSaid c.W z.w.1) (r : Rooted z.w.1) : RFit c.U s o := by
  have I := H.inv.toInv0
  refine ⟨fun P mP Q mQ kP kQ e => ?_, fun nd hd rid p a => ?_⟩
  · obtain ⟨d, d1, d2, d3⟩ := loaded H mP kP
    obtain ⟨d', e1, e2, e3⟩ := loaded H mQ kQ
    obtain ⟨u, _, a1, a2, a3, -⟩ := SKC.disk_at H d1
    obtain ⟨v, _, b1, b2, b3, -⟩ := SKC.disk_at H e1
    rw [d3, e3, ← a3, ← b3, r.one_key a1 b1 (by rw [a2, b2, d2, e2, e])]
  suffices g : ∀ F : Id → List FP → Prop, (∀ j l, F j l → (∃ name, RunAt c s σ z rid hd name) ∧
      ∃ w v, z.w.1.Said (σ.num rid) j w v ∧ w.share v = some (p, a, l)) → OnLine (c.U.par hd) F by
    refine g _ ?_
    rintro _ _ ⟨e, he, ne, P, φ, a1, rfl, a2, rfl, a3, rfl, a4, rfl⟩
    obtain ⟨P', rid', ψ, w, b1, b2, b3, b4, b5, b6, b7⟩ := t nd e he ne
    rw [H.shadow, show (erase s).procs = s.procs.map eraseP from rfl, List.getElem?_map, a1] at b1
    cases Option.some.inj b1
    cases Option.some.inj (a2.symm.trans b4)
    cases Option.some.inj (a3.symm.trans b5)
    refine ⟨run_of H (List.mem_of_getElem? a1) a2 b2 b3, w, e.2.2, ?_, ?_⟩
    · unfold World.Said
      rw [I.said.same]
      exact List.mem_map.2 ⟨_, b6, rfl⟩
    · rw [b7, a4, Nat.add_sub_cancel]
      simp only [Nat.add_right_cancel_iff (n := 1) (k := 1)]
  intro F g
  by_cases ex : ∃ j l, F j l
  · obtain ⟨j, l, y⟩ := ex
    obtain ⟨_, a1, a2, -⟩ := (g j l y).1
    have b := f _ _ p a a2
    rw [I.par_eq a1] at b
    obtain ⟨n, fam, u, b1, b2⟩ := b
    exact ⟨n, fam, u, b1, fun j l y => b2 j l (g j l y).2⟩
  · exact ⟨0, fun _ _ => 0, fun _ => 0, fun _ => Fit.const _ _ _ _, fun j l y => absurd ⟨j, l, y⟩ ex⟩
theorem play_all (U : Setup) (cap : Caps) {B : Adv Bool} (h : ∀ E, All (· = true) (B E)) (fin : Env → Bool → World → Prog VQ VA Bool) :
    play U cap false B (fun E b w => if b then fin E b w else .ret true) eng ≤ play U cap false B fin eng := by
  unfold play
  refine E_mono _ fun E => ?_
  rw [Pr_out_bind, Pr_out_bind]
  exact E_mono _ fun v => (all_fst _ (h E) _).E_le _ v fun y _ e => by dsimp only; rw [if_pos e]; exact Rat.le_refl
end E2E.SR.Ft

namespace E2E.RO
open MM Fields Classical Skel Skel.Dist E2E E2E.SR E2E.SR.Ft
variable {K : Kem1}

attribute [local irreducible] play rplay sstep in
theorem fit_ref (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (sm : np ≤ 2 ^ 120) (A : RAdv K (List (Nat × Nat × RReply × Bytes × Nat))) :
    rplay U cap np false (Borne U) (fun E => (A E).bind replay) (runfit U) (boxESys K cd nk cm) ≤ cap.run * (1 / 2 ^ 384) := by
  refine Rat.le_trans (En.rplay_le keeps (fun _ q _ _ _ _ R => R.wake q) cd U cap np nk cm false sm _ (fun o σ => decide (Told σ o)) _
    (fun E b w => if b then unfit (wide U cap) E b w else .ret true) (fun E => En.rinv0 ⟨cd, U, cap, E, np, nk, cm, false, sm⟩)
    fun E o s x σ z H => ?_) (Rat.le_trans (play_all _ cap (fun E => ?_) _) (fits_said (wide U cap) cap _))
  · unfold runfit unfit Dist.Pr
    by_cases t : Told σ o
    · rw [if_pos (decide_eq_true t)]
      simp only [Prog.run, E_pure]
      by_cases y : FitSaid (wide U cap) z.w.1 ∧ Rooted z.w.1
      · rw [decide_eq_false (p := ¬ RFit U s o) fun n => n (rfit H t y.1 y.2)]; exact ind_nonneg _
      · rw [decide_eq_true (p := ¬ (_ ∧ _)) y]; exact ind_le_one _
    · rw [if_neg fun e => t (of_decide_eq_true e)]
      simp only [Prog.run, E_pure]
      exact ind_le_one _
  · exact SK.All.bind (all_fst implS (all_told cd U cap E np nk cm false (A E) _) _) fun _ y => decide_eq_true y
end E2E.RO
