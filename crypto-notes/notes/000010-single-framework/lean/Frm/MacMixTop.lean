import Frm.MacMixMain
import Frm.MacSumJoin
namespace Frm.Mac.Vs
open Skel Skel.Prog Skel.Dist Classical Lean.Grind Frm.Lss Frm.Sum
open Comp (Res Realizes E_out)
set_option linter.unusedSectionVars false
open Ad.W (mAd mbox)
variable {Pt K Pb L X O A C A' C' : Type} [CommRing K] [Mod K X] [Mod K O] {lam N : Nat} {B : BoxPar Pt X O} (sum : L → Bool)
  (a0 : Al Pt K) (Z : Src Pt Pb X A C)

theorem idealM_count (x : IS Pt Pb L X O Z.σ lam) (q) {r} (h : (idealM sum a0 Z B x q).Supp r) :
    match q with | .inr (.inl (.inl _)) => x.1.1 ≠ 0 ∧ r.2.1.1 = x.1.1 - 1 | _ => r.2.1.1 = x.1.1 := by
  obtain ⟨⟨m, u⟩, b, z⟩ := x
  rcases q with q | (q | j) | (((_ | ⟨i, r⟩) | _ | x) | a') | _
  case inr.inl.inl =>
    refine supp_of_E (fun r : _ × IS Pt Pb L X O Z.σ lam => m ≠ 0 ∧ r.2.1.1 = m - 1) ?_ h
    simp only [idealM, simSys, two, wrap, stepM, E_map, E_vw]
    by_cases hm : m = 0
    · simp only [step, hm, if_true, E_run_fail]; exact Rat.le_refl
    · simp only [step, hm, if_false, E_run_bind]
      refine E_le_const _ Rat.le_refl fun _ _ => E_le_const _ Rat.le_refl fun _ _ => ?_
      split
      · simp only [Prog.run, E_bind, E_pure]; exact E_le_const _ Rat.le_refl fun _ _ => by simp [hm]
      · simp [Prog.run, hm]
  case inr.inr.inl.inl.inl.allow =>
    refine supp_of_E (fun r : _ × IS Pt Pb L X O Z.σ lam => r.2.1.1 = m) ?_ h
    simp only [idealM, simSys, two, wrap, stepM, E_map]
    split
    · rw [Comp.E_ask]; refine E_le_const _ Rat.le_refl fun _ _ => ?_
      split
      · simp [Prog.run]
      · rw [E_run_fail]; exact Rat.le_refl
    · simp [Prog.run]
  all_goals
    refine supp_of_E (fun r : _ × IS Pt Pb L X O Z.σ lam => r.2.1.1 = m) ?_ h
    simp only [idealM, simSys, two, wrap, stepM, E_map, E_vw]
    simp only [step, E_run_map, E_run_bind, Prog.run, E_pure, if_true, E_zero, Rat.le_refl]
theorem bad_countM {Ω : Dist (Al Pt K)} {ε : Rat} (hG : Sound' O Ω lam ε) (hε : 0 ≤ ε) (x : IS Pt Pb L X O Z.σ lam) (q) :
    Ω.Pr (fun a => decide (bad (A := A) B a x q)) ≤ x.1.1 * ε ∧ ∀ r, (idealM sum a0 Z B x q).Supp r →
      Ω.Pr (fun a => decide (bad B a x q)) + r.2.1.1 * ε ≤ x.1.1 * ε := by
  have hΦ : ∀ m : Nat, 0 ≤ (m : Rat) * ε := fun m => Rat.mul_nonneg Rat.natCast_nonneg hε
  have hz : ∀ p : Al Pt K → Bool, (∀ ω, p ω = false) → Ω.Pr p = 0 := fun p h => by simp [Pr, E_zero, h]
  rcases q with q | (q | j) | q
  case inr.inl.inl =>
    by_cases hm : x.1.1 = 0
    · rw [hz (fun a => decide (bad (A := A) B a x (.inr (.inl (.inl q))))) fun _ => decide_eq_false fun h => h.1 hm]
      exact ⟨hΦ _, fun r hr => absurd hm (idealM_count sum a0 Z x _ hr).1⟩
    · have h1 : Ω.Pr (fun a => decide (bad (A := A) B a x (.inr (.inl (.inl q))))) ≤ ε := by
        by_cases d : q.2.2.1 + Mod.smul (-1 : K) (q.2.1.fn (x.2.1.c.val B.x0)) = 0
        · rw [hz _ fun _ => decide_eq_false fun h => h.2.1 d]; exact hε
        · exact Rat.le_trans (E_mono _ fun a => ind_imp fun h => h.2.2) (hG q.1 _ _ d)
      obtain ⟨k, hk⟩ : ∃ k, x.1.1 = k + 1 := ⟨x.1.1 - 1, by omega⟩
      have := hΦ k
      refine ⟨?_, fun r hr => ?_⟩
      · simp only [hk, Rat.natCast_add]; grind
      · have e : r.2.1.1 = k := by rw [(idealM_count sum a0 Z x _ hr).2, hk]; rfl
        simp only [e, hk, Rat.natCast_add]; grind
  all_goals
    rw [hz _ fun _ => decide_eq_false (by intro h; exact h)]
    refine ⟨hΦ _, fun r hr => ?_⟩
    have : r.2.1.1 = x.1.1 := idealM_count sum a0 Z x _ hr
    simp only [this]; grind

theorem chainM (hL : Linear K B) (hN : ∀ G φ, B.adm G φ → ∀ g ∈ G, g < N) {Ω : Dist (Al Pt K)} {ε : Rat} (hG : Sound' O Ω lam ε)
    (hε : 0 ≤ ε) {D : Dist (Be Pt X lam)} (hD : Flat' K D N) (n : Nat) {γ : Type} (T : Prog _ _ γ) (g : γ → Rat) (hg : Test g) (z : Z.σ) :
    Ω.E (fun a => D.E fun β => (T.run (realM sum B n (keyOf B.cor a0 a) β Z.hon Z.adv)
      ((n, fun _ => ([], [])), ((⟨fun _ => none, [], []⟩, []), z), [])).E fun r => g r.1) ≤
    (T.run (simSys (drawStep (stepM sum B.cor a0 A C) (D.map fun u => (n, u))) (wrap (bxH B) Z.hon) (mAd sum B Z))
      (none, (b0 : BSt Pt Pb L X O), z)).E (fun r => g r.1) + n * ε := by
  have hδ : 0 ≤ (n : Rat) * ε := Rat.mul_nonneg Rat.natCast_nonneg hε
  have h1 := E_mono Ω fun a => Rat.le_trans (E_mono D fun β => run_sim (RelM sum (keyOf B.cor a0 a) β)
      (fun s p q h f f' hf _ => to_flatM sum B n hL Z.hon Z.adv s p q h f f' hf) T
      ((n, fun _ => ([], [])), ((⟨fun _ => none, [], []⟩, []), z), []) (n, fun _ => [], (b0 : BSt Pt Pb L X O), z)
      ⟨rfl, fun _ => rfl, fun _ _ => by simp [names, mkd], rfl⟩ (fun r => g r.1) (fun r => g r.1) (fun _ _ _ _ => Rat.le_refl)
      fun r => (hg r.1).1) (le_of_eq' (shiftedM sum (keyOf B.cor a0 a) Z.hon Z.adv hL hN hD g T n z))
  refine Rat.le_trans h1 ?_
  rw [E_comm]
  have h2 := E_mono D fun u => Rat.le_trans (E_mono Ω fun a => Comp.Mac.run_le_upTo (bad := bad B a) (RelH sum Z K B N u)
      (fun p x q h hb f f' hf _ => hyb_stepM sum a0 Z hL hN a u p x q h hb f f' hf) hg T (n, fun _ => [], (b0 : BSt Pt Pb L X O), z)
      ((n, u), b0, z) ⟨rfl, rfl, rfl, rfl, fun _ w => (nomatch w), fun _ _ _ => by simp [lookup], fun _ _ w => (nomatch w),
        fun _ _ _ => Iff.rfl, fun _ w => (nomatch w)⟩)
    (Comp.Mac.upTo_mean Ω (fun x q a => bad B a x q) (fun x => x.1.1 * ε) (fun _ => Rat.mul_nonneg Rat.natCast_nonneg hε)
      (bad_countM sum a0 Z hG hε) hg T ((n, u), b0, z))
  refine Rat.le_trans h2 ?_
  rw [E_add]
  have h3 := D.E_le_const (f := fun _ => (n : Rat) * ε) hδ fun _ _ => Rat.le_refl
  have h4 := before_draw (stepM sum B.cor a0 A C) (D.map fun u => (n, u)) (wrap (bxH B) Z.hon) (mAd sum B Z) T
    ((b0 : BSt Pt Pb L X O), z) g fun x => (hg x).1
  rw [E_map] at h4
  exact Rat.le_trans (Rat.add_le_add_left.2 h3) (Rat.add_le_add_right.2 h4)
theorem idealM_step (n : Nat) (D : Dist (Be Pt X lam)) : ((simM sum B.cor n a0 D A C).on ((mbox sum B).on Z)).sys.step =
    simSys (drawStep (stepM sum B.cor a0 A C) (D.map fun u => (n, u))) (wrap (bxH B) Z.hon) (mAd sum B Z) := by
  funext s q
  rcases q with q | q <;> rfl
theorem out_realM (n : Nat) (α : Al Pt K) (β : Be Pt X lam) {γ : Type} (T : Prog _ _ γ) (g : γ → Rat) :
    (T.out ((partiesM sum B n α β).on (((gbox (highB K lam B) (lowQ B)).on (macSrc α β Z)).par
      (tags B.cor (Req Pt L X O)))).sys).E g = Z.init.E fun z => (T.run (realM sum B n α β Z.hon Z.adv)
        ((n, fun _ => ([], [])), ((⟨fun _ => none, [], []⟩, []), z), [])).E fun r => g r.1 := by
  rw [E_out, realM_step]
  exact (E_map _ _ _).trans ((E_bind _ (fun s => (Dist.pure ([] : List (Pt × Req Pt L X O))).map fun t => (s, t)) _).trans
    ((E_map _ Z.init _).trans (E_congr _ fun z => (E_map _ _ _).trans (E_pure _ _))))

section
variable (B) (hL : Linear K B) (hN : ∀ G φ, B.adm G φ → ∀ g ∈ G, g < N) {Ω : Dist (Al Pt K)} {ε : Rat}
  (hG : Sound' O Ω lam ε) (hε : 0 ≤ ε) {D : Dist (Be Pt X lam)} (hD : Flat' K D N) (n : Nat)
include hL hN hG hε hD
theorem over_both : Realizes (n * ε) (engineM sum B n a0 Ω D fun α β => (gbox (highB K lam B) (lowQ B)).on (macSrc α β Z))
    (simM sum B.cor n a0 D A C) ((mbox sum B).on Z) := by
  intro γ T g hg
  have hδ : 0 ≤ (n : Rat) * ε := Rat.mul_nonneg Rat.natCast_nonneg hε
  rw [engineM, out_mix, E_congr Ω fun a => (out_mix _ _ T g).trans ((E_congr D fun β => out_realM sum Z n _ β T g).trans (E_comm _ _ _)),
    E_comm, E_out, idealM_step]
  refine Rat.le_trans (E_mono _ fun z => chainM sum a0 Z hL hN hG hε hD n T g hg z) ?_
  rw [E_add]
  have h3 := Z.init.E_le_const (f := fun _ => (n : Rat) * ε) hδ fun _ _ => Rat.le_refl
  exact Rat.le_trans (Rat.add_le_add_left.2 h3) (Rat.add_le_add_right.2 (le_of_eq' (init_ideal Z.init fun s =>
    (T.run (simSys (drawStep (stepM sum B.cor a0 A C) (D.map fun u => (n, u))) (wrap (bxH B) Z.hon) (mAd sum B Z)) s).E
      fun r => g r.1).symm))
/-- **On any MPC layer for plain sums and openings** over the source with MAC values. The cap n counts deliveries of sums only. -/
theorem mix_of {δ : Rat} (hδ : 0 ≤ δ) {R : Al Pt K → Be Pt X lam → Res _ _ A' C'} {τ}
    (h : ∀ α β, Realizes δ (R α β) τ ((gbox (highB K lam B) (lowQ B)).on (macSrc α β Z))) :
    Realizes (δ + n * ε) (engineM sum B n a0 Ω D R) (((τ.left _ _).right _ _).comp (simM sum B.cor n a0 D A C)) ((mbox sum B).on Z) :=
  Realizes.trans (mix_realizes hδ Ω fun a => mix_realizes hδ D fun β =>
    ((h _ β).parL (tags B.cor (Req Pt L X O))).under (partiesM sum B n _ β)) (over_both B sum a0 Z hL hN hG hε hD n)
end

end Frm.Mac.Vs
