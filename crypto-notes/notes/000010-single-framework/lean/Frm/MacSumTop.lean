import Frm.MacSumMain
namespace Frm.Mac.Vs
open Skel Skel.Prog Skel.Dist Classical Lean.Grind Frm.Lss Frm.Sum
open Comp (Realizes E_out)
set_option linter.unusedSectionVars false
variable {Pt K Pb L X O A C σ : Type} [CommRing K] [Mod K X] [Mod K O] {lam N : Nat} {B : BoxPar Pt X O}
  (a0 : Al Pt K) (st : SS σ Pt Pb X) (ad : Step σ A C)

theorem ideal_count (x : IS Pt Pb L X O σ lam) (q) {r} (h : (ideal a0 st ad B x q).Supp r) :
    match q with | .inr (.inl (.inl _)) => x.1.1 ≠ 0 ∧ r.2.1.1 = x.1.1 - 1 | _ => r.2.1.1 = x.1.1 := by
  obtain ⟨⟨m, u⟩, b, z⟩ := x
  rcases q with q | (q | j) | (((_ | ⟨i, r⟩) | _ | x) | a') | _
  case inr.inl.inl =>
    refine supp_of_E (fun r : _ × IS Pt Pb L X O σ lam => m ≠ 0 ∧ r.2.1.1 = m - 1) ?_ h
    by_cases hm : m = 0
    · simp only [ideal, simSys, two, wrap, step, hm, if_true, E_map, E_run_fail]; exact Rat.le_refl
    · simp only [ideal, simSys, two, wrap, step, hm, if_false, E_map, E_run_bind]
      refine E_le_const _ Rat.le_refl fun _ _ => E_le_const _ Rat.le_refl fun _ _ => ?_
      split
      · simp only [Prog.run, E_bind, E_pure]; exact E_le_const _ Rat.le_refl fun _ _ => by simp [hm]
      · simp [Prog.run, hm]
  all_goals
    refine supp_of_E (fun r : _ × IS Pt Pb L X O σ lam => r.2.1.1 = m) ?_ h
    simp only [ideal, simSys, two, wrap, step, E_map, E_run_map, Prog.run, E_pure, if_true, E_zero, Rat.le_refl]
theorem bad_count {Ω : Dist (Al Pt K)} {ε : Rat} (hG : Sound' O Ω lam ε) (hε : 0 ≤ ε) (x : IS Pt Pb L X O σ lam) (q) :
    Ω.Pr (fun a => decide (bad (A := A) B a x q)) ≤ x.1.1 * ε ∧ ∀ r, (ideal a0 st ad B x q).Supp r →
      Ω.Pr (fun a => decide (bad B a x q)) + r.2.1.1 * ε ≤ x.1.1 * ε := by
  have hΦ : ∀ m : Nat, 0 ≤ (m : Rat) * ε := fun m => Rat.mul_nonneg Rat.natCast_nonneg hε
  have hz : ∀ p : Al Pt K → Bool, (∀ ω, p ω = false) → Ω.Pr p = 0 := fun p h => by simp [Pr, E_zero, h]
  rcases q with q | (q | j) | q
  case inr.inl.inl =>
    by_cases hm : x.1.1 = 0
    · rw [hz (fun a => decide (bad (A := A) B a x (.inr (.inl (.inl q))))) fun _ => decide_eq_false fun h => h.1 hm]
      exact ⟨hΦ _, fun r hr => absurd hm (ideal_count a0 st ad x _ hr).1⟩
    · have h1 : Ω.Pr (fun a => decide (bad (A := A) B a x (.inr (.inl (.inl q))))) ≤ ε := by
        by_cases d : q.2.2.1 + Mod.smul (-1 : K) (q.2.1.fn (x.2.1.c.val B.x0)) = 0
        · rw [hz _ fun _ => decide_eq_false fun h => h.2.1 d]; exact hε
        · exact Rat.le_trans (E_mono _ fun a => ind_imp fun h => h.2.2) (hG q.1 _ _ d)
      obtain ⟨k, hk⟩ : ∃ k, x.1.1 = k + 1 := ⟨x.1.1 - 1, by omega⟩
      have := hΦ k
      refine ⟨?_, fun r hr => ?_⟩
      · simp only [hk, Rat.natCast_add]; grind
      · have e : r.2.1.1 = k := by rw [(ideal_count a0 st ad x _ hr).2, hk]; rfl
        simp only [e, hk, Rat.natCast_add]; grind
  all_goals
    rw [hz _ fun _ => decide_eq_false (by intro h; exact h)]
    refine ⟨hΦ _, fun r hr => ?_⟩
    have : r.2.1.1 = x.1.1 := ideal_count a0 st ad x _ hr
    simp only [this]; grind

abbrev b0 : BSt Pt Pb L X O := ⟨fun _ => none, [], []⟩
theorem chain (hL : Linear K B) (hN : ∀ G φ, B.adm G φ → ∀ g ∈ G, g < N) {Ω : Dist (Al Pt K)} {ε : Rat} (hG : Sound' O Ω lam ε)
    (hε : 0 ≤ ε) {D : Dist (Be Pt X lam)} (hD : Flat' K D N) (n : Nat) {γ : Type} (T : Prog _ _ γ) (g : γ → Rat) (hg : Test g) (z : σ) :
    Ω.E (fun a => D.E fun β => (T.run (real (L := L) B n (keyOf B.cor a0 a) β st ad)
      ((n, fun _ => ([], [])), ((⟨fun _ => none, [], []⟩, []), z), [])).E fun r => g r.1) ≤
    (T.run (simSys (drawStep (step B.cor a0 A C) (D.map fun u => (n, u))) (wrap (bxH B) st) (onAdv (vN B) st ad))
      (none, (b0 : BSt Pt Pb L X O), z)).E (fun r => g r.1) + n * ε := by
  have hδ : 0 ≤ (n : Rat) * ε := Rat.mul_nonneg Rat.natCast_nonneg hε
  have h1 := E_mono Ω fun a => Rat.le_trans (E_mono D fun β => run_sim (Rel (keyOf B.cor a0 a) β)
      (fun s p q h f f' hf _ => to_flat B n hL st ad s p q h f f' hf) T
      ((n, fun _ => ([], [])), ((⟨fun _ => none, [], []⟩, []), z), []) (n, fun _ => [], (b0 : BSt Pt Pb L X O), z)
      ⟨rfl, fun _ => rfl, fun _ _ => by simp [names], rfl⟩ (fun r => g r.1) (fun r => g r.1) (fun _ _ _ _ => Rat.le_refl)
      fun r => (hg r.1).1) (le_of_eq' (shifted (keyOf B.cor a0 a) st ad hL hN hD g T n z))
  refine Rat.le_trans h1 ?_
  rw [E_comm]
  have h2 := E_mono D fun u => Rat.le_trans (E_mono Ω fun a => Comp.Mac.run_le_upTo (bad := bad B a) (Rel' K B N u)
      (fun p x q h hb f f' hf _ => hyb_step a0 st ad hL hN a u p x q h hb f f' hf) hg T (n, fun _ => [], (b0 : BSt Pt Pb L X O), z)
      ((n, u), b0, z) ⟨rfl, rfl, rfl, rfl, fun _ w => (nomatch w), fun _ _ => by simp [lookup], fun _ _ w => (nomatch w)⟩)
    (Comp.Mac.upTo_mean Ω (fun x q a => bad B a x q) (fun x => x.1.1 * ε) (fun _ => Rat.mul_nonneg Rat.natCast_nonneg hε)
      (bad_count a0 st ad hG hε) hg T ((n, u), b0, z))
  refine Rat.le_trans h2 ?_
  rw [E_add]
  have h3 := D.E_le_const (f := fun _ => (n : Rat) * ε) hδ fun _ _ => Rat.le_refl
  have h4 := before_draw (step B.cor a0 A C) (D.map fun u => (n, u)) (wrap (bxH B) st) (onAdv (vN B) st ad) T
    ((b0 : BSt Pt Pb L X O), z) g fun x => (hg x).1
  rw [E_map] at h4
  exact Rat.le_trans (Rat.add_le_add_left.2 h3) (Rat.add_le_add_right.2 h4)

theorem ideal_step (n : Nat) (D : Dist (Be Pt X lam)) (Z : Src Pt Pb X A C) :
    ((sim (L := L) B.cor n a0 D A C).on ((Ad.vbox B).on Z)).sys.step =
      simSys (drawStep (step B.cor a0 A C) (D.map fun u => (n, u))) (wrap (bxH B) Z.hon) (onAdv (vN B) Z.hon Z.adv) := by
  rw [← show ((Ad.vbox (L := L) (Pb := Pb) B).on Z).adv = onAdv (vN B) Z.hon Z.adv from on_adv _ _]
  funext s q
  rcases q with q | q <;> rfl
theorem out_real (n : Nat) (α : Al Pt K) (β : Be Pt X lam) (Z : Src Pt Pb X A C) {γ : Type} (T : Prog _ _ γ) (g : γ → Rat) :
    (T.out ((parties (L := L) B n α β).on (((gbox (lowB K lam B) (lowQ B)).on (macSrc α β Z)).par
      (tags B.cor (Req Pt L X O)))).sys).E g = Z.init.E fun z => (T.run (real B n α β Z.hon Z.adv)
        ((n, fun _ => ([], [])), ((⟨fun _ => none, [], []⟩, []), z), [])).E fun r => g r.1 := by
  rw [E_out, real_step]
  exact (E_map _ _ _).trans ((E_bind _ (fun s => (Dist.pure ([] : List (Pt × Req Pt L X O))).map fun t => (s, t)) _).trans
    ((E_map _ Z.init _).trans (E_congr _ fun z => (E_map _ _ _).trans (E_pure _ _))))
omit [CommRing K] [Mod K X] [Mod K O] in
theorem init_ideal (ini : Dist σ) (F : Option (Nat × Be Pt X lam) × (BSt Pt Pb L X O × σ) → Rat) :
    ((ini.map fun s => ((b0 : BSt Pt Pb L X O), s)).map fun s => ((none : Option (Nat × Be Pt X lam)), s)).E F =
      ini.E fun z => F (none, b0, z) := by simp only [E_map]
/-- **Over ideal sums**, tags and one MAC key for each receiver realize verified sums. -/
theorem over_sums (B : BoxPar Pt X O) (hL : Linear K B) (hN : ∀ G φ, B.adm G φ → ∀ g ∈ G, g < N) {Ω : Dist (Al Pt K)} {ε : Rat}
    (hG : Sound' O Ω lam ε) (hε : 0 ≤ ε) {D : Dist (Be Pt X lam)} (hD : Flat' K D N) (n : Nat) (Z : Src Pt Pb X A C) :
    Realizes (n * ε) (engine (L := L) B n a0 Ω D fun α β => (gbox (lowB K lam B) (lowQ B)).on (macSrc α β Z))
      (sim B.cor n a0 D A C) ((Ad.vbox B).on Z) := by
  intro γ T g hg
  have hδ : 0 ≤ (n : Rat) * ε := Rat.mul_nonneg Rat.natCast_nonneg hε
  rw [engine, out_mix, E_congr Ω fun a => (out_mix _ _ T g).trans ((E_congr D fun β => out_real n _ β Z T g).trans (E_comm _ _ _)),
    E_comm, E_out, ideal_step]
  refine Rat.le_trans (E_mono _ fun z => chain a0 Z.hon Z.adv hL hN hG hε hD n T g hg z) ?_
  rw [E_add]
  have h3 := Z.init.E_le_const (f := fun _ => (n : Rat) * ε) hδ fun _ _ => Rat.le_refl
  exact Rat.le_trans (Rat.add_le_add_left.2 h3) (Rat.add_le_add_right.2 (le_of_eq' (init_ideal Z.init fun s =>
    (T.run (simSys (drawStep (step B.cor a0 A C) (D.map fun u => (n, u))) (wrap (bxH B) Z.hon) (onAdv (vN B) Z.hon Z.adv)) s).E
      fun r => g r.1).symm))

end Frm.Mac.Vs
