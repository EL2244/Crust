import Model.SK.Step
import Model.RO.Stmt2
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace E2E.QK
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO
variable {K : Kem} {nk cm : Nat} (T : Prog (KemQ K) (KemA K) Bool) {src : Nat → Dist (KK K)} {u t : Nat}

def Kept (nk u t : Nat) (p : Party) (ct : K.CT) (k : Ky) (s s' : HSt K) : Prop :=
  Inv nk s ∧ Past u t s p ∧ ∃ m, s' = { s with made := m } ∧ s.find p ct = none ∧ s'.find p ct = some (p, ct, k) ∧
    ∀ a c, ¬ (a = p ∧ c = ct) → s'.find a c = s.find a c

theorem find_sent (s : HSt K) (a b : Party) (c : K.CT) (r : K.CT × Ky × Bool) : (s.sent a r).find b c =
    if r.2.2 = true ∧ a = b ∧ r.1 = c then some (a, r.1, r.2.1) else s.find b c := by
  unfold HSt.find HSt.sent
  cases h : r.2.2
  · simp
  · simp only [if_true, List.find?_cons, true_and]
    by_cases e : a = b ∧ r.1 = c <;> simp [e]
theorem ensure_made (s : HSt K) (m) (p : Party) (G : HSt K × KK K → Rat) :
    (ensure nk src { s with made := m } p).E G = (ensure nk src s p).E fun y => G ({ y.1 with made := m }, y.2) := by
  unfold ensure
  show (match s.keys p with | some x => _ | none => _ : Dist _).E G = _
  cases s.keys p
  · show (if nk ≤ s.nk then _ else _ : Dist _).E G = _
    simp only [E_ite, E_zero_dist, E_map]; rfl
  · simp only [E_pure]

theorem kept_le (x : KK K) {p : Party} {ct : K.CT} {k : Ky} (hd : K.dec x.2 ct = k) {α : Type} (T : Prog (KemQ K) (KemA K) α)
    {s s' : HSt K} (h : Kept nk u t p ct k s s') {g : α → Rat} (hg : Test g) :
    (T.run (hstep nk cm src (ovx u x) (lawM (earlier u t)) fun _ _ => false) s).E (fun z => g z.1)
      ≤ (T.run (hstep nk cm src (ovx u x) (lawC u t (ct, k, true)) (banC u ct)) s').E fun z => g z.1 := by
  refine run_sim (Kept nk u t p ct k) (fun s s' q ⟨I, pa, m, e, f0, f1, f2⟩ f f' hf h0 => ?_) T s s' h _ _
    (fun _ _ _ _ => Rat.le_refl) fun z => (hg z.1).1
  subst e
  have nh : ¬ Hits u t { s with made := m } q := not_hits (s := s) I pa
  rw [lawC_off nh (m := earlier u t) fun _ _ _ => rfl]
  simp only [hstep, E_bind, ensure_made]
  refine E_mono_supp fun y hy => ?_
  have J := I.ensure hy
  have pb := (past_ensure I hy).2 pa
  have k0 : y.1.keys (who q) ≠ none := by rw [(ensure_supp hy).1]; simp
  have em := (ensure_ix hy).2.2
  have g0 : y.1.find p ct = none := by unfold HSt.find at f0 ⊢; rw [em]; exact f0
  have g2 : ∀ a c, ¬ (a = p ∧ c = ct) → HSt.find { y.1 with made := m } a c = y.1.find a c := fun a c h => by
    have := f2 a c h; unfold HSt.find at this ⊢; rw [em]; exact this
  have same : Kept nk u t p ct k y.1 { y.1 with made := m } := ⟨J, pb, m, rfl, g0, f1, g2⟩
  cases q with
  | ek a => simp only [act, E_pure]; exact hf _ _ _ same
  | enc a =>
    show (if cm ≤ y.1.cnt a then _ else _ : Dist _).E f ≤ (if cm ≤ y.1.cnt a then _ else _ : Dist _).E f'
    simp only [E_ite, E_zero_dist, E_map]
    split
    · exact Rat.le_refl
    refine E_mono_supp fun r hr => hf _ _ _ ⟨J.sent k0 r, ?_, _, rfl, ?_, ?_, fun b c h => ?_⟩
    · refine ⟨pb.1, pb.2.1, ?_⟩
      have := pb.2.2
      simp only [HSt.sent, E2E.upd]; split
      · subst_vars; omega
      · exact this
    all_goals
      have ne : r.2.2 = true → a ≠ p := fun hb e => by
        subst e
        have : earlier u t (y.1.idx a) (y.1.cnt a) = false := by
          have := pb.2.1; have := pb.2.2; unfold earlier; exact decide_eq_false (by omega)
        simp only [lawM, encM, this, Bool.false_eq_true, if_false] at hr
        obtain ⟨z, _, hz⟩ := supp_bind hr
        cases supp_pure hz; cases hb
    · rw [find_sent, if_neg fun c => ne c.1 c.2.1]; exact g0
    · exact (find_sent { y.1 with made := m } a p ct r).trans (by rw [if_neg fun c => ne c.1 c.2.1]; exact f1)
    · exact (find_sent { y.1 with made := m } a b c r).trans (by rw [find_sent, g2 b c h])
  | dec a c =>
    simp only [act]
    by_cases e : a = p ∧ c = ct
    · obtain ⟨rfl, rfl⟩ := e
      have f1' : HSt.find { y.1 with made := m } a c = some (a, c, k) := f1
      simp only [g0, f1', Bool.false_eq_true, if_false, E_pure, pb.2.1, ovx, if_true, hd]
      exact hf _ _ _ same
    · rw [g2 a c e]
      cases y.1.find a c
      · have : banC u ct (y.1.idx a) c = false :=
          decide_eq_false fun z => e ⟨J.inj a p k0 pb.1 (z.1.trans pb.2.1.symm), z.2⟩
        simp only [this, Bool.false_eq_true, if_false, E_pure]; exact hf _ _ _ same
      · simp only [E_pure]; exact hf _ _ _ same

theorem real_side {γ : Rat} (hγ : 0 ≤ γ) (x : KK K) (he : (K.enc x.1).mass = 1)
    (hs : ∀ ct, (K.enc x.1).Pr (fun r => decide (r.1 = ct)) ≤ γ) {nd : Nat} (hT : Budget (KemQ.isDec K) T nd) :
    val T (hstep nk cm src (ovx u x) (lawM (earlier u t)) fun _ _ => false)
      ≤ ((K.enc x.1).E fun r => val T (hstep nk cm src (ovx u x) (lawC u t (r.1, r.2, true)) (banC u r.1))) +
        ((K.enc x.1).Pr (fun r => decide (K.dec x.2 r.1 ≠ r.2)) + cm * γ + nd * γ) := by
  have p0 : 0 ≤ (K.enc x.1).Pr (fun r => decide (K.dec x.2 r.1 ≠ r.2)) + cm * γ :=
    Rat.add_nonneg (E_nonneg _ fun _ => ind_nonneg _) (Rat.mul_nonneg Rat.natCast_nonneg hγ)
  refine plant_le (K.enc x.1) he (st' := fun r => hstep nk cm src (ovx u x) (lawC u t (r.1, r.2, true)) (banC u r.1))
    (Pre := fun s => Inv nk s ∧ ∀ a, ¬ Past u t s a) (KemQ.isDec K) hγ p0 (test_ind id) (fun s q ⟨I, h⟩ => ?_) T nd hT {}
    ⟨Inv.init nk, fun a h => h.1 rfl⟩
  by_cases c : Hits u t s q
  · refine .inr fun k => ?_
    rw [step_hits x c, E_congr _ fun r => step_hits x c _, E_comm]
    have m := Rat.mul_le_mul_of_nonneg_right (ensure nk src s (who q)).mass_le_one p0
    rw [Rat.one_mul, ← E_const] at m
    refine Rat.le_trans (E_mono_supp fun y hy => ?_) (by rw [E_add]; exact Rat.add_le_add_left.2 m)
    obtain ⟨e1, e2, e3⟩ := ensure_ix hy
    have J := I.ensure hy
    have k0 : y.1.keys (who q) ≠ none := by rw [(ensure_supp hy).1]; simp
    split
    · rw [E_zero]; grind
    next lt =>
    have ef : earlier u t u t = false := by unfold earlier; exact decide_eq_false (by omega)
    simp only [lawM, encM, lawC, ef, and_self, if_true, Bool.false_eq_true, if_false, E_bind, E_pure]
    let l := (y.1.made.filter (·.1 = who q)).map (·.2.1)
    refine Rat.le_trans (E_le_off (fun r => decide (K.dec x.2 r.1 ≠ r.2) || decide (r.1 ∈ l))
      (fun r => E_test_le_one _ (test_ind _)) (fun r => E_nonneg _ fun _ => ind_nonneg _) fun r hr => ?_)
      (Rat.add_le_add_left.2 ?_)
    · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Classical.not_not] at hr
      have g0 : y.1.find (who q) r.1 = none := List.find?_eq_none.2 fun z hz a => hr.2 (by
        simp only [decide_eq_true_eq] at a
        exact List.mem_map.2 ⟨z, List.mem_filter.2 ⟨hz, decide_eq_true a.1⟩, a.2⟩)
      refine kept_le x (p := who q) hr.1 _ ⟨J.sent k0 _, ⟨k0, e1.trans c.2.1, ?_⟩, _, rfl, ?_, ?_, fun a b n => ?_⟩ (test_ind id)
      · simp [HSt.sent, E2E.upd, e2, c.2.2]
      · rw [find_sent, if_neg (by simp)]; exact g0
      · exact (find_sent y.1 _ _ _ (r.1, r.2, true)).trans (by simp)
      · exact (find_sent y.1 _ _ _ (r.1, r.2, true)).trans (by
          rw [find_sent, if_neg fun z => n ⟨z.2.1.symm, z.2.2.symm⟩, if_neg (by simp)])
    · have a := Pr_mem_le (K.enc x.1) Prod.fst hγ hs l
      have b : ((l.length : Nat) : Rat) * γ ≤ cm * γ := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (by
        have := J.len (who q); have := c.2.2; simp only [l, List.length_map, e2] at *; omega)) hγ
      refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (Rat.le_trans a b))
      simp only [Dist.Pr]; rw [← E_add]
      exact E_mono _ fun r => by cases decide (K.dec x.2 r.1 ≠ r.2) <;> cases decide (r.1 ∈ l) <;> decide +kernel
  · refine .inl ⟨fun r hr => ⟨I.step hr, fun a x => ((past_step I hr).1 x).elim (h a) fun z => c z.1⟩, fun F hF => ?_⟩
    rw [E_congr _ fun r => lawC_off c (m := earlier u t) (fun _ _ _ => rfl) (F r)]
    simp only [hstep, E_bind]
    rw [E_comm (K.enc x.1)]
    have cg : 0 ≤ (KemQ.isDec K q : Rat) * γ := Rat.mul_nonneg Rat.natCast_nonneg hγ
    have m := Rat.mul_le_mul_of_nonneg_right (ensure nk src s (who q)).mass_le_one cg
    rw [Rat.one_mul, ← E_const] at m
    refine Rat.le_trans (E_mono _ fun y => ?_) (by rw [E_add]; exact Rat.add_le_add_left.2 m)
    have base : ∀ d : Dist (KemA K × HSt K), (d.E fun r => (K.enc x.1).E fun z => F z r) ≤
        ((K.enc x.1).E fun z => d.E (F z)) + (KemQ.isDec K q : Rat) * γ := fun d => by rw [E_comm]; grind
    cases q with
    | dec a b =>
      simp only [act]
      cases y.1.find a b
      · simp only [Bool.false_eq_true, if_false, E_pure, KemQ.isDec, Rat.natCast_ofNat, Rat.one_mul]
        refine Rat.le_trans (E_le_off (fun r => decide (r.1 = b)) (fun r => (hF r _).2)
          (fun r => E_nonneg _ fun z => (hF r z).1) fun r hr => ?_) (Rat.add_le_add_left.2 (hs b))
        have : banC u r.1 (y.1.idx a) b = false := decide_eq_false fun z => of_decide_eq_false hr z.2.symm
        simp only [this, Bool.false_eq_true, if_false, E_pure]; exact Rat.le_refl
      · exact base _
    | _ => exact base _

theorem hyb_step {δ γ : Rat} (G : K.Good δ γ) (hγ : 0 ≤ γ) {nd : Nat} (hT : Budget (KemQ.isDec K) T nd) (u t : Nat) :
    val T (hyb nk cm (earlier u t)) ≤ val T (hyb nk cm (earlier u (t + 1))) +
      (advCCA K (ccaOf K nk cm T u t) + (δ + ((cm : Rat) + nd) * γ)) := by
  have um : (unifT Ky).mass = 1 := mass_unif (List.ne_nil_of_mem (FinT.complete (fun _ => 0)))
  have a : val T (hyb nk cm (earlier u t)) ≤ ccaWin K true (ccaOf K nk cm T u t) + (δ + ((cm : Rat) + nd) * γ) := by
    unfold hyb ccaWin
    rw [key_early T G.gen_mass u]
    refine Rat.le_trans (E_mono_supp fun x hx => real_side T hγ x (G.enc_mass _) (G.spread x hx) hT) ?_
    simp only [E_add, E_const, G.gen_mass, Rat.one_mul, if_true, cca_eq, um]
    have := G.correct; grind
  have b : ccaWin K false (ccaOf K nk cm T u t) ≤ val T (hyb nk cm (earlier u (t + 1))) := by
    unfold hyb ccaWin
    rw [key_early T G.gen_mass u]
    refine E_mono _ fun x => Rat.le_trans (le_of_eq' ?_) (ideal_side T G.enc_mass x)
    simp only [encM, if_true, E_bind, E_map, Bool.false_eq_true, if_false, cca_eq]
  unfold advCCA; grind

theorem telescope (v a : Nat → Rat) (c : Rat) (h : ∀ n, v n ≤ v (n + 1) + (a n + c)) (n : Nat) :
    v 0 ≤ v n + (Skel.lsum (List.range n) a + n * c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := h n
    rw [List.range_succ, Skel.lsum_append, Rat.natCast_add, Rat.add_mul]
    simp only [Skel.lsum_cons, Skel.lsum_nil, Rat.natCast_ofNat, Rat.one_mul]; grind

theorem Good.γ_nonneg {δ γ : Rat} (G : K.Good δ γ) : 0 ≤ γ := by
  have : K.gen.E (fun _ => 0) ≤ K.gen.E fun _ => γ := E_mono_supp fun x hx => by
    have : (K.enc x.1).E (fun _ => 0) ≤ (K.enc x.1).E fun _ => γ :=
      E_mono _ fun r => Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) (G.spread x hx r.1)
    rwa [E_zero, E_const, G.enc_mass, Rat.one_mul] at this
  rwa [E_zero, E_const, G.gen_mass, Rat.one_mul] at this
end E2E.QK

namespace E2E.RO
open Skel QK
theorem hopKem (K : Kem) : StmtKem K (ccaOf K) := fun δ γ G nk cm nd T hT => by
  rw [kem_eq, kem_eq]
  have := telescope (fun u => val T (hyb nk cm (earlier u 0)))
    (fun u => Skel.lsum (List.range cm) fun t => advCCA K (ccaOf K nk cm T u t)) (cm * (δ + ((cm : Rat) + nd) * γ))
    (fun u => by
      rw [← hyb_next]
      exact telescope (fun t => val T (hyb nk cm (earlier u t))) _ _ (hyb_step T G (Good.γ_nonneg G) hT u) cm) nk
  rw [hyb_first, hyb_last] at this
  simp only [Bool.not_true, Bool.not_false]
  grind

end E2E.RO
