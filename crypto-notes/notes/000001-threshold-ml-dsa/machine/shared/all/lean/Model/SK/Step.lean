import Model.SK.Hyb
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace E2E.QK
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO
variable {K : Kem} {nk cm : Nat} {law : Law K} {ban : Nat → K.CT → Bool} (T : Prog (KemQ K) (KemA K) Bool)

def srcx (u : Nat) (x : KK K) : Nat → Dist (KK K) := fun n => if n = u then .pure x else K.gen
def fill (u : Nat) (x : KK K) (s : HSt K) : HSt K := { s with keys := fun p => (s.keys p).map (ovx u x (s.idx p)) }
theorem fill_add (u : Nat) (x y : KK K) (s : HSt K) (p : Party) : fill u x (s.add p y) = (fill u x s).add p (ovx u x s.nk y) := by
  simp only [fill, HSt.add, HSt.mk.injEq, and_true]
  funext a; simp only [E2E.upd]; split <;> rfl
theorem act_fill (u : Nat) (x y : KK K) (s : HSt K) (q : KemQ K) (G : KemA K × HSt K → Rat) :
    (act cm (fun _ y => y) law ban (fill u x s) (ovx u x (s.idx (who q)) y) q).E G
      = (act cm (ovx u x) law ban s y q).E fun r => G (r.1, fill u x r.2) := by
  cases q with
  | ek p => simp only [act, E_pure]; rfl
  | enc p =>
    show (if cm ≤ s.cnt p then _ else _ : Dist _).E G = _
    simp only [act, E_ite, E_zero_dist, E_map]; rfl
  | dec p c =>
    simp only [act]
    show (match s.find p c with | some e => _ | none => _ : Dist _).E G = _
    cases s.find p c
    · show (if ban (s.idx p) c then _ else _ : Dist _).E G = _
      simp only [E_ite, E_zero_dist, E_pure]; rfl
    · simp only [E_pure]
theorem key_early (hg : K.gen.mass = 1) (u : Nat) : val T (hstep nk cm (fun _ => K.gen) (fun _ y => y) law ban)
    = K.gen.E fun x => val T (hstep nk cm (fun _ => K.gen) (ovx u x) law ban) := by
  have off : ∀ x (s : HSt K) q, ¬ (s.keys (who q) = none ∧ s.nk = u) →
      hstep nk cm (srcx u x) (fun _ y => y) law ban s q = hstep nk cm (fun _ => K.gen) (fun _ y => y) law ban s q := by
    intro x s q h
    unfold hstep ensure
    cases e : s.keys (who q)
    · simp only [srcx, if_neg fun c => h ⟨e, c⟩]
    · rfl
  refine (plant_eq K.gen hg (st' := fun x => hstep nk cm (srcx u x) (fun _ y => y) law ban) (Pre := fun s => s.nk ≤ u)
    (Post := fun s => u < s.nk) (fun x s q h => ⟨?_, fun r hr => ?_⟩) (fun s q h => ?_) T {} (Nat.zero_le _) _).trans
    (E_congr _ fun x => ?_)
  · rw [off x s q fun c => by omega]; exact Eqv.refl _
  · rw [step_nk hr]; split <;> omega
  · by_cases c : s.keys (who q) = none ∧ s.nk = u
    · refine .inr ⟨fun G => ?_, fun x r hr => by rw [step_nk hr, if_pos c.1]; omega⟩
      simp only [hstep, ensure, c.1, c.2, srcx, if_true, E_bind, E_ite, E_zero_dist, E_map, E_pure]
      split
      · exact E_zero _
      · rfl
    · refine .inl ⟨fun x => by rw [off x s q c]; exact Eqv.refl _, fun r hr => ?_⟩
      rw [step_nk hr]; split
      · next e => have : s.nk ≠ u := fun x => c ⟨e, x⟩; omega
      · exact h
  · refine Prog.run_map (st := hstep nk cm (fun _ => K.gen) (ovx u x) law ban) (fill u x) (fun s q G => ?_) T {} fun z => ind z.1
    simp only [hstep, ensure, E_bind]
    show (match (s.keys (who q)).map (ovx u x (s.idx (who q))) with | some x => _ | none => _ : Dist _).E _ = _
    cases e : s.keys (who q)
    · show (if nk ≤ s.nk then _ else _ : Dist _).E _ = _
      simp only [E_ite, E_zero_dist, E_map]
      split
      · rfl
      · have i : ∀ y, (s.add (who q) y).idx (who q) = s.nk := fun y => by simp [HSt.add, E2E.upd]
        rw [E_congr K.gen fun y => (act_fill u x y (s.add (who q) y) q G).symm]
        simp only [fill_add, i]
        show (srcx u x s.nk).E _ = _
        unfold srcx ovx
        split
        · rw [E_pure, E_const, hg, Rat.one_mul]
        · rfl
    · simp only [Option.map_some, E_pure]; exact act_fill ..

noncomputable def banC (u : Nat) (ct : K.CT) : Nat → K.CT → Bool := fun v c => decide (v = u ∧ c = ct)
theorem cca_eq (u t : Nat) (x : KK K) (ct : K.CT) (k : Ky) :
    ((ccaOf K nk cm T u t x.1 ct k).run (fun (_ : Unit) c => if c = ct then .zero else .pure (K.dec x.2 c, ())) ()).Pr (·.1)
      = val T (hstep nk cm (fun _ => K.gen) (ovx u x) (lawC u t (ct, k, true)) (banC u ct)) := by
  unfold ccaOf Dist.Pr
  rw [E_run_map]
  refine (E_run_via (ccaStep nk cm u t x.1 ct k) _ T ({} : HSt K) () fun z => ind z.1).trans
    (Prog.run_map (Prod.fst : HSt K × Unit → HSt K) (fun s q G => ?_) T (({} : HSt K), ()) fun z => ind z.1).symm
  have o1 : ∀ v (y : KK K), (ovx u x v y).1 = if v = u then x.1 else y.1 := fun v y => by unfold ovx; split <;> rfl
  cases q with
  | ek p => simp only [hstep, wrap, ccaStep, run, who, act, E_map, E_bind, E_pure, o1]
  | enc p =>
    simp only [hstep, wrap, ccaStep, run, who, act, E_map, E_bind, E_pure, o1]
    refine E_congr _ fun y => ?_
    split
    · simp only [Prog.fail, run, E_bind, E_zero_dist]
    · simp only [run, E_bind, E_map, E_pure]
  | dec p c =>
    simp only [hstep, wrap, ccaStep, run, who, act, E_map, E_bind, E_pure]
    refine E_congr _ fun y => ?_
    cases y.1.find p c
    · by_cases a : y.1.idx p = u <;> by_cases b : c = ct <;>
        simp only [banC, ovx, a, b, run, E_bind, E_pure, E_zero_dist, if_true, if_false, and_self, and_true, and_false, false_and,
          true_and, decide_true, decide_false, Bool.false_eq_true]
    · simp only [run, E_pure]

variable {src : Nat → Dist (KK K)} {ov : Nat → KK K → KK K} {s : HSt K} {q : KemQ K} {u t : Nat}
def Past (u t : Nat) (s : HSt K) (p : Party) : Prop := s.keys p ≠ none ∧ s.idx p = u ∧ t < s.cnt p
def Hits (u t : Nat) (s : HSt K) (q : KemQ K) : Prop := q = .enc (who q) ∧ ix s (who q) = u ∧ s.cnt (who q) = t
theorem past_ensure {p a : Party} {y : HSt K × KK K} (I : Inv nk s) (h : (ensure nk src s p).Supp y) : Past u t y.1 a ↔ Past u t s a := by
  obtain ⟨_, b | ⟨b, _, c⟩⟩ := ensure_supp h
  · rw [b]
  · rw [c]; unfold Past; simp only [HSt.add, E2E.upd]
    by_cases e : a = p
    · subst e; have := I.zero a b; simp [b]; omega
    · simp only [e, if_false]
theorem past_step {a : Party} (I : Inv nk s) {r : KemA K × HSt K} (h : (hstep nk cm src ov law ban s q).Supp r) :
    Past u t r.2 a ↔ Past u t s a ∨ (Hits u t s q ∧ a = who q ∧ r.2.cnt a = t + 1) := by
  obtain ⟨y, hy, hr⟩ := supp_bind h
  obtain ⟨e1, e2, _⟩ := ensure_ix hy
  have k := (ensure_supp hy).1
  rw [← past_ensure I hy]
  unfold Hits Past; rw [← e1, ← e2]
  rcases act_supp hr with e | ⟨z, e', e⟩ <;> rw [e]
  · constructor
    · exact .inl
    · rintro (h | ⟨⟨_, _, h⟩, rfl, h'⟩); exact h; omega
  · simp only [HSt.sent, E2E.upd]
    by_cases c : a = who q
    · subst c; simp only [if_true, k, ← e']; simp; omega
    · simp [c]
theorem not_hits {a : Party} (I : Inv nk s) (h : Past u t s a) : ¬ Hits u t s q := fun ⟨_, b, c⟩ => by
  unfold ix at b
  have := I.lt a h.1
  split at b
  · have := h.2.1; omega
  · next n => have := I.inj _ _ n h.1 (b.trans h.2.1.symm); have := h.2.2; subst_vars; omega
theorem lawC_off {ch} (h : ¬ Hits u t s q) {m : Nat → Nat → Bool} (hm : ∀ v c, ¬ (v = u ∧ c = t) → m v c = earlier u t v c) :
    Eqv (hstep nk cm src ov (lawC u t ch) ban s q) (hstep nk cm src ov (lawM m) ban s q) :=
  hstep_congr fun y hy p e _ => by
    obtain ⟨e1, e2, _⟩ := ensure_ix hy
    subst e
    have n : ¬ (y.1.idx p = u ∧ y.1.cnt p = t) := fun c => h ⟨rfl, e1 ▸ c.1, e2 ▸ c.2⟩
    funext e; unfold lawC lawM; rw [if_neg n, hm _ _ n]
theorem step_hits (x : KK K) (h : Hits u t s q) (G : KemA K × HSt K → Rat) :
    (hstep nk cm src (ovx u x) law ban s q).E G = (ensure nk src s (who q)).E fun y =>
      if cm ≤ t then 0 else (law u t x.1).E fun r => G (.ct r.1 r.2.1, y.1.sent (who q) r) := by
  obtain ⟨a, b, c⟩ := h
  simp only [hstep, E_bind]
  refine E_congr_supp fun y hy => ?_
  obtain ⟨e1, e2, _⟩ := ensure_ix hy
  generalize who q = p at *
  subst a
  simp only [act, E_ite, E_zero_dist, E_map, e1, e2, b, c, ovx, if_true]

theorem encM_mass (he : ∀ e, (K.enc e).mass = 1) (e : K.EK) : (encM true e).mass = 1 := by
  have u : (unifT Ky).mass = 1 := mass_unif (List.ne_nil_of_mem (FinT.complete (fun _ => 0)))
  unfold mass at *
  simp only [encM, if_true, E_bind, E_map, u, he]
theorem ideal_side (he : ∀ e, (K.enc e).mass = 1) (x : KK K) :
    ((encM true x.1).E fun ch => val T (hstep nk cm src (ovx u x) (lawC u t ch) (banC u ch.1)))
      ≤ val T (hstep nk cm src (ovx u x) (lawM (earlier u (t + 1))) fun _ _ => false) := by
  have hm : ∀ v c, ¬ (v = u ∧ c = t) → earlier u (t + 1) v c = earlier u t v c := fun v c h => by
    unfold earlier; exact decide_eq_decide.2 (by omega)
  unfold val
  rw [plant_eq (encM true x.1) (encM_mass he _) (st' := fun ch => hstep nk cm src (ovx u x) (lawC u t ch) fun _ _ => false)
    (Pre := fun s => Inv nk s ∧ ∀ a, ¬ Past u t s a) (Post := fun s => Inv nk s ∧ ∃ a, Past u t s a)
    (fun ch s q ⟨I, a, h⟩ => ⟨lawC_off (not_hits I h) hm, fun r hr => ⟨I.step hr, a, (past_step I hr).2 (.inl h)⟩⟩)
    (fun s q ⟨I, h⟩ => ?_) T {} ⟨Inv.init nk, fun a h => h.1 rfl⟩]
  · refine E_mono _ fun ch => run_sim Eq (fun s s' q e f f' hf h0 => ?_) T _ _ rfl _ _ (fun _ _ _ _ => Rat.le_refl)
      fun _ => ind_nonneg _
    subst e
    simp only [hstep, E_bind]
    refine E_mono _ fun y => ?_
    have base : ∀ d : Dist _, d.E f ≤ d.E f' := fun d => E_mono _ fun r => hf r.1 r.2 r.2 rfl
    cases q with
    | dec p c =>
      simp only [act]
      cases y.1.find p c
      · simp only [Bool.false_eq_true, if_false]
        split
        · rw [E_zero_dist]; exact E_nonneg _ h0
        · exact base _
      · exact base _
    | _ => exact base _
  · by_cases c : Hits u t s q
    · refine .inr ⟨fun G => ?_, fun ch r hr => ⟨I.step hr, who q, ?_⟩⟩
      · rw [E_bind, step_hits x c, E_congr _ fun ch => step_hits x c G, E_comm]
        refine E_congr _ fun y => ?_
        split
        · exact E_zero _
        · have : earlier u (t + 1) u t = true := by unfold earlier; exact decide_eq_true (by omega)
          simp only [lawC, lawM, and_self, if_true, E_pure, this]
      · obtain ⟨y, hy, hz⟩ := supp_bind hr
        obtain ⟨e1, e2, _⟩ := ensure_ix hy
        have k := (ensure_supp hy).1
        obtain ⟨a, b, c⟩ := c
        generalize who q = p at *
        subst a
        simp only [act] at hz
        split at hz
        · exact (supp_zero hz).elim
        · obtain ⟨z, _, rfl⟩ := supp_map hz
          exact ⟨by simp [HSt.sent, k], e1.trans b, by simp [HSt.sent, E2E.upd, e2, c]⟩
    · exact .inl ⟨fun ch => lawC_off c hm, fun r hr => ⟨I.step hr, fun a x => ((past_step I hr).1 x).elim (h a) fun z => c z.1⟩⟩

end E2E.QK
