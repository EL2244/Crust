import Model.PC.PMid
namespace E2E.PC
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog E2E.PB
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] tab Par.step Par.stepR Par.outAt unifT unifNat draws keyLaw wideL TieBad secOf FitS ε η testSum Lighter.Row.Gam
variable {E : Env} {cap : Caps} {j : Nat} {α : Type}

theorem φ_idle {n C δ} {P : Id → Prop} {g : G2} {R ω t} (hr : g.s.runs[n]? = some (R, ω, t, none)) (hP : ∀ i, ¬ P i) :
    φ n C δ P g = g := by
  have a : g.s.runs.modify n (addMv δ) = g.s.runs := List.ext_getElem? fun i => by
    by_cases e : n = i
    · subst e; rw [List.getElem?_modify_eq, hr]; rfl
    · rw [List.getElem?_modify_ne _ _ e]
  have b : (fun m i => if m = n ∧ P i then (g.s.v.out m i).add (δ.at C i) else g.s.v.out m i) = g.s.v.out :=
    funext fun _ => funext fun i => if_neg fun c => hP i c.2
  unfold φ; rw [a, b]
noncomputable def cOf (g : G2) (n m : Nat) : FP := ((secAt g n).getD .zero).p (5506 + m)
theorem newK_move (a : Sec) (w : Nat → Int) (d : KeyDraw) (sd : Nat → Nat) (c : Nat → FP)
    (hc : ∀ m, c m = (a.add ((newK a w d).sub a)).p (5506 + m)) :
    ((newK a w d).sub a).add (dv c sd) = (newK a w { d with sd := sd }).sub a := by
  refine Tr.Sec.ext' (fun n => ?_) fun n => by simp only [Sec.add, Sec.sub, dv, newK]; grind
  simp only [Sec.add, Sec.sub, dv]
  split
  · rename_i h
    have e : ∀ d : KeyDraw, (newK a w d).p n = (d.sd (n - 5506) : FP) := fun d => by
      simp only [newK]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h.2]
    rw [hc, show 5506 + (n - 5506) = n by omega]
    simp only [Sec.add, Sec.sub, e]; grind
  · rename_i h
    have e : (newK a w { d with sd := sd }).p n = (newK a w d).p n := by
      simp only [newK]
      by_cases x : n < 5506
      · by_cases x1 : n < 2048 <;> by_cases x2 : n < 2176 <;> by_cases x3 : n < 5504 <;>
          simp only [x, x1, x2, x3, if_true, if_false]
      · rw [if_neg (show ¬ n < 5518 by omega), if_neg (show ¬ n < 5518 by omega)]
    rw [e]; grind

theorem redraw {h : VH} {g : G2} {n i y R ω t o cs f} (B : BaseX E cap h g) (lg : Legal E h cap (.reply n i y))
    (hr : g.s.runs[n]? = some (R, ω, t, none)) (hk : R.kind = .keygen) (hs : (R.step ω t (.reply i y)).1 = .pass o cs f) (τ : Tb)
    (F : VA × (VH × G2) → Tb → Rat) : ex (gv E cap (h, g) (.reply n i y)) τ F = ex (gv E cap (h, g) (.reply n i y)) τ fun r τ' =>
      sdLaw.E fun sd => F (r.1, (r.2.1, φ n R.cOld (dv (cOf r.2.2 n) sd) (Pd r.2.1 n) r.2.2)) τ' := by
  obtain ⟨c1, _, c3⟩ := clean B lg
  have nr : ¬ R.kind = .reshare := by rw [hk]; exact nofun
  have np : ∀ i, ¬ Pd h n i := fun i ⟨cs, p⟩ => by
    have := ((B.fix n R ω t none hr).2.1 nr).2 ⟨i, cs, p⟩; cases this
  have lt := (List.getElem?_eq_some_iff.1 hr).1
  unfold gv
  rw [ex_guarded, ex_guarded, if_pos lg, if_pos lg]
  simp only [core2, ex_ofD]
  rw [act2_E c1 c3 hr, act2_E c1 c3 hr]
  simp only [stepD, if_neg nr]
  unfold Par.stepKB
  dsimp only
  rw [hs]
  dsimp only
  split
  · generalize nk' g.s.nk R ω t none (.reply i y) = N
    generalize (R.step ω t (.reply i y)).2 = t'
    generalize cs.take (R.k + 6) = c0
    simp only [Par.fresh, if_pos hk, E_map, Par.moved, Par.actor, add_priv hk]
    generalize Par.wide (R.viewAt ω t' R.i0) = w0
    obtain ⟨a, ha⟩ : ∃ a, a = secOf (R.hon R.S) (R.outAt ω t' c0) := ⟨_, rfl⟩
    rw [← ha]
    let st := fun d : KeyDraw => kp g N n i R ω (.pass ((R.outAt ω t' c0 i).add (((newK a w0 d).sub a).at R.cOld i)) cs
      (if i = R.i0 then ⟨f.p.zipIdx.map fun y => y.1 + leadK a w0 d y.2, f.q⟩ else f), t', some ⟨c0, (newK a w0 d).sub a, leadK a w0 d, fun _ => 0⟩)
    have mv : ∀ (d : KeyDraw) sd, ((st d).1, φ n R.cOld (dv (cOf (st d).2 n) sd) (Pd ((.reply n i y, (st d).1) :: h) n) (st d).2) =
        st { d with sd := sd } := fun d sd => by
      have e := newK_move a w0 d sd (cOf (st d).2 n) fun m => by
        unfold cOf secAt
        rw [show (st d).2.s.runs[n]? = _ from List.getElem?_set_self lt, ha]; rfl
      have k := kp_pass (g := g) (m := n) (C := R.cOld) (δ := dv (cOf (st d).2 n) sd) (P := Pd h n) N i R ω t'
        ((R.outAt ω t' c0 i).add (((newK a w0 d).sub a).at R.cOld i)) cs
        (if i = R.i0 then ⟨f.p.zipIdx.map fun y => y.1 + leadK a w0 d y.2, f.q⟩ else f) ⟨c0, (newK a w0 d).sub a, leadK a w0 d, fun _ => 0⟩
      rw [φ_idle hr np, ← moved_add R ω t' ⟨c0, (newK a w0 d).sub a, leadK a w0 d, fun _ => 0⟩ i] at k
      dsimp only at k
      rw [e] at k
      exact (congrArg (fun p => ((st d).1, φ n R.cOld _ p (st d).2)) pd_pass).trans k.symm
    let H := fun d : KeyDraw => F ((st d).1, ((.reply n i y, (st d).1) :: h, (st d).2)) τ
    have e : ∀ d : KeyDraw, (sdLaw.E fun sd => F ((st d).1, ((.reply n i y, (st d).1) :: h,
        φ n R.cOld (dv (cOf (st d).2 n) sd) (Pd ((.reply n i y, (st d).1) :: h) n) (st d).2)) τ) =
        sdLaw.E fun sd => H { d with sd := sd } := fun d => E_congr _ fun sd => by
      have a1 := congrArg Prod.fst (mv d sd)
      have a2 := congrArg Prod.snd (mv d sd)
      dsimp only at a1 a2
      rw [a2, a1]
    show keyDraw.E H = _
    refine Eq.trans ?_ (E_congr _ fun d => (e d).symm)
    unfold keyDraw
    simp only [E_bind, E_map]
    refine E_congr _ fun s => ?_
    rw [PF.E_one sd_mass, E_comm]
  · rw [E_zero_dist, E_zero_dist]

theorem pass_step {h : VH} {g : G2} {n i y R ω t τ r} (B : BaseX E cap h g) (hr : g.s.runs[n]? = some (R, ω, t, none))
    (nr : ¬ R.kind = .reshare) (hy : ((gv E cap (h, g) (.reply n i y)).run lz τ).Supp r) {o cs f} (e : r.1.1 = .out (.pass o cs f)) :
    IsPass (R.step ω t (.reply i y)).1 := by
  obtain ⟨lg, z, hz, rfl⟩ := supp_guarded hy
  obtain ⟨c1, _, c3⟩ := clean B lg
  have hz := (supp_ofD hz).1
  refine Classical.byContradiction fun np => ?_
  rw [act2_kb c1 c3 hr nr] at hz
  obtain ⟨u, hu, e'⟩ := supp_map hz
  rcases (stepKB_supp hu).2 with ⟨_, b, _⟩ | ⟨_, _, _, _, b, _⟩
  · have : z.1.1 = .out u.1 := by rw [e']; exact (keep_nopass _ n i R ω (y := u) (b ▸ np)).1
    rw [show z.1.1 = _ from e] at this
    exact np ⟨o, cs, f, b ▸ (VA.out.inj this).symm⟩
  · exact np ⟨_, _, _, b⟩

theorem early (T : Prog XQ XA α) (q : Nat) (hq : Budget XQ.isTie T q) (s : XS) (B : BaseX E cap s.h s.g)
    (hj : (s.h.firsts .keygen).length ≤ j) (hz : ∀ n, s.frz n ≠ none → ∃ i, Pd s.h n i) : W E cap j T s ≤ bnd s.tab q := by
  induction T generalizing s q with
  | ret x =>
    rw [W_ret, decide_eq_false fun ⟨_, _, _, _, _, e, _⟩ => by have := (List.getElem?_eq_some_iff.1 e).1; omega]
    exact bnd_nn _ _
  | coin D k ih => rw [W_coin]; exact E_le (bnd_nn _ _) fun b hb => ih b q (hq b hb) s B hj hz
  | ask x k ih =>
    cases x with
    | v x =>
      rw [W_v]
      split
      · exact bnd_nn _ _
      by_cases tg : ∃ n i y R ω t, x = .reply n i y ∧ s.g.s.runs[n]? = some (R, ω, t, none) ∧ R.kind = .keygen ∧
          IsPass (R.step ω t (.reply i y)).1 ∧ (s.h.firsts .keygen).length = j ∧ Legal E s.h cap x
      · obtain ⟨n, i, y, R, ω, t, rfl, hr, hk, ⟨o, cs, f, hs⟩, hl, lg⟩ := tg
        have nr : ¬ R.kind = .reshare := by rw [hk]; exact nofun
        have np : ¬ ∃ i cs, s.h.Passed n i cs := fun p => by have := ((B.fix n R ω t none hr).2.1 nr).2 p; cases this
        have hp := Tr.par_of_run B hr
        rw [redraw B lg hr hk hs]
        refine E_le (bnd_nn _ _) fun r hy => ?_
        obtain ⟨_, _, a3⟩ := next_facts B.legal hy
        have B' := base_keeps E cap _ _ _ _ _ _ B hy
        by_cases ps : passOf (.reply n i y, r.1.1) = some n
        · refine mid (j := j) (n := n) (R := R) (cOf r.1.2.2 n) (k (.v r.1.1)) q (hq.2 _)
            { s with h := r.1.2.1, g := r.1.2.2, τ := r.2 } B' ?_ ?_ ?_
          · show (VH.firsts r.1.2.1 _)[j]? = _
            rw [a3, firsts_cons_new B.legal ps (by rw [hp]; exact congrArg some hk) fun c => np (mem_firsts.1 c).1, ← hl]
            exact List.getElem?_concat_length
          · show (VH.pars r.1.2.1)[n]? = _
            rw [a3]; exact prefix_get (pars_prefix _ _) hp
          · exact Classical.byContradiction fun c => let ⟨i, cs, p⟩ := hz n c; np ⟨i, cs, p⟩
        · exfalso
          obtain ⟨_, z, hz', e⟩ := supp_guarded hy
          have hz' := (supp_ofD hz').1
          obtain ⟨c1, _, c3⟩ := clean B lg
          rw [act2_kb c1 c3 hr nr] at hz'
          obtain ⟨u, hu, e''⟩ := supp_map hz'
          rcases (stepKB_supp hu).2 with ⟨b, _⟩ | ⟨_, _, _, _, _, _, _, b, _⟩
          · exact b ⟨_, _, _, hs⟩
          · have k1 := (PB.keep_pass { s.g.s with nk := nk' s.g.s.nk R ω t none (.reply i y) } n i R ω (y := u) b).1
            have k2 : r.1.1 = z.1.1 := by rw [e]
            have k3 := congrArg Prod.fst e''
            exact ps (passOf_some.2 ⟨i, y, _, _, _, congrArg (Prod.mk _) (k2.trans (k3.trans k1))⟩)
      · refine E_le (bnd_nn _ _) fun r hy => ?_
        obtain ⟨_, lg, a3⟩ := next_facts B.legal hy
        refine ih _ _ (hq.2 _) { s with h := r.1.2.1, g := r.1.2.2, τ := r.2 } (base_keeps E cap _ _ _ _ _ _ B hy) ?_
          fun n c => let ⟨i, cs, p⟩ := hz n c; ⟨i, cs, by show VH.Passed r.1.2.1 _ _ _; rw [a3]; exact passed_cons.2 (.inr p)⟩
        show (VH.firsts r.1.2.1 _).length ≤ j
        rw [a3]
        by_cases nw : ∃ n, passOf (x, r.1.1) = some n ∧ (s.h.pars[n]?).map (·.kind) = some .keygen ∧ n ∉ s.h.firsts .keygen
        · obtain ⟨n, p1, p2, p3⟩ := nw
          rw [firsts_cons_new B.legal p1 p2 p3, List.length_append, List.length_singleton]
          obtain ⟨i, y, o, cs, f, e⟩ := passOf_some.1 p1
          obtain ⟨rfl, e2⟩ := Prod.mk.inj e
          obtain ⟨R, hp, hk⟩ := Option.map_eq_some_iff.1 p2
          obtain ⟨ω, t, fx, hr⟩ := Tr.run_of_par B hp
          have nr : ¬ R.kind = .reshare := by rw [hk]; exact nofun
          cases fx with
          | some z => exact absurd (mem_firsts.2 ⟨((B.fix n R ω t _ hr).2.1 nr).1 rfl, p2⟩) p3
          | none =>
            have : (s.h.firsts .keygen).length ≠ j := fun l => tg ⟨n, i, y, R, ω, t, rfl, hr, hk, pass_step B hr nr hy e2, l, lg⟩
            omega
        · rw [firsts_cons_same B.legal fun n p1 p2 => Classical.byContradiction fun p3 => nw ⟨n, p1, p2, p3⟩]; exact hj
    | tie x =>
      rw [W_tie]
      refine E_le (bnd_nn _ _) fun y hy => Rat.le_trans (ih _ _ (hq.2 _) { s with tab := y.2 } B hj hz) (bnd_mono ?_)
      have a := lazy_len hy
      have b : 1 ≤ q := hq.1
      show y.2.length + (q - 1) ≤ _
      omega
    | fix n r d =>
      rw [W_fix]
      refine ih (.v (.bit true)) _ (hq.2 _) { s with
        frz := if s.frz n = none then E2E.upd s.frz n ((secAt s.g n).map fun a => (r, d, a)) else s.frz } B hj fun m c => ?_
      by_cases e : m = n
      · subst e
        by_cases z : s.frz m = none
        · have c : (ite _ _ _ : Nat → _) m ≠ none := c
          rw [if_pos z, upd_self] at c
          unfold secAt at c
          split at c
          · rename_i R ω t x hr
            have F := B.fix m R ω t _ hr
            obtain ⟨i, p⟩ := (F.2.1 fun k => nomatch F.1 k).1 rfl
            exact ⟨i, p⟩
          · exact absurd rfl c
        · exact hz m z
      · exact hz m fun z => c ((fix_ne _ _ e).trans z)

theorem partP : StmtP := fun E cap j _ T q hq => by
  have := early (E := E) (cap := cap) (j := j) T q hq {} (base_init E cap _ _) (Nat.zero_le _) fun _ c => absurd rfl c
  unfold bnd ε η at this
  refine Rat.le_trans this (le_of_eq' ?_)
  rw [show (([] : TieTab).length + q : Nat) = q from Nat.zero_add q, Rat.div_def (q : Rat), Rat.div_def 1 (2 ^ 407), Rat.one_mul]

end E2E.PC
