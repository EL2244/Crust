import Model.PB.RrBatch
import Model.PB.TrLin
namespace E2E.PB.Rr
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat}
attribute [local irreducible] Par.step Par.fresh Par.outAt Par.xkn Par.ykn Par.cand secOf Par.moved Par.stepKB Par.stepR
  batchDraw unifT wsOf keep

structure First (h : VH) (s : SSt) (j : Nat) (q : VQ) (n : Nat) (R : Par) : Prop where
  nf : ∀ i w v, ¬ h.Formed n i w v
  lin : s.nk = j → s.lin = []
  ok : ∀ r ∈ s.runs, r.1.Ok
  te : R.kind = .batch → n ∈ s.lin → s.te.isSome ∧ j < s.nk
  blocks : R.kind = .batch → ∀ o cs f, h.blocks + R.K / 4 ≤ VH.blocks ((q, .out (.pass o cs f)) :: h)

theorem keep_pass (s : SSt) (n i R ω) {y : RunOut × RunSt × Option Fix} (h : IsPass y.1) :
    ∃ o cs f, (keep s n i R ω y).1 = .out (.pass o cs f) := by
  obtain ⟨o, r⟩ := y
  obtain ⟨a, cs, f, e⟩ := h
  have e : o = .pass a cs f := e
  subst e; unfold keep; exact ⟨_, _, _, rfl⟩
theorem first_supp {R : Par} {ω t law x y o cs f} (e : (R.step ω t x).1 = .pass o cs f) (h : (R.stepKB ω t law none x).Supp y) :
    IsPass y.1 ∧ ∃ z, y.2.2 = some z ∧ z.cs = cs.take (R.k + 6) := by
  unfold Par.stepKB at h
  dsimp only at h
  rw [e] at h
  dsimp only at h
  split at h
  · obtain ⟨d, _, rfl⟩ := supp_map h
    exact ⟨by unfold Par.moved; exact ⟨_, _, _, rfl⟩, _, rfl, rfl⟩
  · obtain ⟨_, h, _⟩ := h; cases h

theorem act_le {h : VH} {s : SSt} {w d xk lt} {ps : FS} {τ : Tb} {q : VQ} {f f'}
    (L : LinkB E cap k j (h, ⟨coreOf s, w, d, xk, lt⟩) (s, ps) τ) (hl : AllLegal E cap h) (hq : Plain q)
    (C : Cont (guarded E cap (core2 E k j)) (coreF E cap k j) (fun s => won j s []) (winF E k) (LinkB E cap k j) f f') (n : Nat) (x : RunIn)
    (hf : ∀ R ω t, s.runs[n]? = some (R, ω, t, none) → R.kind ≠ .reshare → IsPass (R.step ω t x).1 → First h s j q n R)
    (once : ∀ R ω t fx, s.runs[n]? = some (R, ω, t, fx) → IsPass (R.step ω t x).1 → ∀ cs, ¬ h.Passed n (Par.actor x) cs) :
    (act2 E k j ⟨coreOf s, w, d, xk, lt⟩ n x).E (fun r => f (r.1, ((q, r.1) :: h, r.2)) τ) ≤
      exF E cap k (simAct j s n x) ps τ fun r ps τ' => f' (r.1, (r.2, ps)) τ' := by
  have nn : ∀ (P : FP' (VA × SSt)) ps, 0 ≤ exF E cap k P ps τ fun r ps τ' => f' (r.1, (r.2, ps)) τ' :=
    fun P ps => exF_nonneg P ps τ fun _ _ _ => C.nn _ _
  have same : s.runs = s.runs ∧ s.d2 = s.d2 ∧ s.pz = s.pz ∧ s.gz = s.gz ∧ s.cz = s.cz ∧ s.msgs = s.msgs ∧ s.out = s.out ∧
      s.blk = s.blk ∧ s.yk = s.yk ∧ s.nb = s.nb ∧ s.v = s.v ∧ s.te = s.te := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have sp : ps.bats = ps.bats ∧ ps.phs = ps.phs ∧ ps.ret = ps.ret ∧ ps.msgs = ps.msgs := ⟨rfl, rfl, rfl, rfl⟩
  have kr : ps.kr = if s.nk ≤ j then {} else ⟨some w, s.te.map (·.1), s.d2.isSome⟩ := L.kr
  unfold act2 simAct
  have er : (coreOf s).runs = s.runs := rfl
  dsimp only
  rw [er]
  cases hr : s.runs[n]? with
  | none => dsimp only; rw [E_zero_dist, exF_fail]; exact Rat.le_refl
  | some r =>
    obtain ⟨R, ω, t, fx⟩ := r
    dsimp only
    by_cases c : R.kind = .reshare
    · rw [if_pos c, if_pos c, E_map, exF_coin]
      refine E_mono _ fun y => ?_
      rw [exF_ret, ← (keep_core s n _ R ω _).1]
      exact C.le _ _ _ _ (link_keep L hl hq hr _ (y.1, y.2, fx) same sp kr (.inr ⟨rfl, rfl⟩) (.inl rfl)
        (fun b => by rw [c] at b; cases b) (.inl rfl) (.inl ⟨rfl, rfl⟩))
    rw [if_neg c, if_neg c]
    have plain : ∀ law, (fx = none → ¬ IsPass (R.step ω t x).1) → ∀ y a, (R.stepKB ω t law fx x).Supp y →
        LinkB E cap k j ((q, a) :: h, ⟨(keep (coreOf s) n (Par.actor x) R ω y).2, w, d, xk, lt⟩)
          ((keep s n (Par.actor x) R ω y).2, ps) τ := fun law np y a hy =>
      link_keep L hl hq hr _ y same sp kr (.inr ⟨rfl, rfl⟩) (.inl rfl) (fun _ p => once R ω t fx hr (stepKB_pass hy p)) (.inl rfl) (.inl ⟨(stepKB_fix hy).resolve_right
        fun ⟨e, o, cs, f, _, e', _⟩ => np e ⟨o, cs, f, e'⟩, rfl⟩)
    cases fx with
    | some z => cases e : (R.step ω t x).1 <;> exact fin_le C.le s w d xk lt ps τ n _ R ω _ (plain _ fun e => by cases e)
    | none =>
      cases e : (R.step ω t x).1 with
      | pass o cs f0 =>
        have Fi := hf R ω t hr c ⟨o, cs, f0, e⟩
        dsimp only
        by_cases ck : R.kind = .keygen
        · have nb : R.kind ≠ .batch := by rw [ck]; decide
          rw [if_pos ck, if_pos ck]
          by_cases cj : s.nk = j
          · rw [if_pos cj, if_pos (show (coreOf s).nk = j from cj), kg_call (by rw [kr, if_pos (by omega)]), E_bind]
            have d0 : s.d2 = none := by
              cases hd : s.d2 with
              | none => rfl
              | some d' =>
                obtain ⟨m, hm, _⟩ := L.d2s d' hd
                have hm : m ∈ s.lin := hm
                rw [Fi.lin cj] at hm; cases hm
            have t0 : s.te = none := by
              cases hd : s.te with
              | none => rfl
              | some d' =>
                obtain ⟨m, hm, _⟩ := L.tes d' hd
                have hm : m ∈ s.lin := hm
                rw [Fi.lin cj] at hm; cases hm
            refine E_mono _ fun w' => ?_
            dsimp only
            generalize (visK (secOf _ _) _ _ _).1.q = vq0
            refine fin_le C.le { s with nk := s.nk + 1, sd := k.sd, vq := vq0, lin := n :: s.lin } w' d xk lt _ τ n _ R ω _
              fun y a _ => link_keep L hl hq hr _ y same sp ?_ (.inl ⟨d0, t0⟩) (.inr (Fi.lin cj)) (fun b => absurd b nb) (.inr ⟨rfl, Fi.nf⟩) (.inr ⟨rfl, .inl nb⟩)
            show (⟨some w', none, false⟩ : KSt) = if s.nk + 1 ≤ j then _ else ⟨some w', s.te.map (·.1), s.d2.isSome⟩
            rw [if_neg (by omega), d0, t0]; rfl
          · rw [if_neg cj, if_neg (show ¬ (coreOf s).nk = j from cj)]
            refine fin_le C.le { s with nk := s.nk + 1 } w d xk lt ps τ n _ R ω _
              fun y a _ => link_keep L hl hq hr _ y same sp ?_ (.inr ⟨rfl, rfl⟩) (.inl rfl) (fun b => absurd b nb) (.inl rfl) (.inr ⟨rfl, .inl nb⟩)
            show ps.kr = if s.nk + 1 ≤ j then _ else ⟨some w, s.te.map (·.1), s.d2.isSome⟩
            rw [kr]
            by_cases c2 : s.nk ≤ j
            · rw [if_pos c2, if_pos (by omega)]
            · rw [if_neg c2, if_neg (by omega)]
        rw [if_neg ck, if_neg ck]
        have cb : R.kind = .batch := by cases hk : R.kind <;> simp_all
        by_cases cl : n ∈ s.lin
        · rw [if_pos cl, if_pos (show n ∈ (coreOf s).lin from cl)]
          have Rok : R.Ok := Fi.ok _ (List.mem_of_getElem? hr)
          have bs : (ps.bats.map (·.K / 4)).sum ≤ h.blocks := L.bsum
          by_cases cc : (ps.bats.map (·.K / 4)).sum + R.K / 4 ≤ cap.blk
          · have hn := Tr.hon_len Rok
            have f1 := Rok.f_pos
            have ke : ps.kr.e.isSome := by
              obtain ⟨z1, z2⟩ := Fi.te cb cl
              rw [kr, if_neg (by omega)]; show (s.te.map _).isSome; rw [Option.isSome_map]; exact z1
            rw [sample_call (H := R.hon R.S) ⟨f1, Rok.f_le, (Rok.K_ok cb).1, ke, (Tr.nodup_of_lt Rok.S_sorted).sublist List.filter_sublist, by omega, cc⟩, E_bind]
            refine E_mono _ fun d0 => ?_
            rw [E_bind]
            refine E_mono _ fun lt0 => ?_
            dsimp only
            rw [E_map, exF_coin]
            refine E_mono_supp fun y hy => ?_
            rw [exF_ret]
            obtain ⟨ip, z, hz, zc⟩ := first_supp e hy
            generalize R.ykn ω (R.step ω t x).2 _ _ = yk0
            generalize R.xkn ω (R.step ω t x).2 _ _ = xk0
            generalize wsOf E k _ = ws0
            let s1 : SSt := { s with nb := s.nb + 1, blk := E2E.upd s.blk n s.nb, yk := E2E.upd s.yk n yk0, ws := E2E.upd s.ws n ws0 }
            show f ((keep (coreOf s1) n (Par.actor x) R ω y).1, ((q, (keep (coreOf s1) n (Par.actor x) R ω y).1) :: h,
              ⟨(keep (coreOf s1) n (Par.actor x) R ω y).2, w, E2E.upd d n d0, E2E.upd xk n xk0, E2E.upd lt n lt0⟩)) τ ≤
              f' ((keep s1 n (Par.actor x) R ω y).1, ((keep s1 n (Par.actor x) R ω y).2, _)) τ
            obtain ⟨k1, k2, k3, k4', k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16⟩ := keep_fields s1 n (Par.actor x) R ω y
            rw [(keep_core s1 n _ R ω y).2, (keep_core s1 n _ R ω y).1]
            obtain ⟨o', cs', f1', e1⟩ := keep_pass s1 n (Par.actor x) R ω ip
            rw [e1]
            have lt' : n < s.runs.length := (List.getElem?_eq_some_iff.1 hr).1
            refine C.le _ _ _ _ (link_batch L hq rfl k7 ⟨k2, k15⟩ k3 k4' k5 k6 ⟨rfl, k16⟩ rfl rfl rfl k10 k11 k12 k8 k9 k13
              (fun m i' c => keep_out s1 n _ R ω y m i' fun _ e => absurd e c) k14 ?_ ?_ ?_ Fi.nf (Fi.blocks cb o' cs' f1'))
            · rintro R' x' ⟨_, _, _, _, e'⟩
              have e' : s.runs[n]? = _ := e'
              rw [hr] at e'; cases e'
            · rintro R' x' ⟨_, _, _, _, e'⟩
              have e' := (congrArg (·[n]?) k1).symm.trans e'
              rw [List.getElem?_set_self lt'] at e'
              exact (Prod.mk.inj (Option.some.inj e')).1.symm
            · intro m R' x' cm
              exact and_congr (Iff.of_eq (congrArg (m ∈ ·) k9)) (and_congr_right fun _ => exists_congr fun ω' => exists_congr fun t' =>
                Iff.of_eq (congrArg (· = some (R', ω', t', some x'))
                  ((congrArg (·[m]?) k1).trans (List.getElem?_set_ne (Ne.symm cm)))))
          · obtain ⟨H, H0, H1, _⟩ := C.halt
            refine Rat.le_trans (b := 0) ?_ (nn _ _)
            rw [E_bind]
            refine Rat.le_trans (E_mono (g := fun _ => 0) _ fun d' => ?_) (le_of_eq' (E_zero _))
            rw [E_bind]
            refine Rat.le_trans (E_mono (g := fun _ => 0) _ fun lt' => ?_) (le_of_eq' (E_zero _))
            rw [E_map]
            refine Rat.le_trans (E_mono_supp (g := fun _ => 0) fun y hy => ?_) (le_of_eq' (E_zero _))
            obtain ⟨o', cs', f1, e'⟩ := keep_pass _ n (Par.actor x) R ω (first_supp e hy).1
            rw [e']
            have := Fi.blocks cb o' cs' f1
            refine Rat.le_trans (H1 _ _ _ (stuck_left _ (.inr (by omega)))) ?_
            rw [won_zero _ _ (by cases q <;> exact fun w => w)]; simp
        · rw [if_neg cl, if_neg (show ¬ n ∈ (coreOf s).lin from cl)]
          exact fin_le C.le s w d xk lt ps τ n _ R ω _
            fun y a hy => link_keep L hl hq hr _ y same sp kr (.inr ⟨rfl, rfl⟩) (.inl rfl)
              (fun _ p => once R ω t none hr (stepKB_pass hy p)) (.inl rfl) (.inr ⟨rfl, .inr cl⟩)
      | _ => exact fin_le C.le s w d xk lt ps τ n _ R ω _ (plain _ fun _ ⟨_, _, _, e'⟩ => by rw [e] at e'; cases e')

theorem rr_fin (n i) : StepB E cap k j (.fin n i) := by
  intro ⟨h, ⟨gs, w, d, xk, lt⟩⟩ ⟨s, ps⟩ τ f f' I L _ C
  have e : gs = coreOf s := L.core
  subst e
  rw [ex_coreF]
  unfold sim core2
  rw [if_neg (sim_live L.out)]
  dsimp only
  rw [ex_ofD]
  refine act_le L I.1.legal ⟨id, (by intro _ e; cases e), (by intro _ _ _ e; cases e)⟩ C n _ (fun R ω t _ _ ⟨_, _, _, e⟩ => ?_)
    fun R ω t _ _ ⟨_, _, _, e⟩ => ?_
  all_goals obtain ⟨_, _, _, e, _⟩ := step_pass e; cases e

theorem rr_peek (n i l kn) : StepB E cap k j (.peek n i l kn) := by
  intro ⟨h, ⟨gs, w, d, xk, lt⟩⟩ ⟨s, ps⟩ τ f f' I L _ C
  have e : gs = coreOf s := L.core
  subst e
  rw [ex_coreF]
  unfold sim core2
  rw [if_neg (sim_live L.out)]
  dsimp only
  rw [ex_ofD]
  refine act_le L I.1.legal ⟨id, (by intro _ e; cases e), (by intro _ _ _ e; cases e)⟩ C n _ (fun R ω t _ _ ⟨_, _, _, e⟩ => ?_)
    fun R ω t _ _ ⟨_, _, _, e⟩ => ?_
  all_goals obtain ⟨_, _, _, e, _⟩ := step_pass e; cases e

theorem run_par {h : VH} {g : G2} (B : Base E cap k j h g) {n : Nat} {R ω t fx} (hr : g.s.runs[n]? = some (R, ω, t, fx)) :
    h.pars[n]? = some R := by rw [← B.pars, List.getElem?_map, hr]; rfl

theorem pass_once {R : Par} {ω t i x o cs f} (e : (R.step ω t (.reply i x)).1 = .pass o cs f) (a : R.stop i ≤ (t.tr i).length) : False := by
  unfold Par.step at e
  dsimp only at e
  split at e
  · cases e
  · rw [if_pos (.inr a)] at e; cases e

theorem rr_reply (n i x) : StepB E cap k j (.reply n i x) := by
  intro ⟨h, ⟨gs, w, d, xk, lt⟩⟩ ⟨s, ps⟩ τ f f' I L _ C
  have e : gs = coreOf s := L.core
  subst e
  rw [ex_coreF]
  unfold sim core2
  rw [if_neg (sim_live L.out)]
  dsimp only
  rw [ex_ofD]
  have B : Base E cap k j h ⟨coreOf s, w, d, xk, lt⟩ := I.1
  refine act_le L B.legal ⟨id, (by intro _ e; cases e), (by intro _ _ _ e; cases e)⟩ C n _ (fun R ω t hr c _ => ?_)
    fun R ω t fx hr ⟨_, _, _, e⟩ cs p => ?_
  rotate_left
  · have a := ((B.pass n R ω t fx hr i cs).1 p).2.2.1
    exact pass_once e (Nat.le_of_eq a.symm)
  have np : ¬ ∃ i cs, h.Passed n i cs := fun p => by
    have := ((B.fix n R ω t none hr).2.1 c).2 p; cases this
  refine ⟨fun i w v hf => np ⟨i, formed_passed B.legal hf⟩, fun cj => ?_, fun r hr => ?_, fun cb cl => ?_, fun cb o cs f => ?_⟩
  · refine List.eq_nil_iff_forall_not_mem.2 fun m hm => ?_
    obtain ⟨n0, c1, _⟩ := (B.lin m).1 hm
    have : j < (VH.firsts h .keygen).length := (List.getElem?_eq_some_iff.1 c1).1
    have nk : s.nk = (VH.firsts h .keygen).length := B.nk
    omega
  · exact B.ok _ (B.pars ▸ List.mem_map_of_mem hr)
  · obtain ⟨k', c'⟩ := bat_key I cl (run_par B hr) cb
    obtain ⟨y, e1, -⟩ := key_te I L c'
    exact ⟨by rw [e1]; rfl, nk_of_lin B cl⟩
  · rw [blocks_cons_new B.legal (n := n) rfl (run_par B hr) cb np]
    exact Nat.le_refl _

theorem rr_join (n i l kn src) : StepB E cap k j (.join n i l kn src) := by
  intro ⟨h, ⟨gs, w, d, xk, lt⟩⟩ ⟨s, ps⟩ τ f f' I L hl C
  have e : gs = coreOf s := L.core
  subst e
  have B : Base E cap k j h ⟨coreOf s, w, d, xk, lt⟩ := I.1
  obtain ⟨R, hR, hi, hC, hj, _⟩ := hl.2.2.2
  have np : ¬ ∃ i cs, h.Passed n i cs := by
    rintro ⟨i', cs, p⟩
    have hrun : ((coreOf s).runs.map (·.1))[n]? = some R := (B.pars ▸ hR :)
    rw [List.getElem?_map] at hrun
    obtain ⟨⟨R', ω, t, fx⟩, hr, eR⟩ := Option.map_eq_some_iff.1 hrun
    have eR : R' = R := eR
    subst eR
    obtain ⟨_, a2, a3, _⟩ := (B.pass n _ ω t fx hr i' cs).1 p
    have := ((B.eng n _ ω t fx hr).all i' a2.2 (by have := stop_ge R' i'; omega) i (mem_hon.2 ⟨hi, hC⟩)).1
    obtain ⟨src', hs⟩ := ((B.join n _ ω t fx hr i).1).1 this
    exact hj src' hs
  have sub : ∀ m, m ∈ (joinS s n i src).lin → m = n ∨ m ∈ s.lin := fun m hm => by
    unfold joinS at hm; dsimp only at hm; split at hm
    · exact List.mem_cons.1 hm
    · exact .inr hm
  have sup : ∀ m ∈ s.lin, m ∈ (joinS s n i src).lin := fun m hm => by
    unfold joinS; dsimp only; split
    · exact List.mem_cons_of_mem _ hm
    · exact hm
  have L' : LinkB E cap k j (h, ⟨coreOf (joinS s n i src), w, d, xk, lt⟩) (joinS s n i src, ps) τ := by
    refine neutral L rfl L.out L.live (Ext.refl _) (fun _ _ a => .inl a) (fun _ _ _ _ => Iff.rfl) (fun _ a => a) (Nat.le_refl _)
      ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl L.kr
      (.inr ⟨rfl, rfl⟩) sup (fun m hm => ?_) (fun m R' x => ⟨fun ⟨a, b, ω, t, c⟩ => ⟨?_, b, ω, t, c⟩, fun ⟨a, b⟩ => ⟨sup m a, b⟩⟩)
      (fun m _ _ _ => ⟨rfl, rfl, rfl, rfl, fun i' cs p => ⟨rfl, ?_⟩⟩) rfl
    · rcases sub m hm with rfl | a
      · exact .inr fun i w v hf => np ⟨i, formed_passed B.legal hf⟩
      · exact .inl a
    · rcases sub m a with rfl | a
      · exact absurd (((B.fix m R' ω t _ c).2.1 (by rw [b]; decide)).1 rfl) np
      · exact a
    · show upd2 s.v.key n i _ m i' = s.v.key m i'
      unfold upd2; rw [upd_off]
      rintro rfl; exact np ⟨i', cs, p⟩
  rw [ex_coreF]
  unfold sim core2
  rw [if_neg (sim_live L.out)]
  dsimp only
  rw [ex_ofD]
  refine act_le L' B.legal ⟨id, (by intro _ e; cases e), (by intro _ _ _ e; cases e)⟩ C n _ (fun R ω t _ _ ⟨_, _, _, e⟩ => ?_)
    fun R ω t _ _ ⟨_, _, _, e⟩ => ?_
  all_goals obtain ⟨_, _, _, e, _⟩ := step_pass e; cases e

end E2E.PB.Rr
