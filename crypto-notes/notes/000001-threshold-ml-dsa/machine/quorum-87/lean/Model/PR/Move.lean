import Model.PR.Peers
namespace E2E.PR
open Lean.Grind MM Fields Classical Skel
set_option linter.unusedSectionVars false
attribute [local irreducible] Par.Form Par.test Par.send Par.out XP' XQ' Par.step

theorem view_p (C ω i J) : (view C ω i J).s.p = mix C J.link (altOf J.known i) i ω.1 J.known.p := rfl
theorem view_q (C ω i J) : (view C ω i J).s.q = mix C J.link (altOf J.known i) i ω.2.1 J.known.q := rfl
attribute [local irreducible] view
/-- A translation of the streams. -/
def tr (a : Ix → FP) (b : Ix → Fq) (ω : Om) : Om := (fun x => ω.1 x + a x, fun x => ω.2.1 x + b x, ω.2.2)
theorem tr_inj (a b) {ω ω' : Om} (h : tr a b ω = tr a b ω') : ω = ω' :=
  Prod.ext (translate_inj a _ _ (congrArg (·.1) h))
    (Prod.ext (translate_inj b _ _ (congrArg (·.2.1) h)) (congrArg (·.2.2) h))

noncomputable def gP (R : Par) (T : RunSt) : EP' :=
  if h : ∃ i, 4 ≤ (T.tr i).length then R.coinP' ((T.tr (choose h)).getD 3 .nil).com else 0
noncomputable def gQ (R : Par) (T : RunSt) : EQ' :=
  if h : ∃ i, 4 ≤ (T.tr i).length then R.coinQ' ((T.tr (choose h)).getD 3 .nil).com else 0
noncomputable def mvK (R : Par) (T : RunSt) : Om → Om :=
  tr (dlt R ptP (muK R ptP XP' 3968 16 (R.kappa T).p (gP R T)) (pdK R ptP XP' 3968 16 (R.kappa T).p (gP R T)))
    (dlt R ptQ (muK R ptQ XQ' 1792 32 (R.kappa T).q (gQ R T)) (pdK R ptQ XQ' 1792 32 (R.kappa T).q (gQ R T)))

variable {R : Par} {ω : Om} (hR : R.Ok) (hk : R.kind = .reshare)
include hR hk
theorem deal_move {μ μ'} (h : Adm R ptP μ) (h' : Adm R ptQ μ') (pd pd') {i : Id} (hi : i ∈ R.hon R.S) (J : Join) :
    R.dealMsg (view R.C (tr (dlt R ptP μ pd) (dlt R ptQ μ' pd') ω) i J) i = R.dealMsg (view R.C ω i J) i := by
  have c : ∀ b, R.cntP b ≤ 2 ^ 22 ∧ R.cntQ b ≤ 2 ^ 22 := fun b => by cases b <;> simp [Par.cntP, Par.cntQ, hk]
  simp only [Par.dealMsg, view_p, view_q, tr, piece_move hR hk (ptsP hR hk) h pd _ _ hi _ (c _).1,
    piece_move hR hk (ptsQ hR hk) h' pd' _ _ hi _ (c _).2]

theorem coin_fixed {u T : RunSt} (hT : Inv R ω T) (hE : Grows u T) {i : Id} (h : (u.tr i).length = 4) :
    R.coinP' ((u.tr i).getD 3 .nil).com = gP R T ∧ R.coinQ' ((u.tr i).getD 3 .nil).com = gQ R T := by
  have h4 : 4 ≤ (T.tr i).length := h ▸ hE.len i
  have ex : ∃ i, 4 ≤ (T.tr i).length := ⟨i, h4⟩
  have e : (u.tr i).getD 3 .nil = (T.tr i).getD 3 .nil := by
    obtain ⟨r, e⟩ := hE.tr i
    rw [e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  unfold gP gQ; rw [dif_pos ex, dif_pos ex, e]
  exact coin_agree hR hk hT h4 (choose_spec ex)

theorem send_K {u T : RunSt} (hI : Inv R ω u) (hT : Inv R ω T) (hE : Grows u T) {i J} (hJ : u.join i = some J) {key : Vec}
    (hkey : 2 ≤ (u.tr i).length →
      (∀ m, m < 3968 → key.p.getD m 0 = J.key.p.getD m 0 - (R.kappa T).p m * ell ptP R.cOld (ptP i)) ∧
      ∀ m, m < 1792 → key.q.getD m 0 = J.key.q.getD m 0 - (R.kappa T).q m * ell ptQ R.cOld (ptQ i)) :
    R.send (view R.C (mvK R T ω) i J) key i (u.tr i) = R.send (view R.C ω i J) J.key i (u.tr i) := by
  obtain ⟨h1, h2⟩ := hI.jn i J hJ
  refine send_congr hk (fun _ hi => deal_move hR hk (adm_K _ _ hR hk) (adm_K _ _ hR hk) _ _ (mem_hon.2 ⟨hi, h2⟩) J)
    (fun hl hi => ?_) (fun _ hi => ?_) fun hl => ?_ <;> simp only [view_p, view_q, mvK, tr]
  · exact ⟨fun m hm => term_K _ _ hR hk (ptsP hR hk) _ _ _ dimP (by decide) (mem_hon.2 ⟨hi, h2⟩) (hkey (by omega)).1 hm,
      fun m hm => term_K _ _ hR hk (ptsQ hR hk) _ _ _ dimQ (by decide) (mem_hon.2 ⟨hi, h2⟩) (hkey (by omega)).2 hm⟩
  · exact ⟨fun m hm => coin_K _ _ hR hk (ptsP hR hk) _ _ _ dimP (by decide) (mem_hon.2 ⟨hi, h2⟩) hm,
      fun m hm => coin_K _ _ hR hk (ptsQ hR hk) _ _ _ dimQ (by decide) (mem_hon.2 ⟨hi, h2⟩) hm⟩
  · rw [(coin_fixed hR hk hT hE hl).1, (coin_fixed hR hk hT hE hl).2]
    exact ⟨row_K _ _ hR hk (ptsP hR hk) _ _ _ dimP (by decide) (mem_hon.2 ⟨h1, h2⟩) fun _ => (hkey (by omega)).1,
      row_K _ _ hR hk (ptsQ hR hk) _ _ _ dimQ (by decide) (mem_hon.2 ⟨h1, h2⟩) fun _ => (hkey (by omega)).2⟩

omit hR hk in
theorem zk_spec {t : RunSt} {i J} (hJ : t.join i = some J) :
    (∀ m, m < 3968 → (zk R t i).p.getD m 0 = J.key.p.getD m 0 - (R.kappa t).p m * ell ptP R.cOld (ptP i)) ∧
    ∀ m, m < 1792 → (zk R t i).q.getD m 0 = J.key.q.getD m 0 - (R.kappa t).q m * ell ptQ R.cOld (ptQ i) := by
  constructor <;> intro m hm <;>
    simp only [zk, Sec.vec, tab_getD, if_pos hm, Sec.sub, Sec.at, Par.keyAt, hJ, Option.map_some, Option.getD_some, Vec.sec]

theorem step_K {t T : RunSt} (hI : Inv R ω t) (hT : Inv R ω T) (x : RunIn) (hE : Grows (R.step ω t x).2 T) :
    R.step (mvK R T ω) (Par.rekey t (zk R t)) x = (setOut (R.step ω t x).1
      (R.out (R.viewAt (mvK R T ω) (R.step ω t x).2 (Par.actor x)) (Par.actor x) ((R.step ω t x).2.tr (Par.actor x))),
      keysOn t (zk R t) (R.step ω t x).2) := by
  have hE0 := (step_ext hk hI x).trans hE
  refine step_congr hk t _ x (fun J hJ _ => send_K hR hk hI hT hE0 hJ fun h => ?_)
    (fun J hJ => send_K hR hk (step_inv hk hI x) hT hE hJ fun h => ?_)
    fun i hi J => deal_move hR hk (adm_K _ _ hR hk) (adm_K _ _ hR hk) _ _ hi J
  · rw [← kappa_congr fun j hj => join_fixed hk hI hE0 h j (hon_places hj)]; exact zk_spec hJ
  · have e := step_join (ω := ω) hk t x (by omega)
    rw [← kappa_congr fun j hj => join_fixed hk (step_inv hk hI x) hE h j (hon_places hj),
      ← kappa_congr (t := t) fun j _ => by rw [e]]
    exact zk_spec (e ▸ hJ)

theorem mask_mv (T u : RunSt) {j : Id} (hj : j ∈ R.hon R.N) :
    (∀ m, m < 3968 → shP R (mvK R T ω) u j (.inr m) = shP R ω u j (.inr m) - (R.kappa T).p m * ell ptP R.cNew (ptP j)) ∧
    ∀ m, m < 1792 → shQ R (mvK R T ω) u j (.inr m) = shQ R ω u j (.inr m) - (R.kappa T).q m * ell ptQ R.cNew (ptQ j) := by
  simp only [shP, shQ, Par.viewAt, view_p, view_q, mvK, tr]
  exact ⟨fun m hm => mask_K _ _ hR hk (ptsP hR hk) _ _ _ dimP (by decide) hj hm,
    fun m hm => mask_K _ _ hR hk (ptsQ hR hk) _ _ _ dimQ (by decide) hj hm⟩
omit hR hk in
theorem viewAt_keys (ω' : Om) (t g u j) : R.viewAt ω' (keysOn t g u) j = R.viewAt ω' u j := by
  unfold Par.viewAt keysOn; dsimp only
  cases u.join j with
  | none => rfl
  | some J => exact view_key _ _ _ J _
omit hR hk in
theorem fit_ell {F : Type} [Field F] {pt : Id → F} (hz : ∀ c, pt c ≠ 0) {C H : List Id} {f : Nat} (hl : C.length ≤ f) (a : F) :
    Fit pt f H (fun j => a * ell pt C (pt j)) a :=
  ⟨fun x => a * ell pt C x, ((ell_isPoly pt C).smul a).mono (by omega), fun _ _ => rfl, by
    show a * ell pt C 0 = a; rw [ell_zero fun c _ => hz c]; grind⟩

theorem stepZ_eq {t T : RunSt} (hI : Inv R ω t) (hT : Inv R ω T) (x : RunIn) (hE : Grows (R.step ω t x).2 T) :
    (mZ R).step (mvK R T ω) t x = R.step ω t x ∧ (badZ R (mvK R T ω) t x → badR R ω t x) := by
  have h := step_K hR hk hI hT x hE
  have hX := step_ext hk hI x
  have pass : ∀ {o cs f}, (R.step ω t x).1 = .pass o cs f → R.kappa t = R.kappa T ∧ Par.actor x ∈ R.hon R.N ∧
      o = R.outAt ω (R.step ω t x).2 cs (Par.actor x) := fun {o cs f} e => by
    obtain ⟨i, y, J, rfl, hJ, hi, hl, e1, e2, _, e4⟩ := pass_case hk e
    obtain ⟨h1, h2⟩ := hI.jn i J hJ
    refine ⟨kappa_congr fun j hj => join_fixed hk hI (hX.trans hE) (i := i) (by omega) j (hon_places hj),
      mem_hon.2 ⟨(List.mem_append.1 h1).resolve_left hi, h2⟩, ?_⟩
    rw [← out_eq hk, e4]; simp only [Par.actor]; rw [e1, viewAt_eq (e2 ▸ hJ)]
  refine ⟨?_, ?_⟩
  · show (addOut _ _, Par.rekey _ _) = _
    rw [h]
    refine Prod.ext ?_ ?_
    · cases e : (R.step ω t x).1 with
      | pass o cs f =>
        obtain ⟨e1, e2, e3⟩ := pass e
        have hm := mask_mv (ω := ω) hR hk T (R.step ω t x).2 e2
        simp only [setOut, addOut]
        rw [out_eq hk _ cs, e3, outAt_eq hk, outAt_eq hk, e1]
        simp only [Sec.add, Sec.at]
        congr 2 <;> funext n
        · by_cases c : n < 3968
          · simp only [if_pos c, hm.1 n c]; grind
          · simp only [if_neg c, kappa_p T c]; grind
        · by_cases c : n < 1792
          · simp only [if_pos c, hm.2 n c]; grind
          · simp only [if_neg c, kappa_q T c]; grind
      | _ => rfl
    · simp only [Par.rekey, keysOn]
      congr 1; funext j
      cases e : t.join j with
      | none => cases (R.step ω t x).2.join j <;> rfl
      | some J => rw [hX.jn j J e]; rfl
  · rintro ⟨o, cs, f, e, h1, h2⟩
    rw [h] at e h2
    cases e' : (R.step ω t x).1 with
    | pass o' cs' f' =>
      rw [e'] at e; simp only [setOut] at e; cases e
      refine ⟨o', cs, f, e', h1, fun hf => h2 ⟨fun n => ?_, fun n => ?_⟩⟩
      · rw [(pass e').1] at hf
        have := (hf.1 n).sub (fit_ell (ptsP hR hk).ne (hR.N_ok hk).2.2.2.2 ((R.kappa T).p n))
        rw [show (R.kappa T).p n - (R.kappa T).p n = Sec.zero.p n by simp only [Sec.zero]; grind] at this
        refine this.congr fun j hj => ?_
        have hm := (mask_mv (ω := ω) hR hk T (R.step ω t x).2 hj).1
        simp only [newSh_p hk, shP, viewAt_keys] at hm ⊢
        by_cases c : n < 3968
        · simp only [if_pos c]; erw [hm n c]; grind
        · simp only [if_neg c, kappa_p T c]; grind
      · rw [(pass e').1] at hf
        have := (hf.2 n).sub (fit_ell (ptsQ hR hk).ne (hR.N_ok hk).2.2.2.2 ((R.kappa T).q n))
        rw [show (R.kappa T).q n - (R.kappa T).q n = Sec.zero.q n by simp only [Sec.zero]; grind] at this
        refine this.congr fun j hj => ?_
        have hm := (mask_mv (ω := ω) hR hk T (R.step ω t x).2 hj).2
        simp only [newSh_q hk, shQ, viewAt_keys] at hm ⊢
        by_cases c : n < 1792
        · simp only [if_pos c]; erw [hm n c]; grind
        · simp only [if_neg c, kappa_q T c]; grind
    | _ => rw [e'] at e; cases e

theorem run_K (qs : List RunIn) {t T : RunSt} (hI : Inv R ω t) (hT : (mR R).after ω t qs = T) :
    (mZ R).ans (mvK R T ω) t qs = (mR R).ans ω t qs ∧ (mZ R).after (mvK R T ω) t qs = T ∧
    ((mZ R).Hit (badZ R) (mvK R T ω) t qs → (mR R).Hit (badR R) ω t qs) := by
  induction qs generalizing t with
  | nil => exact ⟨rfl, hT, fun h => absurd h (Mach.hit_nil _ _ _ _)⟩
  | cons q l ih =>
    have a := after_inv hk (step_inv hk hI q) l
    have hT' : (mR R).after ω (R.step ω t q).2 l = T := hT
    rw [hT'] at a
    obtain ⟨e, b⟩ := stepZ_eq hR hk hI a.1 q a.2
    obtain ⟨i1, i2, i3⟩ := ih (step_inv hk hI q) hT'
    refine ⟨?_, ?_, ?_⟩
    · simp only [Mach.ans, e, i1]; rfl
    · simp only [Mach.after, e, i2]
    · rw [Mach.hit_cons, Mach.hit_cons, e]; exact fun h => h.imp b i3

theorem move_close : SysClose 0 ((mR R).guard (badR R)) ((mZ R).guard (badZ R)) := by
  refine Mach.close_of_cnt _ _ _ _ fun qs as => cnt_le_of_inj (fun ω => mvK R ((mR R).after ω .init qs) ω) ?_ ?_
  · rintro ω ⟨h1, h2⟩
    obtain ⟨a, _, c⟩ := run_K hR hk qs (inv_init (ω := ω)) rfl
    exact ⟨a.trans h1, fun h => h2 (c h)⟩
  · intro ω ω' _ _ e
    have a := (run_K hR hk qs (inv_init (ω := ω)) rfl).2.1
    have b := (run_K hR hk qs (inv_init (ω := ω')) rfl).2.1
    rw [e, b] at a
    rw [← a] at e
    exact tr_inj _ _ e

end E2E.PR
