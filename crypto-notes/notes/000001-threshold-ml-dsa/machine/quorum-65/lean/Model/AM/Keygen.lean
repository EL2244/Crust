import Model.AM.KMove
set_option linter.unusedSectionVars false
namespace E2E.AD.MK
open Lean.Grind MM MM.Pg Fields Classical E2E.PE
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] keygen keygenShape Sig.sumTo tab

theorem mu_false {p : Nat} [FermatPrime p] (R : Par) (i : Id) (y : Zp p) : mu R i false y = - mu R i true y := by
  simp only [mu, if_true, Bool.false_eq_true, if_false]; grind
theorem wide_mv (R : Par) (t : RunSt) (x : Fix) (i : Id) (Δ : Sec) (σ : Bool) (ω : Om) (j : Id) :
    Par.wide (R.viewAt (mvK R t x i Δ σ ω) t j) = Par.wide (R.viewAt ω t (swK R.i0 (R.addC i).i0 j)) := rfl

section
variable {R : Par} {i : Id} {t : RunSt} {x : Fix} (h : R.Ok) (h' : (R.addC i).Ok) (C : CoreM R i t x.cs) (Δ : Sec)
include h' in
theorem k_mem : (R.addC i).i0 ∈ R.hon R.S := by
  have m := mem_hon.1 (i0_mem h')
  refine mem_hon.2 ⟨m.1, ?_⟩
  have := m.2
  simp only [Par.addC, upd] at this
  split at this
  · cases this
  · exact this
include h in
theorem wsum_S {p : Nat} [FermatPrime p] {g : Id → Zp p} (e : lsum (R.hon R.D) (fun j => R.wt placePt j * g j) = 0) (c : Zp p) :
    lsum (R.hon R.S) (fun j => R.wt placePt j * (c * g j)) = 0 := by
  rw [lsum_subset (honS_nodup h) (honD_nodup h) (fun j hj => mem_hon.2 ⟨D_sub h (mem_hon.1 hj).1, (mem_hon.1 hj).2⟩)
    fun j hj hj' => by
      have : j ∉ R.D := fun y => hj' (mem_hon.2 ⟨y, (mem_hon.1 hj).2⟩)
      simp only [Par.wt, this, if_false]; grind,
    lsum_congr (g := fun j => c * (R.wt placePt j * g j)) fun j _ => by grind, lsum_mul_left, e]
  grind
include h h' C
theorem lateP_sum (σ : Bool) (ω : Om) (n : Nat) : lsum (R.hon R.S) (lateP R t x i Δ σ ω n) = 0 := by
  unfold lateP
  rw [lsum_add, lsum_add, lsum_neg, wsum_S h (C.wsumP σ),
    lsum_swK (honS_nodup h) (i0_mem h) (k_mem h') fun j => ((Par.wide (R.viewAt ω t j) n : Int) : FP), lsum_mul_left, lsum_sub,
    lsum_single (honS_nodup h) (i0_mem h) fun _ _ y => if_neg y, lsum_single (honS_nodup h) (k_mem h') fun _ _ y => if_neg y,
    if_pos rfl, if_pos rfl]
  grind
theorem lateQ_sum (σ : Bool) (ω : Om) (n : Nat) : lsum (R.hon R.S) (lateQ R t i Δ σ ω n) = 0 := by
  unfold lateQ
  have e := lsum_swK (honS_nodup h) (i0_mem h) (k_mem h') fun j => ((Par.wide (R.viewAt ω t j) n : Int) : Fq)
  rw [lsum_sub] at e
  rw [lsum_add, wsum_S h (C.wsumQ σ), lsum_sub]
  grind
omit h h' in
theorem amtK_quiet (σ : Bool) (ω : Om) : Quiet R.C (amtK R t x i Δ σ ω).p ∧ Quiet R.C (amtK R t x i Δ σ ω).q :=
  ⟨(C.quiet _ _ _ _).1.add (lateS_quiet _ _), (C.quiet _ _ _ _).2.add (lateS_quiet _ _)⟩
omit h h' C in
theorem near_mv (σ : Bool) (ω : Om) : Near (mvK R t x i Δ σ ω) (tr (coreAmt R t x.cs i σ (dK Δ) Δ.q ω) ω) := fun y _ hl => by
  simp only [mvK, tr, trF, amtK, swOm, lateS_off _ _ hl]
  constructor <;> grind
theorem pad_mv (σ : Bool) (ω : Om) {j : Id} (hj : j ∈ R.hon R.S) {n : Nat} (hn : n < 2902) :
    padAt (R.viewAt (mvK R t x i Δ σ ω) t j).s.p .late R.S j n = padAt (R.viewAt ω t j).s.p .late R.S j n + lateP R t x i Δ σ ω n j ∧
    padAt (R.viewAt (mvK R t x i Δ σ ω) t j).s.q .late R.S j n = padAt (R.viewAt ω t j).s.q .late R.S j n + lateQ R t i Δ σ ω n j := by
  have v := view_tr (amtK_quiet C Δ σ ω).1 (amtK_quiet C Δ σ ω).2 (swOm R.i0 (R.addC i).i0 ω) j
    ((t.join j).getD ⟨fun _ => false, ⟨fun _ _ _ _ => 0, fun _ _ _ _ => 0⟩, .nil⟩)
  have f := fun a b => C.far σ (dK Δ) Δ.q ω .late a b n (.inr rfl)
  have e1 : (fun a b => (amtK R t x i Δ σ ω).p .late a b n) = star (R.hon R.S) (lateP R t x i Δ σ ω n) := by
    funext a b; simp only [amtK, (f a b).1, lateS, hn, and_self, if_true]; grind
  have e2 : (fun a b => (amtK R t x i Δ σ ω).q .late a b n) = star (R.hon R.S) (lateQ R t i Δ σ ω n) := by
    funext a b; simp only [amtK, (f a b).2, lateS, hn, and_self, if_true]; grind
  have a := padAt_sh v.1 (l := .late) trivial R.S n
  have b := padAt_sh v.2.1 (l := .late) trivial R.S n
  rw [e1, star_hon_spec R (S_nodup h) (lateP_sum h h' C Δ σ ω n) j hj] at a
  rw [e2, star_hon_spec R (S_nodup h) (lateQ_sum h h' C Δ σ ω n) j hj] at b
  exact ⟨a, b⟩
omit h h' in
theorem mv_mv (ω : Om) : mvK R t x i Δ true (mvK R t x i Δ false ω) = ω := by
  have c := C.cancel _ _ _ _ (near_mv (x := x) Δ false ω)
  have e : swOm R.i0 (R.addC i).i0 (mvK R t x i Δ false ω) =
      tr (amtK R t x i Δ false ω) (swOm R.i0 (R.addC i).i0 (swOm R.i0 (R.addC i).i0 ω)) := rfl
  rw [swOm_swOm] at e
  show tr _ (swOm _ _ _) = ω
  rw [e]
  refine tr_cancel (fun l a b n => ?_) (fun l a b n => ?_) ω
  · have y : lateS R (lateP R t x i Δ false ω) l a b n + lateS R (lateP R t x i Δ true (mvK R t x i Δ false ω)) l a b n = 0 := by
      unfold lateS; split
      · refine star_cancel _ (fun j _ => ?_) a b
        simp only [lateP, wide_mv, swK_swK, mu_false, sgn, if_true, Bool.false_eq_true, if_false]; grind
      · grind
    have := (c l a b n).1
    simp only [amtK]; grind
  · have y : lateS R (lateQ R t i Δ false ω) l a b n + lateS R (lateQ R t i Δ true (mvK R t x i Δ false ω)) l a b n = 0 := by
      unfold lateS; split
      · refine star_cancel _ (fun j _ => ?_) a b
        simp only [lateQ, wide_mv, swK_swK, mu_false]; grind
      · grind
    have := (c l a b n).2
    simp only [amtK]; grind
omit C in
theorem swK_cor {j : Id} (hj : R.C j = true) : swK R.i0 (R.addC i).i0 j = j := by
  have a := (mem_hon.1 (i0_mem h)).2; have b := (mem_hon.1 (k_mem h')).2
  unfold swK
  rw [if_neg (fun e => by rw [e, a] at hj; cases hj), if_neg fun e => by rw [e, b] at hj; cases hj]
theorem wiped_mv (ω : Om) (w : wipe R.C ω = ω) : wipe R.C (mvK R t x i Δ false ω) = mvK R t x i Δ false ω := by
  have q := amtK_quiet C Δ false ω
  have w1 := fun y => congrFun (congrArg (fun z : Om => z.1) w) y
  have w2 := fun y => congrFun (congrArg (fun z : Om => z.2.1) w) y
  have w3 := fun y => congrFun (congrArg (fun z : Om => z.2.2) w) y
  simp only [wipe] at w1 w2 w3
  refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => ?_) (funext fun y => ?_))
  · simp only [wipe]; split
    · rename_i c
      have := w1 y; rw [if_pos c] at this
      have z := q.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.val (by simp only [Bool.or_eq_true] at c; exact c.imp id .inl)
      simp only [mvK, tr, trF, swOm, z, ← this]; grind
    · rfl
  · simp only [wipe]; split
    · rename_i c
      have := w2 y; rw [if_pos c] at this
      have z := q.2 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.val (by simp only [Bool.or_eq_true] at c; exact c.imp id .inl)
      simp only [mvK, tr, trF, swOm, z, ← this]; grind
    · rfl
  · simp only [wipe]; split
    · rename_i c
      have := w3 y; rw [if_pos c] at this
      simp only [mvK, tr, swOm, swK_cor h h' c]; exact this
    · rfl
omit h h' C in
theorem firstOf_eq (hk : R.kind = .keygen) (ω : Om) (a j : Id) : firstOf R ω t a x j =
    ⟨tab 2902 fun n => R.wt ptP j * (R.outAt ω t x.cs j).p (idxK n) - ((Par.wide (R.viewAt ω t j) n : Int) : FP) +
        padAt (R.viewAt ω t j).s.p .late R.S j n + if j = a then x.lead n else 0,
     tab 2902 fun n => ((Par.wide (R.viewAt ω t j) n : Int) : Fq) - R.wt ptQ j * (R.outAt ω t x.cs j).q n +
        padAt (R.viewAt ω t j).s.q .late R.S j n⟩ := by
  unfold firstOf
  generalize R.viewAt ω t j = v
  generalize R.outAt ω t x.cs j = o
  have e : R.conv v j o = ⟨tab 2902 fun n => R.wt ptP j * o.p (idxK n) - ((Par.wide v n : Int) : FP) + padAt v.s.p .late R.S j n,
      tab 2902 fun n => ((Par.wide v n : Int) : Fq) - R.wt ptQ j * o.q n + padAt v.s.q .late R.S j n⟩ := by
    unfold Par.conv; rw [if_pos hk, addPad_tab, addPad_tab]; rfl
  simp only [e]
  by_cases c : j = a
  · simp only [if_pos c, zipIdx_tab]
  · simp only [if_neg c, Semiring.add_zero]
attribute [local irreducible] Par.wide Par.outAt Par.viewAt mvK padAt Par.wt mu
theorem first_mv (hk : R.kind = .keygen) (ω : Om) {j : Id} (hj : j ∈ R.hon R.S)
    (mp : ∀ m, (R.outAt ω t x.cs j).p m = (R.outAt (mvK R t x i Δ false ω) t x.cs j).p m + Δ.p m * mu R i true (ptP j))
    (mq : ∀ m, (R.outAt ω t x.cs j).q m = (R.outAt (mvK R t x i Δ false ω) t x.cs j).q m + Δ.q m * mu R i true (ptQ j)) :
    firstOf R (mvK R t x i Δ false ω) t R.i0 x j = firstOf R ω t (R.addC i).i0 x j := by
  have pd := fun n (hn : n < 2902) => pad_mv h h' C Δ false ω hj hn
  rw [firstOf_eq hk, firstOf_eq hk, wide_mv]
  refine congr (congrArg Vec.mk (tab_congr fun n hn => ?_)) (tab_congr fun n hn => ?_)
  · rw [(pd n hn).1, mp, lateP, mu_false, sgn, if_neg Bool.false_ne_true]
    grind
  · rw [(pd n hn).2, mq, lateQ, mu_false]
    grind
end
theorem mAt_mu (Δ : Sec) (R : Par) (i j : Id) : (∀ m, (mAt Δ R i j).p m = Δ.p m * mu R i true (ptP j)) ∧
    ∀ m, (mAt Δ R i j).q m = Δ.q m * mu R i true (ptQ j) := by
  constructor <;> intro m <;> simp only [mAt, Sec.sub, Sec.at, mu, if_true] <;> grind

theorem specK_of (C : StCoreM) : SpecKB (fun R => R.kind = .keygen) XK := fun R i t x hh ω' h h' ho hk st cons supp => by
  have k' : R.kind ≠ .reshare := by rw [hk]; decide
  have nb : ¬ R.kind = .batch := by rw [hk]; decide
  have np : ¬ R.pk := npk_of nb
  haveI : Plain R := ⟨nb⟩
  have G := C R i t x.cs h h' ho k' np (by unfold StructKB at st; rwa [if_neg np] at st)
  have N := near_mv (R := R) (i := i) (t := t) (x := x) (x.mv.add hh) false ω'
  have out : ∀ j ∈ R.hon R.S, R.outAt ω' t x.cs j =
      (R.outAt (mvK R t x i (x.mv.add hh) false ω') t x.cs j).add (mAt (x.mv.add hh) R i j) := fun j hj => by
    have := G.out _ _ _ _ N j hj
    rwa [linOut_K hk G supp] at this
  refine ⟨mvK R t x i (x.mv.add hh) false ω', mv_mv G _ ω', wiped_mv h h' G _ ω', fun j hj r hr => ?_, out,
    fun j hj => first_mv h h' G _ hk ω' hj (fun m => by rw [out j hj, ← (mAt_mu _ R i j).1]; rfl)
      fun m => by rw [out j hj, ← (mAt_mu _ R i j).2]; rfl, fun _ => ?_, fun a => ?_, fun a => ?_, fun j _ J => ?_, fun b => absurd b nb⟩
  · rw [places_eq h k'] at hj
    rw [send_eq k', send_eq k']
    obtain ⟨a, b, c, d⟩ := G.send _ _ _ _ _ cons N j hj r hr
    have e := send_rest hk (R.viewAt (mvK R t x i (x.mv.add hh) false ω') t j) j ((t.tr j).take r)
    have e' := send_rest hk (R.viewAt ω' t j) j ((t.tr j).take r)
    have gv := (sendKB_give R (R.viewAt (mvK R t x i (x.mv.add hh) false ω') t j) j ((t.tr j).take r)).trans
      (sendKB_give R (R.viewAt ω' t j) j ((t.tr j).take r)).symm
    have lk : ∀ v, (R.sendKB v j ((t.tr j).take r)).encResps = [] := fun v => by
      unfold Par.sendKB Par.dealMsg; simp only [apply_ite Msg.encResps, ite_self]
    have lk := (lk (R.viewAt (mvK R t x i (x.mv.add hh) false ω') t j)).trans (lk (R.viewAt ω' t j)).symm
    generalize R.sendKB (R.viewAt (mvK R t x i (x.mv.add hh) false ω') t j) j ((t.tr j).take r) = m' at *
    generalize R.sendKB (R.viewAt ω' t j) j ((t.tr j).take r) = m at *
    obtain ⟨_, _, _, _, _, _, _, _⟩ := m; obtain ⟨_, _, _, _, _, _, _, _⟩ := m'
    simp only at a b c d e e' gv lk
    rw [a, b, c, d, e.1, e.2, e'.1, e'.2, gv, lk]
  · rw [wide_mv, swK, if_pos rfl]
  · funext n; unfold xkOf; rw [if_neg fun y => nb y.1, if_neg fun y => nb y.1]
  · funext n; unfold ykOf; rw [if_neg fun y => nb y.1, if_neg fun y => nb y.1]
  · rw [send_eq k', send_eq k']
    exact G.peek _ _ _ _ _ N j J

end E2E.AD.MK
