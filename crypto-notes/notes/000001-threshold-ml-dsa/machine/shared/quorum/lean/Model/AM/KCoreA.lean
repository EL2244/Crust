import Model.AM.KFill
set_option linter.unusedSectionVars false
namespace E2E.AD.MK
open Lean.Grind MM MM.Pg Fields Classical E2E.PE
attribute [local irreducible] keygen keygenShape Par.rounds Par.log Par.nsm Par.nP Par.nq Par.M2 Par.k

section Mu
variable {p : Nat} [FermatPrime p] {R : Par} {i : Id}
theorem cOld_sub {c : Id} (hc : c ∈ R.cOld) : c ∈ (R.addC i).cOld := by
  unfold Par.cOld at hc ⊢
  refine mem_cor.2 ⟨(mem_cor.1 hc).1, ?_⟩
  have := (mem_cor.1 hc).2
  show upd R.C i true c = true
  unfold upd; split <;> simp_all
theorem mu_poly (h : R.Ok) (h' : (R.addC i).Ok) (σ : Bool) : IsPoly (R.f + 1) (mu (p := p) R i σ) := by
  have a := h.S_cor
  have b : (R.addC i).cOld.length ≤ R.f := h'.S_cor
  exact (((ell_isPoly _ _).mono (by omega)).sub ((ell_isPoly _ _).mono (by omega))).smul _
theorem mu_cor (σ : Bool) {c : Id} (hc : c ∈ R.cOld) : mu (p := p) R i σ (placePt c) = 0 := by
  unfold mu; rw [ell_pt _ hc, ell_pt _ (cOld_sub hc)]; grind
theorem mu_zero (hp : 256 < p) (σ : Bool) : mu (p := p) R i σ 0 = 0 := by
  unfold mu; rw [ell_zero fun c _ => placePt_ne hp c, ell_zero fun c _ => placePt_ne hp c]; grind
theorem mu_opp (x : Zp p) : mu R i false x + mu R i true x = 0 := by
  unfold mu; simp only [Bool.false_eq_true, if_false, if_true]; grind
theorem wsum (h : R.Ok) (h' : (R.addC i).Ok) (hp : 256 < p) (σ : Bool) :
    lsum (R.hon R.D) (fun j => R.wt (placePt : Id → Zp p) j * mu R i σ (placePt j)) = 0 := by
  have := interp_poly (distinct_sub h hp (D_nodup h) (D_sub h)) (mu_poly (p := p) h h' σ) (by have := D_len h; omega) 0
  rw [mu_zero hp] at this
  unfold Par.hon
  rw [lsum_filter, lsum_congr (g := fun j => lag placePt R.D j 0 * mu R i σ (placePt j))]
  · exact this
  · intro j hj
    by_cases c : R.C j = true
    · rw [mu_cor σ (mem_cOld h (D_sub h hj) c)]; simp only [c, Bool.not_true, Bool.false_eq_true, if_false]; grind
    · have c' : R.C j = false := by simpa using c
      simp only [c', Bool.not_false, if_true, Par.wt, hj]
theorem dm_poly (h : R.Ok) (h' : (R.addC i).Ok) (In : Val → Prop) (D : Val → Zp p) (σ : Bool) (v : Val) :
    IsPoly (R.f + 1) (dm In D (mu R i σ) v) := by
  unfold dm; split
  · exact (mu_poly h h' σ).smul _
  · exact IsPoly.zero _
theorem dm_cor (In : Val → Prop) (D : Val → Zp p) (σ : Bool) (v : Val) {c : Id} (hc : c ∈ R.cOld) :
    dm In D (mu R i σ) v (placePt c) = 0 := by
  unfold dm; rw [mu_cor σ hc]; split <;> grind
theorem dm_neg (In : Val → Prop) (D : Val → Zp p) (v : Val) (x : Zp p) :
    dm In D (mu R i false) v x + dm In D (mu R i true) v x = 0 := by
  have := mu_opp (R := R) (i := i) x
  unfold dm; split <;> grind
theorem dealD_cancel {δ δ' : Val → Zp p → Zp p} (e : ∀ v x, δ v x + δ' v x = 0) (l : Lab) (a b : Id) (n : Nat) :
    dealD R δ l a b n + dealD R δ' l a b n = 0 := by
  have u : ∀ kept x, dU R δ kept n a x + dU R δ' kept n a x = 0 := fun kept x => by
    unfold dU; split
    · rw [← lsum_add]; exact lsum_eq_zero fun h0 _ => by have := e (valOf kept (R.wd * n + h0)) x; grind
    · grind
  unfold dealD; split
  · split
    · split
      · exact u _ _
      · grind
    · split
      · rename_i kept _; have := u kept (placePt b); grind
      · grind
    · grind
  · grind
end Mu

variable {R : Par} {i : Id} (h : R.Ok) (h' : (R.addC i).Ok) [Plain R] (hk : R.kind ≠ .reshare) {t : RunSt} {c0 : List Common}
include h h' hk in
theorem dm_adm {p : Nat} [FermatPrime p] (In : Val → Prop) (D : Val → Zp p) (σ : Bool) : Adm R (dm In D (mu R i σ)) :=
  fun kept n => ⟨by rw [deg_eq hk]; exact dm_poly h h' _ _ _ _, fun x hx hc => by
    have : x ∈ R.S := by rw [recv_eq hk] at hx; split at hx; exact hx; exact D_sub h hx
    exact dm_cor _ _ _ _ (mem_cOld h this hc)⟩
theorem showS_quiet (sh : Id → Val → FP) (δ : Val → FP → FP) : Quiet R.C (showS R c0 sh δ) := fun l a b n x => by
  cases l with
  | inl _ => rfl
  | inr y =>
    simp only [showS]; split
    · rename_i c
      exact star_hon R _ _ (by rcases x with x | x | x; exact .inl x; exact .inr x; omega)
    · rfl
variable (σ : Bool) (D0 : Nat → FP) (Q0 : Nat → Fq)
include h h' hk in
theorem core_quiet (ω : Om) : Quiet R.C (coreAmt R t c0 i σ D0 Q0 ω).p ∧ Quiet R.C (coreAmt R t c0 i σ D0 Q0 ω).q :=
  ⟨(dealD_quiet h (dm_adm h h' hk _ _ _)).add (showS_quiet _ _), dealD_quiet h (dm_adm h h' hk _ _ _)⟩
theorem core_far' (ω : Om) (l : Lab) (a b : Id) (n : Nat) (hl : l = .round ∨ l = .late) :
    (coreAmt R t c0 i σ D0 Q0 ω).p l a b n = 0 ∧ (coreAmt R t c0 i σ D0 Q0 ω).q l a b n = 0 := by
  rcases hl with rfl | rfl <;> simp only [coreAmt, Lab.round, Lab.late, dealD_pad, showS] <;>
    rw [if_neg (fun y => absurd y.1 (by decide))] <;> exact ⟨by grind, trivial⟩
variable {ω0 ω1 : Om} (N : Near ω1 (tr (coreAmt R t c0 i σ D0 Q0 ω0) ω0))
include h h' hk N
theorem view_core' (j : Id) :
    PE.Sh Mid j (coreAmt R t c0 i σ D0 Q0 ω0).p (R.viewAt ω0 t j).s.p (R.viewAt ω1 t j).s.p ∧
    PE.Sh Mid j (coreAmt R t c0 i σ D0 Q0 ω0).q (R.viewAt ω0 t j).s.q (R.viewAt ω1 t j).s.q := by
  obtain ⟨x, y, -⟩ := view_tr (C := R.C) (d := coreAmt R t c0 i σ D0 Q0 ω0) (core_quiet h h' hk σ D0 Q0 ω0).1
    (core_quiet h h' hk σ D0 Q0 ω0).2 ω0 j ((t.join j).getD ⟨fun _ => false, ⟨fun _ _ _ _ => 0, fun _ _ _ _ => 0⟩, .nil⟩)
  refine ⟨fun l hl a b n => Eq.trans ?_ (x l trivial a b n), fun l hl a b n => Eq.trans ?_ (y l trivial a b n)⟩
  · exact congrFun (congrFun (congrFun (mix_congr fun z hz => (N z (hz ▸ hl.1) (hz ▸ hl.2)).1) a) b) n
  · exact congrFun (congrFun (congrFun (mix_congr fun z hz => (N z (hz ▸ hl.1) (hz ▸ hl.2)).2) a) b) n
theorem view_deal' (j : Id) :
    PE.Sh IsDeal j (dealD R (dm (InP R) (fillP R c0 D0) (mu R i σ))) (R.viewAt ω0 t j).s.p (R.viewAt ω1 t j).s.p ∧
    PE.Sh IsDeal j (dealD R (dm (InQ R) (fillQ R c0 Q0) (mu R i σ))) (R.viewAt ω0 t j).s.q (R.viewAt ω1 t j).s.q := by
  obtain ⟨x, y⟩ := view_core' h h' hk σ D0 Q0 N j
  refine ⟨fun l hl a b n => ?_, fun l hl => y l hl.mid⟩
  rw [x l hl.mid]; obtain ⟨z, rfl⟩ := hl
  simp only [coreAmt, showS]; split <;> grind
theorem core_peek' : SamePeek R ω0 ω1 := fun j J => by
  have hP := (lt_P_q (Nat.le_refl 256)).1; have hQ := (lt_P_q (Nat.le_refl 256)).2
  obtain ⟨x, y, -⟩ := view_tr (C := R.C) (d := coreAmt R t c0 i σ D0 Q0 ω0) (core_quiet h h' hk σ D0 Q0 ω0).1
    (core_quiet h h' hk σ D0 Q0 ω0).2 ω0 j J
  have u : PE.Sh IsDeal j (dealD R (dm (InP R) (fillP R c0 D0) (mu R i σ))) (view R.C ω0 j J).s.p (view R.C ω1 j J).s.p :=
    fun l hl a b n => by
      refine Eq.trans (congrFun (congrFun (congrFun (mix_congr fun z hz => (N z (hz ▸ hl.mid.1) (hz ▸ hl.mid.2)).1) a) b) n) ?_
      refine (x l trivial a b n).trans ?_
      obtain ⟨z, rfl⟩ := hl
      simp only [coreAmt, showS]; split <;> grind
  have w : PE.Sh IsDeal j (dealD R (dm (InQ R) (fillQ R c0 Q0) (mu R i σ))) (view R.C ω0 j J).s.q (view R.C ω1 j J).s.q :=
    fun l hl a b n => Eq.trans (congrFun (congrFun (congrFun (mix_congr fun z hz => (N z (hz ▸ hl.mid.1) (hz ▸ hl.mid.2)).2) a) b) n)
      (y l trivial a b n)
  unfold Par.dealMsg
  simp only [piece_sh h hP (dm_adm h h' hk _ _ _) u _ (ndeal_small h hk _).1, piece_sh h hQ (dm_adm h h' hk _ _ _) w _ (ndeal_small h hk _).2]
theorem core_sh' :
    (∀ v, InP R v → ∀ j ∈ rcvH R v, shAtP R ω1 t j v = shAtP R ω0 t j v + fillP R c0 D0 v * mu R i σ (ptP j)) ∧
    ∀ v, InQ R v → ∀ j ∈ rcvH R v, shAtQ R ω1 t j v = shAtQ R ω0 t j v + fillQ R c0 Q0 v * mu R i σ (ptQ j) := by
  obtain ⟨-, -, s1, s2, s3, -⟩ := size_facts h
  refine ⟨fun v hv j hj => ?_, fun v hv j hj => ?_⟩
  · have x := (view_deal' h h' hk σ D0 Q0 N j).1
    cases v with
    | inl n => exact (share_sh h (lt_P_q (Nat.le_refl 256)).1 (dm_adm h h' hk _ _ _) x false _
        (by rw [recv_eq hk]; exact (mem_hon.1 hj).1) (div_small (n := n) h (by have : n < R.c1 := hv; omega))).trans (congrArg (HAdd.hAdd _) (if_pos hv))
    | inr n => exact (share_sh h (lt_P_q (Nat.le_refl 256)).1 (dm_adm h h' hk _ _ _) x true _
        (by rw [recv_eq hk]; exact (mem_hon.1 hj).1) (div_small (n := n) h (by have : n < R.nP + 12 := hv; omega))).trans (congrArg (HAdd.hAdd _) (if_pos hv))
  · have x := (view_deal' h h' hk σ D0 Q0 N j).2
    cases v with
    | inl n => exact (share_sh h (lt_P_q (Nat.le_refl 256)).2 (dm_adm h h' hk _ _ _) x false _
        (by rw [recv_eq hk]; exact (mem_hon.1 hj).1) (div_small (n := n) h (by have : n < 32 := hv; omega))).trans (congrArg (HAdd.hAdd _) (if_pos hv))
    | inr n => exact (share_sh h (lt_P_q (Nat.le_refl 256)).2 (dm_adm h h' hk _ _ _) x true _
        (by rw [recv_eq hk]; exact (mem_hon.1 hj).1) (div_small (n := n) h (by have : n < R.nq + 32 := hv; omega))).trans (congrArg (HAdd.hAdd _) (if_pos hv))

end E2E.AD.MK
