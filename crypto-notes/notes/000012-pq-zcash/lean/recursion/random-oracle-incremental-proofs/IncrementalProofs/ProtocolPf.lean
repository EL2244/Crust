import IncrementalProofs.QuerySplit
/-! The protocol Pf_j, its tightness and query form, from the root Batch. -/
open Classical
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Frag
variable {K : Type} [Field K] [Fintype K] {ε : ℝ}
section
variable {V V' I : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  {Cls : ∀ M : Type, (I → M) → Prop}
/-- the messages of SC are the line queries (q,i,θ) and the point query (0,θ) -/
theorem sc_fam {q : V → V'} (hq : Quad K q) : ∀ (m b : ℕ) (th : Ten K m) (U : I → (Fin m → Bool) → V),
    (∀ (n : Fin m) (θ : Ten K m) (x : I → Fin 3 → V'),
      (∀ i X, ev (x i) X = S q m (n+1) (U i) (Function.update θ n (ln X))) → Cls _ x) →
    (∀ θ : Ten K m, Cls V fun i => tsum' θ (U i)) →
    Fam Cls (fun a => ∃ θ, a = fun i => (θ, tsum' θ (U i))) fun i => sc q m b th (S q m b (U i) th)
  | 0, b, th, U, _, hp => by
      unfold sc
      refine .msg V _ _ (hp th) (Fam.check (fun i => ?_) (.ret _ ⟨th, rfl⟩))
      rw [S_zero, tsum_zero]
  | m+1, b, th, U, hl, hp => by
      have key : ∀ (c : Bool → K) b', Fam Cls (fun a => ∃ θ, a = fun i => (θ, tsum' θ (U i))) fun i =>
          (sc q m b' (Fin.tail th) (S q m b' (foldT c (U i)) (Fin.tail th))).bind
            fun o => ret ((Fin.cons c o.1 : Ten K (m+1)), o.2) := by
        intro c b'
        refine Fam.bind (g := fun _ o => ret ((Fin.cons c o.1 : Ten K (m+1)), o.2))
          (sc_fam hq m b' _ (fun i => foldT c (U i)) (fun n θ x h => hl n.succ (Fin.cons c θ) x ?_)
            fun θ => ?_) ?_
        · intro i X
          simp only [h, Fin.val_succ, S, Fin.tail_update_succ, Fin.tail_cons, Fin.cons_zero,
            Function.update_of_ne (Fin.succ_ne_zero n).symm]
        · simpa only [tsum_succ, Fin.tail_cons, Fin.cons_zero] using hp (Fin.cons c θ)
        · rintro _ ⟨θ, rfl⟩
          exact .ret _ ⟨Fin.cons c θ, by simp only [tsum_succ, Fin.tail_cons, Fin.cons_zero]⟩
      rcases b with _ | b
      · have h := fun i => ev_coef (pd_line hq (m+1) 0 (U i) th)
        have h' : ∀ i X, _ = S q m 0 (foldT (ln X) (U i)) (Fin.tail th) := fun i X => (h i X).trans (by
          simp only [Fin.val_zero, S, Function.update_self, Fin.tail_update_zero])
        unfold sc
        refine .msg _ _ _ (hl 0 th _ h) (Fam.check (fun i => ?_) (.coin K _ fun r => ?_))
        · rw [h', h', S, S, S, tsum_succ]
          simp [tsum', foldT, ln, Finset.smul_sum, Finset.sum_add_distrib, smul_smul, mul_comm]
        · simp only [h']; exact key _ _
      · unfold sc; simp only [S]; exact key _ _
theorem sc_cnt (q : V → V') : ∀ m b (th : Ten K m) y, Cnt (sc q m b th y) (m+1) m
  | 0, _, _, _ => by unfold sc; exact .msg' fun _ => .check trivial
  | m+1, b+1, _, _ => by
      unfold sc
      exact (Cnt.bind (b := 0) (μ := 0) (fun _ => by exact trivial) (sc_cnt q m b _ _)).mono (by omega) (by omega)
  | m+1, 0, _, _ => by
      unfold sc
      exact .msg' fun _ => .check (.coin' fun _ =>
        Cnt.bind (b := 0) (μ := 0) (fun _ => by exact trivial) (sc_cnt q m 0 _ _))
theorem chain_cnt {m} : ∀ (C : List (V → V)) b (th : Ten K m) y,
    Cnt (chain C b th y) (C.length * (m+1)) (C.length * m)
  | [], _, _, _ => trivial
  | q :: C, b, th, y => (Cnt.bind (fun _ => chain_cnt C _ _ _) (sc_cnt q m b th y)).mono
      (le_of_eq (by simp; ring)) (le_of_eq (by simp; ring))
end

theorem Fits.mono {A Qy} {wf wf' : Qy → Prop} {an : Qy → A} {f qt} (h : Fits wf an f qt)
    (h1 : ∀ Q, wf Q → wf' Q) : Fits wf' an f qt := by
  induction h with
  | ret => exact .ret
  | msg M k e Q nx m hw hm _ ih => exact .msg M k _ _ _ m (h1 _ hw) hm ih
  | coin C k k' _ ih => exact .coin C k _ ih
namespace Qr
variable {Cb X2 : Type} [AddCommGroup X2] [Module K X2]
/-- what Pf_j needs of the root Batch (row c = row_0 of the run from c), with counts -/
structure Root (K : Type) [Field K] [Fintype K] [Module K X2] (ε : ℝ) (lam : ℕ) (F : Cb → Cb)
    (row : Cb → X2) (nb N J δ : ℕ) (Rr : ℕ → ℕ) where
  rt : ∀ j, Option (((Fin (bits lam j) → Bool) → K) × X2) → Cb → Cb → Frag Unit
  tight : ∀ j ≤ J, ∀ Γ c c', TightAt ε (rt j Γ c c') (c' = F^[(2 ^ lam) ^ j] c ∧
    ∀ g, Γ = some g → ∑ t, g.1 t • row (F^[num t] c) = g.2) fun _ => True
  fam : ∀ j ≤ J, ∀ (p : ℕ → Bool) (_ : ∀ k, bits lam J ≤ k → p k = false)
    (w : Option (Ten K (bits lam j))),
    Fam (QCls K (fun Q : Qr K (K × X2) nb N => wf lam J δ j Q ∧ Q.p = p) (ans lam F (fun c => ((1:K), row c)) j))
    (fun _ => True) fun c =>
      rt j (w.map fun w => (tw w, ∑ t, tw w t • row (F^[num t] c))) c (F^[(2 ^ lam) ^ j] c)
  cnt : ∀ j ≤ J, ∀ Γ c c', Cnt (rt j Γ c c') (Rr j) (2 * Rr j)

variable {lam : ℕ} {F : Cb → Cb} {row : Cb → X2} {nb N J δ : ℕ} {Rr : ℕ → ℕ}
  (T : Root K ε lam F row nb N J δ Rr)
/-- at del = 0: V checks the part of y that does not depend on the run; the rest is Gam -/
noncomputable def fin0 (j : ℕ) (p : ℕ → Bool) (c c' : Cb) (o : Ten K (bits lam j) × VV K (K × X2) nb N) :
    Frag Unit :=
  check ((o.2.1, o.2.2.1.1, o.2.2.2) = tsum' o.1 fun t => (fun k : Fin nb => if gx t p k then 1 else 0, 1, 0))
    (T.rt j (some (tw o.1, o.2.2.1.2)) c c')
noncomputable def pf (j : ℕ) (c : Cb) (Q : Qr K (K × X2) nb N) (c' : Cb) (y : Fin 3 → VV K (K × X2) nb N) :
    Frag Unit :=
  if Q.on then
    (if Q.line then coin K fun r => chain Q.C Q.b (rs _ (Q.thX r)) (ev y r)
      else check (y = pt (y 0)) (chain Q.C Q.b (rs _ Q.th) (y 0))).bind (fin0 T j Q.p c c')
  else check (y = 0) (T.rt j none c c')

theorem v0_iff {m p c} (θ : Ten K m) (v : VV K (K × X2) nb N) :
    tsum' θ (V0 F (fun c => ((1:K), row c)) m p c) = v ↔
    ((v.1, v.2.1.1, v.2.2) = tsum' θ fun t => (fun k : Fin nb => if gx t p k then 1 else 0, 1, 0)) ∧
      ∑ t, tw θ t • row (F^[num t] c) = v.2.1.2 := by
  obtain ⟨a, ⟨b, c⟩, d⟩ := v
  simp only [tsum', V0, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩; exact ⟨⟨h1.symm, h2.symm, h4.symm⟩, h3⟩
  · rintro ⟨⟨h1, h2, h4⟩, h3⟩; exact ⟨h1.symm, ⟨h2.symm, h3⟩, h4.symm⟩
theorem tight_check {α} {p G : Prop} {f : Frag α} {Tr} (h : TightAt ε f G Tr) :
    TightAt ε (check p f) (p ∧ G) Tr :=
  ⟨fun x => ok_check.2 ⟨x.1, h.1 x.2⟩, fun x => dm_check.2 fun y => h.2 fun z => x ⟨y, z⟩⟩
theorem ans_off (hK : 2 < Fintype.card K) {W} [AddCommGroup W] [Module K W] {r0 : Cb → W} {j c}
    {Q : Qr K W nb N} (h : ¬ Q.on) : ans lam F r0 j c Q = 0 :=
  (coef_eq hK fun X => by simp [ev, val, h]).symm

/-- tightness of Pf_j -/
theorem pf_tight (hK : 2 < Fintype.card K) (hε : (2:ℝ) / Fintype.card K ≤ ε) {j c Q c' y}
    (h : wf lam J δ j Q) : TightAt ε (pf T j c Q c' y)
      (c' = F^[(2 ^ lam) ^ j] c ∧ y = ans lam F (fun c => ((1:K), row c)) j c Q) fun _ => True := by
  have h0 : 0 ≤ ε := le_trans (by positivity) hε
  unfold pf; split
  · rename_i hon
    by_cases hc : c' = F^[(2 ^ lam) ^ j] c
    · rw [and_iff_right hc]
      refine TightAt.bind (Tr := fun o => tsum' o.1 (V0 F (fun c => ((1:K), row c)) _ Q.p c) = o.2)
        ?_ fun o => ?_
      · have hv := fun X => ev_coef (pd_val (F := F) (r0 := fun c => ((1:K), row c)) (c := c) h) X
        have ct := chain_tight hε (V0 F (fun c => ((1:K), row c)) (bits lam j) Q.p c) Q.C h.2.1 Q.b
        simp only [val, if_pos hon] at hv
        split
        · refine ⟨fun e r => (ct _ _).1 (by rw [e]; exact (hv r).symm), fun e => ?_⟩
          exact dm_coin_of_bad _ ((dens_ev_eq (d := 2) e).trans (by exact_mod_cast hε)) fun r hr =>
            (ct _ _).2 fun x => hr (x.symm.trans (hv r).symm)
        · rename_i hl
          have e : ans lam F (fun c => ((1:K), row c)) j c Q = pt (ansPt Q.C Q.b (rs _ Q.th)
              (V0 F (fun c => ((1:K), row c)) (bits lam j) Q.p c)) :=
            (coef_eq hK fun X => by simp [ev_pt, val, hon, thX, hl]).symm
          convert tight_check (ct _ (y 0)) using 2
          rw [e]
          exact ⟨fun x => by rw [x]; exact ⟨rfl, rfl⟩, fun x => by rw [x.2]; exact x.1⟩
      · rw [v0_iff, fin0]
        convert tight_check (T.tight j h.1 (some (tw o.1, o.2.2.1.2)) c c') using 3
        simp [hc]
    · exact ⟨fun x => absurd x.1 hc, fun _ => dm_bind_irrel h0 _ fun o =>
        dm_check.2 fun _ => (T.tight j h.1 _ c c').2 fun x => hc x.1⟩
  · rename_i hon
    convert tight_check (T.tight j h.1 none c c') using 1
    rw [ans_off hK hon]; simp [and_comm]

theorem chain_fam (hK : 2 < Fintype.card K) {W} [AddCommGroup W] [Module K W] [MsgSpace K W] {r0 : Cb → W} {j}
    (hj : j ≤ J) (p) (hp : ∀ k, bits lam J ≤ k → p k = false) :
    ∀ (C : List (VV K W nb N → VV K W nb N)) (_ : ∀ q ∈ C, Quad K q) (_ : ∀ q ∈ C, SP K N q)
    (_ : C.length ≤ δ) b
    (θ : Ten K _),
    Fam (QCls K (fun Q : Qr K W nb N => wf lam J δ j Q ∧ Q.p = p) (ans lam F r0 j))
      (fun a => ∃ θ : Ten K _, a = fun c => (θ, tsum' θ (V0 F r0 (bits lam j) p c)))
      fun c => chain C b θ (ansPt C b θ (V0 F r0 (bits lam j) p c))
  | [], _, _, _, _, θ => .ret _ ⟨θ, rfl⟩
  | q :: C, h1, h5, h2, b, θ => by
      have h6 := fun q h => h5 q (List.mem_cons_of_mem _ h)
      have h3 := fun q h => h1 q (List.mem_cons_of_mem _ h)
      have h4 : C.length ≤ δ := by simp at h2; omega
      refine Fam.bind (g := fun _ o => chain C 0 o.1 o.2) (sc_fam (h1 q List.mem_cons_self) _ b θ
        (fun c => layer C (V0 F r0 (bits lam j) p c)) (fun n θ x hx => ?_) fun θ => ?_) ?_
      · refine ⟨_, _, inferInstance, .id, ⟨p, true, q :: C, n+1, true, gx θ 0⟩, fun _ _ e => e,
          ⟨⟨hj, h1, h2, n.2, by simp, by simp, hp, gx_can hj _, h5⟩, rfl⟩, fun c => coef_eq hK fun X => ?_⟩
        simp only [val, if_true, ansPt, thX, Nat.add_sub_cancel, rs_upd, rs_gx]
        exact hx c X
      · refine ⟨_, _, inferInstance, ptL, ⟨p, true, C, 0, false, gx θ 0⟩, fun a b e => congrFun e 0,
          ⟨⟨hj, h3, h4, by simp, by simp, by simp, hp, gx_can hj _, h6⟩, rfl⟩, fun c => coef_eq hK fun X => ?_⟩
        refine (ev_pt _ X).trans ?_
        simp [val, ansPt_zero, thX, rs_gx]
      · rintro _ ⟨θ, rfl⟩
        simp only [← ansPt_zero]
        exact chain_fam hK hj p hp C h3 h6 h4 0 θ

/-- query form: every prescribed message answers a query on the same run, same prefix,
depth ≤ δ, ONE tensor, determined by (F,j,Q) and the coins -/
theorem pf_fam [MsgSpace K X2] (hK : 2 < Fintype.card K) {j} {Q : Qr K (K × X2) nb N} (h : wf lam J δ j Q) :
    Fam (QCls K (fun Q' : Qr K (K × X2) nb N => wf lam J δ j Q' ∧ Q'.p = Q.p) (ans (K := K) lam F (fun c => ((1:K), row c)) j))
      (fun _ => True) fun c =>
      pf T j c Q (F^[(2 ^ lam) ^ j] c) (ans lam F (fun c => ((1:K), row c)) j c Q) := by
  unfold pf
  by_cases hon : Q.on
  · simp only [if_pos hon]
    refine Fam.bind (P := fun a => ∃ θ : Ten K _, a = fun c =>
      (θ, tsum' θ (V0 F (fun c => ((1:K), row c)) (bits lam j) Q.p c))) ?_ ?_
    · have cf := chain_fam (lam := lam) (F := F) (r0 := fun c => ((1:K), row c)) hK h.1 Q.p
        h.2.2.2.2.2.2.1 Q.C
        h.2.1 h.2.2.2.2.2.2.2.2 h.2.2.1 Q.b
      by_cases hl : Q.line
      · simp only [if_pos hl]
        refine .coin K _ fun r => ?_
        simp only [ans, ev_coef (pd_val h), val, if_pos hon]
        exact cf _
      · simp only [if_neg hl]
        have e : ∀ c, ans lam F (fun c => ((1:K), row c)) j c Q = pt (ansPt Q.C Q.b (rs _ Q.th)
            (V0 F (fun c => ((1:K), row c)) (bits lam j) Q.p c)) := fun c =>
          (coef_eq hK fun X => by simp [ev_pt, val, hon, thX, hl]).symm
        simp only [e]
        exact Fam.check (fun _ => rfl) (cf _)
    · rintro _ ⟨θ, rfl⟩
      refine Fam.check (fun c => ((v0_iff θ _).1 rfl).1) ?_
      simp only [← ((v0_iff θ _).1 rfl).2]
      exact T.fam j h.1 Q.p h.2.2.2.2.2.2.1 (some θ)
  · simp only [if_neg hon]
    exact Fam.check (fun _ => ans_off hK hon) (T.fam j h.1 Q.p h.2.2.2.2.2.2.1 none)

theorem pf_fits [MsgSpace K X2] (hK : 2 < Fintype.card K) {j} {Q : Qr K (K × X2) nb N} (h : wf lam J δ j Q) :
    ∃ qt, ∀ c, Fits (fun Q' => wf lam J δ j Q' ∧ Q'.p = Q.p)
      (ans (K := K) (nb := nb) (N := N) lam F (fun c => ((1:K), row c)) j c)
      (pf T j c Q (F^[(2 ^ lam) ^ j] c) (ans lam F (fun c => ((1:K), row c)) j c Q)) qt :=
  fam_fits (pf_fam T hK h)

theorem pf_cnt {j c Q c' y} (h : wf lam J δ j Q) :
    Cnt (pf T j c Q c' y) (Rr j + δ * (bits lam j + 1)) (2 * (Rr j + δ * (bits lam j + 1))) := by
  have hc := fun θ v => (chain_cnt (K := K) (m := bits lam j) Q.C Q.b θ v).mono
    (Nat.mul_le_mul_right _ h.2.2.1) (Nat.mul_le_mul_right _ h.2.2.1)
  unfold pf; split
  · refine (Cnt.bind (a := δ * (bits lam j + 1)) (κ := δ * (bits lam j + 1))
      (fun _ => .check (T.cnt j h.1 _ _ _)) ?_).mono (by omega) (by omega)
    split
    · rename_i hl
      have : 0 < δ := (List.length_pos_iff.2 fun e => (h.2.2.2.2.1 hl).ne' (h.2.2.2.2.2.1 e)).trans_le h.2.2.1
      exact (Cnt.coin' fun _ => hc _ _).mono le_rfl (by rw [mul_add]; omega)
    · exact .check ((hc _ _).mono le_rfl (by rw [mul_add]; omega))
  · exact .check ((T.cnt j h.1 _ _ _).mono (by omega) (by omega))

/-- the combination rule, tightness and query form packed for the stack; R_j = Rr j + δ(m+1) -/
noncomputable def lvl [MsgSpace K X2] (hK : 2 < Fintype.card K) (hε : (2:ℝ) / Fintype.card K ≤ ε) :
    Lvl (syn (K := K) (W := K × X2) (nb := nb) (N := N) lam) ε (2 ^ lam) F J
      fun j => Rr (j+1) + δ * (bits lam (j+1) + 1) where
  wf := wf lam J δ
  ans := ans lam F fun c => ((1:K), row c)
  fr j := pf T (j+1)
  qt j Q := if h : wf lam J δ (j+1) Q then (pf_fits T hK h).choose else .done
  wf_emp := by simp [wf, syn]
  wf_split _ _ _ h _ := wf_split h
  combAns _ _ _ h := answer_split h
  pd_ok _ _ _ h := ⟨by simpa [wf, syn] using ⟨h.1, h.2.2.2.2.2.2.1⟩, ans_off hK (by simp [syn])⟩
  tight _ _ _ _ _ h := pf_tight T hK hε h
  cnt _ _ _ _ _ h := pf_cnt T h
  fits j c Q h := by rw [dif_pos h]; exact ((pf_fits T hK h).choose_spec c).mono fun _ => And.left
end Qr
#print axioms Qr.pf_tight
#print axioms Qr.pf_fam
#print axioms Qr.lvl
end IncrementalProofs
