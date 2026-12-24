import Model.AM.Sum
set_option linter.unusedSectionVars false
namespace E2E.AD.MP
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay MM.Index
open Par (upE)
open E2E.PE (mem_hon)
open E2E.PP
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Par.task Par.lay Task.M1 Task.M2 Task.M Par.opening Par.gives Par.pDeal

variable {R : Par} {i : Id} (x : Ctx R i) {t : RunSt} {c0 : List Common}
include x
theorem gateP_congr (j : Id) {a a' v v' : Nat → FP} {u u' : Nat → Fq} (ea : ∀ n, n < nS R.task + 12 → a' n = a n)
    (ev : j ∈ R.S → ∀ n, n < nW R.task + 12 → v' n = v n) (eu : j ∈ R.S → ∀ n, n < R.task.n2 → u' n = u n) :
    R.gateP j c0 a' v' u' = R.gateP j c0 a v u := by
  have o := P_ok x.h x.k c0
  have dP : XP.dim = 12 := spec_fields.1.1
  have dQ : XQ.dim = 32 := Setting.dimQ
  have y := Prog.lxy_congr o (upE v') (upE v) (a := upE a') (a' := upE a) (x := ptE j)
    (fun n hn => congrArg XP.emb (ea n (Nat.lt_add_right 12 hn))) (R.lay c0).ς (R.lay c0).γ (R.lay c0).γ1 (R.lay c0).γ2
  have c1 : Packed.comb (fun _ => eltAt XP a' (nS R.task)) (nS R.task) (upE a') (R.lay c0).γ (XP.emb (ptP j))
      = Packed.comb (fun _ => eltAt XP a (nS R.task)) (nS R.task) (upE a) (R.lay c0).γ (XP.emb (ptP j)) :=
    cmb_congr XP _ _ fun n hn => ea n (dP ▸ hn)
  unfold Par.gateP
  simp only []
  rw [y.1, y.2, c1]
  split
  · rename_i iS
    have w := Prog.lw_congr o (upE a') (upE a) (b := upE v') (b' := upE v) (x := ptE j)
      (fun n hn => congrArg XP.emb (ev iS n (Nat.lt_add_right 12 hn))) (R.lay c0).ς (R.lay c0).γ (R.lay c0).γ1 (R.lay c0).γ2
      (R.lay c0).s1 (R.lay c0).s2
    have c2 : Packed.comb (fun _ => eltAt XP v' (nW R.task)) (nW R.task) (upE v') (R.lay c0).γ (XP.emb (ptP j))
        = Packed.comb (fun _ => eltAt XP v (nW R.task)) (nW R.task) (upE v) (R.lay c0).γ (XP.emb (ptP j)) :=
      cmb_congr XP _ _ fun n hn => ev iS n (dP ▸ hn)
    have c3 : cmb XQ (3840 * R.task.Kc) (R.pCoinQ c0) u' = cmb XQ (3840 * R.task.Kc) (R.pCoinQ c0) u :=
      cmb_congr XQ _ _ fun n hn => eu iS n (by unfold Task.n2; omega)
    unfold cmb at c3
    rw [w.1, w.2.1, w.2.2, c2, c3]
  · rfl

attribute [local irreducible] Par.gateP
variable {Δ : Sec} {b : Nat → FP} {c : Nat → Fq} (F : Filled R c0 Δ b c) (σ : Bool) {ω : Om} (S : Struct R t c0)
  (cw : ∀ n, n < nW R.task + 12 → Cons ptP R.f (R.hon R.S) fun j => atW R ω t j n)
include F S cw
theorem core_mv {j : Id} (hj : j ∈ R.hon R.places) {r : Nat} (hr : r ≤ 16) :
    let m := R.sendP (R.viewAt ω t j) j ((t.tr j).take r); let m' := R.sendP (R.viewAt (mv R t c0 b c i σ ω) t j) j ((t.tr j).take r)
    m'.sum = m.sum ∧ m'.ent = m.ent ∧ m'.give = m.give := by
  have h := x.h; have k := x.k
  have O := openSpec h k
  have cs : ((t.tr j).take r).map (·.com) = c0.take r := by rw [← S.coms j hj, List.take_take, Nat.min_eq_left hr, List.map_take]
  have len : ((t.tr j).take r).length = r := by have := S.long hj; rw [List.length_take]; omega
  have V := view_mv x (t := t) (c0 := c0) b c σ ω j
  have bd := bounds h k
  have sS := fun tr n hn => onS_mv x (t := t) (c0 := c0) b c σ ω (hon_sub hj) tr (n := n) hn
  have sW := fun (d : j ∈ R.S) tr n hn => onW_mv x (t := t) (c0 := c0) b c σ ω F.ret d tr (n := n) hn
  have sQ := fun (d : j ∈ R.S) tr n hn => onQ_mv x (t := t) (c0 := c0) b c σ ω d tr (n := n) hn
  refine ⟨?_, ?_, ?_⟩
  · rw [send_sum, send_sum, cs, len]
    split
    · rename_i e0
      have hg : j ∈ R.hon (grp R r) ∧ (grp R r).Nodup := by
        unfold grp; split
        · exact ⟨mem_hon.2 ⟨by rcases e0 with e0 | e0; exact e0.2; omega, (mem_hon.1 hj).2⟩, PE.D_nodup h⟩
        · exact ⟨hj, pl_nodup h k⟩
      have d5 : r = 5 → j ∈ R.D := fun e => by rcases e0 with e0 | e0; exact e0.2; omega
      have e : ∀ v : View, terms R (c0.take r) r j (R.onS v j ((t.tr j).take r)) (R.onW v j ((t.tr j).take r))
          = terms R c0 r j (R.onS v j (t.tr j)) (R.onW v j (t.tr j)) := fun v => by
        rw [terms_take, onW_take R v j _ (by omega)]
        by_cases r5 : r = 5
        · unfold terms; simp only [r5, if_true]
        · rw [onS_take R v j _ (by omega)]
      rw [e, e]
      congr 1
      refine addPad_ext (by rw [terms_len, terms_len]) fun n hn => ?_
      have hn : n < 2 ^ 22 := by rw [terms_len] at hn; (repeat' split at hn) <;> omega
      rw [PE.padAt_sh V.1 trivial, amt_show b c σ ω (by omega) hn, star_hon_spec R hg.2 (showU_sum x b σ cw r n) j hg.1]
      have e2 := terms_congr h k (c0 := c0) r j d5 O (fun n hn => sS (t.tr j) n (Nat.lt_add_right 12 hn))
        fun d n hn => sW (D_subS k d) (t.tr j) n (Nat.lt_add_right 12 hn)
      rw [e2]; unfold showU atS atW; grind
    · rfl
  · rw [send_ent, send_ent, cs, len]
    unfold entOf
    simp only []
    split
    · have e : ∀ a b u, R.gateP j (c0.take r) a b u = R.gateP j c0 a b u := fun a b u => by
        unfold Par.gateP; rw [lay_take R c0 (by omega), pCoinQ_take R c0 (by omega)]
      rw [e, e, gateP_congr x j (sS _) (fun d => sW d _) fun d => sQ d _]
      exact F.gate j _ _ _ _ _
    split
    · rfl
    rename_i d
    have d : j ∈ R.D := byContradiction d
    have bw := Layout.baseW_eq (T := R.task)
    have el : ∀ e, e < 4 → (tab 12 fun y => R.onW (R.viewAt (mv R t c0 b c i σ ω) t j) j ((t.tr j).take r) (Layout.iel R.task e y))
        = tab 12 fun y => R.onW (R.viewAt ω t j) j ((t.tr j).take r) (Layout.iel R.task e y) := fun e he => by
      refine List.map_congr_left fun y hy => ?_
      have hy := List.mem_range.1 hy
      rw [sW (D_subS k d) _ _ (by unfold Layout.iel; omega), F.coin _ (by unfold Layout.iel; omega) (by unfold Layout.iel; omega)]
      grind
    split
    · rw [el 0 (by omega), el 1 (by omega)]
      congr 1
      refine List.map_congr_left fun y hy => ?_
      have hy := List.mem_range.1 hy
      rw [sQ (D_subS k d) _ _ (by unfold Task.n2; omega), F.coinq y hy]; grind
    split
    · rw [el 2 (by omega)]
    split
    · rw [el 3 (by omega)]
    · rfl
  · rw [send_give, send_give, len]
    split
    · exact pDeal_mv x b c σ ω (hon_sub hj)
    split
    · congr 1
      unfold Par.gives
      simp only [cs, len]
      refine List.map_congr_left fun y hy => ?_
      have hy := List.mem_range.1 hy
      have lt : R.task.maskNo (R.live (c0.take r)) (r + 2) y < R.task.wd * nD R.task := by
        have m := R.task.maskNo_kind (live_ok R (c0.take r)).1 hy
        unfold nD Task.IsZero at *
        simp only [Nat.mul_add] at m ⊢
        omega
      rw [zAt_mv x b c σ ω hj lt, O.congr _ _ _ _ hy fun m hm => sS _ m (Nat.lt_add_right 12 hm)]
    · rfl

theorem send_mv {j : Id} (hj : j ∈ R.hon R.places) {r : Nat} (hr : r ≤ 16) :
    R.sendP (R.viewAt (mv R t c0 b c i σ ω) t j) j ((t.tr j).take r) = R.sendP (R.viewAt ω t j) j ((t.tr j).take r) := by
  have h := x.h; have k := x.k
  have three := core_mv x F σ S cw hj hr
  have m := rnd x (t := t) (c0 := c0) b c σ ω F.ret
  have jh := (mem_hon.1 hj).2
  have ok : R.pDrawOk (R.pDraw c0).1 (R.pDraw c0).2 := by
    have := (S.tests 1 (by omega)).2.1
    unfold Par.pDraw
    cases e : (c0.getD 1 .nil).word <;> rw [e] at this <;> simp only [Par.WordP] at this
    all_goals first | omega | exact absurd (by simp) this | (simp only [if_pos this.2]; exact this.2)
  have dr : ((t.tr j).take r).length = 2 → R.pDraw (((t.tr j).take r).map (·.com)) = R.pDraw c0 := fun e => by
    have e1 : 2 ≤ r := by rw [List.length_take] at e; omega
    unfold Par.pDraw
    rw [← S.coms j hj, List.map_take]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show 1 < r by omega, show 1 < 16 by omega, if_true]
  obtain ⟨x1, x2, x3, x4⟩ := B.sendP_side R (R.viewAt (mv R t c0 b c i σ ω) t j) j ((t.tr j).take r)
  obtain ⟨y1, y2, y3, y4⟩ := B.sendP_side R (R.viewAt ω t j) j ((t.tr j).take r)
  have side : (R.sendP (R.viewAt (mv R t c0 b c i σ ω) t j) j ((t.tr j).take r)).tell =
      (R.sendP (R.viewAt ω t j) j ((t.tr j).take r)).tell ∧
      (R.sendP (R.viewAt (mv R t c0 b c i σ ω) t j) j ((t.tr j).take r)).seeds =
      (R.sendP (R.viewAt ω t j) j ((t.tr j).take r)).seeds := by
    rw [x1, x2, y1, y2]
    by_cases c0' : ((t.tr j).take r).length = 0
    · simp only [c0', if_true, and_self]
    have r0 : r ≠ 0 := fun e => c0' (by rw [e]; rfl)
    constructor
    · by_cases c1 : ((t.tr j).take r).length = 1 ∧ j ∈ R.D
      · have key : (tab (3840 * R.task.Kc) fun n => R.rounded (R.viewAt (mv R t c0 b c i σ ω) t j) j
              (R.xsP (R.viewAt (mv R t c0 b c i σ ω) t j) j ((t.tr j).take r)) n
              - R.wt ptQ j * R.onQ (R.viewAt (mv R t c0 b c i σ ω) t j) j ((t.tr j).take r) n
              + padAt (R.viewAt (mv R t c0 b c i σ ω) t j).s.q .round R.D j n) = tab (3840 * R.task.Kc) fun n =>
              R.rounded (R.viewAt ω t j) j (R.xsP (R.viewAt ω t j) j ((t.tr j).take r)) n
              - R.wt ptQ j * R.onQ (R.viewAt ω t j) j ((t.tr j).take r) n + padAt (R.viewAt ω t j).s.q .round R.D j n :=
          List.map_congr_left fun n hn => by
            have hn := List.mem_range.1 hn
            have e : ∀ w : Om, R.rounded (R.viewAt w t j) j (R.xsP (R.viewAt w t j) j ((t.tr j).take r)) n = MK.gR R t w j n := fun w => by
              simp only [MK.gR, Par.xsh, k, if_true, Par.rounded, Par.addShare, Par.xsP, B.onW_take R _ j (t.tr j) r0 (B.in_out hn).1]
            rw [e, e]
            exact m.msg h x.h' (L_le x) (mem_hon.2 ⟨c1.2, jh⟩) hn (onQ_mv x b c σ ω (D_subS k c1.2) _ (B.in_out hn).2.2)
        rw [if_pos c1, if_pos c1, key]
      · by_cases c2 : ((t.tr j).take r).length = 2 ∧ j ∈ R.S
        · have lt : ∀ u ∈ (R.pDraw c0).1, ∀ y, y < 3840 → 3840 * u + y < 3840 * R.task.Kc := fun u hu y hy => by
            have := ok.2.2.1 u hu; omega
          simp only [if_neg c1, if_pos c2]
          rw [B.rowP_congr (dr c2.1 ▸ ok) (y := fun n => ((rowL.lam (n % 3840) : Int) : FP) *
              R.onW (R.viewAt ω t j) j ((t.tr j).take r) (R.xAt n)) fun u hu y hy => by
                rw [dr c2.1] at hu
                simp only [onW_mv x b c σ ω F.ret c2.2 _ (B.in_out (lt u hu y hy)).2.1, (F.aud u hu y hy).1]; grind,
            B.rowP_congr (F := Fq) (dr c2.1 ▸ ok) (y := R.onQ (R.viewAt ω t j) j ((t.tr j).take r)) fun u hu y hy => by
                rw [dr c2.1] at hu
                rw [onQ_mv x b c σ ω c2.2 _ (B.in_out (lt u hu y hy)).2.2, (F.aud u hu y hy).2]; grind]
        · simp only [if_neg c1, if_neg c2]
    · by_cases c2 : ((t.tr j).take r).length = 2 ∧ j ∈ R.D
      · have : (R.pDraw c0).1.map (R.viewAt (mv R t c0 b c i σ ω) t j).blk = (R.pDraw c0).1.map (R.viewAt ω t j).blk :=
          List.map_congr_left fun u hu => m.blk_off j (by simp [un, hu])
        simp only [if_pos c2, dr c2.1, this]
      · simp only [if_neg c2]
  have e3 := x3.trans y3.symm; have e4 := x4.trans y4.symm
  have lk : ∀ v tr, (R.sendP v j tr).encResps = [] := fun v tr => by unfold Par.sendP; simp only [apply_ite Msg.encResps, ite_self]
  have e5 := (lk (R.viewAt (mv R t c0 b c i σ ω) t j) ((t.tr j).take r)).trans (lk (R.viewAt ω t j) ((t.tr j).take r)).symm
  clear x1 x2 x3 x4 y1 y2 y3 y4 lk
  dsimp only at three
  generalize R.sendP (R.viewAt (mv R t c0 b c i σ ω) t j) j ((t.tr j).take r) = m' at *
  generalize R.sendP (R.viewAt ω t j) j ((t.tr j).take r) = m0 at *
  obtain ⟨_, _, _, _, _, _, _, _⟩ := m0; obtain ⟨_, _, _, _, _, _, _, _⟩ := m'
  obtain ⟨rfl, rfl, rfl⟩ := three; obtain ⟨rfl, rfl⟩ := side
  cases e3; cases e4; cases e5; rfl

end E2E.AD.MP
