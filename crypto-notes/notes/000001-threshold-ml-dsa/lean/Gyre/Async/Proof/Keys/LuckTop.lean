import Gyre.Async.Proof.Keys.LuckChk
import Gyre.Async.Proof.Keys.LuckDeal
import Gyre.Async.Proof.Keys.LuckGame
import Gyre.Async.Proof.Signing.LuckTop
open Gyre.Async.Base.Luck Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling.Luck
open Classical Function Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Base.Luck
open Gyre.Async.Game (Lies field degree thetaIn zetaIn roundsIn sidOf inField Low sixQ share_theta_in share_first_in share_zeta_in div_le_six)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] (E : EnvU L) (H : Bytes → Common.Out)

def clsD : Cls L where
  call := isD
  pre := preD
  top c r := r.d5.map fun d => topD (d.hd c)
  bad := badD E H
  Rd U := ReadD fun z => ∀ y ∈ upto preD (topD z), U y
  ev c σ := ∃ s b sts, σ.Had (.echoed (.deal s b sts)) ∧ ∃ d ∈ Ctx.counted .none s b sts, c.Lucky s d.1 d.2
  named σ := (namedD σ).map topD
def clsG : Cls L where
  call := isG
  pre _ := []
  top _ r := r.dig.map .kings
  bad := badG E H
  Rd U := ReadG fun dg => U (.kings dg)
  ev c σ := ∃ dg, σ.Had (.tookSums dg) ∧ c.LuckySums dg
  named σ := (namedG σ).map .kings
def clsK : Cls L where
  call := isK
  pre := preK
  top c r := r.k6.map fun k => topK (k.pf c)
  bad := badK E H
  Rd U := ReadK fun z => ∀ y ∈ upto preK (topK z), U y
  ev c σ := ∃ s st j pf, σ.Had (.tookCheck s st j pf) ∧ c.LuckyCheck s st j pf
  named σ := (namedK σ).map topK

variable {E H} {τ τ' : Tb L}
attribute [local irreducible] cx
theorem dig_congr {dg} (h : τ' (.kings dg) = τ (.kings dg)) : (inner E H τ').digestW dg = (inner E H τ).digestW dg := by
  simp only [inner, bare, inner₃, Setup.bare, h]
theorem cx_dig_congr {dg} (h : τ' (.kings dg) = τ (.kings dg)) : (cx E H τ').digestW dg = (cx E H τ).digestW dg := by
  rw [cx_eq, cx_eq, proved_digestW, proved_digestW, dig_congr h]
theorem hdT_mkHeader (d : Ctx Fq (V L) ℕ) (s i prev N keys sh) : hdT s i (d.mkHeader s i prev N keys sh) =
    (s, i, prev, N, (d.mkHeader s i prev N keys sh).roots,
      d.masked s i prev N (d.mkHeader s i prev N keys sh).roots (d.dealTot s i prev N keys sh)) := rfl
theorem hd_agree (c : Ctx Fq (V L) ℕ) {w cw fw s i prev N ro v} (h : SameD τ τ' s i prev N ro v)
    (h1 : cw s i prev N (ro.take s.n) = c.colW s i prev N (ro.take s.n)) (h2 : fw s i prev N ro = c.coefW s i prev N ro) :
    HdAgree (pr E τ c) (pr E τ' { c with digestW := w, colW := cw, coefW := fw }) s i prev N ro v :=
  ⟨fun e => forms_congr _ h.1 h.2.2 _ _ _ e, by rw [proved_colW, proved_colW]; exact h1,
    by rw [proved_coefW, proved_coefW]; exact h2⟩
theorem d5_pr (c : Ctx Fq (V L) ℕ) {w cw fw} (d : D5 L) (hd : ∀ s i prev N ro v, d.hd (pr E τ c) = (s, i, prev, N, ro, v) →
    SameD τ τ' s i prev N ro v ∧ cw s i prev N (ro.take s.n) = c.colW s i prev N (ro.take s.n) ∧
      fw s i prev N ro = c.coefW s i prev N ro) :
    d.Agree (pr E τ c) (pr E τ' { c with digestW := w, colW := cw, coefW := fw }) := by
  cases d with
  | forms s i prev N ro v =>
    obtain ⟨h0, h1, h2⟩ := hd _ _ _ _ _ _ rfl
    exact hd_agree c h0 h1 h2
  | deal s i prev N keys sh =>
    obtain ⟨h0, h1, h2⟩ := hd _ _ _ _ _ _ (hdT_mkHeader ..)
    simp only [D5.Agree]
    generalize ((pr E τ c).mkHeader s i prev N keys sh).roots = ro at h0 h1 h2 ⊢
    generalize (pr E τ c).dealTot s i prev N keys sh = x at h0 ⊢
    have hl : ((pr E τ c).masked s i prev N ro x).length ≤ 56 := by
      have := masks_le s prev
      rw [masked_len]
      omega
    exact ⟨eq_of_take (masked_length ..) (masked_take _ h0.1 x _ _ _ _ fun b hb _ => (h0.2.2 hl).1 b hb),
      hd_agree c h0 h1 h2⟩
theorem d5_agree (h : ∀ y, ¬ Luck.IsChain y → τ' y = τ y) (d : D5 L) (hd : ∀ s i prev N ro v, d.hd (cx E H τ) = (s, i, prev, N, ro, v) →
    SameD τ τ' s i prev N ro v) : d.Agree (cx E H τ) (cx E H τ') := by
  rw [cx_dig h]
  rw [cx_eq] at hd ⊢
  exact d5_pr _ d fun s i prev N ro v e =>
    ⟨hd s i prev N ro v e, colW_congr (hd s i prev N ro v e).1, coefW_congr (hd s i prev N ro v e).2.1⟩
theorem deal_ord (ho : OffBy isD τ τ') (s i prev N keys sh) (j : ℕ)
    (hr : ∀ y ∈ (upto preD (topD (hdT s i ((cx E H τ).mkHeader s i prev N keys sh)))).take j, τ' y = τ y) :
    (upto preD (topD (hdT s i ((cx E H τ').mkHeader s i prev N keys sh)))).take (j + 1) =
      (upto preD (topD (hdT s i ((cx E H τ).mkHeader s i prev N keys sh)))).take (j + 1) := by
  have h : ∀ y, ¬ Luck.IsChain y → τ' y = τ y := fun y hy => ho y fun e => hy (by cases y <;> trivial)
  obtain ⟨Fm, Mk, W, CF, CM, Cw, Pw, e⟩ := (reproof_cx (E := E) (H := H) h).exists_rp
  have e0 : ((cx E H τ').mkHeader s i prev N keys sh).roots.take s.n =
      ((cx E H τ).mkHeader s i prev N keys sh).roots.take s.n := by rw [e]; exact take_roots_rp
  have len : ∀ (t : Tb L) ro x, ((cx E H t).masked s i prev N ro x).length ≤ 56 := fun t ro x => by
    have := masks_le s prev
    rw [cx_eq, masked_len]
    omega
  simp only [hdT_mkHeader, upto_topD, len, if_true] at hr ⊢
  cases j with
  | zero => simp only [List.take_succ_cons, List.take_zero, zD, e0]
  | succ j =>
    simp only [List.take_succ_cons, List.forall_mem_cons] at hr
    have e1 : ((cx E H τ').mkHeader s i prev N keys sh).roots = ((cx E H τ).mkHeader s i prev N keys sh).roots := by
      have k : (cx E H τ').colW s i prev N (((cx E H τ).mkHeader s i prev N keys sh).roots.take s.n) =
          (cx E H τ).colW s i prev N (((cx E H τ).mkHeader s i prev N keys sh).roots.take s.n) := by
        generalize ((cx E H τ).mkHeader s i prev N keys sh).roots = ro at hr
        rw [cx_eq, cx_eq, proved_colW, proved_colW]
        exact colW_congr hr.1
      rw [e] at k ⊢
      exact roots_rp k
    have e2 : (cx E H τ').dealTot = (cx E H τ).dealTot := by rw [e]; rfl
    rw [e1, e2]
    generalize ((cx E H τ).mkHeader s i prev N keys sh).roots = ro at hr ⊢
    generalize (cx E H τ).dealTot s i prev N keys sh = x at hr ⊢
    cases j with
    | zero => simp only [List.take_succ_cons, List.take_zero]
    | succ j =>
      simp only [List.take_succ_cons, List.forall_mem_cons] at hr ⊢
      rw [cx_dig h]
      rw [cx_eq] at hr ⊢
      rw [tail_take _ _ (masked_length ..) (masked_take _ hr.1 x _ _ _ _ fun b hb hl =>
        tail_rnd (fun _ h => h.2.trans (by omega)) ho hr.2.2 hl (by omega))]
theorem k6_agree (h : ∀ y, ¬ Luck.IsChain y → τ' y = τ y) (k : K6 L) (hk : ∀ s st j dg ts v, k.pf (cx E H τ) = (s, st, j, dg, ts, v) →
    (∀ d ∈ dg, τ' (.kings d) = τ (.kings d)) ∧ (∀ b, 2 * b + 2 < v.length →
      τ' (rK s j st dg ts (v.take (2 * b + 2))) = τ (rK s j st dg ts (v.take (2 * b + 2)))) ∧
      τ' (lK s j st dg ts v) = τ (lK s j st dg ts v)) : k.Agree (cx E H τ) (cx E H τ') := by
  rw [cx_dig h]
  rw [cx_eq] at hk ⊢
  cases k with
  | forms s η pub st j pf =>
    obtain ⟨h1, h2, h3⟩ := hk _ _ _ _ _ _ rfl
    exact fun e => chkForms_congr _ (fun d hd => dig_congr (h1 d hd)) h2 h3 e
  | masked s η pub st j dg u x =>
    intro hp
    obtain ⟨h1, h2, -⟩ := hk s st j (some dg) [u] _ (by rw [K6.pf, if_pos hp])
    exact eq_of_take (chkMasked_length ..) (chkMasked_take _ (dig_congr (h1 dg rfl)) _ fun b hb _ => h2 b hb)
theorem no_fact {y : Fact ℕ (V L)} : ¬ State.init.Had y := fun ⟨_, hx, _⟩ => nomatch hx

theorem fitD (hE : E.Fit) : CFit (clsD E H) E H 30 ((7 * E.p.eps : ℕ) / sixQ) where
  order := orderedD
  chain y hy := by cases y <;> trivial
  topCall c r y hy := by
    obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact isD_topD _
  none _ := rfl
  agree τ τ' σ a ho hr := by
    have h : ∀ y, ¬ Luck.IsChain y → τ' y = τ y := fun y hy => ho y fun e => hy (by cases y <;> trivial)
    refine ⟨fun d hd => d5_agree h d fun s i prev N ro v e => ?_, fun dg _ => cx_dig_congr (ho _ id),
      fun k _ => k6_agree h k fun _ _ _ _ _ _ _ => ⟨fun _ _ => ho _ id, fun _ _ => ho _ id, ho _ id⟩⟩
    simp only [Cls.list, clsD, Option.mem_def.1 hd, Option.map_some, Option.elim, e] at hr
    exact sameD_upto ho hr
  ord τ τ' σ a j ho hr := by
    have h : ∀ y, ¬ Luck.IsChain y → τ' y = τ y := fun y hy => ho y fun e => hy (by cases y <;> trivial)
    simp only [Cls.list, clsD, reads_reproof (reproof_cx h) fun dg _ => cx_dig_congr (ho _ id)] at hr ⊢
    rcases e : (readsOf (cx E H τ) σ a).d5 with _ | ⟨_ | ⟨s, i, prev, N, keys, sh⟩⟩
    · simp only [Option.map_none]
    · simp only [Option.map_some, D5.hd]
    simp only [e, Option.map_some, Option.elim, D5.hd] at hr ⊢
    exact deal_ord ho s i prev N keys sh j hr
  badLoc _ _ y ho hp := badD_loc ho y hp
  share _ y := badD_share y
  mono _ _ _ h hU s i H key item hg y hy := hU y (h s i H key item hg y hy)
  init _ _ _ _ _ h := (no_fact h).elim
  keep U c σ a σ' h hs hr := ReadD.step (R := fun z => ∀ y ∈ upto preD (topD z), U y) h hs fun d hd => by
    simpa only [Cls.list, clsD, Option.mem_def.1 hd, Option.map_some, Option.elim] using hr
  last U τ σ h hb hσ := fun ⟨s, b, sts, h1, d, h2, h3⟩ => by
    obtain ⟨⟨key, item, hg⟩, z, hz, hbad⟩ := last_D hE hσ h1 h2 h3
    exact hb z (h s d.1 d.2 key item hg z hz) hbad
  named c σ a y hy := by
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact ((reads_named c σ a).1 d hd).imp List.mem_map_of_mem List.mem_map_of_mem
theorem fitG (hE : E.Fit) : CFit (clsG E H) E H 1 ((28 * E.p.eps : ℕ) / sixQ) where
  order := orderedG
  chain y hy := by cases y <;> trivial
  topCall c r y hy := by
    obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    trivial
  none _ := rfl
  agree τ τ' σ a ho hr := by
    have h : ∀ y, ¬ Luck.IsChain y → τ' y = τ y := fun y hy => ho y fun e => hy (by cases y <;> trivial)
    have hg : ∀ dg ∈ (readsOf (cx E H τ) σ a).dig, τ' (.kings dg) = τ (.kings dg) := fun dg hd =>
      hr _ (by simp [Cls.list, clsG, Option.mem_def.1 hd, upto])
    refine ⟨fun d _ => d5_agree h d fun _ _ _ _ _ _ _ => sameD_off (fun _ _ _ _ => ho _ id) ..,
      fun dg hd => cx_dig_congr (hg dg hd), fun k hk => k6_agree h k fun s st j dg ts v e =>
        ⟨fun d hd => hg d ?_, fun _ _ => ho _ id, ho _ id⟩⟩
    have := reads_dig (cx E H τ) σ a k hk
    cases k <;> cases e <;> exact this ▸ hd
  ord τ τ' σ a j ho _ := by
    have h : ∀ y, ¬ Luck.IsChain y → τ' y = τ y := fun y hy => ho y fun e => hy (by cases y <;> trivial)
    simp only [Cls.list, clsG, reads_dig_same (reproof_cx h)]
  badLoc _ _ y ho _ := badG_loc ho y
  share _ y := badG_share hE y
  mono _ _ _ h hU dg hg := hU _ (h dg hg)
  init _ h := (no_fact h).elim
  keep U c σ a σ' h hs hr := h.step hs fun d hd => hr _ (by simp [Cls.list, clsG, Option.mem_def.1 hd, upto])
  last U τ σ h hb hσ := fun ⟨dg, h1, h2⟩ => hb _ (h dg h1) (last_G hE hσ h1 h2)
  named c σ a y hy := by
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact ((reads_named c σ a).2.1 d hd).imp List.mem_map_of_mem List.mem_map_of_mem
theorem fitK (hE : E.Fit) : CFit (clsK E H) E H 29 ((4 * E.p.eps : ℕ) / sixQ) where
  order := orderedK
  chain y hy := by cases y <;> trivial
  topCall c r y hy := by
    obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact isK_topK _
  none _ := rfl
  agree τ τ' σ a ho hr := by
    have h : ∀ y, ¬ Luck.IsChain y → τ' y = τ y := fun y hy => ho y fun e => hy (by cases y <;> trivial)
    refine ⟨fun d _ => d5_agree h d fun _ _ _ _ _ _ _ => sameD_off (fun _ _ _ _ => ho _ id) ..,
      fun dg _ => cx_dig_congr (ho _ id), fun k hk => k6_agree h k fun s st j dg ts v e => ?_⟩
    simp only [Cls.list, clsK, Option.mem_def.1 hk, Option.map_some, Option.elim, e, upto_topK] at hr
    exact ⟨fun _ _ => ho _ id, fun b hb => tail_rnd (rp := rK s j st dg ts) (j := b + 1) (fun _ h => h.2) ho
      (fun y hy => hr y (List.mem_of_mem_take hy)) hb b.lt_succ_self,
      tail_last (lp := lK s j st dg ts) (fun _ h => h.2) ho hr⟩
  ord τ τ' σ a j ho hr := by
    have h : ∀ y, ¬ Luck.IsChain y → τ' y = τ y := fun y hy => ho y fun e => hy (by cases y <;> trivial)
    simp only [Cls.list, clsK, reads_reproof (reproof_cx h) fun dg _ => cx_dig_congr (ho _ id)] at hr ⊢
    rcases e : (readsOf (cx E H τ) σ a).k6 with _ | ⟨_ | ⟨s, η, pub, st, i, dg, u, x⟩⟩
    · simp only [Option.map_none]
    · simp only [Option.map_some, K6.pf]
    simp only [e, Option.map_some, Option.elim, K6.pf, upto_topK] at hr ⊢
    cases hp : η.proved
    · simp only [Bool.false_eq_true, if_false]
    simp only [hp, if_true] at hr ⊢
    rw [cx_dig h]
    rw [cx_eq] at hr ⊢
    exact tail_take _ _ (chkMasked_length ..) (chkMasked_take _ (dig_congr (ho _ id)) _ fun b hb hl =>
      tail_rnd (fun _ h => h.2) ho hr hl (by omega))
  badLoc _ _ y ho hp := badK_loc ho y hp
  share _ y := badK_share hE y
  mono _ _ _ h hU s st j pf hg y hy := hU y (h s st j pf hg y hy)
  init _ _ _ _ h := (h.elim no_fact fun h => h.elim no_fact no_fact).elim
  keep U c σ a σ' h hs hr := ReadK.step (R := fun z => ∀ y ∈ upto preK (topK z), U y) h hs fun d hd => by
    simpa only [Cls.list, clsK, Option.mem_def.1 hd, Option.map_some, Option.elim] using hr
  last U τ σ h hb hσ := fun ⟨s, st, j, pf, h1, h2⟩ => by
    obtain ⟨z, hz, hbad⟩ := last_K hE hσ h1 h2
    exact hb z (h s st j pf (.inr (.inr h1)) z hz) hbad
  named c σ a y hy := by
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact ((reads_named c σ a).2.2 d hd).imp List.mem_map_of_mem List.mem_map_of_mem
end Gyre.Async.Coupling.Luck
