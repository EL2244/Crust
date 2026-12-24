import Model.PP.SoundA
set_option linter.unusedSectionVars false
namespace E2E.PP.Snd
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay
open MM.Packed.Layout (isCoin)
open E2E.PE (Amt Sh Quiet mem_hon tr view_tr S_nodup)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Par.task Real.at' Par.opening Par.lay corrs pshare returned

structure Mv (R : Par) (i : Id) (cp : Nat → FP) (cq : Nat → Fq) (v v' : View) : Prop where
  deal : R.pDeal v' i = R.pDeal v i
  z : ∀ n, R.zAt v' i n = R.zAt v i n
  onS : ∀ t, R.onS v' i t = R.onS v i t
  padP : ∀ x, v'.s.p (.inr x) = v.s.p (.inr x)
  padQ : ∀ x, v'.s.q (.inr x) = v.s.q (.inr x)
  blk : v'.blk = v.blk
  onW : i ∈ R.S → ∀ t n, R.onW v' i t n = R.onW v i t n + cp n * ell ptP R.cOld (ptP i)
  onQ : i ∈ R.S → ∀ t n, R.onQ v' i t n = R.onQ v i t n + cq n * ell ptQ R.cOld (ptQ i)
noncomputable def act (R : Par) (cp : Nat → FP) (cq : Nat → Fq) : Om → Om := tr ⟨amt R cp, amt R cq⟩

theorem tgt_congr {T : Index.Task} (L : Layout FP EP Id T) {p p' : A T → FP → FP} (e0 : ∀ x, p' (.inl x) = p (.inl x))
    (e1 : ∀ x : Fin (a1 T), x.val < T.κ * T.nun → p' (.inr x) = p (.inr x)) (d : D T) {g : Nat} (hg : g < T.κ) :
    L.X.T d g p' = L.X.T d g p := by
  simp only [Packed.Layout.X]
  split
  · congr 1; funext e; exact congrFun (e0 _) _
  · split
    · rw [A1, e1 _ (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Index.divmod_lt hg (by omega)))]
    · rfl

section
variable {R : Par} (h : R.Ok) (k : R.pk)
include h k
theorem cnt_le : R.task.n1 ≤ 2 ^ 22 ∧ R.task.n2 ≤ 2 ^ 22 ∧ 2816 * R.task.Kc ≤ 147200 ∧ nS R.task ≤ 4300000 ∧ nW R.task ≤ 4300000 ∧
    R.task.relPath ≤ 4300000 := by
  have z := tk h k
  have a := R.task.largest_counts z.m128
  have b := Layout.baseW_eq (T := R.task)
  have c := (R.task.sizes z.m128).2.2.2.2.2.2.1
  have d := nS_comb R.task; have e := nW_comb R.task
  unfold Index.Task.n2; omega
theorem mv {cp : Nat → FP} {cq : Nat → Fq} (hp : ∀ n, ¬ isCoin R.task n → cp n = 0) (hq : ∀ n, ¬ n < R.task.n2 → cq n = 0)
    (ω : Om) (i : Id) (J : Join) : Mv R i cp cq (view R.C ω i J) (view R.C (act R cp cq ω) i J) := by
  have s := view_tr (d := ⟨amt R cp, amt R cq⟩) (amt_quiet h k cp) (amt_quiet h k cq) ω i J
  have c := cnt_le h k
  have o := Layout.oS_lt (T := R.task)
  have b := Layout.baseW_eq (T := R.task)
  have w := R.task.wd_pos
  have cd : ∀ n, n ≤ 2 ^ 22 → Index.cdiv n R.task.wd ≤ 2 ^ 22 := fun n hn =>
    Index.cdiv_le_of_le_mul w (Nat.le_trans hn (Nat.le_mul_of_pos_left _ w))
  have dv : ∀ n, n < 2 ^ 22 → n / R.task.wd < 2 ^ 22 := fun n hn => Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn
  change Sh _ i _ _ (view R.C (act R cp cq ω) i J).s.p ∧ Sh _ i _ _ (view R.C (act R cp cq ω) i J).s.q ∧
    (view R.C (act R cp cq ω) i J).blk = _ at s
  generalize view R.C (act R cp cq ω) i J = v' at s
  generalize view R.C ω i J = v at s
  have e0 : v'.s.p (.point false) = v.s.p (.point false) := other_mv cp s.1 (by decide)
  have e1 : v'.s.p (.deal false) = v.s.p (.deal false) := other_mv cp s.1 (by decide)
  have eT : ∀ a d g, g < R.task.κ → (R.lay []).X.T d g ((R.lay []).X.dp (R.strms v') a)
      = (R.lay []).X.T d g ((R.lay []).X.dp (R.strms v) a) := fun a d g hg =>
    tgt_congr _ (fun x => by simp only [Sys.dp, Par.strms, e0]) (fun x hx => by
      have : ∀ a b, v'.s.p (.point true) a b x = v.s.p (.point true) a b x := low_mv cp s.1 fun g hg => hp _ (by
        have := Index.divmod_lt hg hx
        unfold isCoin; unfold oS at o; rw [← Nat.mul_assoc] at this; omega)
      simp only [Sys.dp, Par.strms, this]) d hg
  have eZ : ∀ a d, (R.lay []).X.zp (R.strms v') d a = (R.lay []).X.zp (R.strms v) d a := fun a d => by
    unfold Sys.zp; rw [eT a d 0 R.task.κ_pos]; simp only [Par.strms, e1]
  refine ⟨?_, fun n => ?_, fun t => ?_, fun x => other_mv cp s.1 (by intro e; cases e), fun x => other_mv cq s.2.1 (by intro e; cases e),
    s.2.2, fun hi t n => ?_, fun hi t n => ?_⟩
  · have eo : ((List.finRange (nD R.task)).flatMap fun d => tab (R.kap - 1) fun g => (R.lay []).X.offs (R.strms v') d i (g + 1))
        = (List.finRange (nD R.task)).flatMap fun d => tab (R.kap - 1) fun g => (R.lay []).X.offs (R.strms v) d i (g + 1) :=
      flatMap_congr' fun d _ => List.map_congr_left fun g hg => by
        unfold Sys.offs; rw [eZ, eT _ _ _ (by have := List.mem_range.1 hg; have := (tk h k).κ; omega)]
    unfold Par.pDeal; dsimp only
    rw [e0, corrs_mv h k (by decide) cp s.1 (cd _ c.1), corrs_mv h k (by decide) cq s.2.1 (cd _ c.2.1), eo]
  · unfold Par.zAt Sys.zsh; simp only [eZ]; simp only [Par.strms, e1]
  · funext n; unfold Par.onS; simp only [e0]
  · unfold Par.onW Layout.srcWN
    by_cases c1 : n < baseW R.task
    · simp only [if_pos c1]; exact pshare_mv h k (by decide) cp s.1 hi _ _ (.inl (dv _ (by omega)))
    · by_cases c2 : n < nW R.task
      · simp only [if_neg c1, if_pos c2, hp n (by unfold isCoin; omega)]; grind
      · simp only [if_neg c1, if_neg c2]
        rw [pshare_mv h k (by decide) cp s.1 hi _ _ (.inr (hp _ (by unfold isCoin; omega))), hp n (by unfold isCoin; omega),
          hp _ (by unfold isCoin; omega)]
  · exact pshare_mv h k (by decide) cq s.2.1 hi _ _ (if c1 : n < R.task.n2 then .inl (dv _ (by omega)) else .inr (hq n c1))
end

def Co (R : Par) (c n : Nat) : Prop := oE R.task + 12 * (if c = 0 then 0 else c + 1) ≤ n ∧ n < oE R.task + 48
theorem first_b {E : Type} [Field E] (P : Prog E) (a b b' : Nat → E → E) (γ ς : E) :
    (P.log a b).first γ ς = (P.log a b').first γ ς := rfl
theorem uval_congr {F E : Type} [Field F] [Field E] {T : Index.Task} (L : Packed.Layout F E Id T) {p : Nat → Prop}
    (h : L.P.ReadsW p) {b b' : Nat → F} (e : ∀ n, p n → b' n = b n) (x : Nat) :
    L.C.uval x (fun n _ => b' n) 0 = L.C.uval x (fun n _ => b n) 0 :=
  lsum_congr fun y hy => by
    have z := h x _ (List.mem_map.2 ⟨y, hy, rfl⟩)
    rw [Aff.congr_on (φ := y.1) (p := p) (a := fun n _ => b' n) (b := fun n _ => b n) (y := 0) (fun w hw => z.1 _ (List.mem_map.2 ⟨w, hw, rfl⟩)) e,
      Aff.congr_on (φ := y.2) (p := p) (a := fun n _ => b' n) (b := fun n _ => b n) (y := 0) (fun w hw => z.2 _ (List.mem_map.2 ⟨w, hw, rfl⟩)) e]
theorem ite_eq' {α : Type} {c : Prop} [Decidable c] {a a' b b' : α} (h1 : c → a = a') (h2 : ¬ c → b = b') :
    ite c a b = ite c a' b' := by split; exact h1 ‹_›; exact h2 ‹_›
theorem xAt_lt (R : Par) {n : Nat} (hn : n < 2816 * R.task.Kc) : R.xAt n < oS R.task := by
  have a := R.task.crd_block (n / 2816) (Nat.mod_lt n (by decide : 0 < 2816))
  have b := R.task.nun_cover
  have c : n / 2816 < R.task.Kc := Nat.div_lt_of_lt_mul hn
  have d := Index.divmod_lt a.2.1 c
  exact R.task.un_lt (by omega) (R.task.crd_slot_lt _ _)
theorem rowP_congr {F : Type} [Field F] (R : Par) (cs : List Common) {x y : Nat → F} (e : ∀ n, n < 2816 * R.task.Kc → x n = y n) :
    R.rowP cs x = R.rowP cs y := by
  funext j; unfold Par.rowP
  refine lsum_congr fun n _ => ?_
  have K : 0 < R.task.Kc := by unfold Index.Task.Kc Index.Task.Ka; omega
  have : (R.pDraw cs).1.getD (n / 2816) 0 < R.task.Kc := by
    rw [List.getD_eq_getElem?_getD]
    cases c : (R.pDraw cs).1[n / 2816]? with
    | none => exact K
    | some y =>
      have m := List.mem_of_getElem? c
      unfold Par.pDraw at m; split at m
      · split at m
        · rename_i x; exact x.2.2.1 y m
        · cases m
      · cases m
  rw [e _ (Index.divmod_lt (Nat.mod_lt n (by decide)) this)]

section
variable {R : Par} (h : R.Ok) (k : R.pk) {i : Id} {cp cp' : Nat → FP} {cq cq' : Nat → Fq} {u v v' : View}
include h k
theorem send_congr (a : Mv R i cp cq u v) (a' : Mv R i cp' cq' u v') {c : Nat} (hc : c ≤ 2) (ep : ∀ n, ¬ Co R c n → cp' n = cp n)
    (eq : ∀ n, n < 2816 * R.task.Kc + 32 ∨ 0 < c → cq' n = cq n) {t : List Reply} (hm : i ∈ R.S → t.length < 10 + 2 * c) :
    R.sendP v' i t = R.sendP v i t := by
  have deal := a'.deal.trans a.deal.symm
  have eS := (a'.onS t).trans (a.onS t).symm
  have pP := fun x => (a'.padP x).trans (a.padP x).symm
  have pQ := fun x => (a'.padQ x).trans (a.padQ x).symm
  have blk := a'.blk.trans a.blk.symm
  have pa : ∀ r G l, addPad v'.s.p (.show r) G i l = addPad v.s.p (.show r) G i l := fun x G l => by
    simp only [addPad, padAt, Lab.show, pP]
  have gv : R.gives v' i t = R.gives v i t := by simp only [Par.gives, eS, a'.z, a.z]
  by_cases hi : i ∈ R.S
  · have hm := hm hi
    have o := Layout.oS_lt (T := R.task)
    have pr := progOk h k (t.map (·.com))
    have eW : ∀ n, ¬ Co R c n → R.onW v' i t n = R.onW v i t n := fun n hn => by rw [a'.onW hi, a.onW hi, ep n hn]
    have eN : ∀ n, ¬ isCoin R.task n → R.onW v' i t n = R.onW v i t n := fun n hn =>
      eW n fun x => hn (by unfold Co at x; unfold isCoin; omega)
    have eQ : ∀ n, n < 2816 * R.task.Kc + 32 ∨ 0 < c → R.onQ v' i t n = R.onQ v i t n := fun n hn => by
      rw [a'.onQ hi, a.onQ hi, eq n hn]
    have eX : ∀ n, n < 2816 * R.task.Kc → R.onW v' i t (R.xAt n) = R.onW v i t (R.xAt n) := fun n hn =>
      eN _ (by have := xAt_lt R hn; unfold isCoin; omega)
    have eU : ∀ n, ¬ isCoin R.task n → Par.upE (R.onW v' i t) n = Par.upE (R.onW v i t) n := fun n hn => by
      funext x; unfold Par.upE; rw [eN n hn]
    have lg := Prog.log_on (a := Par.upE (R.onS v i t)) pr.ok.readsS pr.prods pr.nc (fun j => (pr.up j).1) (fun _ _ => rfl) eU
    have fn : ∀ {φ : Aff EP}, φ.on (¬ isCoin R.task ·) → φ.fn (Par.upE (R.onW v' i t)) = φ.fn (Par.upE (R.onW v i t)) := fun x =>
      funext fun _ => Aff.congr_on x fun n hn => by rw [eU n hn]
    have e1 : (tab (2816 * R.task.Kc) fun n => R.rounded v' i (R.xsP v' i t) n - R.wt ptQ i * R.onQ v' i t n + padAt v'.s.q .round R.D i n)
        = tab (2816 * R.task.Kc) fun n => R.rounded v i (R.xsP v i t) n - R.wt ptQ i * R.onQ v i t n + padAt v.s.q .round R.D i n :=
      List.map_congr_left fun n hn => by
        have hn := List.mem_range.1 hn
        simp only [Par.rounded, Par.addShare, Par.dither, Par.xsP, padAt, Lab.round, pP, pQ, blk, eX n hn, eQ n (.inl (by omega))]
    have e2 := rowP_congr R (t.map (·.com)) (x := fun n => ((rowL.lam (n % 2816) : Int) : FP) * R.onW v' i t (R.xAt n))
      (y := fun n => ((rowL.lam (n % 2816) : Int) : FP) * R.onW v i t (R.xAt n)) fun n hn => by rw [eX n hn]
    have e3 := rowP_congr R (t.map (·.com)) (x := R.onQ v' i t) (y := R.onQ v i t) fun n hn => eQ n (.inl (by omega))
    have e4 : (tab (648 * R.task.K) fun x => R.wt ptP i * ((R.lay (t.map (·.com))).C.uval x (fun n _ => R.onW v' i t n) 0
          - R.onW v' i t (oU R.task + x))) = tab (648 * R.task.K) fun x => R.wt ptP i *
          ((R.lay (t.map (·.com))).C.uval x (fun n _ => R.onW v i t n) 0 - R.onW v i t (oU R.task + x)) :=
      List.map_congr_left fun x hx => by
        have hx := List.mem_range.1 hx
        rw [eN _ (by unfold isCoin oE; omega), uval_congr _ pr.prods eN]
    have el : ∀ e, e < (if c = 0 then 0 else c + 1) → (tab 12 fun x => R.onW v' i t (Layout.iel R.task e x))
        = tab 12 fun x => R.onW v i t (Layout.iel R.task e x) := fun e he => List.map_congr_left fun x hx => eW _ (by
      have := List.mem_range.1 hx; unfold Co Layout.iel; omega)
    unfold Par.sendP; dsimp only
    refine ite_eq' (fun _ => by rw [deal]) fun _ => ite_eq' (fun _ => ?_) fun _ => ite_eq' (fun _ => ?_) fun _ =>
      ite_eq' (fun _ => ?_) fun _ => ite_eq' (fun r => absurd r (by omega)) fun _ => ite_eq' (fun _ => rfl) fun _ =>
      ite_eq' (fun r => ?_) fun _ => ite_eq' (fun r => ?_) fun _ => ite_eq' (fun r => absurd r (by omega)) fun _ => rfl
    · rw [gv, pa, e1, e2, e3, e4, blk]
    · rw [pa, eS, lg]; simp only [fun j => fn (pr.up j).2.1]
    · rw [pa, eS, lg, fn pr.x0.1, fn pr.x0.2]; simp only [fun j => fn (pr.up j).2.2]
    · have c0 : c ≠ 0 := by omega
      rw [el 0 (by rw [if_neg c0]; omega), el 1 (by rw [if_neg c0]; omega)]
      simp only [fun n => eQ n (.inr (by omega))]
    · rw [el 2 (by rw [if_neg (by omega)]; omega)]
  · have hD : i ∉ R.D := fun x => hi (D_subS k x)
    have ft : ∀ cs a b c, R.foldTerm cs i a b c = R.foldTerm cs i a 0 0 := fun cs a b c => by
      have z : ∀ x y : EP, x + 0 * y = x := fun x y => by grind
      unfold Par.foldTerm Par.wt; dsimp only; rw [if_neg hD, XP.hom.zero, z, z]
    unfold Par.sendP; dsimp only
    refine ite_eq' (fun _ => by rw [deal]) fun _ => ite_eq' (fun _ => ?_) fun _ => ite_eq' (fun _ => ?_) fun _ =>
      ite_eq' (fun _ => ?_) fun _ => ite_eq' (fun _ => ?_) fun _ => ite_eq' (fun _ => rfl) fun x => absurd hD x
    · rw [gv]; simp only [hi, hD, and_false, if_false]
    · rw [pa, eS, first_b _ _ (Par.upE (R.onW v' i t)) (Par.upE (R.onW v i t))]; simp only [ft]
    · rw [pa, eS, first_b _ _ (Par.upE (R.onW v' i t)) (Par.upE (R.onW v i t))]; simp only [ft]
    · unfold Par.gateP Prog.lx Prog.ly; dsimp only
      rw [eS, first_b _ _ (Par.upE (R.onW v' i t)) (Par.upE (R.onW v i t)), if_neg hi, if_neg hi, if_neg hi, if_neg hi]
end

end E2E.PP.Snd
