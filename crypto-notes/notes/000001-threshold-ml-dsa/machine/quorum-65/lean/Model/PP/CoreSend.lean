import Model.PP.CoreSum
set_option linter.unusedSectionVars false
namespace E2E.PP
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay MM.Index
open Par (upE)
open E2E.PE (Amt Sh Near mem_hon padAmt)
attribute [local irreducible] Par.task Task.M1 Task.M2 Task.M Real.at' in
theorem uval_take (R : Par) (cs : List Common) {r : Nat} (hr : 2 ≤ r) : (R.lay (cs.take r)).C.uval = (R.lay cs).C.uval := by
  funext x v y
  show lsum ((R.lay (cs.take r)).uprods x) _ = lsum ((R.lay cs).uprods x) _
  have w : (R.lay (cs.take r)).watom = (R.lay cs).watom := by
    funext c z; cases z <;> simp only [Layout.watom, Par.lay, live_take R cs hr]
  unfold Layout.uprods Layout.wform; rw [w, usp_eq, usp_eq]
theorem P_upd {T : Task} (L : Packed.Layout FP EP Id T) (x y z w : EP) (s1 s2 : Nat → EP) :
    ({ L with ς := x, γ := y, γ1 := z, γ2 := w, s1 := s1, s2 := s2 } : Packed.Layout FP EP Id T).P = L.P := rfl
attribute [local irreducible] Par.task Task.M1 Task.M2 Task.M Real.at' in
theorem lay_part (R : Par) (cs : List Common) {r : Nat} (hr : 11 ≤ r) : (R.lay (cs.take r)).P = (R.lay cs).P ∧
    (R.lay (cs.take r)).Φ = (R.lay cs).Φ ∧ (R.lay (cs.take r)).ς = (R.lay cs).ς ∧ (R.lay (cs.take r)).γ = (R.lay cs).γ ∧
    (13 ≤ r → (R.lay (cs.take r)).γ1 = (R.lay cs).γ1) := by
  have e : R.lay (cs.take r) = { R.lay cs with ς := (R.lay (cs.take r)).ς, γ := (R.lay (cs.take r)).γ, γ1 := (R.lay (cs.take r)).γ1, γ2 := (R.lay (cs.take r)).γ2, s1 := (R.lay (cs.take r)).s1, s2 := (R.lay (cs.take r)).s2 } := by
    unfold Par.lay
    rw [live_take R cs (by omega), opened_take R cs (by omega), uSum_take cs (by omega)]
  exact ⟨(congrArg Layout.P e).trans (P_upd _ _ _ _ _ _ _), rfl, pCoin_take R cs (by omega) 1, pCoin_take R cs (by omega) 0,
    fun x => pCoin_take R cs (by omega) 0⟩
attribute [local irreducible] Par.task Par.lay Task.M1 Task.M2 Task.M Par.opening Par.gives Par.pDeal Par.gateP

variable {R : Par}
theorem send_give (v : View) (i : Id) (tr : List Reply) : (R.sendP v i tr).give =
    if tr.length = 0 then R.pDeal v i else if tr.length ≤ 9 then ⟨R.gives v i tr, []⟩ else .nil := by
  unfold Par.sendP
  simp only []
  repeat' split
  all_goals rfl
theorem send_sum (v : View) (i : Id) (tr : List Reply) : (R.sendP v i tr).sum =
    if (tr.length = 5 ∧ i ∈ R.D) ∨ tr.length = 11 ∨ tr.length = 13 then
      ⟨addPad v.s.p (.show (tr.length + 2)) (grp R tr.length) i
        (terms R (tr.map (·.com)) tr.length i (R.onS v i tr) (R.onW v i tr)), []⟩ else .nil := by
  unfold Par.sendP terms grp
  simp only []
  by_cases r5 : tr.length = 5
  · by_cases d : i ∈ R.D <;> simp only [r5, d] <;> rfl
  by_cases r11 : tr.length = 11
  · simp only [r11]; rfl
  by_cases r13 : tr.length = 13
  · simp only [r13]; rfl
  simp only [r5, r11, r13, false_and, false_or, if_false]
  repeat' split
  all_goals rfl
noncomputable def entOf (R : Par) (cs : List Common) (r : Nat) (i : Id) (a b : Nat → FP) (u : Nat → Fq) : Vec :=
  let el := fun e => tab 12 fun t => b (Layout.iel R.task e t)
  if r = 15 then R.gateP i cs a b u else if i ∉ R.D then .nil
  else if r = 10 then ⟨el 0 ++ el 1, tab 32 fun t => u (2816 * R.task.Kc + 32 + t)⟩
  else if r = 12 then ⟨el 2, []⟩ else if r = 14 then ⟨el 3, []⟩ else .nil
theorem send_ent (v : View) (i : Id) (tr : List Reply) : (R.sendP v i tr).ent =
    entOf R (tr.map (·.com)) tr.length i (R.onS v i tr) (R.onW v i tr) (R.onQ v i tr) := by
  unfold Par.sendP entOf
  simp only []
  by_cases a : tr.length = 0
  · simp only [a, Nat.reduceEqDiff, if_true, if_false, ite_self]
  by_cases b : tr.length ≤ 9
  · simp only [a, b, if_true, if_false, show ¬ tr.length = 15 by omega, show ¬ tr.length = 10 by omega,
      show ¬ tr.length = 12 by omega, show ¬ tr.length = 14 by omega, ite_self]
  by_cases c : tr.length = 11
  · simp only [c, Nat.reduceEqDiff, Nat.reduceLeDiff, if_true, if_false, ite_self]
  by_cases d : tr.length = 13
  · simp only [d, Nat.reduceEqDiff, Nat.reduceLeDiff, if_true, if_false, ite_self]
  simp only [a, b, c, d, if_false]
  repeat' split
  all_goals rfl
theorem addPad_ext {F : Type} [Field F] {st st' : Amt F} {l : Lab} {G : List Id} {i : Id} {L L' : List F} (hl : L'.length = L.length)
    (e : ∀ n, n < L.length → L'.getD n 0 + padAt st' l G i n = L.getD n 0 + padAt st l G i n) :
    addPad st' l G i L' = addPad st l G i L := by
  unfold addPad
  refine List.ext_getElem (by simp [hl]) fun n h1 h2 => ?_
  have hn : n < L.length := by simpa using h2
  have := e n hn
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, List.getElem?_eq_getElem (hl ▸ hn)] at this
  simpa only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, Option.getD_some] using this
theorem terms_len (cs r i) (a b : Nat → FP) : (terms R cs r i a b).length =
    if r = 5 then 648 * R.task.K else if r = 11 then 12 * (2 * R.task.M1 - 2) else if r = 13 then 12 * (2 * R.task.M2 - 1 + 1) else 0 := by
  have fl : ∀ (J : List Nat) (G : Nat → List FP), (∀ j, (G j).length = 12) → (J.flatMap G).length = 12 * J.length := fun J G e => by
    induction J with
    | nil => rfl
    | cons j J ih => rw [List.flatMap_cons, List.length_append, ih, e, List.length_cons]; omega
  have c : ∀ cs i x y z, (R.foldTerm cs i x y z).length = 12 := fun _ _ _ _ _ => by
    simp only [Par.foldTerm, coords, tab, List.length_map, List.length_range]; exact spec_fields.1.1
  unfold terms
  simp only []
  repeat' split
  · simp [tab]
  · rw [fl _ _ fun _ => c _ _ _ _ _]; simp [tab]
  · rw [fl _ _ fun _ => c _ _ _ _ _]; simp [tab]
  · rfl
theorem terms_take (cs : List Common) (r : Nat) (i : Id) (a b : Nat → FP) : terms R (cs.take r) r i a b = terms R cs r i a b := by
  by_cases r5 : r = 5
  · rw [r5]; simp only [terms, if_true, uval_take R cs (show 2 ≤ 5 by omega)]
  by_cases r11 : r = 11
  · have e := lay_part R cs (show 11 ≤ 11 by omega)
    rw [r11, (terms_fold _ _ _ _).1, (terms_fold _ _ _ _).1, e.1, e.2.1, e.2.2.1, e.2.2.2.1]
  by_cases r13 : r = 13
  · have e := lay_part R cs (show 11 ≤ 13 by omega)
    rw [r13, (terms_fold _ _ _ _).2, (terms_fold _ _ _ _).2, e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2 (by omega)]
  · simp only [terms, r5, r11, r13, if_false]

variable (h : R.Ok) (k : R.pk) {c0 : List Common}
include h k
theorem terms_congr (r : Nat) (i : Id) (hi : r = 5 → i ∈ R.D) (O : OpenSpec R) {a a' b b' : Nat → FP}
    (ea : ∀ n, n < nS R.task → a' n = a n) (eb : i ∈ R.D → ∀ n, n < nW R.task → b' n = b n) :
    terms R c0 r i a' b' = terms R c0 r i a b := by
  have o := P_ok h k c0
  have A : ∀ n, n < (R.lay c0).P.nS → upE a' n (ptE i) = upE a n (ptE i) := fun n hn => congrArg XP.emb (ea n hn)
  have B : i ∈ R.D → ∀ n, n < (R.lay c0).P.nW → upE b' n (ptE i) = upE b n (ptE i) := fun d n hn => congrArg XP.emb (eb d n hn)
  have c := term_congr (S := R.places) (D := R.D) (ς := (R.lay c0).ς) (γ := (R.lay c0).γ) (γ1 := (R.lay c0).γ1) o A B
  by_cases r5 : r = 5
  · have ou := Layout.oS_lt (T := R.task)
    have bw := Layout.baseW_eq (T := R.task)
    simp only [terms, r5, if_true]
    refine List.map_congr_left fun x hx => ?_
    have := List.mem_range.1 hx
    rw [O.ucongr c0 x b' b (eb (hi r5)), eb (hi r5) _ (by unfold oE at bw; omega)]
  by_cases r11 : r = 11
  · simp only [r11, (terms_fold _ _ _ _).1, fun j => (c j).1]
  by_cases r13 : r = 13
  · simp only [r13, (terms_fold _ _ _ _).2, fun j => (c j).2]
  · simp only [terms, r5, r11, r13, if_false]

variable {t : RunSt} {ω : Om} (g : Good R ω t c0) (O : OpenSpec R) {a' : Nat → Nat → FP} {b' : Nat → FP} {c' : Nat → Fq}
  (T : Tg R c0 (secS R ω t) (secW R ω t) (secQ R ω t) a' b' c') {ω' : Om} (N : Near ω' (core R t c0 a' b' c' ω))
include g O T N
theorem gate_same (hς : (R.lay c0).ς ≠ 0) {j : Id} (hj : j ∈ R.hon R.places) :
    R.gateP j c0 (atS R ω' t j) (atW R ω' t j) (atQ R ω' t j) = R.gateP j c0 (atS R ω t j) (atW R ω t j) (atQ R ω t j) := by
  have o := P_ok h k c0
  have dP : XP.dim = 12 := spec_fields.1.1
  have dQ : XQ.dim = 32 := Setting.dimQ
  obtain ⟨A, B, A', B', l, l', m, eS, eW⟩ := exists_lift h k g a' b'
  have sS := fun n hn => sh_S h k g O T N (hon_sub hj) (n := n) hn
  have x' := Prog.lxy_congr o (upE (atW R ω' t j)) B' (a := upE (atS R ω' t j)) (x := ptE j) (a' := A') (fun n hn =>
    (congrArg XP.emb (sS n (Nat.lt_add_right 12 hn))).trans (eS j hj n hn).2) (R.lay c0).ς (R.lay c0).γ (R.lay c0).γ1 (R.lay c0).γ2
  have y := Prog.lxy_congr o (upE (atW R ω t j)) B (fun n hn => (eS j hj n hn).1) (R.lay c0).ς (R.lay c0).γ (R.lay c0).γ1 (R.lay c0).γ2
  have z := gate_S o m (lift_same h k T l l') (sepEC h k c0) (ptE j)
  have c1 : cmb XP (nS R.task) (R.lay c0).γ (atS R ω' t j) = cmb XP (nS R.task) (R.lay c0).γ (atS R ω t j) :=
    (cmb_congr _ _ _ fun n hn => sS n (dP ▸ hn)).trans (cmb_steps _ _ _ _ _ (fun s hs => T.cS s (List.mem_range.1 hs)) _)
  unfold Par.gateP
  simp only []
  rw [x'.1, x'.2, z.1, z.2, y.1, y.2]
  have c1' : Packed.comb (fun _ => eltAt XP (atS R ω' t j) (nS R.task)) (nS R.task) (upE (atS R ω' t j)) (R.lay c0).γ (XP.emb (ptP j))
      = Packed.comb (fun _ => eltAt XP (atS R ω t j) (nS R.task)) (nS R.task) (upE (atS R ω t j)) (R.lay c0).γ (XP.emb (ptP j)) := c1
  rw [c1']
  split
  · rename_i iS
    have hS : j ∈ R.hon R.S := mem_hon.2 ⟨iS, (mem_hon.1 hj).2⟩
    have sW := fun n hn => sh_W h k g O T N iS (n := n) hn
    have w' := Prog.lw_congr o (upE (atS R ω' t j)) A' (b := upE (atW R ω' t j)) (b' := B') (x := ptE j) (fun n hn =>
      (congrArg XP.emb (sW n (Nat.lt_add_right 12 hn))).trans (eW j hS n hn).2) (R.lay c0).ς (R.lay c0).γ (R.lay c0).γ1 (R.lay c0).γ2
      (R.lay c0).s1 (R.lay c0).s2
    have w := Prog.lw_congr o (upE (atS R ω t j)) A (fun n hn => (eW j hS n hn).1) (R.lay c0).ς (R.lay c0).γ (R.lay c0).γ1
      (R.lay c0).γ2 (R.lay c0).s1 (R.lay c0).s2
    have zw := gate_W o m (lift_same h k T l l') (sepEC h k c0) (by rw [κ_eq h k]; have := fb_eq h k; omega)
      (by rw [P_sl]; exact XP.hom.zero) (lift_z h k T l l' g.rel hς (R.lay c0).s1 (R.lay c0).s2) (ptE j)
    have c2 : Packed.comb (fun _ => eltAt XP (atW R ω' t j) (nW R.task)) (nW R.task) (upE (atW R ω' t j)) (R.lay c0).γ (XP.emb (ptP j))
        = Packed.comb (fun _ => eltAt XP (atW R ω t j) (nW R.task)) (nW R.task) (upE (atW R ω t j)) (R.lay c0).γ (XP.emb (ptP j)) :=
      (cmb_congr XP _ _ fun n hn => sW n (dP ▸ hn)).trans (cmb_step XP _ _ T.cW _ _)
    have c3 : cmb XQ (2816 * R.task.Kc) (R.pCoinQ c0) (atQ R ω' t j) = cmb XQ (2816 * R.task.Kc) (R.pCoinQ c0) (atQ R ω t j) :=
      (cmb_congr XQ _ _ fun n hn => sh_Q h k g O T N iS (by unfold Task.n2; omega)).trans (cmb_step XQ _ _ T.cq _ _)
    unfold cmb at c3
    rw [w'.1, w'.2.1, w'.2.2, zw.1, zw.2.1, zw.2.2, w.1, w.2.1, w.2.2, c2, c3]
  · rfl

theorem core_peek : SamePeek R ω ω' := fun j hj J => by
  have A := core_adm h k g O T
  have V := view_coreJ h k g O T N j J
  have p := pDeal_p h k A (fun l hl => V.1 l (deal_mid hl)) hj
  have q := pDeal_q h k (fun _ => dV_poly h _ _ _ _) fun l hl => V.2 l (deal_mid hl)
  generalize R.pDeal (view R.C ω' j J) j = x at p q
  generalize R.pDeal (view R.C ω j J) j = y at p q
  cases x; cases y; cases p; cases q; rfl

theorem core_send (S : Struct R t c0) (hς : (R.lay c0).ς ≠ 0) : ∀ j ∈ R.hon R.places, ∀ r, r ≤ 16 →
    let m := R.sendP (R.viewAt ω t j) j ((t.tr j).take r); let m' := R.sendP (R.viewAt ω' t j) j ((t.tr j).take r)
    m'.sum = m.sum ∧ m'.ent = m.ent ∧ m'.give = m.give := by
  intro j hj r hr
  have cs : ((t.tr j).take r).map (·.com) = c0.take r := by rw [← S.coms j hj, List.take_take, Nat.min_eq_left hr, List.map_take]
  have len : ((t.tr j).take r).length = r := by have := S.long hj; rw [List.length_take]; omega
  have A := core_adm h k g O T
  have V := view_core h k g O T N j
  have bd := bounds h k
  have sS := fun n hn => sh_S h k g O T N (hon_sub hj) (n := n) hn
  have sW := fun (d : j ∈ R.D) n hn => sh_W h k g O T N (D_subS k d) (n := n) hn
  refine ⟨?_, ?_, ?_⟩
  · rw [send_sum, send_sum, cs, len]
    split
    · rename_i c
      have hg : j ∈ R.hon (grp R r) ∧ (grp R r).Nodup := by
        unfold grp; split
        · exact ⟨mem_hon.2 ⟨by rcases c with c | c; exact c.2; omega, (mem_hon.1 hj).2⟩, PE.D_nodup h⟩
        · exact ⟨hj, pl_nodup h k⟩
      have d5 : r = 5 → j ∈ R.D := fun e => by rcases c with c | c; exact c.2; omega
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
      have md : Mid (.show (r + 2)) := by
        constructor <;> intro e <;> have := congrArg Fin.val (Sum.inr.inj e) <;> simp only [] at this <;> omega
      have e1 : (fun a b => (amt R t c0 a' b' c' ω).p (.show (r + 2)) a b n) = padAmt (grp R r) (R.hon (grp R r))
          (padU R c0 (atS R ω t) (atW R ω t) (secS R ω t) a' (secW R ω t) b' r n) := by
        funext a b
        simp only [amt, amtOf, amtP, Lab.show, padD, hn, Nat.mod_lt _ (show 0 < 32 by omega), if_true,
          show (r + 2) % 32 - 2 = r by omega]
      rw [PE.padAt_sh V.1 md, e1, PE.padAmt_spec (H := R.hon (grp R r)) hg.2 (hg.2.filter _) hon_sub (padU_sum h k g O T r n) j hg.1]
      have e2 := terms_congr h k (c0 := c0) r j d5 O (fun n hn => sS n (Nat.lt_add_right 12 hn))
        fun d n hn => sW d n (Nat.lt_add_right 12 hn)
      unfold atS atW at e2
      rw [e2]; unfold padU atS atW; grind
    · rfl
  · rw [send_ent, send_ent, cs, len]
    unfold entOf
    simp only []
    split
    · have e : ∀ a b u, R.gateP j (c0.take r) a b u = R.gateP j c0 a b u := fun a b u => by
        unfold Par.gateP; rw [lay_take R c0 (by omega), pCoinQ_take R c0 (by omega)]
      rw [e, e, onS_take R _ j _ (by omega), onS_take R _ j _ (by omega), onW_take R _ j _ (by omega), onW_take R _ j _ (by omega),
        onQ_take R _ j _ (by omega), onQ_take R _ j _ (by omega)]
      exact gate_same h k g O T N hς hj
    split
    · rfl
    rename_i d
    have d : j ∈ R.D := byContradiction d
    have bw := Layout.baseW_eq (T := R.task)
    have el : 5 ≤ r → ∀ e, e < 4 → (tab 12 fun x => R.onW (R.viewAt ω' t j) j ((t.tr j).take r) (Layout.iel R.task e x))
        = tab 12 fun x => R.onW (R.viewAt ω t j) j ((t.tr j).take r) (Layout.iel R.task e x) := fun r5 e he => by
      rw [onW_take R _ j _ r5, onW_take R _ j _ r5]
      refine List.map_congr_left fun x hx => ?_
      have hx := List.mem_range.1 hx
      have := sW d (Layout.iel R.task e x) (by unfold Layout.iel; omega)
      rw [mvW, dV, T.coin _ (by unfold Layout.iel; omega) (by unfold Layout.iel; omega)] at this
      unfold atW at this; rw [this]; grind
    split
    · rw [el (by omega) 0 (by omega), el (by omega) 1 (by omega), onQ_take R _ j _ (by omega), onQ_take R _ j _ (by omega)]
      congr 1
      refine List.map_congr_left fun x hx => ?_
      have hx := List.mem_range.1 hx
      have := sh_Q h k g O T N (D_subS k d) (n := 2816 * R.task.Kc + 32 + x) (by unfold Task.n2; omega)
      rw [dV, T.coinq x hx] at this
      unfold atQ at this; rw [this]; grind
    split
    · rw [el (by omega) 2 (by omega)]
    split
    · rw [el (by omega) 3 (by omega)]
    · rfl
  · rw [send_give, send_give, len]
    split
    · have p := pDeal_p h k A (fun l hl => V.1 l (deal_mid hl)) (hon_sub hj)
      have q := pDeal_q h k (fun _ => dV_poly h _ _ _ _) fun l hl => V.2 l (deal_mid hl)
      generalize R.pDeal (R.viewAt ω' t j) j = x at p q
      generalize R.pDeal (R.viewAt ω t j) j = y at p q
      cases x; cases y; cases p; cases q; rfl
    split
    · congr 1
      unfold Par.gives
      simp only [cs, len]
      refine List.map_congr_left fun x hx => ?_
      have hx := List.mem_range.1 hx
      have lv := (live_ok R c0).1
      have mk : R.task.maskNo (R.live (c0.take r)) (r + 2) x = R.task.maskNo (R.live c0) (r + 2) x := by
        by_cases r2 : 2 ≤ r
        · rw [live_take R c0 r2]
        · unfold Task.maskNo
          simp only [show ¬ r + 2 = 5 by omega, show ¬ r + 2 = 6 by omega, show ¬ r + 2 = 11 by omega, false_and, if_false]
      have lt : R.task.maskNo (R.live c0) (r + 2) x < R.task.wd * nD R.task := by
        have m := R.task.maskNo_kind lv hx
        unfold nD Task.IsZero at *
        simp only [Nat.mul_add] at m ⊢
        omega
      have ex : ∃ p, Opens R c0 (R.task.maskNo (R.live c0) (r + 2) x) p := ⟨(r + 2, x), hx, rfl⟩
      have u := R.task.maskNo_inj lv (choose_spec ex).1 hx (choose_spec ex).2
      rw [mk, O.take _ _ _ r x (by omega) hx, O.take _ _ _ r x (by omega) hx,
        zAt_sh h k A (fun l hl => V.1 l (deal_mid hl)) hj lt, dZ, dif_pos ex, u.1, u.2,
        ← O.congr _ _ _ _ hx fun m hm => sS m (Nat.lt_add_right 12 hm)]
      unfold atS; grind
    · rfl

end E2E.PP
