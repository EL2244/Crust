import Model.AR.PhK
import Model.AR.EmU
import Model.AR.FnA
import Model.AR.AvE
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {s : RWorld K} {x y : SB K} {σ : Sh K} {z v : RW K} {P Q : RProc K} {κ κ' : Kap}
  {th t t' : Y} {m m' : Inner}

theorem pG_eq {U : Setup} (e1 : Q.hd = P.hd) (e2 : Q.i = P.i) : pG U Q = pG U P := by unfold pG; rw [e1, e2]
theorem toG_eq {U : Setup} (e1 : Q.hd = P.hd) (e2 : Q.i = P.i) (n : Tn) : toG U Q n = toG U P n := by unfold toG RProc.at; rw [e1, e2]
theorem PSent.lt (h : PSent c s x σ P κ th t m) : ∀ j ∈ pG c.U P, P.pk j < x.1.names.length := fun j hj =>
  let ⟨_, _, co, _⟩ := h.core; co.pk_lt j (pG_others hj)
theorem ps_partySlot (I : Inv c none s x σ z) (h : PSent c s x σ P κ th t m) :
    ∃ Q m₁ ρ P' cm k, PPartySlot c s x σ z Q m₁ ρ P' cm k ∧ ρ.rid = κ.1 ∧ Twin c.U x.1 P Q := by
  obtain ⟨_, _, _, _, a, b, e, R, _⟩ := h.rdy
  obtain ⟨_, co⟩ := a.core'
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (co.static.kh (by rw [h.batch]; nofun)).1
  obtain ⟨Q, m₁, ρ, P', cm, St, er, tw, -⟩ := ready_partySlot I a b e R hk
  exact ⟨Q, m₁, ρ, P', cm, k, St, er, tw⟩
/-- One run has one task; one th of a batch has one run. -/
theorem PSent.task (I : Inv c none s x σ z) (h : PSent c s x σ P κ th t m) {u} (h' : PSent c s x σ Q κ' u t' m') :
    (κ'.1 = κ.1 → Q.hd = P.hd) ∧ (κ'.2.1 = κ.2.1 → κ'.1 = κ.1) := by
  obtain ⟨_, _, ρ, R, a, b, er, ⟨-, -, -, -, _, -, ch, -⟩, et⟩ := h.rdy
  obtain ⟨_, _, ρ', R', a', b', er', ⟨-, -, -, -, _, -, ch', -⟩, et'⟩ := h'.rdy
  obtain ⟨_, co⟩ := a.core'; obtain ⟨_, co'⟩ := a'.core'
  refine ⟨fun e => (co'.same_rid I.sound co (er'.trans (e.trans er.symm))).1, fun e => ?_⟩
  rw [et] at ch; rw [et', e] at ch'
  exact (ChainB.inj I.sound ch' ch).1
theorem PSent.twin (I : Inv c none s x σ z) (h : PSent c s x σ P κ th t m) {m₀ hs ρ R} (a' : Sent c s x Q m₀ hs ρ) (b' : Sealed c.U x Q)
    (er : ρ.rid = κ.1) (rd : Ready c s x σ Q R κ.1) (ei : P.i = Q.i) : Twin c.U x.1 P Q := by
  obtain ⟨A, _, _, _, _, k, S1, f1, t1⟩ := ps_partySlot I h
  obtain ⟨_, co⟩ := a'.core'
  obtain ⟨k', hk⟩ := Option.isSome_iff_exists.1 (co.static.kh (by rw [rd.1]; nofun)).1
  obtain ⟨B, _, _, _, _, S2, f2, t2, -⟩ := ready_partySlot I a' b' er rd hk
  obtain ⟨_, _, _, _, a, -⟩ := h.rdy
  exact (I.toInv0.base.twin a a' ei (t1.eqs.2.2.1.symm.trans ((S1.same I S2 (f2.trans f1.symm)).1.symm.trans t2.eqs.2.2.1))).1
theorem PSent.tl (h : PSent c s x σ P κ th t m) : ∀ e ∈ toG c.U P .wListed, e.2 ∈ others c.U P := fun e he => by
  rw [toG_pG h.batch] at he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
  exact pG_others hj
theorem PSent.same (I : Inv c none s x σ z) (h : PSent c s x σ P κ th t m) (h' : PSent c s x σ Q κ' th t' m') :
    κ' = κ ∧ t' = t ∧ Q.hd = P.hd ∧ (P.i = Q.i → Twin c.U x.1 P Q ∧ m = m') := by
  have e := Hs.inj I.sound h'.sign h.sign
  injection e with e1 e2 e3
  have ek : κ' = κ := Prod.ext ((h.task I h').2 e1) (Prod.ext e1 (Prod.ext e2 e3))
  subst ek
  have e5 : t' = t := h'.view.fn h.view
  subst e5
  refine ⟨rfl, rfl, (h.task I h').1 rfl, fun ei => ?_⟩
  obtain ⟨_, _, _, _, a', b', er', rd', -⟩ := h'.rdy
  have tw := h.twin I a' b' er' rd' ei
  have q := tw.rest
  have eo : Q.out = P.out ∧ Q.share = P.share := by rw [q]; exact ⟨rfl, rfl⟩
  have m1 : m.1 = m'.1 := by rw [h.ent, h'.ent, eo.1, eo.2]
  have g := h'.tags
  rw [← m1, toG_eq tw.eqs.1 tw.eqs.2.1] at g
  exact ⟨tw, Prod.ext m1 (tw.tags h.tl h.tags g)⟩
theorem PSent.sh {σ' : Sh K} (h : PSent c s x σ P κ th t m) (e : σ' = { σ with precs := σ'.precs }) : PSent c s x σ' P κ th t m := by
  generalize σ'.precs = d at e
  subst e
  have r : Reg c s x { σ with precs := d } = Reg c s x σ := by
    funext n P m hs ρ; exact propext ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩
  have q : Ready c s x { σ with precs := d } = Ready c s x σ := by
    funext P Q t; unfold Ready Last Lists Ent Open; rw [r]
  exact ⟨q ▸ h.rdy, h.ok, h.log, h.sign, h.view, h.ent, h.tags⟩
theorem ps_tagged (I : Inv c none s x σ z) {k i j} (q : (look x.1.priv (k, .vtag i j th none)).isSome) : Hot x k ∨ PTagged c s x σ i th :=
  let ⟨_, q⟩ := Option.isSome_iff_exists.1 q; (I.ps.tag _ _ _ _ _ q).imp_right PTied.tagged
theorem ps_tied {s' σ'} (B : Ground c s x σ) (M : Mono s x σ z s' y σ' v) {k i j} (h : Hot x k ∨ PTied c s x σ k i j th) :
    Hot y k ∨ PTied c s' y σ' k i j th :=
  h.imp (·.grow M.grow) fun ⟨P, κ, t, m, a, b⟩ =>
    ⟨P, κ, t, m, M.psent B a, b.imp (fun ⟨b1, b2, b3⟩ => ⟨b1, b2, (M.grow.name (a.lt j b2)).trans b3⟩) (M.bound B)⟩
theorem ps_bad {R : Par} (ok : R.Ok) : (R.S.filter R.C).length ≤ R.f :=
  Nat.le_trans (List.Nodup.length_le_of_subset ((nodup_of_ltL ok.S_sorted).filter R.C) (l₂ := R.cOld) fun j hj =>
    List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true (ok.S_old j (List.mem_filter.1 hj).1)⟩, (List.mem_filter.1 hj).2⟩) ok.S_cor
/-- A quorum for A whose tags have come launches the request. -/
theorem PSent.bound (I : Inv c none s x σ z) (h : PSent c s x σ P κ th t m) {L : List Id} (w : Wide c.U P.hd P.i (κ.2.2.2.take 32) L)
    (a : ∀ j ∈ pG c.U P, j ∈ L → Hot x (x.1.name (P.pk j)) ∨ PTagged c s x σ j th) : Bound c s x σ κ := by
  refine Classical.byContradiction fun nb => nb ⟨P, th, t, m, L, h, w, fun j hj hL => ?_⟩
  obtain ⟨_, _, co, _⟩ := h.core
  obtain ⟨j1, j2⟩ := tw_mem_hon.1 hj
  by_cases e : j = P.i
  · exact ⟨P, th, t, m, h, e.symm⟩
  have hg := (pG_mem (U := c.U) (P := P)).2 ⟨j1, e⟩
  rcases a j hg hL with q | ⟨Q, _, _, _, g, q⟩
  · exact (q.not_cold ((I.toInv0.says co).cold j (pG_others hg) j2)).elim
  · obtain ⟨rfl, -⟩ := h.same I g
    exact ⟨Q, _, _, _, g, q.resolve_right nb⟩
theorem PSent.full (I : Inv c none s x σ z) (h : PSent c s x σ P κ th t m)
    (a : ∀ j ∈ RO.bound c.U P.hd P.i (κ.2.2.2.take 32), Hot x (x.1.name (P.pk j)) ∨ PTagged c s x σ j th) : Bound c s x σ κ :=
  h.bound I h.ok.2.1.2.2.2 fun j hj hL => a j (List.mem_filter.2 ⟨hj, decide_eq_true hL⟩)
theorem PSent.opened (I : Inv c none s x σ z) (h : PSent c s x σ P κ th t m) {u : Nat}
    (sl : SealedAt x P th none (RO.bound c.U P.hd P.i (κ.2.2.2.take 32)) u) (o : (look x.1.opened (x.1.name u)).isSome) : Bound c s x σ κ := 
  h.full I fun j hj => (sl.allTags I.sound o j hj).elim (fun q => .inl (.ofVal q)) (ps_tagged I)
theorem ps_cnt (p q : Id → Bool) (i : Id) : ∀ l : List Id, l.Nodup → (∀ j ∈ l, p j = true → j = i ∨ q j = true) →
    (l.filter p).length ≤ (l.filter q).length + (if i ∈ l then 1 else 0)
  | [], _, _ => Nat.le_refl _
  | a :: l, nd, h => by
    have n := List.nodup_cons.1 nd
    have ih := ps_cnt p q i l n.2 fun j hj => h j (List.mem_cons_of_mem _ hj)
    have ha := h a List.mem_cons_self
    by_cases e : a = i
    · subst e
      rw [if_neg n.1] at ih; rw [if_pos List.mem_cons_self]
      simp only [List.filter_cons]; split <;> split <;> simp <;> omega
    · have : (i ∈ a :: l) ↔ i ∈ l := by simp [Ne.symm e]
      simp only [this, List.filter_cons]
      cases pa : p a
      · simp only [Bool.false_eq_true, if_false]; split <;> simp <;> omega
      · rw [(ha pa).resolve_left e]; simp; omega
/-- The seal of an honest place holds a key that is cold. -/
theorem PSent.ng (I : Inv c none s x σ z) (h : PSent c s x σ P κ th t m) {u : Nat}
    (sl : SealedAt x P th none (RO.bound c.U P.hd P.i (κ.2.2.2.take 32)) u) : ¬ Gone x (x.1.name u) := by
  obtain ⟨_, _, co, _⟩ := h.core
  have ok := co.static.ok
  refine Classical.byContradiction fun g => ?_
  have g := Classical.not_not.1 g
  have w := h.ok.2.1.2.2.2.1
  have a := ps_cnt (fun j => decide (j = P.i ∨ j ∈ inMask (κ.2.2.2.take 32) 0)) (c.U.par P.hd).C P.i _ (nodup_of_ltL ok.S_sorted) fun j hj q => by
    refine Classical.or_iff_not_imp_left.2 fun ne => Classical.byContradiction fun b => ?_
    have hg := (pG_mem (U := c.U) (P := P)).2 ⟨hj, ne⟩
    exact sl.not_gone (List.mem_filter.2 ⟨hg, decide_eq_true ((_root_.of_decide_eq_true q).resolve_left ne)⟩)
      ((I.toInv0.says co).cold j (pG_others hg) (by simpa using b)) g
  have b : ((c.U.par P.hd).S.filter (c.U.par P.hd).C).length ≤ (c.U.com P.hd.desc).f := ps_bad ok
  have d := (c.U.fit P.hd.desc).1
  unfold Cmt.need at w; unfold Cmt.f at b
  split at a <;> omega
/-- The record behind a name of kind none. -/
theorem ps_named (I : Inv c none s x σ z) {i ids l} (h : .vk th i none ids l ∈ x.1.names) (ng : ¬ Gone x (.vk th i none ids l)) : ∃ ρ m P sk,
    look σ.precs (.vk th i none ids l) = some ρ ∧ PSent c s x σ P ρ.κ th ρ.th m ∧ (ρ.P.pk = P.pk ∧ ρ.P.i = P.i ∧ ρ.P.hd = P.hd) ∧
      SealedAt x P th none (bound c.U P.hd P.i (ρ.κ.2.2.2.take 32)) sk ∧ x.1.name sk = .vk th i none ids l ∧ P.i = i ∧
      ρ.P.p = P.p ∧ ρ.P.rk = P.rk ∧ ρ.P.t.tr = P.t.tr := by
  obtain ⟨ρ, hr⟩ := Option.isSome_iff_exists.1 (I.ps.vk _ _ _ _ h)
  obtain ⟨m, P, t, sk, a, b, d, e, -, f⟩ := (I.ps.recs _ _ hr).resolve_right fun q => ng q.1
  obtain ⟨_, _, g, _⟩ := d.isVk
  rw [e] at g; injection g with g1 g2
  subst g1
  exact ⟨ρ, m, P, sk, hr, a, b, d, e, g2.symm, f⟩
/-- The messages that wait under the name of a clone are its own. -/
theorem ps_pend (I : Inv c none s x σ z) (h : PSent c s x σ P κ th t m) {ids l} (ng : ¬ Gone x (.vk th P.i none ids l)) :
    ∀ d ∈ x.1.pend, d.sk = .vk th P.i none ids l → d.m = m ∧ d.hs = [] := fun d hd q => by
  obtain ⟨a, b⟩ := I.ps.pend d hd (by rw [q]; rfl)
  obtain ⟨ρ, Q, t, sk, b, -, sl, e, -⟩ := b.resolve_right (q ▸ ng)
  obtain ⟨_, _, g, _⟩ := sl.isVk
  rw [e, q] at g; injection g with g1 g2
  subst g1
  exact ⟨((h.same I b).2.2.2 g2).2.symm, a⟩
/-- A real process with the phase φ, as it was before the last reply of its batch. -/
theorem Here.psent (I : Inv c none s x σ z) {rid cs k m₁ ρ P' cm φ} (He : Here c s x σ z P rid cs k Q m₁ ρ P' cm)
    (h : PhReal c s x σ P rid k cs φ) : ∃ P₀ t m, PSent c s x σ P₀ (rid, P.th, φ.I, φ.ms ++ φ.M) φ.th1 t m ∧
      P₀.pk = P.pk ∧ P₀.i = P.i ∧ P₀.hd = P.hd ∧ P₀.out = P.out ∧ P₀.share = P.share ∧ (φ.r = 1 → t = φ.th) := by
  obtain ⟨R, th, t, m, ps, ei⟩ := h.beg
  cases ps.sign.fn h.sign
  obtain ⟨P₀, m₀, hs, ρ₀, a1, a2, a3, a4, -⟩ := He.rdy
  have ⟨_, _, _, _, _, _, _, eP⟩ := a4
  have e1 : P₀.pk = P.pk ∧ P₀.i = P.i ∧ P₀.hd = P.hd ∧ P₀.out = P.out ∧ P₀.share = P.share := by rw [eP]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have tw := ps.twin I a1 a2 a3 a4 (ei.trans e1.2.1.symm)
  have q := tw.rest
  have eo : P₀.out = R.out ∧ P₀.share = R.share ∧ csOf P₀ = csOf R ∧ (P₀.at c.U).f = (R.at c.U).f := by rw [q]; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨eh, ej, -⟩ := tw.eqs
  refine ⟨P₀, t, m, ⟨⟨m₀, hs, ρ₀, P, a1, a2, a3, a4, rfl⟩, by rw [eh, ej, eo.2.2.1]; exact ps.ok, by rw [eh, ej]; exact ps.log, ps.sign, ps.view,
    by rw [eo.1, eo.2.1]; exact ps.ent, ?_⟩, e1.1, e1.2.1, e1.2.2.1, e1.2.2.2.1, e1.2.2.2.2, fun r => ps.view.fn (h.one r)⟩
  rw [toG_eq eh ej]
  refine ⟨ps.tags.1, fun e he => ?_⟩
  rw [ej, eo.2.2.2, ← tw.pk _ (ps.tl _ (List.of_mem_zip he).1)]
  exact ps.tags.2 e he

theorem ps_mono (st : SealStep x z y v) {pr : List (KN K × PRec K)} (hp : ∀ a r, look σ.precs a = some r → look pr a = some r) :
    Mono s x σ z s y { σ with precs := pr } v := { fn_mono (s := s) (σ := σ) st σ.frecs with precs := hp }
/-- A step of the store that touches sums of phases only. -/
theorem ps_left (H : RInv c s x σ z) (st : SealStep x z y v) {pr : List (KN K × PRec K)}
    (hp : ∀ a r, look σ.precs a = some r → look pr a = some r)
    (vk : ∀ t i w ids l, .vk t i (some w) ids l ∈ y.1.names → .vk t i (some w) ids l ∈ x.1.names)
    (op : ∀ n, isPh n = false → (look y.1.opened n).isSome → (n.opens = some .seed ∨ n.opens = some .run ∨ ∃ t i w ids l, n = .vk t i w ids l) →
      (look x.1.opened n).isSome)
    (nd : ((y.1.pend.filter (!isFail ·.sk)).map (·.sk)).Nodup) (lk : y.1.link = x.1.link)
    (pend : ∀ e ∈ y.1.pend, e ∈ x.1.pend ∨ (isPh e.sk = true ∧ e.hs = [] ∧ ∃ ρ, PReg c s y { σ with precs := pr } e.sk ρ e.m))
    (recs : ∀ n ρ, look pr n = some ρ → look σ.precs n = some ρ ∨ ∃ m, PReg c s y { σ with precs := pr } n ρ m)
    (pvk : ∀ t i ids l, .vk t i none ids l ∈ y.1.names → .vk t i none ids l ∈ x.1.names ∨ (look pr (.vk t i none ids l)).isSome)
    (newp : NewP x y (Allowed c none s y { σ with precs := pr } v)) : RInv c s y { σ with precs := pr } v := by
  have I := H.inv.toInv0; have B := I.ground; have g := st.grow
  have M : Mono s x σ z s y { σ with precs := pr } v := ps_mono st hp
  have B' := I.base.grow (s' := s) g st.sound rfl
  have hw : v.w = z.w := by rw [st.right]
  have S : Seals c none s y { σ with precs := pr } := by
    refine { recs := recs_keep I M rfl, vk := fun t i ids l h => I.vk t i ids l (vk _ _ _ _ _ h), pend := ⟨nd, fun e he f => ?_⟩
             waits := fun n P m hs ρ r o ne => ?_, fvk := fun r i ids l h => fvk_keep I M rfl r i ids l (vk _ _ _ _ _ h)
             link := by rw [lk]; exact link_keep I M
             expo := fun n o => Classical.or_iff_not_imp_left.2 fun nh =>
               ⟨fun q => ((expo_keep I M n (op n (by cases n <;> first | rfl | cases q) o (.inr (.inl q)))).resolve_left nh).1 q,
               fun q => ((expo_keep I M n (op n (by cases n <;> first | rfl | cases q) o (.inl q))).resolve_left nh).2 q⟩
             src := I.src.grow g lk
             precs := fun n ρ h => (recs n ρ h).elim 
               (fun q => (I.ps.recs n ρ q).imp (fun ⟨m, a⟩ => ⟨m, M.preg B a⟩) fun a => ⟨a.1.grow g, a.2⟩) .inl
             pvk := fun t i ids l h => (pvk t i ids l h).elim (fun q => twSome (hp _) (I.ps.vk _ _ _ _ q)) id
             ppend := fun e he f => (pend e he).elim 
               (fun q => (I.ps.pend e q f).imp_right (·.imp (fun ⟨ρ, b⟩ => ⟨ρ, M.preg B b⟩) (·.grow g))) fun q => ⟨q.2.1, .inl q.2.2⟩ }
    · rcases pend e he with q | q
      · exact pend_keep I M e q f
      · rw [q.1] at f; cases f
    · have o' : look x.1.opened n = none := by
        cases q : look x.1.opened n with
        | none => rfl
        | some t => rw [g.opened _ _ q] at o; cases o
      obtain ⟨e, he, q⟩ := I.waits n P m hs ρ (reg_back I M B' r r.entry) o' ne
      exact ⟨e, g.pend e he, q⟩
  refine ⟨⟨I.keep M st.sound st.same (.refl I g) rfl rfl (by rw [hw]) (by rw [hw]) (by rw [hw]) (by rw [st.right])
    (fun k h => .inl (by rw [st.right] at h; exact h)) (known_same B M (.inl rfl)) (fun k h => .inl h) S newp,
    fun t i ids l => (H.inv.msgs t i ids l).trans ⟨twSome (g.opened _), fun o => op _ rfl o (.inr (.inr ⟨_, _, _, _, _, rfl⟩))⟩,
    fun t i ids l o => (H.inv.burns t i ids l (op _ rfl o (.inr (.inr ⟨_, _, _, _, _, rfl⟩)))).imp_right (·.grow g),
    H.inv.warm.grow I.sound g⟩, H.shadow, fun Q a b => M.pinv B (H.procs Q a b), H.len⟩
theorem ps_patch (H : RInv c s x σ z) {n : KN K} (nf : isFail n = false) (hm : ∀ d ∈ x.1.pend, d.sk = n → d.m = m) :
    RInv c s x σ (advZ z n m) ∧ Mono s x σ z s x σ (advZ z n m) := by
  have S := H.inv.same
  have sm : Same x (advZ z n m) := by
    refine ⟨S.tau, ?_, ?_, ?_, S.gamE, S.early⟩
    · show (_, z.x.2) = _
      unfold advZ; rw [S.rest]
    · show _ = (z.x.1.pend.map _).map blankP
      rw [S.pend, List.map_map]
      refine List.map_congr_left fun a ha => ?_
      simp only [Function.comp]; split
      · rename_i q
        obtain ⟨b, hb, eb⟩ := List.mem_map.1 (S.pend ▸ List.mem_map_of_mem (f := blankP) ha)
        have e1 : b.sk = a.sk := congrArg (·.1.sk) eb
        have e3 := hm b hb (e1.trans q)
        have e4 : b.m.shape = a.m.shape := congrArg (·.2) eb
        unfold blankP; dsimp only; rw [← e3, e4]
      · rfl
    · show _ = (z.x.1.pend.map _).filter _
      rw [S.fail]
      generalize z.x.1.pend = l
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.map_cons]; split
        · rename_i q; rw [List.filter_cons_of_neg (by rw [q, nf]; simp), List.filter_cons_of_neg (by dsimp only; rw [q, nf]; simp), ih]
        · rw [List.filter_cons, List.filter_cons, ih]
  have st : SealStep x z x (advZ z n m) := ⟨sm, .refl x, H.inv.sound, rfl, rfl⟩
  exact ⟨ps_left (pr := σ.precs) H st (fun _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ h _ => h) H.inv.pend.1 rfl (fun _ h => .inl h)
    (fun _ _ h => .inl h) (fun _ _ _ _ h => .inl h) (.of_eq rfl _), ps_mono (pr := σ.precs) st fun _ _ h => h⟩

end E2E.AR
