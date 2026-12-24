import Model.AR.LoopA
import Model.AR.EmW
import Model.AR.FnB
import Model.AR.Advance
import Model.AR.Box
/-! Tags for the sums of the corrupted parties, and for rounds. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {s : RWorld K} {x y : SB K} {σ : Sh K} {z v : RW K} {e : AK.Await} {n : KN K} {L : AK.LSt K}

noncomputable def lpPre (c : Cx) (L : AK.LSt K) (e : AK.Await) (σ : Sh K) (d : List (KN K)) : M K (Sh K) :=
  if e.l.all fun y => !L.shut y.2 then .ret σ else match d with
    | [] => .ret σ
    | [n] => before c.U c.cap σ e.w n
    | _ => .fail
abbrev Dm (c : Cx) (s : RWorld K) : List Big → SB K → Prop := fun _ _ => Doom c.U s
/-- One tag keeps J. -/
def OneTag (c : Cx) (s : RWorld K) (L : AK.LSt K) (J : SB K → Sh K → RW K → Prop) (e : AK.Await) : Prop :=
  ∀ x σ z (kk : Big → BP K (List Big)) (k' : Sh K → M K (Sh K)) S, J x σ z → x.2.L = L →
    (∀ a y σ' v, J y σ' v → Fix x y → SentE y e → Tri c (Dm c s) (kk a) (k' σ') y v S) →
    Tri c (Dm c s) ((getBig e.call).bind kk) ((lpPre c L e σ (dueAt x.1 (keyAt x e))).bind fun σ =>
      (loc c.cd c.nk c.cm σ (getBig e.call)).bind fun _ => k' σ) x z S
theorem own_iff : (e.l.all fun y => !L.shut y.2) = true ↔ OwnE L e := by simp [OwnE]
theorem lp_key (so : Sound x) (m : e ∈ x.2.L.cold) (h : x.2.L.hot e.x.2 = true) :
    Hot x (x.1.name e.x.2) ∧ isPair (x.1.name e.x.2) = true := let p := (so.lab.cold e m).2.1; ⟨(so.hot_iff p).1.1 h, p⟩
theorem lp_fin {σ₁ : Sh K} {kk : Big → BP K (List Big)} {k' : Sh K → M K (Sh K)} {S}
    (h : Tri c No (getBig e.call) (loc c.cd c.nk c.cm σ₁ (getBig e.call)) x z fun _ y _ v => Tagged c s x σ₁ z e y v)
    (hk : ∀ a y v, Tagged c s x σ₁ z e y v → Tri c (Dm c s) (kk a) (k' σ₁) y v S) :
    Tri c (Dm c s) ((getBig e.call).bind kk) ((loc c.cd c.nk c.cm σ₁ (getBig e.call)).bind fun _ => k' σ₁) x z S :=
  Tri.bind (h.mono (fun _ _ _ _ q => q) fun _ _ d => d.elim) fun a y _ v q => hk a y v q
def AwayAt (c : Cx) (s : RWorld K) (y : SB K) (σ : Sh K) : Prop := ∀ n P m hs ρ P₀ r sum rc, Reg c s y σ n P m hs ρ →
  P.hd.kind = .batch → P.round = (c.U.par P.hd).k + 9 → Got c y P₀ r sum rc P.th → WarmAt y P₀.th false
theorem AwayAt.step {σ' : Sh K} (h : AwayAt c s x σ) (I : Inv0 c none s x σ z) (M : Mono s x σ z s y σ' v) (F : Fix x y) (so : Sound y)
    (er : σ'.recs = σ.recs) : AwayAt c s y σ' := fun n P m hs ρ P₀ r sum rc g k rd G => by
  have g0 := reg_back I M (I.base.grow F.grow so rfl) g (er ▸ g.entry)
  obtain ⟨_, co⟩ := g0.sent.core'
  obtain ⟨P1, _, _, r1, s1, c1, _, G1, _⟩ := co.under (by omega)
  have : P₀.th = P1.th := (PCall.view.inj (G.hth.inj so (G1.hth.grow F.grow))).1
  rw [this]; exact F.warm (h n P m hs ρ P1 r1 s1 c1 g0 k rd G1)
/-- A disclosure of an honest place. -/
theorem lp_fail (I : Inv0 c none s x σ z) {Q : RProc K} {rid ids l} (t : Two σ Q rid) (m : .vk rid Q.i true ids l ∈ x.1.names) :
    ¬ Gone x (.vk rid Q.i true ids l) := by
  obtain ⟨P, _, _, co, _, er, eq⟩ := I.two_core t
  rcases I.fvk _ _ _ _ m with ⟨_, hd, _, _, a, b⟩ | ⟨Q', sk, t', _, _, sl, en, _⟩
  · obtain ⟨_, _, _, _, a', _⟩ := (I.says co).rid
    have := (PCall.rid.inj (Hs.inj I.sound a (er ▸ a'))).1
    have o := co.static.hon
    rw [eq, this] at b; exact absurd (o.symm.trans b) nofun
  · obtain ⟨P', _, _, co', _, _, eq'⟩ := I.two_core t'
    obtain ⟨j, a, b⟩ := hon_peer co'.static.ok P'.i P'.round
    have o := peers_others (P := P') a
    rw [← en]
    exact sl.not_gone (j := j) (by rw [eq']; exact o) (by rw [eq']; exact (I.says co').cold j o b)
theorem lp_own (m : e ∈ L.cold) (h : L.hot e.x.2 = true) (o : OwnE L e) : OneTag c s L (Mid c s) e := fun x σ z kk k' S J eL hk => by
  subst eL
  have I := J.inv; have so := I.sound
  obtain ⟨hot, pr⟩ := lp_key so m h
  have gn : ∀ n ∈ dueAt x.1 (keyAt x e), Gone x n := fun n hn => by
    obtain ⟨ns, d1, _, ids, l, q, _⟩ := lp_due so hn
    obtain ⟨mx, _, n', m', f⟩ := so.lab.cold e m
    obtain ⟨ids', l', q', w⟩ := f.lp_part
    have g := (f.lp_gone so).2 o
    subst q q'
    refine J.apart _ _ _ _ _ _ _ m' d1 g ?_
    cases u : look x.1.opened (.vk e.th e.i e.w ids' l') with
    | none => rfl
    | some t =>
      obtain ⟨_, _, _, _, _, a, _, b⟩ := (so.opened _ _ u).resolve_left fun a => a rfl
      cases a
      rcases b _ (w _ mx pr) with ⟨_, b⟩ | b
      · dsimp only at b; rw [b] at pr; cases pr
      · exact absurd b ns
  unfold lpPre; rw [if_pos (own_iff.2 o)]
  refine lp_fin (lp_tag I hot pr (fun n hn => J.patched n (gn n hn) (lp_due so hn).2.2.1) fun d d1 d2 a ha n cl _ => .inl (hot_cls I ?_ cl))
    fun a y v T => hk a y σ v ?_ T.fix T.sent
  · have g := gn _ d2
    cases ph : isPh d.sk with
    | true => rw [(I.ps.pend d d1 ph).1] at ha; cases ha
    | false =>
      refine ((I.pend.2 d d1 ph).resolve_right fun q => ?_).2 a ha
      split at q
      · obtain ⟨_, Q, _, _, _, t, q, _⟩ := q
        exact lp_fail I t (q ▸ (lp_due so d2).2.1) (q ▸ g)
      · obtain ⟨_, _, _, r, _⟩ := q; exact r.not_gone I.base g
  · have F := T.fix
    refine ⟨T.inv, J.shadow, fun P a b => T.mono.pinv I.ground (J.procs P a b), J.len, fun th i ids l => ?_, fun r i ids l q => ?_,
      fun n g q => ?_, AwayAt.step J.away I T.mono F T.inv.sound rfl, fun th i w ids l ids' l' a b g q => ?_⟩
    · rw [J.msgs, T.vk, F.names]
      exact ⟨fun q => q.elim (fun q => .inl (.inl q)) fun q => .inr ⟨q.1, q.2.grow F.grow⟩,
        fun q => q.elim (fun q => q.imp_right fun q => ⟨(lp_due so q).2.1, gn _ q⟩) fun q => .inr ⟨q.1, F.gone q.2⟩⟩
    · rcases (T.vk ..).1 q with q | q
      · exact (J.burns _ _ _ _ q).imp_right (·.grow F.grow)
      · exact .inr ((gn _ q).grow F.grow)
    · rw [T.pend.1, T.pend.2]; exact J.patched n (F.gone g) (lp_shut F.grow q)
    · exact (J.apart _ _ _ _ _ _ _ (F.names ▸ a) (F.names ▸ b) (F.gone g) (lp_shut F.grow q)).grow F.grow

/-- The sums of the corrupted parties are open. -/
structure Mi (c : Cx) (s : RWorld K) (y : SB K) (σ : Sh K) (v : RW K) : Prop where
  inv : Inv0 c none s y σ v
  shadow : σ.w = erase s
  procs : ∀ P ∈ s.procs, ¬ Corrupted c.U P.p → PInv c s y σ P
  len : s.procs.length ≤ c.np
  msgs : Taken' y σ
  burns : ∀ r i ids l, (look y.1.opened (.vk r i true ids l)).isSome → r ∈ σ.burnt ∨ Gone y (.vk r i true ids l)
  gone : ∀ n ∈ y.1.names, Gone y n → (look y.1.opened n).isSome
  away : AwayAt c s y σ
theorem Mid.mi (J : Mid c s x σ z) (h : ∀ e ∈ x.2.L.cold, x.2.L.hot e.x.2 = true → OwnE x.2.L e → SentE x e) : Mi c s x σ z := by
  have so := J.inv.sound
  have gn : ∀ n ∈ x.1.names, Gone x n → (look x.1.opened n).isSome := fun n m g => by
    refine Option.isSome_iff_ne_none.2 fun q => ?_
    obtain ⟨th, i, w, ids, l, rfl, hot⟩ := id g
    refine due_nil.1 so.due _ ⟨m, th, i, w, ids, l, rfl, q, fun u hu => (so.lab.cover _ _ _ _ _ m u hu).elim id fun ⟨e, a, f, b, d⟩ => .inr ?_⟩
    have := h e a ((so.hot_iff (so.lab.cold e a).2.1).1.2 (d ▸ hot _ (List.of_mem_zip hu).2)) ((f.lp_gone so).1 g)
    obtain ⟨_, _, t, _⟩ := f.lp_part
    cases t
    rw [← b, ← d]; exact this
  exact ⟨J.inv, J.shadow, J.procs, J.len, fun _ _ _ _ => (J.msgs ..).trans ⟨fun q => q.elim id fun q => gn _ q.1 q.2, .inl⟩, J.burns, gn, J.away⟩
theorem Mi.ng (J : Mi c s x σ z) (h : n ∈ dueAt x.1 (keyAt x e)) : ¬ Gone x n := fun g => by
  obtain ⟨_, a, b, _⟩ := lp_due J.inv.sound h
  have := J.gone n a g; rw [b] at this; cases this
theorem lp_round (m : e ∈ L.cold) (h : L.hot e.x.2 = true) (o : ¬ OwnE L e) (w : e.w = some false) : OneTag c s L (Mi c s) e :=
  fun x σ z kk k' S J eL hk => by
  subst eL
  have I := J.inv; have so := I.sound
  obtain ⟨hot, pr⟩ := lp_key so m h
  have key : ∀ n ∈ dueAt x.1 (keyAt x e), ∃ P m' hs ρ, Reg c s x σ n P m' hs ρ ∧ P.th = e.th ∧ P.i = e.i ∧
      (Due c none s x σ z P m' hs ρ ∨ Doom c.U s) := fun n hn => by
    obtain ⟨_, d1, d2, ids, l, q, _⟩ := lp_due so hn
    rw [w] at q
    obtain ⟨ρ, hr⟩ := Option.isSome_iff_exists.1 (I.vk _ _ _ _ (q ▸ d1))
    obtain ⟨P, m', hs, r⟩ := (I.recs _ _ (q ▸ hr)).resolve_right fun g => J.ng hn g.1
    obtain ⟨a1, a2, -, a4⟩ := lp_parts so hot hn r.sealed r.name
    refine ⟨P, m', hs, ρ, r, a1, a2, em_due_or I (r.name ▸ r) ?_ (fun _ _ _ _ o _ => (J.msgs ..).2 o) (fun _ _ _ o hr => ?_) nofun
      (fun _ _ _ _ => (J.msgs ..).1) (fun P₀ y sum rc => J.away n P m' hs ρ P₀ y sum rc r) fun j hj => (a4 j hj).elim .inl fun g => ?_⟩
    · rw [r.name]
      refine Option.not_isSome_iff_eq_none.1 fun g => ?_
      have := (J.msgs ..).1 (q ▸ g); rw [← q, d2] at this; cases this
    · obtain ⟨_, co⟩ := o.core
      obtain ⟨Q, m, ρ, _, _, _, a, b, d, e, f, _⟩ := I.prev co hr fun _ _ _ _ _ q => (J.msgs ..).2 q
      exact ⟨Q, m, ρ, a, b, d, e, f⟩
    · obtain ⟨_, g⟩ := Option.isSome_iff_exists.1 g
      exact (I.vtag _ _ _ _ _ g).imp_right fun ⟨Q, m₂, hs₂, ρ₂, g2, g3, g4, _, g6⟩ => ⟨Q, m₂, hs₂, ρ₂, g2.sent.1, g2.sent.2, g3, g4, g6⟩
  have fin : ∀ σ₁ z₁, Inv0 c none s x σ₁ z₁ → Mono s x σ z s x σ₁ z₁ → σ₁.w = σ.w → σ₁.recs = σ.recs →
      (∀ th i ids l, (look σ₁.msgs (.vk th i false ids l)).isSome ↔ (look x.1.opened (.vk th i false ids l)).isSome ∨
        .vk th i false ids l ∈ dueAt x.1 (keyAt x e)) →
      (∀ n ∈ dueAt x.1 (keyAt x e), x.1.pend.filter (·.sk = n) = z₁.x.1.pend.filter (·.sk = n) ∧
        ∃ P m' ρ', n = x.1.name P.sk ∧ Open c s x σ₁ P m' ρ') →
      Tri c (Dm c s) ((getBig e.call).bind kk) ((loc c.cd c.nk c.cm σ₁ (getBig e.call)).bind fun _ => k' σ₁) x z₁ S :=
    fun σ₁ z₁ I₁ M₁ hw er hm hp => by
    refine lp_fin (lp_tag I₁ hot pr (fun n hn => (hp n hn).1) fun d d1 d2 a ha n cl _ => ?_) fun a y v T => hk a y σ₁ v ?_ T.fix T.sent
    · obtain ⟨P, m', ρ', e1, op⟩ := (hp _ d2).2
      obtain ⟨⟨hs', r⟩, _⟩ := id op
      obtain ⟨_, _, e2, _⟩ := r.sealed.isVk
      have := (I₁.pend.2 d d1 (by rw [e1, e2]; rfl)).resolve_left fun g => J.ng d2 g.1
      rw [if_neg (by rw [e1, e2]; simp [isFail])] at this
      obtain ⟨P₁, hs₁, ρ₁, r₁, e3⟩ := this
      cases (e1 ▸ r₁.entry).symm.trans r.entry
      obtain ⟨rfl, _, rfl⟩ := I₁.base.one_rec r₁.sent r.sent
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (e3 ▸ ha)
      obtain ⟨a, b1, b2, b3, b4⟩ := r₁.sent.seedOf I₁ r₁.anc ht
      exact .inr (.inr ⟨_, _, a, b1.cls I₁ cl, .inr ⟨P₁, m', _, op, rfl, rfl, b3, b2, b4⟩⟩)
    · have F := T.fix; have M := M₁.trans T.mono
      refine ⟨T.inv, hw.trans J.shadow, fun P a b => M.pinv I.ground (J.procs P a b), J.len, fun _ _ _ _ => (hm ..).trans (T.vk ..).symm,
        fun r i ids l q => ?_, fun n a g => twSome (F.grow.opened _) (J.gone n (F.names ▸ a) (F.gone g)),
        J.away.step I M F T.inv.sound er⟩
      rcases (T.vk ..).1 q with q | q
      · exact (J.burns _ _ _ _ q).imp (M₁.burnt _) (·.grow F.grow)
      · obtain ⟨_, _, _, _, _, q, _⟩ := lp_due so q; rw [w] at q; cases q
  unfold lpPre; rw [if_neg fun q => o (own_iff.1 q)]
  rcases lp_one _ key (fun a ha b hb => by
    obtain ⟨P, _, _, _, r, a1, a2, _⟩ := key a ha; obtain ⟨Q, _, _, _, r', b1, b2, _⟩ := key b hb
    exact r.name.symm.trans (((I.base.twin r.sent r'.sent (a2.trans b2.symm) (a1.trans b1.symm)).2.2.2.2.2.2.2 r.sealed r'.sealed).trans r'.name))
    with q | ⟨n, q, P, m', hs, ρ, r, -, -, D | d⟩
  · rw [q]; exact fin σ z I (.refl ..) rfl rfl (fun _ _ _ _ => by rw [q]; simpa using J.msgs _ _ _ _) (by rw [q]; nofun)
  · have en := r.name; subst en
    rw [q, w]; dsimp only; unfold before; dsimp only; rw [r.entry]; dsimp only
    refine Tri.bindR (R := fun σ₁ v => Advanced c none s x σ z P m' (m', σ₁) v)
      (Tri.bindR (advance_tri K c _ s x σ z P m' hs ρ D) fun u v h => Tri.ret ⟨rfl, rfl, h.2⟩) fun σ₁ v ⟨_, a2, a3, a4, a5, a6, _, _, a9⟩ => ?_
    dsimp only at a2 a3 a4 a5 a6
    refine fin σ₁ v a2 a3 a4 a6 (fun th i ids l => ?_) fun n hn => ?_
    · rw [q, a5, em_look_cons, List.mem_singleton]; split
      · exact ⟨fun _ => .inr (Eq.symm ‹_›), fun _ => rfl⟩
      · rename_i ne; rw [J.msgs]; exact ⟨.inl, fun h => h.resolve_right fun q => ne q.symm⟩
    · rw [q, List.mem_singleton] at hn; subst hn
      refine ⟨a9 ▸ patch_filter _ _ I.same.pend fun d hd u => ?_, P, m', ρ, rfl, ⟨hs, a3.reg I.ground r⟩, by rw [a5, em_look_cons, if_pos rfl]⟩
      obtain ⟨_, _, e2, _⟩ := r.sealed.isVk
      have := (I.pend.2 d hd (by rw [u, e2]; rfl)).resolve_left fun g => r.not_gone I.base (u ▸ g.1)
      rw [if_neg (by rw [u, e2]; simp [isFail])] at this
      obtain ⟨Q, _, ρ₂, g, _⟩ := this
      cases g.entry.symm.trans (u ▸ r.entry)
      exact (I.base.one_rec g.sent r.sent).2.1
  · exact Tri.doom (em_postT d)

end E2E.AR
