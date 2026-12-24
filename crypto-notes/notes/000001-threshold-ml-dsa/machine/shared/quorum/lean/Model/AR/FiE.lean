import Model.AR.FiD
import Model.AR.JnC
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z v : RW K} {h : Nat} {P Q Q' : RProc K} {rid rid' : Y}
  {ns : Id → Y} {cts : Id → K.CT} {m : Msg} {ω₀ ω : Om} {p : Pin} {t : RunSt}

theorem fi_partner_symm {R : Par} {i j : Id} (hi : i ∈ R.places) (h : j ∈ partners R i) : i ∈ partners R j := by
  have ne := partner_neL h
  by_cases a : j ∈ R.D
  · exact partner_of_DL a hi ne.symm
  · unfold partners at h; have := (List.mem_filter.1 h).1; split at this
    · rename_i b; exact b.elim (partner_DL · ne.symm) (partner_pkL · hi ne.symm)
    · exact absurd this a
theorem fi_used_symm {R : Par} {i j : Id} {l a b} (hi : i ∈ R.places) (h : Used R i l a b) (ne : j ≠ i) (hj : a = j ∨ b = j) : Used R j l a b := by
  rcases h with ⟨k, hk, h⟩ | ⟨h1, h3, k, hk, nk, h4, h5⟩
  · have nk := partner_neL hk
    have e : k = j := by
      rcases h with ⟨_, h | h⟩ | ⟨_, h1, h2⟩
      · rcases hj with e | e; exact absurd (e.symm.trans h.1) ne; exact h.2.symm.trans e
      · rcases hj with e | e; exact h.1.symm.trans e; exact absurd (e.symm.trans h.2) ne
      · rcases lohiL i k with q | q <;> rcases hj with e | e <;> simp_all
    subst e
    refine .inl ⟨i, fi_partner_symm hi hk, h.imp (fun h => ⟨h.1, h.2.symm⟩) fun h => ⟨h.1, ?_⟩⟩
    rw [(fi_lohi nk).1, (fi_lohi nk).2]; exact h.2
  · have e : k = j := by rcases lohiL i k with q | q <;> rcases hj with e | e <;> simp_all
    subst e
    exact .inr ⟨h1, hk, i, h3, nk.symm, by rw [(fi_lohi nk).1]; exact h4, by rw [(fi_lohi nk).2]; exact h5⟩
theorem send_nil (R : Par) (u : View) (k k' : Vec) (i : Id) : R.send u k i [] = R.send u k' i [] := by
  unfold Par.send; split
  · unfold Par.sendR; simp only [List.length_nil, show ¬ (0 = 4) by decide, if_false, if_true]
  · rfl
def Hon (R : Par) (y : Kx × Lab × Id × Id) : Prop := y.2.2.1 ∈ R.hon R.places ∧ y.2.2.2 ∈ R.hon R.places ∧ y.2.2.1 ≠ y.2.2.2
structure EPre (c : Cx) (x : SB K) (σ : Sh K) (z : RW K) (R : Par) (rid : Y) (ω : Om) (p : Pin) (t : RunSt) : Prop where
  old : ∀ Q', Two σ Q' rid → (∀ y, Reads Q'.i (kix σ.alts x.1 Q') y → Hon R y → p.s y = true) ∧
    ∀ e ∈ planS c.U σ.alts x.1 Q' rid, e.1 ∈ z.used ∧ ∃ v, look z.Γ e.1 = some v ∧ Has e.2 ω v ∧ look σ.rest e.1 = some (blank e.2 v)
  back : ∀ y, p.s y = true → Hon R y → ∃ Q', Two σ Q' rid ∧ Reads Q'.i (kix σ.alts x.1 Q') y
  join : ∀ i, (t.join i ≠ none ↔ (look σ.hs (rid, i)).isSome) ∧ (t.join i = none → R.C i = false → p.b i = false ∧ t.tr i = [] ∧ t.dead i = false)
noncomputable def fiJ (c : Cx) (x : SB K) (al : List (Y × KN K)) (Q : RProc K) (kn : Strm) : Join :=
  ⟨fun j => (kix al x.1 Q j).isLeft, withAlt c.U al x.1 Q kn, .nil⟩
theorem fiJ_keys {al kn j} (hc : (c.U.par Q.hd).C j = false) : keysOf Q.i (fiJ c x al Q kn) j = kix al x.1 Q j := by
  unfold keysOf fiJ; dsimp only
  have : ∀ k : Kx, kix al x.1 Q j = k → (∀ e, k = .inr e → e.1 = Q.i) →
      (if k.isLeft then Sum.inl () else Sum.inr (Q.i, altOf (withAlt c.U al x.1 Q kn) Q.i j)) = k := fun k e q => by
    cases k with
    | inl _ => rfl
    | inr a =>
      refine congrArg Sum.inr (Prod.ext (q a rfl).symm (funext fun n => ?_))
      simp only [altOf, withAlt, hc, and_self, if_true, e, dif_pos n.isLt]
  exact this _ rfl fun e q => by unfold kix at q; dsimp only at q; split at q <;> cases q; rfl

namespace FiCx
variable (F : FiCx c s x σ z h P Q rid ns cts m) {r : List (GK K × Big)}
include F
theorem says : Says c (fiW s h Q rid) x Q m { P := eraseP Q, rid := rid } := F.base.says F.core
theorem hon {d : FiCl} (hd : d ∈ calls c.U Q) (hc : (c.U.par Q.hd).C (far Q.i d) = false) (k : Kx) : Hon (c.U.par Q.hd) (k, d.2) := by
  obtain ⟨a, b, _⟩ := call_name F.says.rk hd
  have hj := tw_mem_hon.2 ⟨(fi_others.1 a).1, hc⟩; have hi := tw_mem_hon.2 ⟨F.fst.st.place, F.fst.st.hon⟩
  have ne := (fi_others.1 a).2
  rcases b with b | b
  · exact ⟨b.1 ▸ hi, b.2 ▸ hj, by rw [b.1, b.2]; exact ne.symm⟩
  · exact ⟨b.1 ▸ hj, b.2 ▸ hi, by rw [b.1, b.2]; exact ne⟩
theorem hd_old (a : Two σ Q' rid) : Q'.hd = Q.hd ∧ Q'.name = Q.name := (F.keyInv (r := [])).hd_eq (Q := eraseP Q) F.two_new (two_old a)
theorem slot (E : EPre c x σ z (c.U.par Q.hd) rid ω₀ p t) {d : FiCl} (hd : d ∈ calls c.U Q) (hc : (c.U.par Q.hd).C (far Q.i d) = false)
    (b : Bool) : let k := kix (fiS c s x σ h Q rid ns cts r).alts x.1 Q (far Q.i d)
    (p.s (k, d.2) = true → keyOfC x.1 rid b d ∈ z.used ∧ ∃ v, look z.Γ (keyOfC x.1 rid b d) = some v ∧ Has (slotOf b k d) ω₀ v ∧
      look σ.rest (keyOfC x.1 rid b d) = some (blank (slotOf b k d) v)) ∧ (keyOfC x.1 rid b d ∈ z.used → p.s (k, d.2) = true) := by
  intro k
  have KI := F.keyInv (r := r)
  have hn := F.hon hd hc k
  refine ⟨fun hp => ?_, fun hu => ?_⟩
  · obtain ⟨Q', a, rd⟩ := E.back _ hp hn
    have eh := (F.hd_old a).1
    have us := (used_iff Q.pk Q.rk F.says.rk.1 _ _ _).2 ⟨d, hd, rfl⟩
    have us' : Used (c.U.par Q.hd) Q'.i d.2.1 d.2.2.1 d.2.2.2 := by
      by_cases e : Q'.i = Q.i
      · rw [e]; exact us
      · exact fi_used_symm F.fst.st.place us e rd.1
    obtain ⟨d', hd', ed⟩ := (used_iff Q'.pk Q'.rk (KI.facts (two_old a)).2.2.2.2.1 _ _ _).1 (eh ▸ us')
    have ed : d'.2 = d.2 := ed
    have hc' : (c.U.par Q'.hd).C (far Q'.i d') = false := by
      rw [eh]; rcases KI.ends F.two_new (two_old a) hd hd' ed with q | q <;> rw [q.2]
      · exact hc
      · exact F.fst.st.hon
    have ek : kix σ.alts x.1 Q' (far Q'.i d') = k := by unfold far; rw [ed]; exact rd.2.symm
    have en := KI.slot_key F.two_new (two_old a) hd hd' ed hc ((F.kix_old a (call_name (KI.facts (two_old a)).2.2.2.2 hd').1 hc').trans ek)
    have := (E.old Q' a).2 _ (plan_mem.2 ⟨d', hd', hc', b, rfl⟩)
    simpa only [keyOfC, slotOf, en, ek, ed] using this
  · obtain ⟨Q', rid', a, q⟩ := (used_plan F.I0 hu rfl).resolve_left fun g => by
      rcases g.2 with g | ⟨Q', rid', b', a, d', hd', hc', w⟩
      · exact KI.not_hot F.two_new hd hc g
      · rw [(KI.key_slot F.two_new (two_old a) hd hd' hc w.symm).2.2.2.1] at hc'; cases hc'
    obtain ⟨e, he, q⟩ := List.mem_map.1 q
    obtain ⟨d', hd', hc', b', rfl⟩ := plan_mem.1 he
    obtain ⟨rfl, _, ed, _, ek⟩ := KI.key_slot F.two_new (two_old a) hd hd' hc q
    obtain ⟨o, en, _⟩ := call_name (KI.facts (two_old a)).2.2.2.2 hd'
    rw [F.kix_old a o hc'] at ek
    refine (E.old Q' a).1 _ ⟨by rw [← ed]; exact en.elim (fun u => .inl u.1) fun u => .inr u.2, ?_⟩ hn
    rw [← ed]; exact ek.symm
theorem burnt_used (hb : rid ∈ σ.burnt) : ∀ e ∈ planS c.U (fiS c s x σ h Q rid ns cts r).alts x.1 Q rid, e.1 ∈ z.used := fun e he => by
  obtain ⟨_, Q₀, a, k, all⟩ := F.I0.burnt rid hb
  have eh := (F.hd_old a).1
  rw [eh] at all k
  obtain ⟨_, Q', a', ei⟩ := all Q.i (tw_mem_hon.2 ⟨F.fst.st.place, F.fst.st.hon⟩)
  obtain ⟨P', _, _, bk⟩ := two_bk F.I0.two a'
  obtain ⟨u, ρ, co, er, _⟩ := bk.core
  obtain ⟨e1, _, e3, _, _, _, e7⟩ := bk.eqs
  have kin := (F.base.one_place F.core (co.grow (fi_ext ..) (.refl x)) er.symm (ei.symm.trans e3)).2.2.2.2 k
  rw [← kin.planS (e1.symm.trans (F.hd_old a').1) (e3.symm.trans ei) (e7.symm.trans (a'.2.trans F.fst.hrid.symm)) F.says.rk.1] at he
  have : planS c.U (fiS c s x σ h Q rid ns cts r).alts x.1 P' rid = planS c.U (fiS c s x σ h Q rid ns cts r).alts x.1 Q' rid := by
    rw [bk.eq]; rfl
  rw [this, F.plan_old a'] at he
  obtain ⟨_, _, _, _, _, _, pl⟩ := F.I0.eng Q' rid a'
  exact (pl e he).1
theorem fresh_ok (M : JnMore (JnBad c x Q rid) z v) {e} (he : e ∈ planS c.U (fiS c s x σ h Q rid ns cts r).alts x.1 Q rid)
    (hu : e.1 ∉ z.used) : readable e.1 = false ∧ e.1 ∉ v.known := by
  have KI := F.keyInv (r := r)
  have nb : rid ∉ σ.burnt := fun b => hu (F.burnt_used b e he)
  obtain ⟨d, hd, hc, b, rfl⟩ := plan_mem.1 he
  obtain ⟨o, _, a3, a4⟩ := call_name F.says.rk hd
  have nv : isVal (x.1.name (Q.pk (far Q.i d))) = false := KI.hidden F.two_new o hc
  have run : ∀ k r' l u, x.1.name d.1 = .der k (.run r' l u) → r' = rid := fun k r' l u q => by
    rw [a4 nv] at q; unfold keyN at q; split at q
    · rcases (F.says.pk _ o).2.2 with w | ⟨_, _, _, _, _, _, _, w⟩ <;> rw [q] at w <;> cases w
    · injection q with _ q; injection q with q; exact q.symm
  have no : ¬ (look x.1.opened (x.1.name d.1)).isSome := fun op => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 op
    have q := a4 nv; unfold keyN at q; split at q
    · rcases (F.says.pk _ o).2.2 with w | ⟨_, _, _, _, _, _, _, w⟩
      · rw [nv] at w; cases w
      · rcases F.I0.sound.opened _ _ hy with g | ⟨_, _, _, _, _, g, _⟩ <;> rw [q, w] at g
        · exact g rfl
        · cases g
    · obtain ⟨r', g, k, l, u, w⟩ := ((F.I0.expo _ op).resolve_left (KI.not_hot F.two_new hd hc)).1 (by rw [q]; rfl)
      exact nb (run _ _ _ _ w ▸ g)
  refine ⟨by unfold readable keyOfC fcall; dsimp only; rw [a3, nv]; by_cases l : d.2.1 = .late <;> simp only [l, if_true, if_false] <;> rfl,
    fun q => ?_⟩
  rcases M.2.2 _ q with q | ⟨d', hd', b', q, _⟩
  · rcases F.I0.known _ q with g | g | ⟨r', g, ⟨k, l, u, w⟩ | ⟨_, _, _, w⟩⟩ | ⟨Q', r', b', a, d', hd', hc', w⟩
    · exact hu g
    · exact g.elim no (KI.not_hot F.two_new hd hc)
    · exact nb (run _ _ _ _ w ▸ g)
    · exact (fcall_ne _ _ _ _ _).2 _ _ _ _ w
    · rw [(KI.key_slot F.two_new (two_old a) hd hd' hc w.symm).2.2.2.1] at hc'; cases hc'
  · have hd' := List.mem_filter.1 hd'
    cases w : x.1.name d'.1 with
    | val y =>
      rw [w] at q; unfold gkey at q; dsimp only at q
      have q := (Prod.mk.inj q).1
      cases o : x.1.owner y (fcall rid b' d'.2.1 d'.2.2.1 d'.2.2.2) with
      | none => rw [o] at q; rw [q] at a3; rw [nv] at a3; cases a3
      | some n =>
        rw [o] at q
        obtain ⟨g, g1, rfl⟩ := Option.map_eq_some_iff.1 o
        exact no (by rw [q]; show (look x.1.opened g.1).isSome; rw [(F.I0.sound.own g (List.mem_of_find?_eq_some g1)).1]; rfl)
    | _ =>
      have := (KI.key_slot (Q' := eraseP Q) F.two_new F.two_new hd hd'.1 hc (m' := b') (by unfold keyOfC; rw [w]; rw [w] at q; exact q.symm)).2.2.2.1
      rw [show (c.U.par Q.hd).C (far Q.i d') = false from this] at hd'; cases hd'.2
theorem gam {d : FiCl} (hd : d ∈ calls c.U Q) (hc : (c.U.par Q.hd).C (far Q.i d) = false) (b : Bool) :
    look z.Γ (keyOfC x.1 rid b d) = ans x.1 (x.1.name d.1) (fcall rid b d.2.1 d.2.2.1 d.2.2.2) := by
  obtain ⟨o, _, a3, _⟩ := call_name F.says.rk hd
  rw [show isVal (x.1.name (Q.pk _)) = false from (F.keyInv (r := [])).hidden F.two_new o hc] at a3
  rw [← jn_gam F.I0.same (jn_hid ..)]; unfold keyOfC
  revert a3; cases x.1.name d.1 <;> intro a3 <;> first | rfl | cases a3
theorem peek_msg (E : EPre c x σ z (c.U.par Q.hd) rid ω₀ p t) {kn : Strm} (f' : Fetched x.1 rid (badCalls c.U Q) kn)
    (hω : ∀ e ∈ fresh z.used (planS c.U (fiS c s x σ h Q rid ns cts r).alts x.1 Q rid), ∀ v, look z.Γ e.1 = some v → Has e.2 ω v) :
    (c.U.par Q.hd).step (p.merge ω₀ ω) t (.peek Q.i (fiJ c x (fiS c s x σ h Q rid ns cts r).alts Q kn)) = (.msg m, t) := by
  have sy := F.says; have st := F.fst.st
  obtain ⟨J, _, _, _, f, j5⟩ := sy.join
  have sh : Q.cs = none ∧ Q.t.tr Q.i = [] := by
    rcases F.core.shape with q | q | q
    · exact ⟨q.2.2.1, q.2.2.2.1⟩
    · have := F.round; omega
    · have := F.round; have := q.1; unfold lastRound at this; split at this <;> omega
  have em := (j5 sh.1).1
  rw [sh.2] at em
  unfold Par.step; dsimp only
  rw [if_pos ⟨st.place, st.hon⟩, em, send_nil _ _ Q.share .nil]
  refine congrArg (fun u => (RunOut.msg u, t)) (send_congr st.ok st.place (fun l a b us => ?_) _ _ fun _ q => absurd rfl q)
  rw [(view_alone Q.ω J l a b us).1, (view_alone Q.ω J l a b us).2]
  have nd := fcalls_nodup st.ok Q.pk Q.rk sy.rk.1
  obtain ⟨d, hd, ed⟩ := (used_iff Q.pk Q.rk sy.rk.1 l a b).1 us
  obtain ⟨a1, a2, _⟩ := call_name sy.rk hd
  obtain ⟨d0, l', a', b'⟩ := d
  cases ed
  have ne := (fi_others.1 a1).2
  have en : ¬ (a ≠ Q.i ∧ b ≠ Q.i) := fun g => a2.elim (fun q => g.1 q.1) fun q => g.2 q.2
  obtain ⟨⟨u, v1, v2⟩, w, w1, w2⟩ := jn_val f nd hd
  dsimp only at v1 v2 w1 w2
  cases hc : (c.U.par Q.hd).C (far Q.i (d0, l, a, b)) with
  | true =>
    obtain ⟨⟨u', x1, x2⟩, w', y1, y2⟩ := jn_val f' (nd.sublist (List.filter_sublist.map _)) (List.mem_filter.2 ⟨hd, hc⟩)
    dsimp only at x1 x2 y1 y2
    cases v1.symm.trans x1; cases w1.symm.trans y1
    have hc' : (c.U.par Q.hd).C (if a = Q.i then b else a) = true := hc
    have na : ¬ (l = .late ∧ a = Q.i ∧ (c.U.par Q.hd).C b = false) := fun g => by rw [if_pos g.2.1, g.2.2] at hc'; cases hc'
    constructor <;> funext n <;> simp only [view, mix, if_neg en, hc', if_true, fiJ, withAlt, if_neg na]
    · rw [v2, x2]
    · rw [w2, y2]
  | false =>
    have hc' : ¬ (c.U.par Q.hd).C (if a = Q.i then b else a) = true := by rw [show (if a = Q.i then b else a) = far Q.i (d0, l, a, b) from rfl, hc]; decide
    have kx := fiJ_keys (x := x) (al := (fiS c s x σ h Q rid ns cts r).alts) (kn := kn) hc
    have go : ∀ (bb : Bool) val, ans x.1 (x.1.name d0) (fcall rid bb l a b) = some val →
        Has (slotOf bb (kix (fiS c s x σ h Q rid ns cts r).alts x.1 Q (far Q.i (d0, l, a, b))) (d0, l, a, b)) (p.merge ω₀ ω) val :=
      fun bb val q => by
        have g := (F.gam hd hc bb).trans q
        have sl := F.slot (r := r) E hd hc bb
        dsimp only at sl
        by_cases pd : p.s (kix (fiS c s x σ h Q rid ns cts r).alts x.1 Q (far Q.i (d0, l, a, b)), l, a, b) = true
        · obtain ⟨_, val', g', hs, _⟩ := sl.1 pd
          cases g.symm.trans g'
          cases bb <;> exact fun n => (if_pos pd).trans (hs n)
        · have hs := hω _ (List.mem_filter.2 ⟨plan_mem.2 ⟨_, hd, hc, bb, rfl⟩, decide_eq_true fun u => pd (sl.2 u)⟩) val g
          cases bb <;> exact fun n => (if_neg pd).trans (hs n)
    have g1 := go false u v1; have g2 := go true w w1
    unfold keysOf at kx
    constructor <;> funext n <;> simp only [view, mix, if_neg en, if_neg hc', rdS]
    · rw [v2]; unfold rd22; split
      · erw [kx]; exact g1 _
      · rfl
    · rw [w2]; unfold rd22; split
      · erw [kx]; exact g2 _
      · rfl
end FiCx

end E2E.AR
