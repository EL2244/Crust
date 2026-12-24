import Model.PC.Final
import Model.SKC.LaW4
namespace E2E.SKC.W
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.PB E2E.PC
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] tab rowV

def encO (o : Option Y) : Rid := enc (o.getD fun _ => 0)

variable {U : Setup} {E : Env} {cap : Caps} {s : World} {x : XS}
  (I : PA.Inv U E s x.h cap) (W : PubL U s x.h fun n => (x.frz n).map fun y => (y.1, y.2.1)) {lb : Lb}
  (tied : Tied U s lb x.tab) (lab : ∀ n r d a, x.frz n = some (r, d, a) → r = encO (lb n))
  (T : Truth E x.h x.g) (X : XI x) (good : ∀ j, j < cap.kg → ¬ BadX j x)
include I W tied lab T X good

theorem eps_zero {n : Nat} {r : Rid} (hr : s.runs[n]? = some r) (hk : r.hd.kind = .keygen) {i p k d} (st : x.h.Stored n i p k d)
    {a0 w0 dd} (ha : secAt x.g n = some (newK a0 w0 dd)) (hd : keyDraw.Supp dd) :
    (stored .keygen (newK a0 w0 dd) d).sec = keySec dd.s ∧ ∀ m, m < 2816 → (newK a0 w0 dd).q m + dOf d m = (dd.s m : Fq) := by
  have ok := PA.par_ok (I.1.heads r (List.mem_of_getElem? hr))
  have hs := keyDraw_short hd
  obtain ⟨e, e', P, ns, cs, p1, p2, p3, p4, p5, a1, a2, a4, a5⟩ := W.tie n r i p k d hr hk st
  obtain ⟨y, V, t1, a3, t3⟩ := tied P p1 n ns cs p2 (p3 ▸ hk) p4 p5
  have et : PA.tieC cs = V.rows := by unfold PA.tieC; rw [t3]; rfl
  rw [et] at a4 a5
  generalize sdAt U P cs = sd at a2 a3
  have fits := (T.kg n _ _ (I.1.par hr) hk ha).1
  obtain ⟨i0, hi0⟩ := PA.hon_exists ok
  obtain ⟨⟨r', d', a'⟩, hf⟩ := Option.ne_none_iff_exists'.1 (X.2 n i0 _ (a1 i0 hi0))
  have ea : a' = newK a0 w0 dd := Option.some.inj ((X.1 n r' d' a' hf).symm.trans ha)
  obtain ⟨b1, b2⟩ := W.fix n r' d' (by rw [hf]; rfl)
  have er : r' = enc y := by rw [lab n r' d' a' hf, t1]; rfl
  have ed : d = d' := b2 i p k d st
  subst ea er ed
  have esd : sd = sdOf (newK a0 w0 dd) := by
    have := Tr.short_true ok (T := form E (newK a0 w0 dd) .zero .seed) (fun t => (fits _ e a1 rfl t).1) a2
    refine Tr.ext_getD 0 (by rw [this.1, sdOf, Tr.tab_len]) fun t ht => ?_
    rw [this.2 t (this.1 ▸ ht)]; rfl
  obtain ⟨_, _, _, _, _, _, _, _, ⟨c0, pas⟩, _⟩ := I.1.diskFact st
  obtain ⟨j, hj, hjn⟩ := I.index hr hk pas
  have cp : ∀ m, m < 2816 → cenP ((newK a0 w0 dd).p m) = dd.s m := fun m hm => by
    show cenP (if m < 2816 then _ else _) = _
    rw [if_pos (by omega)]; exact cenP_small (hs m (by omega))
  have nb : ¬ TieBad (newK a0 w0 dd) d V := fun c => good j hj ⟨n, _, d, _, V, hjn, hf, esd ▸ a3, c⟩
  have eq : ∀ m, m < 2816 → (newK a0 w0 dd).q m + cenQ d m + d.q.getD m 0 = (dd.s m : Fq) := fun m hm =>
    Classical.byContradiction fun c => nb ⟨fun m hm => by rw [cp m hm]; exact hs m (by omega), ⟨m, hm, by rw [cp m hm]; exact c⟩,
      fun l hl => by
        obtain ⟨y, z, o1, o2, o3⟩ := a5 l hl
        have e1 := MM.Share.opens_sound (Tr.hon_distP ok) (Tr.hon_sub _ _) (Tr.hon_len ok) (fits _ e' a4 rfl (2 + l)).1 o1
        have e2 := MM.Share.opens_sound (Tr.hon_distQ ok) (Tr.hon_sub _ _) (Tr.hon_len ok) (fits _ e' a4 rfl l).2 o2
        simp only [form] at e1 e2
        rw [Tr.tab_getD, if_pos hl] at e2
        have := getD_app (tab 2 fun n => (newK a0 w0 dd).p (4480 + n))
          (tab 86 fun l => rowV V.rows (newK a0 w0 dd).p l + (newK a0 w0 dd).p (4494 + l)) 0 l
        rw [Tr.tab_len] at this
        rw [this, Tr.tab_getD, if_pos hl] at e1
        rw [← e1, ← e2]; exact o3⟩
  have eq' : ∀ m, m < 2816 → (newK a0 w0 dd).q m + dOf d m = (dd.s m : Fq) := fun m hm => by
    rw [← eq m hm]; unfold dOf cenQ; grind
  refine ⟨Tr.Sec.ext' (fun m => ?_) fun m => ?_, eq'⟩
  · show (tab 2944 (newK a0 w0 dd).p).getD m 0 = if m < 2816 then _ else if m < 2944 then _ else 0
    rw [Tr.tab_getD]
    by_cases c1 : m < 2816
    · rw [if_pos (by omega), if_pos c1]; exact if_pos c1
    · by_cases c2 : m < 2944
      · rw [if_pos c2, if_neg c1, if_pos c2]; exact (if_neg c1).trans (if_pos c2)
      · rw [if_neg c2, if_neg c1, if_neg c2]
  · show (tab 1280 _).getD m 0 = if m < 1280 then _ else 0
    rw [Tr.tab_getD]
    by_cases c : m < 1280
    · rw [if_pos c, if_pos c]; exact eq' m (by omega)
    · rw [if_neg c, if_neg c]

theorem line_key {n : Nat} {r : Rid} (hr : s.runs[n]? = some r) (hk : r.hd.kind = .keygen) {a} (ha : secAt x.g n = some a) :
    ∃ y : Nat → Int, Short y ∧ ∀ i p k d, x.h.Stored n i p k d →
      (stored .keygen a d).sec = keySec y ∧ rowL.KeyTest y ∧ tOf (E.xa k.ρ) y = k.t := by
  obtain ⟨_, a0, w0, dd, hd, rfl, key⟩ := T.kg n _ _ (I.1.par hr) hk ha
  exact ⟨dd.s, keyDraw_short hd, fun i p k d st => have z := eps_zero I W tied lab T X good hr hk st ha hd
    ⟨z.1, (key i p k d st).1, ((key i p k d st).2.trans (move_true _ _ _ _ z.2)).symm⟩⟩

theorem consistent (wr : Wr s) : Consistent U E s x.g.s.v := And.intro (rooted I.1 wr) fun r => by
  by_cases ex : ∃ n a, s.runs[n]? = some r ∧ r.hd.kind = .keygen ∧ secAt x.g n = some a
  case neg =>
    refine ⟨fun _ => 0, fun p d _ hd hroot => (ex ?_).elim⟩
    obtain ⟨m, j, d0, st⟩ := I.1.disk p d hd
    obtain ⟨dk, _, _, c1, _, _, _, _, _, _, n, r', c2, c3, _, c5, i, c, c6⟩ := I.1.diskFact st
    cases Option.some.inj (c1.symm.trans hd)
    cases Option.some.inj (c2.symm.trans hroot)
    obtain ⟨a, ha⟩ := T.passed n i c _ (I.1.par c3) c5 c6
    exact ⟨n, a, c3, c5, ha⟩
  obtain ⟨n, a, hr, hk, ha⟩ := ex
  obtain ⟨y, hy, key⟩ := line_key I W tied lab T X good hr hk ha
  refine ⟨y, fun p d hm hd hroot => ?_⟩
  obtain ⟨m, j, d0, st⟩ := I.1.disk p d hd
  obtain ⟨dk, rm, cs, c1, -, c2, c3, c4, -, role, n', r', c5, c6, root, -⟩ := I.1.diskFact st
  cases Option.some.inj (c1.symm.trans hd)
  cases Option.some.inj (c5.symm.trans hroot)
  cases idx_unique I.1.nodup c6 hr
  obtain ⟨dk, e0, all⟩ := W.mark p hm
  cases Option.some.inj (e0.symm.trans hd)
  obtain ⟨a', i0, p0, d1, fam, f1, f2, f3, f4⟩ := T.disk m n _ j p d.key d0 root (I.1.par c2) st
  cases Option.some.inj (f1.symm.trans ha)
  obtain ⟨k1, k2, k3⟩ := key i0 p0 _ d1 f2
  have head := I.1.heads rm (List.mem_of_getElem? c2)
  have mem : ∀ i ∈ U.good p.1, ∃ d', s.disk (atId p.1 i) = some d' ∧ d'.name = d.name ∧ d'.key = d.key ∧
      ∃ j' ∈ PC.side (U.par rm.hd), j'.val % 128 = i.val % 128 ∧ (x.g.s.v.disk (atId p.1 i)).sec = fam j' := fun i hi => by
    obtain ⟨d', g1, g2⟩ := all i hi
    obtain ⟨m', j', d2, st'⟩ := I.1.disk _ d' g1
    obtain ⟨dk', rm', cs', b1, -, b2, b3, b4, -, role', -⟩ := I.1.diskFact st'
    cases Option.some.inj (b1.symm.trans g1)
    have en := b3.symm.trans (g2.trans c3)
    injection en with n1 n2 n3 n4
    have : rm' = rm := by cases rm'; cases rm; simp_all
    subst this n4
    cases idx_unique I.1.nodup b2 c2
    have ed : d2 = d0 := b4.trans c4.symm
    subst ed
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hi
    obtain ⟨u1, u2⟩ := List.mem_filter.1 hu
    have ea : (atId p.1 (oldId u)).2 = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
    have bad : (U.com p.1).bad u = false := by unfold Cmt.bad; simp_all
    refine ⟨d', g1, g2, ?_, j', ?_, ?_, f4 j' _ _ st'⟩
    · rcases role' with ⟨q1, -⟩ | ⟨q1, -, -, q4⟩
      · exact I.1.key_unique b2 q1 st' st
      · rcases role with ⟨q, -⟩ | ⟨-, -, -, q5⟩
        · rw [q1] at q; cases q
        · exact Option.some.inj (q4.symm.trans q5)
    · unfold PC.side
      rcases role' with ⟨q1, q2, q3, -⟩ | ⟨q1, q2, q3, -⟩
      · have q2 : p.1 = rm'.hd.desc := q2
        rw [if_neg (show ¬ (U.par rm'.hd).kind = .reshare by rw [show (U.par rm'.hd).kind = rm'.hd.kind from rfl, q1]; nofun), q3, ea]
        refine PA.mem_hon.2 ⟨List.mem_map.2 ⟨u, ?_, rfl⟩, by rw [PA.par_C_old, ← q2]; exact bad⟩
        rw [PA.W_plain (U := U) (PA.not_pk (by rw [show (U.par rm'.hd).kind = rm'.hd.kind from rfl, q1]; nofun)),
          head.2.2.2.1 q1, ← q2]; exact u1
      · have q2 : p.1 = rm'.hd.newDesc := q2
        rw [if_pos (show (U.par rm'.hd).kind = .reshare from q1), q3, ea]
        refine PA.mem_hon.2 ⟨?_, by rw [PA.par_C_new, ← q2]; exact bad⟩
        show newId u ∈ (if rm'.hd.kind = .reshare then _ else _)
        rw [if_pos q1, ← q2]; exact List.mem_map.2 ⟨u, u1, rfl⟩
    · rcases role' with ⟨-, -, q3, -⟩ | ⟨-, -, q3, -⟩
      · rw [q3, ea]
      · rw [q3, ea]; show (128 + u.val) % 128 = u.val % 128; omega
  refine ⟨fun i hi => let ⟨d', a, b, c, _⟩ := mem i hi; ⟨d', a, b, c⟩, ?_, hy, k2, k3⟩
  have deg : sideDeg (U.par rm.hd) = (U.com p.1).f := by
    unfold sideDeg
    rcases role with ⟨q1, q2, -⟩ | ⟨q1, q2, -⟩
    · rw [if_neg (show ¬ (U.par rm.hd).kind = .reshare by rw [show (U.par rm.hd).kind = rm.hd.kind from rfl, q1]; nofun), q2]; rfl
    · rw [if_pos (show (U.par rm.hd).kind = .reshare from q1), q2]; rfl
  rw [← deg, ← k1]
  exact Tr.FitS.move f3 fun i hi => let ⟨_, _, _, _, z⟩ := mem i hi; z

end E2E.SKC.W
