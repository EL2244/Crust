import Model.AR.JnA
import Model.AR.JnH
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {cur : Option (RProc K)} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {P Q : RProc K} {rid rid' : Y}
  {u : Msg} {ρ : Rec K} {ω ω' : Om} {p p' : Pin} {t t' : RunSt}

theorem jn_find {α β κ : Type} [DecidableEq κ] (k : α → κ) : ∀ {l : List α} {v : List β}, (l.map k).Nodup → ∀ {e}, e ∈ l.zip v →
    (l.zip v).find? (fun x => k x.1 = k e.1) = some e
  | [], _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | a :: l, b :: v, nd, e, h => by
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.zip_cons_cons] at h ⊢
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · rw [List.find?_cons_of_neg (by simpa using fun (q : k a = k e.1) => nd.1 (q ▸ List.mem_map_of_mem (List.of_mem_zip h).1)), jn_find k nd.2 h]
theorem jn_mkS {calls : List (Nat × Lab × Id × Id)} (nd : (calls.map (·.2)).Nodup) {bp bq : List Big} :
    (∀ e ∈ calls.zip bp, (mkS calls bp bq).p e.1.2.1 e.1.2.2.1 e.1.2.2.2 = rd22 e.2.2.1) ∧
    ∀ e ∈ calls.zip bq, (mkS calls bp bq).q e.1.2.1 e.1.2.2.1 e.1.2.2.2 = rd22 e.2.2.2.1 :=
  ⟨fun e he => by funext n; simp only [mkS]; rw [show (fun x : (Nat × Lab × Id × Id) × Big => decide (x.1.2 = (e.1.2.1, e.1.2.2.1, e.1.2.2.2))) =
      fun x => decide (x.1.2 = e.1.2) from rfl, jn_find (·.2) nd he]; rfl,
   fun e he => by funext n; simp only [mkS]; rw [show (fun x : (Nat × Lab × Id × Id) × Big => decide (x.1.2 = (e.1.2.1, e.1.2.2.1, e.1.2.2.2))) =
      fun x => decide (x.1.2 = e.1.2) from rfl, jn_find (·.2) nd he]; rfl⟩
theorem jn_zip_mem {α β : Type} {l : List α} {v : List β} (h : v.length = l.length) {a} (ha : a ∈ l) : ∃ b, (a, b) ∈ l.zip v := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  exact ⟨v[k]'(h ▸ hk), List.mem_iff_getElem.2 ⟨k, by simp [h, hk], by simp⟩⟩
theorem jn_val {b : ISt K} {calls kn} (h : Fetched b rid calls kn) (nd : (calls.map (·.2)).Nodup) {d} (hd : d ∈ calls) :
    (∃ v, ans b (b.name d.1) (fcall rid false d.2.1 d.2.2.1 d.2.2.2) = some v ∧ kn.p d.2.1 d.2.2.1 d.2.2.2 = rd22 v.2.1) ∧
    ∃ v, ans b (b.name d.1) (fcall rid true d.2.1 d.2.2.1 d.2.2.2) = some v ∧ kn.q d.2.1 d.2.2.1 d.2.2.2 = rd22 v.2.2.1 := by
  obtain ⟨bp, bq, rfl, l1, l2, a1, a2⟩ := h
  obtain ⟨v, hv⟩ := jn_zip_mem l1 hd; obtain ⟨v', hv'⟩ := jn_zip_mem l2 hd
  exact ⟨⟨v, a1 _ hv, (jn_mkS nd).1 _ hv⟩, v', a2 _ hv', (jn_mkS nd).2 _ hv'⟩
theorem jn_fcall_inj {b b' l l' a a' e e'} (h : (fcall rid b l a e : KCall K) = fcall rid' b' l' a' e') :
    b = b' ∧ l = l' ∧ a = a' ∧ e = e' ∧ (l = .late → rid = rid') := by
  unfold fcall at h; split at h <;> split at h <;> cases h <;> simp_all
theorem jn_partner {R : Par} {i j : Id} (h : j ∈ partners R i) : j ∈ R.places := by
  unfold partners at h; have := (List.mem_filter.1 h).1; split at this; exact this; exact D_placesL R this
theorem jn_far {i j : Id} (ne : j ≠ i) {d : Nat × Lab × Id × Id} (h : (d.2.2.1 = i ∧ d.2.2.2 = j) ∨ (d.2.2.1 = j ∧ d.2.2.2 = i)) : far i d = j := by
  unfold far; rcases h with h | h
  · rw [if_pos h.1, h.2]
  · rw [if_neg (h.1 ▸ ne), h.1]
theorem jn_call (sy : Says c s x P u ρ) {d} (hd : d ∈ fcalls (c.U.par P.hd) P.i P.pk P.rk) :
    far P.i d ∈ others c.U P ∧ ((d.2.2.1 = P.i ∧ d.2.2.2 = far P.i d) ∨ (d.2.2.1 = far P.i d ∧ d.2.2.2 = P.i)) ∧
      (isVal (x.1.name (P.pk (far P.i d))) = false → isVal (x.1.name d.1) = false) ∧
      (d.2.1 ≠ .late → isVal (x.1.name d.1) = false → ∃ k l h, x.1.name d.1 = .der k (.run ρ.rid l h)) := by
  rcases List.mem_append.1 hd with hd | hd
  · obtain ⟨k, hk, hd⟩ := List.mem_flatMap.1 hd
    have hp := sy.rk.1 ▸ List.mem_map_of_mem (f := fun e : Id × Nat => e.1) hk
    have dn := (sy.rk.2 k hk).2
    have fx : d.1 = k.2 ∧ ((d.2.2.1 = P.i ∧ d.2.2.2 = k.1) ∨ (d.2.2.1 = k.1 ∧ d.2.2.2 = P.i)) := by
      rcases List.mem_append.1 hd with hd | hd
      · obtain ⟨l, hl, hd⟩ := List.mem_flatMap.1 hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
        · exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hd
        exact ⟨rfl, lohiL _ _⟩
    rw [jn_far (partner_neL hp) fx.2, fx.1]
    refine ⟨List.mem_filter.2 ⟨jn_partner hp, by simpa using partner_neL hp⟩, fx.2, ?_⟩
    revert dn; generalize x.1.name (P.pk k.1) = nm; generalize x.1.name k.2 = nk
    cases nm <;> intro dn <;> first | (obtain ⟨_, _, e⟩ := dn; rw [e]; exact ⟨fun h => (by cases h), fun _ h => by cases h⟩) |
      (rw [show nk = _ from dn]; exact ⟨fun _ => rfl, fun _ _ => ⟨_, _, _, rfl⟩⟩)
  · split at hd
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hd
      have hj := List.mem_filter.1 hj
      have ne : j ≠ P.i := by simpa using hj.2
      rw [jn_far ne (lohiL _ _)]
      exact ⟨List.mem_filter.2 ⟨List.mem_append_left _ hj.1, hj.2⟩, lohiL _ _, id, fun h => absurd rfl h⟩
    · cases hd
theorem jn_planB {b : ISt K} {k : GK K} (h : k ∈ (planB b ρ).map (·.1)) (m l a e) : k.2 ≠ fcall rid m l a e := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
  unfold planB at hg; split at hg
  · rw [List.mem_singleton.1 hg]; unfold fcall; split <;> nofun
  · split at hg
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hg; unfold fcall; split <;> nofun
    · cases hg
theorem jn_unplanned (I : Inv0 c cur s x σ z) (h : Core c s x P u ρ) {d} (hd : d ∈ badCalls c.U P) (hv : isVal (x.1.name d.1) = false) (m) :
    (x.1.name d.1, fcall ρ.rid m d.2.1 d.2.2.1 d.2.2.2) ∉ z.used ∨ (x.1.name d.1, fcall ρ.rid m d.2.1 d.2.2.1 d.2.2.2) ∈ z.known := by
  refine byContradiction fun no => no (.inl fun hu => ?_)
  have hd := List.mem_filter.1 hd
  obtain ⟨_, a2, _, a4⟩ := jn_call (I.says h) hd.1
  rcases I.used _ hu with g | ⟨Q, r', q, hk⟩ | ⟨e, l, g, hk⟩ | ⟨_, _, _, _, _, hk⟩
  · exact no (.inr g.1)
  · obtain ⟨P₁, u₁, ρ₁, c1, _, c3, c4⟩ := I.two_core q
    subst c3
    have e : planS c.U σ.alts x.1 Q ρ₁.rid = planS c.U σ.alts x.1 { eraseP P₁ with sk := Q.sk } ρ₁.rid := by rw [← c4]
    rw [e] at hk
    obtain ⟨g, hg, ek⟩ := List.mem_map.1 hk
    obtain ⟨d', hd', hg⟩ := List.mem_flatMap.1 hg
    have hd' := List.mem_filter.1 hd'
    obtain ⟨_, b2, _, b4⟩ := jn_call (I.says c1) hd'.1
    have ek' : ∃ m', (x.1.name d'.1, fcall (K := K) ρ₁.rid m' d'.2.1 d'.2.2.1 d'.2.2.2) = (x.1.name d.1, fcall ρ.rid m d.2.1 d.2.2.1 d.2.2.2) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> exact ⟨_, ek⟩
    obtain ⟨m', ek'⟩ := ek'
    injection ek' with k1 k2
    obtain ⟨_, f1, f2, f3, f4⟩ := jn_fcall_inj k2
    have er : ρ₁.rid = ρ.rid := by
      by_cases l : d'.2.1 = .late
      · exact f4 l
      · obtain ⟨_, _, _, w⟩ := b4 l (k1 ▸ hv); obtain ⟨_, _, _, w'⟩ := a4 (f1 ▸ l) hv
        rw [w, w'] at k1; injection k1 with _ k1; injection k1
    have eh := (Core.same_rid I.sound c1 h er).1
    have h1 : (c.U.par P.hd).C P₁.i = false := eh ▸ c1.static.hon
    have h2 : (c.U.par P.hd).C (far P₁.i d') = false := by
      have : (!(c.U.par P₁.hd).C (far P₁.i d')) = true := hd'.2
      rw [← eh]; simpa using this
    have h3 : (c.U.par P.hd).C (far P.i d) = true := hd.2
    rw [f2, f3] at b2
    rcases a2 with a | a <;> rcases b2 with b | b
    · rw [← a.2, b.2, h2] at h3; cases h3
    · rw [← a.2, b.2, h1] at h3; cases h3
    · rw [← a.1, b.1, h1] at h3; cases h3
    · rw [← a.1, b.1, h2] at h3; cases h3
  · obtain ⟨⟨_, _, _, _, _, _, _, e⟩, _⟩ := I.blk e.1 e.2 l g
    exact jn_planB (e ▸ hk) _ _ _ _ rfl
  · exact jn_planB hk _ _ _ _ rfl
theorem jn_readable (I : Inv0 c cur s x σ z) (h : Core c s x P u ρ) {d} (hd : d ∈ badCalls c.U P) (m) :
    readable (gkey x.1 (x.1.name d.1) (fcall ρ.rid m d.2.1 d.2.2.1 d.2.2.2)) = true ∨
      gkey x.1 (x.1.name d.1) (fcall ρ.rid m d.2.1 d.2.2.1 d.2.2.2) ∉ z.used ∨
      gkey x.1 (x.1.name d.1) (fcall ρ.rid m d.2.1 d.2.2.1 d.2.2.2) ∈ z.known := by
  have un := fun hv => jn_unplanned I h hd hv m
  revert un; generalize fcall (K := K) ρ.rid m d.2.1 d.2.2.1 d.2.2.2 = q, (show (fcall (K := K) ρ.rid m d.2.1 d.2.2.1 d.2.2.2).kind = some .pair ∨
    (fcall (K := K) ρ.rid m d.2.1 d.2.2.1 d.2.2.2).kind = some .run by unfold fcall; split; exact .inl rfl; exact .inr rfl) = hq
  intro un
  cases e : x.1.name d.1 with
  | val v =>
    unfold gkey; dsimp only
    cases o : x.1.owner v q with
    | none => exact .inl rfl
    | some n =>
      obtain ⟨g, g1, rfl⟩ := Option.map_eq_some_iff.1 o
      have g2 := List.find?_some g1
      have g2 := _root_.of_decide_eq_true g2
      have op : (look x.1.opened g.1).isSome := by rw [(I.sound.own g (List.mem_of_find?_eq_some g1)).1]; rfl
      have rn : g.1.opens = some .run := by
        rcases hq with hq | hq
        · have := g2.2.2.trans hq
          revert this; unfold KN.opens; split <;> nofun
        · exact g2.2.2.trans hq
      by_cases hu : (g.1, q) ∈ z.used
      · rcases I.expo _ op with ht | ex
        · exact .inr (.inr (I.hot_known hu ht))
        obtain ⟨r', b, k, l, h', e'⟩ := ex.1 rn
        exact .inr (.inr (I.taught.1 r' b _ hu (.inl ⟨k, l, h', e'⟩)))
      · exact .inr (.inl hu)
  | _ => rw [e] at un; exact .inr (un rfl)

theorem jn_jpre (I : Inv0 c cur s x σ z) (h : Core c s x P u ρ) (A : Anc σ P) (n : look σ.hs (ρ.rid, P.i) = none) :
    ∃ ω p t, JPre c x σ z P ρ.rid ω p t ∧ p.b P.i = false ∧ t.tr P.i = [] ∧ t.dead P.i = false := by
  have sy := I.says h; have st := sy.static
  have r1 := sy.rid.2.1
  obtain ⟨Q, q, _, e1, _⟩ := I.two_of h A
  obtain ⟨_, ω, p, t, en, _⟩ := I.eng Q _ q
  rw [e1] at en
  have pn := (I.pins _ r1 _ _ _ _ en).2 P.i
  have tj : t.join P.i = none := byContradiction fun a => by have := pn.1.1 a; rw [n] at this; cases this
  obtain ⟨J, _, _, _, fe, _⟩ := sy.join
  have nd := fcalls_nodup st.ok P.pk P.rk sy.rk.1
  refine ⟨ω, p, t, ⟨I.same, ⟨st.place, st.hon⟩, fun e he m => ⟨?_, jn_readable I h he m⟩, n, ⟨en, tj⟩, jn_idx I (I.runAt h), jn_free I r1 n st.hon,
    ?_, jn_admit I h n, jn_pos I st r1, ⟨fun k => ?_, fun k => (st.kh k).1⟩, I.quiet, ?_⟩, pn.2 tj st.hon⟩
  · have := jn_val fe nd (List.mem_filter.1 he).1
    cases m
    · obtain ⟨v, a, _⟩ := this.1; rw [a]; rfl
    · obtain ⟨v, a, _⟩ := this.2; rw [a]; rfl
  · rw [jn_party st.party]; dsimp only; rw [av_com (jn_ix_le I r1)]; exact st.slot
  · have := st.admit.2.2.2; rw [k] at this; exact this.2.2.2.1
  · split <;> rename_i o
    · obtain ⟨d', a, _, _, b⟩ := jn_loads I st o ρ.rid
      exact ⟨d', a, ((I.idisk _ _ a).resolve_left (jn_stands I st r1)).1, b⟩
    · have := st.load; rwa [if_neg o] at this

theorem jn_seqS (I : Inv0 c cur s x σ z) (h : Core c s x P u ρ) (A : Anc σ P)
    (tr : ∀ j ∈ others c.U P, (c.U.par P.hd).C j = false → (ρ.rid, x.1.name (P.pk j)) ∉ σ.alts)
    (e : z.w.2.2.2[σ.num ρ.rid]? = some (some (c.U.par P.hd, ω, p, t))) (ag : Agree P.i ω p t ω' p' t') {known kn : Strm} {k : Vec}
    (f : Fetched x.1 ρ.rid (fcalls (c.U.par P.hd) P.i P.pk P.rk) known) (f' : Fetched x.1 ρ.rid (badCalls c.U P) kn) :
    SEq (c.U.par P.hd) P.i known (view (c.U.par P.hd).C ω' P.i ⟨fun _ => true, kn, k⟩).s := fun l a b us => by
  have sy := I.says h; have st := sy.static
  have nd := fcalls_nodup st.ok P.pk P.rk sy.rk.1
  obtain ⟨d, hd, ed⟩ := (used_iff P.pk P.rk sy.rk.1 l a b).1 us
  obtain ⟨a1, a2, a3, _⟩ := jn_call sy hd
  obtain ⟨d0, l', a', b'⟩ := d
  cases ed
  have ne : far P.i (d0, l, a, b) ≠ P.i := by simpa using (List.mem_filter.1 a1).2
  have en : ¬ (a ≠ P.i ∧ b ≠ P.i) := fun g => a2.elim (fun q => g.1 q.1) fun q => g.2 q.2
  obtain ⟨⟨v, v1, v2⟩, w, w1, w2⟩ := jn_val f nd hd
  dsimp only at v1 v2 w1 w2
  cases hc : (c.U.par P.hd).C (far P.i (d0, l, a, b)) with
  | true =>
    obtain ⟨⟨v', x1, x2⟩, w', y1, y2⟩ := jn_val f' (nd.sublist (List.filter_sublist.map _)) (List.mem_filter.2 ⟨hd, hc⟩)
    dsimp only at x1 x2 y1 y2
    cases v1.symm.trans x1; cases w1.symm.trans y1
    have hc' : (c.U.par P.hd).C (if a = P.i then b else a) = true := hc
    constructor <;> funext n <;> simp only [view, mix, if_neg en, hc', if_true]
    · rw [v2, x2]
    · rw [w2, y2]
  | false =>
    have nv : isVal (x.1.name d0) = false := a3 (Bool.eq_false_iff.2 fun q => by have := (sy.pk _ a1).2.1 q; rw [hc] at this; cases this)
    have va : ∀ q, ans x.1 (x.1.name d0) q = valAt x.1 (x.1.name d0) q := fun q => by
      unfold ans; revert nv; cases x.1.name d0 <;> intro nv <;> first | rfl | cases nv
    obtain ⟨Q, q, _, e1, _, e3, _, e5, e6, _⟩ := I.two_of h A
    obtain ⟨_, ω₀, p₀, t₀, g, pin, pl⟩ := I.eng Q _ q
    rw [e1, e] at g; cases g
    have kx : kix σ.alts x.1 Q (far P.i (d0, l, a, b)) = .inl () := by
      unfold kix; rw [q.2, e5]; exact if_neg (tr _ a1 hc)
    have hj := tw_mem_hon.2 ⟨(List.mem_filter.1 a1).1, hc⟩
    have hi := tw_mem_hon.2 ⟨st.place, st.hon⟩
    have pd : p.s (.inl (), l, a, b) = true := by
      rw [e1, e3] at pin
      refine pin _ ⟨a2.elim (fun g => .inl g.1) fun g => .inr g.2, kx.symm⟩ ?_ ?_ ?_ <;> dsimp only <;> rcases a2 with g | g <;> dsimp only at g
      · exact g.1 ▸ hi
      · exact g.1 ▸ hj
      · exact g.2 ▸ hj
      · exact g.2 ▸ hi
      · exact fun r => ne (g.2.symm.trans (r.symm.trans g.1))
      · exact fun r => ne (g.1.symm.trans (r.trans g.2))
    have mem : ∀ g ∈ [((x.1.name d0, fcall (K := K) ρ.rid false l a b), Sl.p (.inl ()) l a b),
        ((x.1.name d0, fcall ρ.rid true l a b), Sl.q (.inl ()) l a b)], g ∈ planS c.U σ.alts x.1 Q ρ.rid := fun g hg => by
      unfold planS; rw [e1, e3, e5, e6]
      exact List.mem_flatMap.2 ⟨(d0, l, a, b), List.mem_filter.2 ⟨hd, by simp [hc]⟩, by dsimp only; rw [kx]; exact hg⟩
    obtain ⟨_, v', x1, x2, _⟩ := pl _ (mem _ List.mem_cons_self)
    obtain ⟨_, w', y1, y2, _⟩ := pl _ (mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    dsimp only at x1 y1 x2 y2
    rw [I.same.gam _ _ (jn_hid ..).1 (.inl (jn_hid ..).2), ← va, v1] at x1; rw [I.same.gam _ _ (jn_hid ..).1 (.inl (jn_hid ..).2), ← va, w1] at y1
    cases x1; cases y1
    have x3 : Has (.p (.inl ()) l a b) ω' v := ag.has (e := .p (.inl ()) l a b) pd x2
    have y3 : Has (.q (.inl ()) l a b) ω' w := ag.has (e := .q (.inl ()) l a b) pd y2
    have hc' : (c.U.par P.hd).C (if a = P.i then b else a) = false := hc
    constructor <;> funext n <;> simp only [view, mix, if_neg en, hc', if_true, Bool.false_eq_true, if_false]
    · rw [v2]; unfold rd22 rdS; split
      · exact (x3 _).symm
      · rfl
    · rw [w2]; unfold rd22 rdS; split
      · exact (y3 _).symm
      · rfl

end E2E.AR
