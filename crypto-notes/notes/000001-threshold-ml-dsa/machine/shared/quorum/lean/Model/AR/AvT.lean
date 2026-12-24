import Model.AR.AvS
import Model.AR.BnA
import Model.AR.Box
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ σ₀ : Sh K} {z z₀ : RW K} {P Q P₀ : RProc K} {m m' : Inner} {hs : List Nat}
  {ρ ρ' ρ₀ : Rec K} {cur : Option (RProc K)} {u u₀ : Msg} {h : Nat}

theorem av_stepping (co : Core c s x P u ρ) (h : P.round ≤ 6 ∨ P.hd.kind = .batch) (h3 : 3 ≤ P.round) : ρ.x ≠ none := fun n => by
  rcases co.shape with g | g | g
  · omega
  · exact g.2.2.1 n
  · have := g.1; rcases h with h | h
    · have := last_mid (c.U.par P.hd); omega
    · exact absurd h g.2.2.1
theorem av_two_seed (I : Inv0 c cur s x σ z) {rid} (t : Two σ Q rid) {a : Nat} {d} (e : Q.seeds[a]? = some d) :
    ∃ k th nl rc, x.1.name d = .der k (.seed th Q.i a) ∧ Hs x (.first rid nl rc) th := by
  obtain ⟨P, _, ρ, co, _, rfl, q⟩ := I.two_core t
  obtain ⟨_, _, _, th, _, _, _, g, sd, _⟩ := (I.says co).rid
  rw [q] at e ⊢; exact ⟨_, th, _, _, (sd.2 a d e).2, g⟩
theorem Due.fresh (D : Due c cur s x σ z P m hs ρ) (hx : ρ.x ≠ none) (nb : ρ.rid ∉ σ.burnt) {e} (he : e ∈ planB x.1 ρ) :
    e.1 ∉ z.used ∧ readable e.1 = false ∧ look x.1.opened e.1.1 = none ∧ (∀ rid, OfRun e.1 rid → rid = ρ.rid) ∧ e.1 ∉ z.known := by
  have I := D.inv
  obtain ⟨_, co, _⟩ := D.core
  have sy := I.says co
  have nf := fun rid => jn_planB (rid := rid) (List.mem_map_of_mem (f := fun e : GK K × Sl => e.1) he)
  have nS : ∀ Q rid, e.1 ∉ (planS c.U σ.alts x.1 Q rid).map (·.1) := fun Q rid g => by
    obtain ⟨d, hd, q⟩ := List.mem_map.1 g
    obtain ⟨a, _, hd⟩ := List.mem_flatMap.1 hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> exact nf _ _ _ _ _ (congrArg (·.2) q).symm
  have nh : ¬ Hot x e.1.1 := by
    have := av_sv_cool I sy.static
    rcases av_planB I.base co he with ⟨d, g, rfl⟩ | ⟨_, _, _, a, d, _, g, rfl⟩
    · show ¬ Hot x (x.1.name d); rw [(av_seedN co g).1]; exact this
    · obtain ⟨_, _, _, _, _, _, _, _, sd, _⟩ := sy.rid
      show ¬ Hot x (x.1.name d); rw [(sd.2 a d g).2]; exact this
  have us := fun hu : e.1 ∈ z.used => (I.used _ hu).resolve_left fun g => g.2.elim nh fun ⟨_, _, _, _, _, _, _, q⟩ => nf _ _ _ _ _ (congrArg (·.2) q)
  have main : e.1 ∉ z.used ∧ readable e.1 = false ∧ look x.1.opened e.1.1 = none ∧ ∀ rid, OfRun e.1 rid → rid = ρ.rid := by
    rcases av_planB I.base co he with ⟨d, g, rfl⟩ | ⟨_, r3, k, a, d, _, g, rfl⟩
    · have en := (av_seedN co g).1
      refine ⟨fun hu => ?_, by simp [readable, en, isVal], ?_, fun rid o => o.elim (fun ⟨_, _, _, q⟩ => by rw [en] at q; cases q) fun ⟨_, _, _, q⟩ => nomatch q⟩
      · rcases us hu with ⟨Q, rid, _, q⟩ | ⟨b, l, q, q'⟩ | ⟨T, mT, ρT, o, n, q⟩
        · exact nS _ _ q
        · obtain ⟨T, _, ρT, o, _, _, r, rfl⟩ := (I.blk b.1 b.2 l q).1
          obtain ⟨_, cT⟩ := o.core; obtain ⟨e', he', q'⟩ := List.mem_map.1 q'
          rcases av_planB I.base cT he' with ⟨_, g', _⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
          · exact (av_seed_round cT (by rw [g']; nofun)).1 r
          · injection q' with _ q'; cases q'
        · obtain ⟨_, gT, sl, _⟩ := o.sent; obtain ⟨_, cT⟩ := o.core; obtain ⟨e', he', q⟩ := List.mem_map.1 q
          rcases av_planB I.base cT he' with ⟨d', g', rfl⟩ | ⟨g', _⟩
          · injection q with q; rw [en, (av_seedN cT g').1] at q; injection q with _ q; injection q with q1 q2
            have := (I.base.twin gT D.reg.sent q2 q1).2.2.2.2.2.2.2 sl D.reg.sealed
            have h := o.2; rw [this, D.new] at h; cases h
          · exact n g'
      · cases o : look x.1.opened (x.1.name d) with
        | none => rfl
        | some v =>
          obtain ⟨Q, rid, a, d', t, g', q, _⟩ := ((I.expo _ (by rw [o]; rfl)).resolve_left nh).2 (by rw [en]; rfl)
          obtain ⟨_, th, _, _, q', f⟩ := av_two_seed I t g'
          rw [q, en] at q'; injection q' with _ q'; injection q' with q'
          have ch := sy.chain fun n => by have := sy.round; rw [n] at this; have := D.reg.sent.round; simp at *; omega
          rw [if_neg hx] at ch
          obtain ⟨_, _, w⟩ := ch.isView
          cases Hs.inj I.sound w (q' ▸ f)
    · obtain ⟨_, _, _, th, _, _, _, f, sd, _⟩ := sy.rid
      have en := (sd.2 a d g).2
      refine ⟨fun hu => ?_, by simp [readable, en, isVal], ?_, fun rid o => o.elim (fun ⟨_, _, _, q⟩ => by rw [en] at q; cases q)
        fun ⟨_, _, _, q⟩ => by injection q with q; exact q.symm⟩
      · rcases us hu with ⟨Q, rid, _, q⟩ | ⟨b, l, q, q'⟩ | ⟨T, mT, ρT, o, n, q⟩
        · exact nS _ _ q
        · obtain ⟨T, _, ρT, o, _, _, r, rfl⟩ := (I.blk b.1 b.2 l q).1
          obtain ⟨_, cT⟩ := o.core; obtain ⟨e', he', q'⟩ := List.mem_map.1 q'
          rcases av_planB I.base cT he' with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
          · injection q' with _ q'; cases q'
          · injection q' with _ q'; injection q' with q1 _ q3
            have := D.below hx o (av_stepping cT (.inl (by omega)) (by omega)) q1 q3; omega
        · obtain ⟨_, cT⟩ := o.core; obtain ⟨e', he', q⟩ := List.mem_map.1 q
          rcases av_planB I.base cT he' with ⟨d', g', rfl⟩ | ⟨g', _⟩
          · injection q with _ q; cases q
          · exact n g'
      · cases o : look x.1.opened (x.1.name d) with
        | none => rfl
        | some v =>
          obtain ⟨Q, rid, a', d', t, g', q, w⟩ := ((I.expo _ (by rw [o]; rfl)).resolve_left nh).2 (by rw [en]; rfl)
          obtain ⟨_, th', _, _, q', f'⟩ := av_two_seed I t g'
          rw [q, en] at q'; injection q' with _ q'; injection q' with q1 q2
          have := Hs.inj I.sound f (q1 ▸ f'); injection this with er
          subst er
          obtain ⟨T, _, ρT, oT, b1, b2, b3, b4, _⟩ := w.resolve_left nb
          obtain ⟨_, cT⟩ := oT.core
          have := D.below hx oT (av_stepping cT (.inr b4) (by omega)) b1 (b2.trans q2.symm); omega
  refine ⟨main.1, main.2.1, main.2.2.1, main.2.2.2, fun g => ?_⟩
  rcases I.known _ g with q | (q | q) | ⟨r, b, q⟩ | ⟨_, _, _, _, _, _, _, q⟩
  · exact main.1 q
  · rw [main.2.2.1] at q; cases q
  · exact nh q
  · exact nb (main.2.2.2 r q ▸ b)
  · exact nf _ _ _ _ _ (congrArg (·.2) q)
theorem av_nodupB (B : Base c s x) (co : Core c s x P u ρ) : ((planB x.1 ρ).map (·.1)).Nodup ∧ ((planB x.1 ρ).map (·.2)).Nodup := by
  have key : (planB x.1 ρ).Pairwise fun e e' => e.1 ≠ e'.1 ∧ e.2 ≠ e'.2 := by
    have lt : ∀ e ∈ planB x.1 ρ, ∀ r t i a, e.1.2 = .dither r t i a → a < 64 := fun e he r t i a q => by
      rcases av_planB B co he with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, l, _, rfl⟩
      · cases q
      · injection q with _ _ _ q; exact q ▸ l
    revert lt; unfold planB; split
    · exact fun _ => List.pairwise_singleton _ _
    · split
      · intro lt; unfold planD at lt ⊢
        have nd : (ρ.P.seeds.zipIdx.map (·.2)).Nodup := by rw [List.zipIdx_map_snd]; exact List.nodup_range'
        refine List.pairwise_map.2 ((List.pairwise_map.1 nd).imp_of_mem fun {a b} ha hb ne => ⟨fun e => ?_, fun e => ?_⟩)
        · injection e with _ e; injection e with _ _ _ e; exact ne e
        · injection e with _ e
          have := congrArg Fin.val e
          have := lt _ (List.mem_map_of_mem ha) _ _ _ _ rfl; have := lt _ (List.mem_map_of_mem hb) _ _ _ _ rfl
          simp only [Fin.ofNat] at *; omega
      · exact fun _ => .nil
  exact ⟨List.pairwise_map.2 (key.imp (·.1)), List.pairwise_map.2 (key.imp (·.2))⟩
theorem av_look_zip {β : Type} (f : Nat → β) : ∀ {l : List Nat} {a}, a ∈ l → look (l.zip (l.map f)) a = some (f a)
  | b :: l, a, h => by
    rw [List.map_cons, List.zip_cons_cons, av_look_cons]; split
    · rename_i e; rw [e]
    · rename_i e; exact av_look_zip f ((List.mem_cons.1 h).resolve_left fun q => e q.symm)
theorem av_fill {C : Id → Bool} {i : Id} {a : Fin 64} {ω : Om} {J : Join} {v : Big} {w : View} (h : Has (.b i a) ω v)
    (e : w.blk a = (view C ω i J).blk a) : fill w (.b i a) (blank (.b i a) v) = v := by
  unfold fill blank; dsimp only; rw [e]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun y => ?_)))
  unfold view; dsimp only
  rw [dif_pos ⟨a.isLt, y.1.isLt, y.2.isLt⟩, h]; exact Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))
theorem av_byHand (D : Due c cur s x σ z P m hs ρ) (co : Core c s x P u ρ) (bt : ρ.rid ∈ σ.burnt) (r : P.round < (c.U.par P.hd).k + 8) :
    Tri c No (.ret ()) (byHand c.U (eraseP P) ρ.rid) x z fun _ y a v => y = x ∧ a = u ∧ ρ.seed = none ∧ v = { z with known := v.known } ∧
      (∀ k ∈ z.known, k ∈ v.known) ∧ ∀ k ∈ v.known, k ∈ z.known ∨ (look x.1.opened k.1).isSome ∨ OfRun k ρ.rid := by
  have I := D.inv; have sy := I.says co
  obtain ⟨Q, _, t, kb, _⟩ := I.burnt _ bt
  obtain ⟨Q', t', _, e3, _⟩ := I.two_of co D.reg.anc
  have k : P.hd.kind = .batch := by rw [← e3, ← (I.ground.two_task t t').1]; exact kb
  have r3 := D.reg.sent.round
  have cs : P.cs = none := byContradiction fun n => by
    rcases co.shape with g | g | g
    · omega
    · have := (g.2.2.2.2.1 n).2; have := (tw_stop_ba (R := c.U.par P.hd) k P.i).2.2.1; have := sy.round; omega
    · exact g.2.2.1 k
  obtain ⟨J, _, j2, _, j4, j5⟩ := sy.join
  obtain ⟨eu, di⟩ := j5 cs
  obtain ⟨bs, eo, l, w⟩ := di k fun n => by have := sy.round; rw [csOf_none cs, n] at this; simp at this; omega
  have nd := fcalls_nodup sy.static.ok P.pk P.rk sy.rk.1
  have key : ∀ d ∈ fcalls (c.U.par P.hd) P.i P.pk P.rk, d.2.1 ≠ .late → ∀ b, let g := gkey x.1 (x.1.name d.1) (fcall ρ.rid b d.2.1 d.2.2.1 d.2.2.2)
      readable g = true ∨ (look x.1.opened g.1).isSome ∨ OfRun g ρ.rid := fun d hd nl b => by
    cases v : isVal (x.1.name d.1)
    · rw [gkey_sec _ v]; exact .inr (.inr (.inl ((jn_call sy hd).2.2.2 nl v)))
    · revert v; cases x.1.name d.1 <;> intro v <;> cases v
      unfold gkey; dsimp only
      cases o : x.1.owner _ (fcall ρ.rid b d.2.1 d.2.2.1 d.2.2.2) with
      | none => exact .inl (by simp [readable, isVal])
      | some n => exact .inr (.inl (by have := (I.sound.own _ (owner_some o).1).1; dsimp only at this ⊢; simp [this]))
  obtain ⟨_, _, _, th, _, _, _, _, sd, _⟩ := sy.rid
  unfold byHand
  refine Tri.get (av_seq (Tri.readS (l := (fcalls (c.U.par P.hd) P.i P.pk P.rk).filter (·.2.1 ≠ .late)) I.same fun d hd b => ⟨?_, ?_⟩) fun kn v ⟨f, kl, ev, hk⟩ => ?_)
  · have hd := (List.mem_filter.1 hd).1
    rw [gkey_snd]; cases b
    · obtain ⟨_, a, _⟩ := (jn_val j4 nd hd).1; exact Option.isSome_iff_exists.2 ⟨_, a⟩
    · obtain ⟨_, a, _⟩ := (jn_val j4 nd hd).2; exact Option.isSome_iff_exists.2 ⟨_, a⟩
  · obtain ⟨hd, nl⟩ := List.mem_filter.1 hd
    have nl := _root_.of_decide_eq_true nl
    cases hc : (c.U.par P.hd).C (far P.i d)
    · have v := (jn_call sy hd).2.2.1 (av_nonval I co (jn_call sy hd).1 hc)
      rw [gkey_sec _ v]; exact .inr fun g => I.taught.1 _ bt _ g (.inl ((jn_call sy hd).2.2.2 nl v))
    · exact (jn_readable I co (List.mem_filter.2 ⟨hd, hc⟩) b).imp_right fun g => g.elim (fun g q => absurd q g) fun g _ => g
  · have pd : planD z.x.1 (eraseP P) ρ.rid = planD x.1 P ρ.rid := by unfold planD; rw [jn_name I.same]; rfl
    have gd : ∀ {a d}, P.seeds[a]? = some d → look v.Γ (x.1.name d, .dither ρ.rid (saltOf P) P.i a) = bs[a]? := fun {a d} g => by
      have lt : a < bs.length := l ▸ (List.getElem?_eq_some_iff.1 g).1
      rw [ev, List.getElem?_eq_getElem lt, ← w a d _ g (List.getElem?_eq_getElem lt)]
      show look z.Γ _ = _; rw [I.same.gam _ _ rfl, (sd.2 _ _ g).2]; rfl
    rw [pd]
    refine av_seq (jn_looks (fun e : GK K × Sl => e.1) (OfRun · ρ.rid) (planD x.1 P ρ.rid) v fun e he => ?_) fun zs v' ⟨⟨a1, a2, a3⟩, lz, hz⟩ => Tri.ret ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨a, d, g, rfl⟩ := av_planD.1 he
      have o : OfRun (x.1.name d, .dither ρ.rid (saltOf P) P.i a) ρ.rid := .inr ⟨_, _, _, rfl⟩
      refine ⟨by rw [gd g, List.getElem?_eq_getElem (l ▸ (List.getElem?_eq_some_iff.1 g).1)]; rfl, .inr ?_, fun _ => o⟩
      rw [ev]; exact (Classical.em _).symm.imp_right fun q => List.mem_append_right _ (I.taught.1 _ bt _ q o)
    · have lp : (planD x.1 P ρ.rid).length = P.seeds.length := by simp [planD]
      have ez : zs = bs := List.ext_getElem (by omega) fun a h1 h2 => by
        have h3 : a < P.seeds.length := l ▸ h2
        have := hz ((planD x.1 P ρ.rid)[a]'(lp ▸ h3), zs[a]) (List.mem_iff_getElem.2 ⟨a, by simp; omega, by simp⟩)
        simp only [planD, List.getElem_map, List.getElem_zipIdx, Nat.zero_add] at this
        rw [gd (List.getElem?_eq_getElem h3), List.getElem?_eq_getElem h2] at this; exact (Option.some.inj this).symm
      rw [eu, ez, ← eo]
      have bl : ∀ J J' : Join, (view (alone (c.U.par P.hd) P.i).C P.ω P.i J).blk = (view (alone (c.U.par P.hd) P.i).C P.ω P.i J').blk :=
        fun _ _ => rfl
      show (c.U.par P.hd).send (view (alone (c.U.par P.hd) P.i).C P.ω P.i ⟨fun _ => true, kn, .nil⟩) .nil P.i (P.t.tr P.i) = _
      refine send_early (R := c.U.par P.hd) (i := P.i) (u := view (alone (c.U.par P.hd) P.i).C P.ω P.i ⟨fun _ => true, kn, .nil⟩)
        (v := view (alone (c.U.par P.hd) P.i).C P.ω P.i J) sy.static.ok k (fun l a b nl us => ?_) (bl _ _) .nil P.share (P.t.tr P.i)
      obtain ⟨d, hd, ed⟩ := (used_iff P.pk P.rk sy.rk.1 l a b).1 us
      obtain ⟨d0, l', a', b'⟩ := d
      cases ed
      obtain ⟨⟨v1, x1, x2⟩, w1, y1, y2⟩ := jn_val j4 nd hd
      obtain ⟨⟨v2, x3, x4⟩, w2, y3, y4⟩ := jn_val f (nd.sublist (List.filter_sublist.map _)) (List.mem_filter.2 ⟨hd, decide_eq_true nl⟩)
      cases x1.symm.trans x3; cases y1.symm.trans y3
      have e1 := view_alone (R := c.U.par P.hd) (i := P.i) P.ω ⟨fun _ => true, kn, .nil⟩ l a b us
      have e2 := view_alone (R := c.U.par P.hd) (i := P.i) P.ω J l a b us
      exact ⟨e1.1.trans (x4.trans (x2.symm.trans e2.1.symm)), e1.2.trans (y4.trans (y2.symm.trans e2.2.symm))⟩
    · exact byContradiction fun n => by have := (av_seed_round co n).2; rw [k] at this; cases this
    · rw [a1, ev]
    · exact fun g q => a2 g (by rw [ev]; exact List.mem_append_right _ q)
    · intro g q
      rcases a3 g q with q | q
      · rw [ev] at q
        refine (List.mem_append.1 q).symm.imp_right fun q => ?_
        obtain ⟨n, d, hd, b, rfl⟩ := hk g q
        exact (key d (List.mem_filter.1 hd).1 (_root_.of_decide_eq_true (List.mem_filter.1 hd).2) b).resolve_left (by simp [n])
      · exact .inr (.inr q)
end E2E.AR
