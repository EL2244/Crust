import Model.TR.AvT
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ σ₀ : Sh K} {z z₀ : RW K} {P Q P₀ : RProc K} {m m' : Inner} {hs : List Nat}
  {ρ ρ' ρ₀ : Rec K} {cur : Option (RProc K)} {u u₀ : Msg} {P' P₁ : Proc} {h : Nat}

theorem av_look_append {X A : Type} [DecidableEq X] (k : X) : ∀ (l t : Table X A), look (l ++ t) k = (look l k).or (look t k)
  | [], _ => by simp [look]
  | (a, b) :: l, t => by rw [List.cons_append, av_look_cons, av_look_cons]; split; rfl; exact av_look_append k l t
theorem av_eff (D : Due c cur s x σ z P m hs ρ) (hx : ρ.x ≠ none) (nb : ρ.rid ∉ σ.burnt) (V : Prev c s x P₀ u₀ ρ₀ P ρ)
    (T : PartySlot c x σ z P₀ ρ.rid σ₀ z₀ h P') {w : IW} (R : Rep c s x σ z P ρ z₀ h u w P₁) (em : m.1.ent = u.ent) {r : List (GK K × Big)}
    (hr : Rest z₀ (planB x.1 ρ) r) {σ₁ : Sh K} {z₁ : RW K} (e1 : σ₁.hs = σ₀.hs) (e2 : σ₁.rest = r ++ σ.rest)
    (e3 : σ₁.blk = if P.round = 3 then ((ρ.rid, P.i), planB x.1 ρ) :: σ.blk else σ.blk) (e4 : z₁.w = w)
    (e5 : z₁.used = (planB x.1 ρ).map (·.1) ++ z.used)
    (au : P.round = 4 → P.hd.kind = .batch → ∀ a ∈ audOf (c.U.par P.hd) (csOf P), ∀ l, look σ.blk (ρ.rid, P.i) = some l →
      ∀ e ∈ l, e.2 = .b P.i (Fin.ofNat 64 a) → e.1 ∈ z₁.known) : StepEff c s x σ z P m ρ σ₁ z₁ P₁ := by
  have fr : fresh z₀.used (planB x.1 ρ) = planB x.1 ρ := List.filter_eq_self.2 fun e he => by simpa [T.zx.2.2] using (D.fresh hx nb he).1
  unfold Rest at hr; rw [fr, T.zx.2.1] at hr
  obtain ⟨i1, i2, _⟩ := V.same
  obtain ⟨w1, w2, w3⟩ := T.world; obtain ⟨v1, v2, v3⟩ := R.world
  subst e4
  refine { procs := ?_, eng := ?_, keys := ?_, used := ⟨e5, fun e he => ⟨(D.fresh hx nb he).1, (D.fresh hx nb he).2.2.2.1⟩⟩
           rest := fun k hk => ?_, blk := e3, aud := au, world := ⟨by rw [v1, w1], v2.trans w2, by rw [v3, w3], by rw [v3, w3]⟩
           tags := fun g q => R.tags g (by rw [w1]; exact q)
           vault := fun a j q => ⟨by rw [v3]; exact T.vault a j (i1 ▸ q), by rw [R.vault a j q, w3]⟩
           kgs := by have := R.kgs; rwa [w1] at this, bats := by have := R.bats; rwa [w1] at this
           cur := R.cur _ rfl, logged := em ▸ R.logged _ rfl }
  · rw [e1, R.procs, ← i1]
    rcases T.procs with ⟨a, b, d⟩ | ⟨a, b, d, e⟩
    · exact .inl ⟨h, P', a, b, d ▸ T.proc.2, by rw [d]⟩
    · exact .inr ⟨a, b, by rw [e, d]; simp⟩
  · obtain ⟨ω, p, t, ω₀, p₀, t₀, _, _, a1, a2, A, _⟩ := T.eng
    obtain ⟨_, _, _, ω', p', t', b1, b2, B, b3, _⟩ := R.eng
    rw [i2] at a1 a2; rw [i1] at A
    rw [a2, List.getElem?_set_self (List.getElem?_eq_some_iff.1 a1).1] at b1; cases b1
    exact ⟨ω, p, t, ω', p', t', a1, by rw [b2, a2, List.set_set], A.trans B, fun e he =>
      let ⟨g, v, g1, g2⟩ := b3 e he; ⟨g, v, g1, g2, by rw [e2, av_look_append, hr.1 e he v g1]; rfl⟩⟩
  · obtain ⟨Q, a, b, d, e⟩ := D.keys hx
    exact ⟨Q, a, b, fun j hj hc => by unfold kix; rw [a.2, d]; exact if_neg (e j hj hc)⟩
  · rw [e2, av_look_append, hr.2 k fun q => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 q; exact (D.fresh hx nb he).1 hk]; rfl
theorem av_pass_tri (D : Due c cur s x σ z P m hs ρ) (nb : ρ.rid ∉ σ.burnt) (co : Core c s x P u ρ) (em : m.1.ent = u.ent) {y : Reply}
    (ey : ρ.x = some y) : Tri c No (.ret ()) (pass c.U c.cap { σ with line := ((ρ.rid, P.round), P.th) :: σ.line } ρ y) x z fun _ y' r v =>
      y' = x ∧ r.1 = u ∧ Mid c s x σ z P m ρ r.2 v := by
  have I := D.inv; have sy := I.says co
  have hx : ρ.x ≠ none := by rw [ey]; nofun
  obtain ⟨P₀, u₀, ρ₀, V, rk, go⟩ := av_reply D nb co ey
  have eP := sy.entry
  unfold pass; rw [eP]
  refine av_seq (av_partySlot D hx nb V rk _) fun σ₀ z₀ ⟨es, h, P', T⟩ => Tri.get ?_
  have pl : planB z₀.x.1 ρ = planB x.1 ρ := by unfold planB planD; rw [T.zx.1, jn_name I.same]
  have fr : fresh z₀.used (planB x.1 ρ) = planB x.1 ρ := List.filter_eq_self.2 fun e he => by simpa [T.zx.2.2] using (D.fresh hx nb he).1
  have nk : ∀ e ∈ planB x.1 ρ, e.1 ∉ z₀.known := fun e he g => by
    rcases T.knew _ g with q | q | ⟨_, _, _, _, _, _, _, q⟩
    · exact (D.fresh hx nb he).2.2.2.2 q
    · rw [(D.fresh hx nb he).2.2.1] at q; cases q
    · exact jn_planB (List.mem_map_of_mem (f := fun e : GK K × Sl => e.1) he) _ _ _ _ (congrArg (·.2) q)
  have gm : ∀ e ∈ planB x.1 ρ, (look z.Γ e.1).isSome := fun e he => by
    obtain ⟨_, _, _, _, _, _, _, _, sd, _⟩ := sy.rid
    rcases av_planB I.base co he with ⟨d, g, rfl⟩ | ⟨_, r, k, a, d, _, g, rfl⟩
    · rw [I.same.gam _ _ rfl, valAt_sec _ (by rw [(av_seedN co g).1]; rfl)]; exact (av_seedN co g).2
    · have cs : P.cs = none := byContradiction fun n => by
        rcases co.shape with q | q | q
        · omega
        · have := (q.2.2.2.2.1 n).2; have := (tw_stop_ba (R := c.U.par P.hd) k P.i).2.2.1; have := sy.round; omega
        · exact q.2.2.1 k
      obtain ⟨_, _, _, _, _, j5⟩ := sy.join
      obtain ⟨bs, _, l, w⟩ := (j5 cs).2 k fun n => by have := sy.round; rw [csOf_none cs, n] at this; simp at this; omega
      rw [I.same.gam _ _ rfl, valAt_sec _ (by rw [(sd.2 _ _ g).2]; rfl),
        w a d _ g (List.getElem?_eq_getElem (l ▸ (List.getElem?_eq_some_iff.1 g).1))]; rfl
  rw [pl, show σ₀.proc ρ.rid (eraseP P).i = h from V.same.1 ▸ T.proc.1]
  refine av_seq (Tri.idlMsg (R := fun a w => a = u ∧ ∃ P₁, Rep c s x σ z P ρ z₀ h u w P₁)
    (by rw [fr]; exact ⟨(av_nodupB I.base co).1, (av_nodupB I.base co).2, fun e he => ⟨(D.fresh hx nb he).2.1, nk e he⟩⟩)
    (by rw [fr, T.zx.2.1]; exact gm) fun c' hc => let ⟨w, P₁, R, g⟩ := go _ _ _ _ c' T (by rwa [fr, T.zx.2.1] at hc); ⟨u, w, ⟨rfl, P₁, R⟩, g.ist⟩)
    fun a v ⟨ev, ⟨ea, P₁, R⟩, hr⟩ => ?_
  rw [fr, T.zx.2.2] at ev
  have eb : σ₀.blk = σ.blk ∧ σ₀.rest = σ.rest := by rw [es]; exact ⟨rfl, rfl⟩
  have fin : ∀ v' : RW K, v' = { v with known := v'.known } → (∀ k ∈ v.known, k ∈ v'.known) → (∀ k ∈ v'.known, k ∈ v.known ∨ k ∈ v.used) →
      (P.round = 4 → P.hd.kind = .batch → ∀ a ∈ audOf (c.U.par P.hd) (csOf P), ∀ l, look σ.blk (ρ.rid, P.i) = some l →
        ∀ e ∈ l, e.2 = .b P.i (Fin.ofNat 64 a) → e.1 ∈ v'.known) →
      Mid c s x σ z P m ρ { σ₀ with rest := a.2 ++ σ₀.rest, blk := if P.round = 3 then ((ρ.rid, P.i), planB x.1 ρ) :: σ₀.blk else σ₀.blk } v' :=
    fun v' q1 q2 q3 q4 => ⟨by rw [es], by rw [es, if_neg hx], by rw [q1, ev]; exact ⟨T.zx.1, T.zx.2.1⟩,
      fun k g => q2 k (by rw [ev]; exact T.kmono k g), fun k g => (q3 k g).elim (fun g => (T.knew k (by rw [ev] at g; exact g)).imp_right fun g =>
        .inr (g.imp_right .inr)) fun g => .inr (.inl (by rw [q1]; exact g)),
      .inr ⟨hx, nb, P₁, av_eff D hx nb V T R em hr rfl (by rw [eb.2]) (by rw [eb.1]) (by rw [q1]) (by rw [q1, ev]) q4⟩⟩
  obtain ⟨_, _, _, ω', p', t', b1, b2, B, _, sd⟩ := R.eng
  unfold audit; dsimp only; rw [ea]
  split
  · rename_i n
    refine Tri.ret ⟨rfl, rfl, fin v rfl (fun _ g => g) (fun _ g => .inl g) fun r k a ha l hl e he _ => ?_⟩
    obtain ⟨T₃, _, ρ₃, o, t1, t2, _, rfl⟩ := (I.blk _ _ _ hl).1
    obtain ⟨_, c3⟩ := o.core
    by_cases d : P.i ∈ (c.U.par P.hd).D
    · rw [if_pos ⟨k, r, d⟩] at sd; obtain ⟨_, _, sd⟩ := sd
      rw [n] at sd; rw [List.map_eq_nil_iff.1 sd.symm] at ha; cases ha
    · have eh := (c3.same_rid I.sound co t1).1
      rcases av_planB I.base c3 he with ⟨_, g, _⟩ | ⟨_, _, _, _, _, _, g, _⟩
      · have := (av_seed_round c3 (by rw [g]; nofun)).2; rw [eh, k] at this; cases this
      · obtain ⟨_, _, _, _, _, _, _, _, s3, _⟩ := (I.says c3).rid
        have := (List.getElem?_eq_some_iff.1 g).1; rw [s3.1, if_neg fun q => d (eh ▸ t2 ▸ q.2)] at this; cases this
  · rename_i n
    split at sd
    case isFalse => exact absurd sd n
    rename_i q; obtain ⟨cs, J, sd⟩ := sd
    have ec : ((eraseP P).t.tr (eraseP P).i).map Reply.com = csOf P := (csOf_none cs).symm
    unfold teach
    rw [ec, show (eraseP P).hd = P.hd from rfl, if_neg (show ¬ (eraseP P).round = 3 from fun g => by have : P.round = 3 := g; omega), eb.1]
    rw [M.bind_assoc]
    refine av_seq (bn_teach _ _ v fun e he => ?_) fun _ v' ⟨g1, g2⟩ => Tri.ret ⟨rfl, rfl, ?_⟩
    · obtain ⟨he, ha⟩ := List.mem_filter.1 he
      cases hl : look σ.blk (ρ.rid, (eraseP P).i) with
      | none => rw [hl] at he; cases he
      | some l =>
        rw [hl] at he
        obtain ⟨⟨T₃, _, ρ₃, o, _, t2, _, el⟩, g⟩ := I.blk _ _ _ hl
        obtain ⟨ω, p, t, _, _, _, _, _, a1, a2, A, _⟩ := T.eng
        rw [V.same.2.1] at a1 a2
        rw [a2, List.getElem?_set_self (List.getElem?_eq_some_iff.1 a1).1] at b1; cases b1
        obtain ⟨g1, g2, w, g3, g4, g5⟩ := g _ _ _ _ a1 e he
        obtain ⟨b, eb'⟩ := av_planB_slot (el ▸ he)
        obtain ⟨_, c3⟩ := o.core
        rw [show ρ₃.P.i = P.i by rw [(I.says c3).entry]; exact t2] at eb'
        have nf : e.1 ∉ (fresh z₀.used (planB x.1 ρ)).map (·.1) := fun q => by
          rw [fr] at q; obtain ⟨e', he', q⟩ := List.mem_map.1 q; exact (D.fresh hx nb he').1 (q ▸ g1)
        refine ⟨by rw [ev]; exact List.mem_append_right _ g1, w, by rw [ev]; exact T.zx.2.1 ▸ g3,
          by show look (a.2 ++ σ₀.rest) _ = _; rw [av_look_append, hr.2 _ nf, eb.2]; exact g5, ?_⟩
        rw [eb'] at ha g4 ⊢
        exact av_fill ((V.same.1 ▸ A.trans (V.same.1 ▸ B)).has (e := .b P.i b) g2 g4) (by
          dsimp only; rw [sd, av_look_zip _ (_root_.of_decide_eq_true ha)]; rfl)
    · have := fin v' g1 (fun k g => (g2 k).2 (.inl g)) (fun k g => ((g2 k).1 g).imp_right fun g => ?_) fun _ _ a ha l hl e he q' =>
        (g2 _).2 (.inr (List.mem_map_of_mem (List.mem_filter.2 ⟨by rw [show look σ.blk (ρ.rid, (eraseP P).i) = _ from hl]; exact he, ?_⟩)))
      · rwa [if_neg (by omega), eb.1] at this
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 g
        have he := (List.mem_filter.1 he).1
        cases hl : look σ.blk (ρ.rid, (eraseP P).i) with
        | none => rw [hl] at he; cases he
        | some l =>
          rw [hl] at he
          obtain ⟨_, _, _, _, _, _, _, _, a1, _⟩ := T.eng
          rw [ev]; exact List.mem_append_right _ ((I.blk _ _ _ hl).2 _ _ _ _ a1 e he).1
      · have := audOf_lt _ _ a ha; have := av_K sy.static q.1
        have l : a < 64 := by omega
        rw [q']; exact _root_.decide_eq_true (by simpa [Fin.ofNat, Nat.mod_eq_of_lt l] using ha)
theorem av_patch {α β : Type} {D : α → SB K → Prop} {T : BP K α} {n : KN K} {b : β} {S : α → SB K → β → RW K → Prop}
    (h : Tri c D T (.ret b) x (advZ z n m) S) : Tri c D T ((patch n m).bind fun _ => .ret b) x z S := h
theorem advance_tri (K : Kem1) [Tb K] : StAdvance K := fun c cur s x σ z P m hs ρ D => by
  have I := D.inv
  obtain ⟨u, co, em⟩ := D.core
  have eP := (I.says co).entry
  have en : m.1.ent = u.ent := by rw [em]
  unfold advance; dsimp only
  refine av_seq (R := fun r v => r.1 = u ∧ Mid c s x σ z P m ρ r.2 v) ?_ fun r v ⟨e, F⟩ => ?_
  · cases ey : ρ.x with
    | none =>
      have := D.reg.sent.round
      rcases co.shape with g | g | g
      · omega
      · exact absurd ey g.2.2.1
      · exact Tri.ret ⟨rfl, g.2.2.2.2.2.1.symm, rfl, (if_pos ey).symm, ⟨rfl, rfl⟩, fun _ q => q, fun _ q => .inl q,
          .inl ⟨.inl ey, g.2.2.2.2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl⟩⟩
    | some y =>
      have hx : ρ.x ≠ none := by rw [ey]; nofun
      dsimp only; rw [eP, if_neg fun ⟨t, a, b⟩ => b ((D.line hx).1 t a)]
      split
      · rename_i bt
        rw [if_neg (by exact Nat.not_le.2 ((D.line hx).2 bt))]
        exact av_seq (av_byHand D co bt ((D.line hx).2 bt)) fun a v ⟨e, sd, ev, k1, k2⟩ => Tri.ret ⟨rfl, e, rfl, (if_neg hx).symm,
          by rw [ev]; exact ⟨rfl, rfl⟩, k1, fun k g => (k2 k g).imp_right fun g => .inr (g.imp_right fun g => .inl ⟨bt, g⟩),
          .inl ⟨.inr bt, sd, rfl, rfl, rfl, by rw [ev], by rw [ev]⟩⟩
      · exact av_pass_tri D ‹_› co en ey
  · have sm : Same x v := ⟨I.same.tau.trans F.tau.symm, F.zx.1 ▸ I.same.rest, F.zx.1 ▸ I.same.pend, F.zx.1 ▸ I.same.fail, F.zx.2 ▸ I.same.gamE, I.same.early⟩
    rw [e, ← em, ← en, eP]
    refine av_seq (Tri.sTagsR (P := P) sm ⟨rfl, rfl, rfl⟩ D.reg.sent.tags) fun tg v' ⟨e1, e2⟩ => ?_
    subst e1 e2
    refine av_patch (Tri.ret ?_)
    exact ⟨rfl, F.advanced D⟩
end E2E.TR
