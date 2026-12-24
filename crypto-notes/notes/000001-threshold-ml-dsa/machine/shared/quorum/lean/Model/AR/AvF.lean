import Model.AR.AvE
import Model.AR.FmB
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ σ₁ : Sh K} {z z₁ : RW K} {P Q P₀ : RProc K} {m m' : Inner} {hs : List Nat}
  {ρ ρ' : Rec K} {cur : Option (RProc K)} {u : Msg} {P' : Proc}

theorem AvMid.invS (D : Due c cur s x σ z P m hs ρ) (F : AvMid c s x σ z P m ρ σ₁ z₁) :
    InvS c cur s x (advSh c x σ₁ P m ρ) (advZ z₁ (x.1.name P.sk) m) := by
  have I := D.inv; have B := I.ground; have M := F.mono D
  have op : ∀ {Q m' ρ'}, Open c s x (advSh c x σ₁ P m ρ) Q m' ρ' ↔ Open c s x σ Q m' ρ' ∨ (Q = P ∧ m' = m ∧ ρ' = ρ) := F.opened D
  have sm := F.same D
  have hl := F.line
  obtain ⟨ln, h1, r1, b1, e⟩ : ∃ ln h1 r1 b1, σ₁ = { σ with line := ln, hs := h1, rest := r1, blk := b1 } := ⟨_, _, _, _, F.sh⟩
  subst e
  dsimp only at hl
  have oP := op.2 (.inr ⟨rfl, rfl, rfl⟩)
  refine { same := sm, sound := I.sound, rids := I.rids, stat := I.stat, two := I.two, vk := I.vk, ftag := I.ftag, felt := I.felt
           fvk := I.fvk, link := I.link, src := I.src
           ps := PS.keep I M rfl (fun _ _ _ _ h => h) (fun _ h _ => h) fun _ _ _ _ _ h => h
           recs := fun a r h => (I.recs a r h).imp_left fun ⟨Q, m', hs', g⟩ => ⟨Q, m', hs', M.reg B g⟩
           true_msg := fun a m' h => ?_, pend := ⟨I.pend.1, fun e he np => ?_⟩
           waits := fun a Q m' hs' r h => I.waits a Q m' hs' r ⟨h.sent, h.sealed, h.anc, h.name, h.entry⟩
           line := fun rid r th => ?_
           vtag := fun k i j th v h => (I.vtag k i j th v h).imp_right fun ⟨Q, m', hs', ρ', a1, a2⟩ => ⟨Q, m', hs', ρ', M.knownS B (.inr rfl) a1, a2⟩
           echo := fun k nm i j th v u h => (I.echo k nm i j th v u h).imp_right fun g => g.imp (fun ⟨Q, m', hs', ρ', a1, a2, a3, a4, a5, a6, a7⟩ =>
             ⟨Q, m', hs', ρ', M.knownS B (.inr rfl) a1, a2, a3, a4, a5, a6, fun r => M.shown _ (a7 r)⟩) (M.aside B)
           shown := fun k h => ?_, logged := fun Q m' ρ' o e he => ?_, burnt := fun rid h => ?_
           expo := fun n h => (I.expo n h).imp_right fun g => ⟨g.1, fun q => let ⟨Q, rid, a, d, a1, a2, a3, a4⟩ := g.2 q
             ⟨Q, rid, a, d, a1, a2, a3, a4.imp_right (M.aud B)⟩⟩ }
  · have h : look (_ :: σ.msgs) a = some m' := h
    rw [av_look_cons] at h; split at h
    · rename_i e; cases h; exact .inl ⟨P, hs, ρ, e ▸ M.reg B D.reg⟩
    · exact (I.true_msg a m' h).imp_left fun ⟨Q, hs', r, g⟩ => ⟨Q, hs', r, M.reg B g⟩
  · refine (I.pend.2 e he np).imp_right fun this => ?_
    split
    · rename_i q; rwa [if_pos q] at this
    · rename_i q; rw [if_neg q] at this; obtain ⟨Q, hs', r, a, b⟩ := this; exact ⟨Q, hs', r, M.reg B a, b⟩
  · show look ln _ = _ ↔ _
    have old : look σ.line (rid, r) = some th ↔ _ := I.line rid r th
    rw [congrArg (look · (rid, r)) hl]; split
    · rename_i hx; rw [old]
      exact ⟨fun ⟨Q, m', ρ', o, q⟩ => ⟨Q, m', ρ', op.2 (.inl o), q⟩, fun ⟨Q, m', ρ', o, q⟩ => (op.1 o).elim (fun o => ⟨Q, m', ρ', o, q⟩)
        fun ⟨_, _, e3⟩ => absurd (e3 ▸ hx) q.1⟩
    · rename_i hx; rw [av_look_cons]; split
      · rename_i e; injection e with e1 e2; subst e1 e2
        refine ⟨fun h => by cases h; exact ⟨P, m, ρ, oP, hx, rfl, rfl, rfl⟩, fun ⟨Q, m', ρ', o, n, a, b, d⟩ => ?_⟩
        rcases op.1 o with o | ⟨rfl, _, _⟩
        · rw [← d, D.on_line hx o n a b]
        · rw [d]
      · rename_i e; rw [old]
        exact ⟨fun ⟨Q, m', ρ', o, q⟩ => ⟨Q, m', ρ', op.2 (.inl o), q⟩, fun ⟨Q, m', ρ', o, q⟩ => (op.1 o).elim (fun o => ⟨Q, m', ρ', o, q⟩)
          fun ⟨e1, _, e3⟩ => absurd (by rw [← q.2.1, ← q.2.2.1, e1, e3]) e⟩
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
      obtain ⟨v, a, _⟩ := D.reg.sent.tags.2 (ρ.tl[k], m.2[k]'(D.reg.sent.tags.1 ▸ hk))
        (List.mem_iff_getElem.2 ⟨k, by simp [D.reg.sent.tags.1, hk], by simp⟩)
      rw [a]; rfl
    · exact I.shown k h
  · rcases op.1 o with o | ⟨rfl, rfl, rfl⟩
    · have := I.logged Q m' ρ' o e he; exact ⟨M.shown _ this.1, fun a b => M.logged (this.2 a b)⟩
    · refine ⟨List.mem_append_left _ (List.mem_map_of_mem he), fun a b => ?_⟩
      rcases F.body with q | ⟨_, _, _, E⟩
      · exact (q.1.elim a b).elim
      · exact E.logged e he
  · obtain ⟨Q, q1, q2, q3⟩ := I.burnt rid h
    refine ⟨Q, ?_, q2, q3⟩
    show look ln _ = _
    rw [hl]; split
    · exact q1
    · rename_i hx
      rw [av_look_cons, if_neg fun e => ?_]; exact q1
      injection e with e1 e2
      obtain ⟨_, co, _⟩ := D.core
      obtain ⟨Q', t', _, e3, _⟩ := I.two_of co D.reg.anc
      have := (D.line hx).2 (e1 ▸ h); rw [← e3, ← (B.two_task (e1 ▸ q2) t').1] at this; omega

theorem av_planB_slot {b : ISt K} {e} (he : e ∈ planB b ρ) : ∃ a, e.2 = .b ρ.P.i a := by
  unfold planB at he; split at he
  · exact ⟨0, by rw [List.mem_singleton.1 he]⟩
  · split at he
    · obtain ⟨a, _, rfl⟩ := List.mem_map.1 he; exact ⟨_, rfl⟩
    · cases he
theorem av_seed_round (h : Core c s x P u ρ) (e : ρ.seed ≠ none) : P.round ≠ 3 ∧ P.hd.kind = .keygen := by
  have rd : ∀ {P₀ u₀ ρ₀}, Core c s x P₀ u₀ ρ₀ → P₀.cs = none → (P₀.t.tr P₀.i).length = 21 → P₀.round ≠ 2 := fun co _ l r => by
    rcases co.shape with q | q | q
    · rw [q.2.2.2.1] at l; cases l
    · omega
    · have := Nat.le_trans (last_mid _).1 (Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq q.1.symm)); omega
  cases h with
  | run co tk _ _ q | pass co tk _ _ _ _ q =>
    have dr := tk.drawn; unfold Drawn at dr; split at dr
    · rename_i k; subst q; exact ⟨by have := rd co tk.pre k.2; simp only [next]; omega, k.1⟩
    · exact absurd dr.1 e
  | _ => exact absurd rfl e
theorem AvMid.invG (D : Due c cur s x σ z P m hs ρ) (F : AvMid c s x σ z P m ρ σ₁ z₁) :
    InvG c s x (advSh c x σ₁ P m ρ) (advZ z₁ (x.1.name P.sk) m) := by
  have I := D.inv; have B := I.ground; have M := F.mono D
  have op : ∀ {Q m' ρ'}, Open c s x (advSh c x σ₁ P m ρ) Q m' ρ' ↔ Open c s x σ Q m' ρ' ∨ (Q = P ∧ m' = m ∧ ρ' = ρ) := F.opened D
  obtain ⟨ln, h1, r1, b1, e⟩ : ∃ ln h1 r1 b1, σ₁ = { σ with line := ln, hs := h1, rest := r1, blk := b1 } := ⟨_, _, _, _, F.sh⟩
  subst e
  have oP := op.2 (.inr ⟨rfl, rfl, rfl⟩)
  have eG : (advZ z₁ (x.1.name P.sk) m).Γ = z.Γ := F.zx.2
  obtain ⟨u, co, _⟩ := D.core
  have sy := I.says co
  have kn : ∀ k ∈ z₁.known, k ∈ z₁.used ∨ ((look x.1.opened k.1).isSome ∨ Hot x k.1) ∨ (∃ rid ∈ σ.burnt, OfRun k rid) ∨
      ∃ Q rid m, Two σ Q rid ∧ ∃ e ∈ fcalls (c.U.par Q.hd) Q.i Q.pk Q.rk, (c.U.par Q.hd).C (far Q.i e) = true ∧
        k = (x.1.name e.1, fcall rid m e.2.1 e.2.2.1 e.2.2.2) := fun k h =>
    (F.knew k h).elim (fun h => (I.known k h).imp_left (M.used k)) fun h => h.imp_right fun h => h.imp .inl fun h =>
      h.imp_left fun h => ⟨_, h⟩
  rcases F.body with ⟨q, sd, e1, e2, e3, e4, e5⟩ | ⟨hx, nb, P', E⟩
  · dsimp only at e1 e2 e3; subst e1 e2 e3
    have ew : (advZ z₁ (x.1.name P.sk) m).w = z.w := e5
    have eu : (advZ z₁ (x.1.name P.sk) m).used = z.used := e4
    refine { alts := I.alts, eng := fun Q rid h => ⟨M.runAt B (I.eng Q rid h).1, by rw [ew, eu, eG]; exact (I.eng Q rid h).2⟩
             pins := by rw [ew]; exact I.pins
             blk := fun rid i l h => ⟨let ⟨Q, m', ρ', o, r⟩ := (I.blk rid i l h).1; ⟨Q, m', ρ', op.2 (.inl o), r⟩,
               by rw [ew, eu, eG]; exact (I.blk rid i l h).2⟩
             blk_of := fun Q m' ρ' o r nb => (op.1 o).elim (fun o => I.blk_of Q m' ρ' o r nb) fun ⟨a, _, b⟩ => ?_
             wides := fun Q m' ρ' o n => (op.1 o).elim (fun o => by rw [ew, eu, eG]; exact I.wides Q m' ρ' o n) fun ⟨_, _, b⟩ => absurd (b ▸ sd) n
             used := fun k h => (I.used k (eu ▸ h)).imp (fun g => ⟨F.kmono _ g.1, g.2⟩) fun h => h.imp_right fun h => h.imp_right fun ⟨Q, m', ρ', o, r⟩ => ⟨Q, m', ρ', op.2 (.inl o), r⟩
             known := kn
             taught := ⟨fun rid h k hk o => F.kmono _ (I.taught.1 rid h k (eu ▸ hk) o), fun rid i a l ⟨Q, m', ρ', o, r⟩ hl e he q' => ?_⟩ }
    · subst a b
      rcases co.shape with g | g | g
      · omega
      · exact absurd (q.resolve_left g.2.2.1) nb
      · have := g.1; have := last_mid (c.U.par Q.hd); omega
    · rcases op.1 o with o | ⟨rfl, _, rfl⟩
      · exact F.kmono _ (I.taught.2 rid i a l ⟨Q, m', ρ', o, r⟩ hl e he q')
      · have bt : rid ∈ σ.burnt := r.1 ▸ q.resolve_left fun n => by
          rcases co.shape with g | g | g
          · omega
          · exact g.2.2.1 n
          · exact g.2.2.1 r.2.2.2.1
        obtain ⟨⟨T, mT, ρT, oT, t1, _, t3, rfl⟩, g⟩ := I.blk rid i l hl
        obtain ⟨_, _, _, ω, p, t, _, _, en⟩ := I.ridok rid (r.1 ▸ sy.rid.2.1)
        refine F.kmono _ (I.taught.1 rid bt _ (g _ _ _ _ en e he).1 ?_)
        obtain ⟨_, cT⟩ := oT.core
        unfold planB at he; split at he
        · rename_i d ed; exact absurd t3 (av_seed_round cT (by rw [ed]; nofun)).1
        · split at he
          · obtain ⟨a, _, rfl⟩ := List.mem_map.1 he; exact .inr ⟨_, _, _, by rw [t1]⟩
          · cases he
  · obtain ⟨ω₀, p₀, t₀, ω₁, p₁, t₁, a1, a2, A, a4⟩ := E.eng
    have a2' : z₁.w.2.2.2[σ.num ρ.rid]? = some (some (c.U.par P.hd, ω₁, p₁, t₁)) := by
      rw [a2]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 a1).1
    have um : ∀ k ∈ z.used, k ∈ z₁.used := M.used
    have bk : ∀ {a R ω p t}, z₁.w.2.2.2[a]? = some (some (R, ω, p, t)) → (a ≠ σ.num ρ.rid ∧ z.w.2.2.2[a]? = some (some (R, ω, p, t))) ∨
        (a = σ.num ρ.rid ∧ R = c.U.par P.hd ∧ ω = ω₁ ∧ p = p₁ ∧ t = t₁) := fun {a _ _ _ _} h => by
      by_cases e : a = σ.num ρ.rid
      · subst e; cases a2'.symm.trans h; exact .inr ⟨rfl, rfl, rfl, rfl, rfl⟩
      · rw [a2, List.getElem?_set_ne (Ne.symm e)] at h; exact .inl ⟨e, h⟩
    have eb : b1 = _ := E.blk
    have ePi : ρ.P.i = P.i := by rw [sy.entry]; rfl
    refine { alts := I.alts, eng := fun Q rid h => ⟨M.runAt B (I.eng Q rid h).1, ?_⟩, pins := fun rid hr R ω p t h => ?_
             blk := fun rid i l h => ?_, blk_of := fun Q m' ρ' o r nb => ?_
             wides := fun Q m' ρ' o n e he => ?_
             used := fun k h => ?_, known := kn
             taught := ⟨fun rid h k hk o => ?_, fun rid i a l ⟨Q, m', ρ', o, r⟩ hl e he q' => ?_⟩ }
    · obtain ⟨_, ω, p, t, b1, b2, b3⟩ := I.eng Q rid h
      have rs : ∀ e ∈ planS c.U σ.alts x.1 Q rid, look r1 e.1 = look σ.rest e.1 := fun e he => E.rest _ (b3 e he).1
      rcases E.engAt b1 with ⟨_, q⟩ | ⟨_, ω', p', t', q, A⟩
      · exact ⟨ω, p, t, q, b2, fun e he => let ⟨g, v, g1, g2, g3⟩ := b3 e he; ⟨um _ g, v, eG ▸ g1, g2, (rs e he).trans g3⟩⟩
      · refine ⟨ω', p', t', q, fun y r u1 u2 u3 => (A.s y (b2 y r u1 u2 u3)).1, fun e he => ?_⟩
        obtain ⟨g, v, g1, g2, g3⟩ := b3 e he
        obtain ⟨y, k, r, u1, u2, u3⟩ := planS_slot B h.1 he
        exact ⟨um _ g, v, eG ▸ g1, A.has (by rcases k with k | k <;> rw [k] <;> exact b2 y r u1 u2 u3) g2, (rs e he).trans g3⟩
    · rcases bk h with ⟨ne, q⟩ | ⟨e, rfl, rfl, rfl, rfl⟩
      · obtain ⟨g1, g2⟩ := I.pins rid hr _ _ _ _ q
        refine ⟨g1, fun i => ⟨(g2 i).1.trans ⟨fun a => twSome (fun _ => E.hsM) a, fun a => ?_⟩, (g2 i).2⟩⟩
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 a
        exact (E.hsB hv).elim (fun g => by rw [g]; rfl) fun g => by injection g with g; subst g; exact absurd rfl ne
      · cases av_num_inj I hr sy.rid.2.1 e
        obtain ⟨g1, g2⟩ := I.pins _ hr _ _ _ _ a1
        refine ⟨fun y hy u1 u2 u3 => (A.s_new y hy).elim (fun q => g1 y q u1 u2 u3) fun q => ?_, fun i => ?_⟩
        · obtain ⟨Q, k1, k2, k3⟩ := E.keys
          refine ⟨Q, k1, k2 ▸ q.1, q.2.trans (k3 _ (av_others.2 ?_) ?_).symm⟩
          · rw [k2]; split
            · rename_i e; exact ⟨(tw_mem_hon.1 u2).1, fun g => u3 (e.trans g.symm)⟩
            · rename_i e; exact ⟨(tw_mem_hon.1 u1).1, e⟩
          · split; exact (tw_mem_hon.1 u2).2; exact (tw_mem_hon.1 u1).2
        · by_cases e : i = P.i
          · subst e; obtain ⟨h, g, _⟩ := E.own
            exact ⟨⟨fun _ => by show (look h1 _).isSome; rw [show look h1 _ = _ from g]; rfl, fun _ => A.join⟩, fun q => absurd q A.join⟩
          · obtain ⟨c1, c2, c3, c4⟩ := A.b i e
            rw [c1, c2, c3, c4]
            refine ⟨(g2 i).1.trans ⟨fun a => twSome (fun _ => E.hsM) a, fun a => ?_⟩, (g2 i).2⟩
            obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 a
            exact (E.hsB hv).elim (fun g => by rw [g]; rfl) fun g => by injection g with _ g; exact absurd g e
    · have old : look σ.blk (rid, i) = some l → (∃ P₁ m₁ ρ₁, Open c s x (advSh c x _ P m ρ) P₁ m₁ ρ₁ ∧ ρ₁.rid = rid ∧
          P₁.i = i ∧ P₁.round = 3 ∧ l = planB x.1 ρ₁) ∧ ∀ R ω p t, z₁.w.2.2.2[σ.num rid]? = some (some (R, ω, p, t)) → ∀ e ∈ l,
          e.1 ∈ z₁.used ∧ p.b i = true ∧ ∃ v, look z.Γ e.1 = some v ∧ Has e.2 ω v ∧ look r1 e.1 = some (blank e.2 v) := fun h => by
        obtain ⟨⟨Q, m', ρ', o, r⟩, g⟩ := I.blk rid i l h
        refine ⟨⟨Q, m', ρ', op.2 (.inl o), r⟩, fun R ω p t q e he => ?_⟩
        rcases bk q with ⟨_, q⟩ | ⟨en, rfl, rfl, rfl, rfl⟩
        · obtain ⟨g1, g2, v, g3, g4, g5⟩ := g _ _ _ _ q e he; exact ⟨um _ g1, g2, v, g3, g4, (E.rest _ g1).trans g5⟩
        · obtain ⟨g1, g2, v, g3, g4, g5⟩ := g _ _ _ _ (en ▸ a1) e he
          obtain ⟨_, cq⟩ := o.core
          obtain ⟨a, ea⟩ := av_planB_slot (r.2.2.2 ▸ he)
          have : ρ'.P.i = i := by rw [(I.says cq).entry]; exact r.2.1
          exact ⟨um _ g1, (A.blk _ g2).1, v, g3, A.has (by rw [ea, this]; exact g2) g4, (E.rest _ g1).trans g5⟩
      rw [eG]
      have h' : look b1 (rid, i) = some l := h
      rw [eb] at h'; split at h'
      · rename_i r3; rw [av_look_cons] at h'; split at h'
        · rename_i e; injection e with e1 e2; subst e1 e2; obtain rfl := Option.some.inj h'
          refine ⟨⟨P, m, ρ, oP, rfl, rfl, r3, rfl⟩, fun R ω p t q e he => ?_⟩
          cases a2'.symm.trans q
          exact ⟨by show e.1 ∈ z₁.used; rw [E.used.1]; exact List.mem_append_left _ (List.mem_map_of_mem he), a4 e he⟩
        · exact old h'
      · exact old h'
    · rcases op.1 o with o | ⟨rfl, _, rfl⟩
      · exact M.blk _ _ (I.blk_of Q m' ρ' o r nb)
      · show look b1 _ = _; rw [eb, if_pos r, av_look_cons, if_pos rfl]
    · rw [eG]
      rcases op.1 o with o | ⟨rfl, _, rfl⟩
      · obtain ⟨g1, g⟩ := I.wides Q m' ρ' o n e he
        refine ⟨um _ g1, fun R ω p t q => ?_⟩
        rcases bk q with ⟨_, q⟩ | ⟨en, rfl, rfl, rfl, rfl⟩
        · obtain ⟨g2, v, g3, g4, g5⟩ := g _ _ _ _ q; exact ⟨g2, v, g3, g4, (E.rest _ g1).trans g5⟩
        · obtain ⟨g2, v, g3, g4, g5⟩ := g _ _ _ _ (en ▸ a1)
          obtain ⟨_, cq⟩ := o.core
          obtain ⟨a, ea⟩ := av_planB_slot he
          have : ρ'.P.i = Q.i := by rw [(I.says cq).entry]; rfl
          exact ⟨(A.blk _ g2).1, v, g3, A.has (by rw [ea, this]; exact g2) g4, (E.rest _ g1).trans g5⟩
      · refine ⟨by show e.1 ∈ z₁.used; rw [E.used.1]; exact List.mem_append_left _ (List.mem_map_of_mem he), fun R ω p t q => ?_⟩
        cases a2'.symm.trans q
        exact a4 e he
    · have h : k ∈ z₁.used := h
      rw [E.used.1] at h
      rcases List.mem_append.1 h with h | h
      · cases sd : ρ.seed with
        | some d => exact .inr (.inr (.inr ⟨P, m, ρ, oP, by rw [sd]; nofun, h⟩))
        | none =>
          have r3 : P.round = 3 := byContradiction fun n => by
            unfold planB at h; rw [sd, sy.entry] at h; dsimp only at h; rw [if_neg (show ¬ (eraseP P).round = 3 from n)] at h; cases h
          exact .inr (.inr (.inl ⟨(ρ.rid, P.i), _, by show look b1 _ = _; rw [eb, if_pos r3, av_look_cons, if_pos rfl], h⟩))
      · exact (I.used k h).imp (fun g => ⟨F.kmono _ g.1, g.2⟩) fun h => h.imp_right fun h => h.imp (fun ⟨e, l, a, b⟩ => ⟨e, l, M.blk _ _ a, b⟩)
          fun ⟨Q, m', ρ', o, r⟩ => ⟨Q, m', ρ', op.2 (.inl o), r⟩
    · have hk : k ∈ z₁.used := hk
      rw [E.used.1] at hk
      rcases List.mem_append.1 hk with hk | hk
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk; exact absurd ((E.used.2 e he).2 rid o ▸ h) nb
      · exact F.kmono _ (I.taught.1 rid h k hk o)
    · have hl : look b1 (rid, i) = some l := hl
      rcases op.1 o with o | ⟨rfl, _, rfl⟩
      · refine F.kmono _ (I.taught.2 rid i a l ⟨Q, m', ρ', o, r⟩ ?_ e he q')
        rw [eb] at hl; split at hl
        · rename_i r3; rw [av_look_cons, if_neg fun g => ?_] at hl; exact hl
          injection g with g1 g2
          obtain ⟨_, cq⟩ := o.core
          have := D.below hx o (fun n => by
            rcases cq.shape with g | g | g
            · omega
            · exact g.2.2.1 n
            · exact g.2.2.1 r.2.2.2.1) (r.1.trans g1.symm) (r.2.1.trans g2.symm)
          omega
        · exact hl
      · rw [eb, if_neg (by omega), ← r.1, ← r.2.1] at hl
        exact E.aud r.2.2.1 r.2.2.2.1 a r.2.2.2.2 l hl e he (r.2.1 ▸ q')

end E2E.AR
