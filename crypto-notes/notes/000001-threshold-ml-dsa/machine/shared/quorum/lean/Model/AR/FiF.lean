import Model.AR.FiE
import Model.AR.Frame
import Model.AR.Ideal
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
section
variable {K : Kem1} {c : Cx} {cur cur' : Option (RProc K)} {s s' : RWorld K} {x y : SB K} {σ σ' : Sh K} {z z' : RW K}
theorem Hold.invS2 (F : Hold c cur s x σ z s' y σ' z') (same : Same y z') (hr : σ'.w.rids = s'.rids)
    (ht : ∀ Q ∈ σ'.two, ∃ P u ρ, Core c s' y P u ρ ∧ P.round = 2 ∧ Q = { eraseP P with sk := Q.sk })
    (hl : σ'.line = σ.line) (hb : σ'.burnt = σ.burnt) (stat : ∀ Q ∈ s'.procs, ¬ Corrupted c.U Q.p → Static c s' y Q)
    (kn : StaysKnown c cur s x σ cur' s' y σ')
    (sh : ∀ k ∈ σ'.shown, k ∈ σ.shown ∨ (valAt y.1 k.1 k.2).isSome) (S : Seals c cur' s' y σ')
    (hp : NewP x y (Allowed c cur' s' y σ' z')) : InvS c cur' s' y σ' z' := by
  have I := F.inv; have M := F.mono; have B := I.ground; have g := M.grow
  refine { same := same, sound := F.base.sound, rids := hr, stat := stat, recs := S.recs, vk := S.vk, pend := S.pend, waits := S.waits
           fvk := S.fvk, link := S.link, expo := S.expo, src := S.src, felt := F.base.felt
           ps := ⟨S.precs, S.pvk, S.ppend, fun k i j th v h => (hp _ _ h).elim
             (fun h => (I.ps.tag k i j th v h).imp (·.grow g) (M.ptied B)) fun a => a.ptag i j th rfl⟩
           two := ht
           true_msg := fun n m h => (I.true_msg n m (F.msgs ▸ h)).imp (fun ⟨P, hs, ρ, r⟩ => ⟨P, hs, ρ, M.reg B r⟩) (·.grow g)
           line := fun rid r th => ?_, vtag := fun k i j th v h => ?_, ftag := fun k i j r v h => ?_
           echo := fun k nm i j th v u h => ?_
           shown := fun k h => (sh k h).elim (fun q => twSome (fun _ => g.val) (I.shown k q)) id
           logged := fun P m ρ o e he => ?_, burnt := fun rid h => ?_ }
  · rw [hl, I.line]; exact ⟨fun ⟨P, m, ρ, o, r⟩ => ⟨P, m, ρ, F.opn o, r⟩, fun ⟨P, m, ρ, o, r⟩ => ⟨P, m, ρ, F.opn' o, r⟩⟩
  · rcases hp _ _ h with h | a
    · refine (I.vtag k i j th v h).imp (·.grow g) fun ⟨P, m, hs, ρ, a1, a2, a3, a4, a5⟩ => ?_
      obtain ⟨P', hs', ρ', b1, b2, b3, b4, b5, _, b7⟩ := kn P m hs ρ a1
      exact ⟨P', m, hs', ρ', b1, b2.trans a2, b3.trans a3, by rw [b4, b2, b5]; exact a4, (b7 j (mo_peers a4)).trans a5⟩
    · exact a.vtag i j th rfl
  · rcases hp _ _ h with h | a
    · refine (I.ftag k i j r v h).imp (·.grow g) fun ⟨Q, a1, a2, a3, a4, a5, a6⟩ => ?_
      exact ⟨Q, M.twoM a1, a2, a3, a4, (M.pkTwo B a1.1 a4).trans a5, M.ext.log _ a6⟩
    · exact a.ftag i j r rfl
  · rcases hp _ _ h with h | a
    · refine (I.echo k nm i j th v u h).imp (·.grow g) fun q => ?_
      rcases q with ⟨P, m, hs, ρ, a1, a2, a3, a4, a5, a6, a7⟩ | a
      · obtain ⟨P', hs', ρ', b1, b2, b3, b4, b5, b6, b7⟩ := kn P m hs ρ a1
        obtain ⟨_, co⟩ := a1.sent.1.core'
        exact .inl ⟨P', m, hs', ρ', b1, b2.trans a2, b3.trans a3, b6 ▸ a4, by rw [a5]; simp only [RProc.at, b4],
          (b7 j (mo_peers ((I.says co).tl _ a4))).trans a6, fun q => M.shown _ (a7 (b5 ▸ q))⟩
      · exact .inr (M.aside B a)
    · exact a.echo nm i j th v rfl
  · have o' := F.opn' o
    obtain ⟨_, co⟩ := o'.core
    have sy := I.says co
    obtain ⟨a, b⟩ := I.logged P m ρ o' e he
    rw [M.pkName B co (mo_peers (sy.tl e he)), M.num B sy.rid.2.1, hb]
    exact ⟨M.shown _ a, fun u v => M.logged (b u v)⟩
  · obtain ⟨Q, a, b, d, e⟩ := I.burnt rid (hb ▸ h)
    exact ⟨Q, hl ▸ a, M.twoM b, d, fun i hi => let ⟨u, Q', v, w⟩ := e i hi; ⟨M.ext.log _ u, Q', M.twoM v, w⟩⟩

end
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z v u : RW K} {h : Nat} {P Q Q' : RProc K} {rid rid' : Y}
  {ns : Id → Y} {cts : Id → K.CT} {m : Msg} {ω₀ ω : Om} {p : Pin} {t : RunSt} {r : List (GK K × Big)} {kn : Strm}

theorem fi_look_append {X A : Type} [DecidableEq X] (k : X) : ∀ (l l' : Table X A), look (l ++ l') k = (look l k).or (look l' k)
  | [], _ => by simp [look]
  | (a, b) :: l, l' => by simp only [List.cons_append, look]; split; rfl; exact fi_look_append k l l'
structure FiEnd (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (h : Nat) (Q : RProc K) (rid : Y) (ns : Id → Y) (cts : Id → K.CT)
    (kn : Strm) (ω₀ ω : Om) (p : Pin) (t : RunSt) (r : List (GK K × Big)) (v u : RW K) : Prop where
  pre : EPre c x σ z (c.U.par Q.hd) rid ω₀ p t
  more : JnMore (JnBad c x Q rid) z v
  rest : Rest z (planS c.U (fiS c s x σ h Q rid ns cts r).alts x.1 Q rid) r
  has : ∀ e ∈ fresh z.used (planS c.U (fiS c s x σ h Q rid ns cts r).alts x.1 Q rid), ∀ a, look z.Γ e.1 = some a → Has e.2 ω a
  eq : u = { z with
    used := (fresh z.used (planS c.U (fiS c s x σ h Q rid ns cts r).alts x.1 Q rid)).map (·.1) ++ z.used, known := v.known
    w := ({ z.w.1 with runs := u.w.1.runs }, { z.w.2.1 with kinds := u.w.2.1.kinds }, z.w.2.2.1,
      z.w.2.2.2.set ((fiS c s x σ h Q rid ns cts r).num rid) (some (c.U.par Q.hd, p.merge ω₀ ω,
        p.need (c.U.par Q.hd) t (.peek Q.i (fiJ c x (fiS c s x σ h Q rid ns cts r).alts Q kn)), t))) }
  runs : z.w.1.runs <+: u.w.1.runs ∧ u.w.1.runs.length = (fiW s h Q rid).rids.length ∧ u.w.2.1.kinds = u.w.1.runs.map (·.hd.kind) ∧
    u.w.1.runs[(fiS c s x σ h Q rid ns cts r).num rid]? = some ((fiS c s x σ h Q rid ns cts r).rid c.cap Q.hd Q.name rid)
  old : rid ∈ s.rids → z.w.2.2.2[σ.num rid]? = some (some (c.U.par Q.hd, ω₀, p, t))

namespace FiCx
variable (F : FiCx c s x σ z h P Q rid ns cts m)
include F
theorem num_old (a : rid' ∈ s.rids) : (fiS c s x σ h Q rid ns cts r).num rid' = σ.num rid' :=
  mo_idx (l' := (fiW s h Q rid).rids) (by rw [F.I0.rids]; exact (fi_ext s h Q rid).rids) (F.I0.rids ▸ a)
theorem num_new (a : rid ∉ s.rids) : (fiS c s x σ h Q rid ns cts r).num rid = s.rids.length := by
  show (if rid ∈ s.rids then s.rids else s.rids ++ [rid]).idxOf rid = _
  rw [if_neg a, List.idxOf_append, if_neg a]; simp
theorem num_lt : (fiS c s x σ h Q rid ns cts r).num rid < c.cap.run := by
  by_cases a : rid ∈ s.rids
  · rw [F.num_old a]; have := jn_num_lt F.I0 a; have := F.I0.runs.2.2.2.2; omega
  · rw [F.num_new a]; exact F.cap.resolve_left a
theorem num_ne (a : rid' ∈ s.rids) (ne : rid' ≠ rid) : (fiS c s x σ h Q rid ns cts r).num rid ≠ σ.num rid' := fun e => by
  by_cases b : rid ∈ s.rids
  · rw [F.num_old b] at e; exact ne (jn_num_inj F.I0 b a e).symm
  · rw [F.num_new b] at e; have := jn_num_lt F.I0 a; omega
theorem plan_run {e} (he : e ∈ planS c.U (fiS c s x σ h Q rid ns cts r).alts x.1 Q rid) (o : OfRun e.1 rid') : rid' = rid := by
  obtain ⟨d, hd, hc, b, rfl⟩ := plan_mem.1 he
  obtain ⟨o', _, _, a4⟩ := call_name F.says.rk hd
  have nv : isVal (x.1.name (Q.pk (far Q.i d))) = false := (F.keyInv (r := r)).hidden F.two_new o' hc
  rcases o with ⟨k, l, u, q⟩ | ⟨_, _, _, q⟩
  · have q : x.1.name d.1 = _ := q
    rw [a4 nv] at q; unfold keyN at q; split at q
    · rcases (F.says.pk _ o').2.2 with w | ⟨_, _, _, _, _, _, _, w⟩ <;> rw [q] at w <;> cases w
    · injection q with _ q; injection q with q; exact q.symm
  · exact absurd q ((fcall_ne _ _ _ _ _).2 _ _ _ _)
variable (E : FiEnd c s x σ z h Q rid ns cts kn ω₀ ω p t r v u)
include E
theorem at_new : u.w.2.2.2[(fiS c s x σ h Q rid ns cts r).num rid]? = some (some (c.U.par Q.hd, p.merge ω₀ ω,
    p.need (c.U.par Q.hd) t (.peek Q.i (fiJ c x (fiS c s x σ h Q rid ns cts r).alts Q kn)), t)) := by
  rw [E.eq]; exact List.getElem?_set_self (by rw [F.I0.runs.2.1]; exact F.num_lt)
theorem at_old (a : rid' ∈ s.rids) (ne : rid' ≠ rid) : u.w.2.2.2[σ.num rid']? = z.w.2.2.2[σ.num rid']? := by
  rw [E.eq]; exact List.getElem?_set_ne (F.num_ne a ne)
theorem mono : Mono s x σ z (fiW s h Q rid) x (fiS c s x σ h Q rid ns cts r) u :=
  { Mono.refl s x σ z with
    ext := fi_ext .., rids := by rw [F.I0.rids]; exact (fi_ext s h Q rid).rids
    two := fun _ a => List.mem_cons_of_mem _ a, alts := List.prefix_append _ _
    used := fun _ a => by rw [E.eq]; exact List.mem_append_right _ a
    known := fun _ a => by rw [E.eq]; exact E.more.2.1 _ a
    runs := fun n _ a => by
      obtain ⟨l, e⟩ := E.runs.1; rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1]; exact a
    ptags := fun _ a => by rw [E.eq]; exact a
    etags := fun n R ω' p' t' a => by
      by_cases e : (fiS c s x σ h Q rid ns cts r).num rid = n
      · by_cases b : rid ∈ s.rids
        · have := E.old b; rw [← F.num_old (r := r) b, e, a] at this; cases this
          exact ⟨_, _, _, e ▸ F.at_new E, fun _ g => g⟩
        · have := F.I0.unused n (by rw [← e, F.num_new b]; exact Nat.le_refl _) (e ▸ F.num_lt); rw [a] at this; cases this
      · exact ⟨ω', p', t', by rw [E.eq]; exact (List.getElem?_set_ne e).trans a, fun _ g => g⟩
    disk := fun _ _ a => by rw [E.eq]; exact ⟨a, rfl⟩
    mark := fun _ a => by rw [E.eq]; exact a
    appr := by rw [E.eq]; exact ⟨fun _ a => a, fun _ a => a⟩
    ilog := fun _ a => by rw [E.eq]; exact a }
theorem hold : Hold c none s x σ z (fiW s h Q rid) x (fiS c s x σ h Q rid ns cts r) u := ⟨F.I0, F.mono E, F.base, rfl⟩
omit F in
theorem rest_old {k} (a : k ∈ z.used) : look (r ++ σ.rest) k = look σ.rest k := by
  rw [fi_look_append, E.rest.2 k fun q => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 q; exact of_decide_eq_true (List.mem_filter.1 he).2 a]; rfl
omit F in
theorem used_eq : u.used = (fresh z.used (planS c.U (fiS c s x σ h Q rid ns cts r).alts x.1 Q rid)).map (·.1) ++ z.used ∧
    u.Γ = z.Γ ∧ u.known = v.known := by rw [E.eq]; exact ⟨rfl, rfl, rfl⟩
theorem at_cases (a : rid' ∈ (fiW s h Q rid).rids) {R ω' p' t'}
    (e : u.w.2.2.2[(fiS c s x σ h Q rid ns cts r).num rid']? = some (some (R, ω', p', t'))) :
    (rid' = rid ∧ R = c.U.par Q.hd ∧ ω' = p.merge ω₀ ω ∧ t' = t ∧
      p' = p.need (c.U.par Q.hd) t (.peek Q.i (fiJ c x (fiS c s x σ h Q rid ns cts r).alts Q kn))) ∨
    (rid' ≠ rid ∧ rid' ∈ s.rids ∧ z.w.2.2.2[σ.num rid']? = some (some (R, ω', p', t'))) := by
  by_cases q : rid' = rid
  · subst q; rw [F.at_new E] at e; cases e; exact .inl ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have b : rid' ∈ s.rids := by
      unfold fiW at a; dsimp only at a; split at a
      · exact a
      · exact (List.mem_append.1 a).resolve_right fun g => q (List.mem_singleton.1 g)
    rw [F.num_old b, F.at_old E b q] at e; exact .inr ⟨q, b, e⟩
theorem invG : InvG c (fiW s h Q rid) x (fiS c s x σ h Q rid ns cts r) u := by
  have I := F.I0; have B := I.ground; have M := F.mono E; have H := F.hold E; have KI := F.keyInv (r := r)
  obtain ⟨eu, eΓ, ek⟩ := used_eq E
  have rd : ∀ y, Hon (c.U.par Q.hd) y → (Reads Q.i (keysOf Q.i (fiJ c x (fiS c s x σ h Q rid ns cts r).alts Q kn)) y ↔
      Reads Q.i (kix (fiS c s x σ h Q rid ns cts r).alts x.1 Q) y) := fun y hn => and_congr_right fun _ => by
    split
    · rw [fiJ_keys (tw_mem_hon.1 hn.2.1).2]
    · rw [fiJ_keys (tw_mem_hon.1 hn.1).2]
  have keep : ∀ {sl : Sl} {y : Kx × Lab × Id × Id} {a}, (sl = .p y.1 y.2.1 y.2.2.1 y.2.2.2 ∨ sl = .q y.1 y.2.1 y.2.2.1 y.2.2.2) →
      p.s y = true → Has sl ω₀ a → Has sl (p.merge ω₀ ω) a := fun e pd hs => by
    rcases e with rfl | rfl <;> exact fun n => (if_pos pd).trans (hs n)
  have slb : ∀ {P' a ρ w}, Core c s x P' a ρ → w ∈ planB x.1 ρ → ∃ a, w.2 = .b P'.i a := fun co hw => by
    unfold planB at hw; rw [(I.says co).entry] at hw
    split at hw
    · exact ⟨_, by rw [List.mem_singleton.1 hw]; rfl⟩
    · split at hw
      · obtain ⟨d, _, rfl⟩ := List.mem_map.1 hw; exact ⟨_, rfl⟩
      · cases hw
  refine { alts := ⟨F.alts_len, fun e he => ?_, fun _ _ a _ hj hc => F.alts_iff a hj hc⟩
           eng := fun Q' rid' a => ?_, pins := fun rid' a R ω' p' t' e => ?_, blk := fun rid' i l a => ?_
           blk_of := fun P m ρ o => I.blk_of P m ρ (H.opn' o), wides := fun P m ρ o b w hw => ?_
           used := fun k a => ?_, known := fun k a => ?_
           taught := ⟨fun rid' b k a o => ?_, fun rid' i a l b d e he q => M.known _ (I.taught.2 rid' i a l (H.aud' b) d e he q)⟩ }
  · rcases List.mem_append.1 he with he | he
    · exact (I.alts.2.1 e he).imp_right fun ⟨Q', j, a, b⟩ => ⟨Q', j, two_old a, b⟩
    · obtain ⟨_, j, a, b, _, rfl⟩ := new_mem.1 he; exact .inr ⟨eraseP Q, j, F.two_new, rfl, a, b⟩
  · by_cases q : rid' = rid
    · subst q
      obtain ⟨e1, e2⟩ : Q'.hd = Q.hd ∧ Q'.name = Q.name := KI.hd_eq (Q := eraseP Q) F.two_new a
      refine ⟨⟨fi_rid_mem .., by rw [e1, e2]; exact E.runs.2.2.2, by rw [e2]; exact B.known F.fst.st⟩, _, _, _, e1 ▸ F.at_new E, ?_⟩
      rw [e1]
      rcases F.two_cases a with ⟨rfl, _⟩ | b
      · refine ⟨fun y g h1 h2 ne => by simp only [Pin.need, Bool.or_eq_true, decide_eq_true_eq]; exact .inr ((rd y ⟨h1, h2, ne⟩).2 g),
          fun e he => ?_⟩
        have he : e ∈ planS c.U (fiS c s x σ h Q rid' ns cts r).alts x.1 Q rid' := he
        obtain ⟨d, hd, hc, b, ee⟩ := plan_mem.1 he
        have sl := F.slot (r := r) E.pre hd hc b
        dsimp only at sl
        by_cases pd : p.s (kix (fiS c s x σ h Q rid' ns cts r).alts x.1 Q (far Q.i d), d.2) = true
        · obtain ⟨g1, a', g2, g3, g4⟩ := sl.1 pd
          rw [ee]; exact ⟨M.used _ g1, a', eΓ ▸ g2, keep (by cases b; exact .inl rfl; exact .inr rfl) pd g3, (rest_old E g1).trans g4⟩
        · have fr : e ∈ fresh z.used (planS c.U (fiS c s x σ h Q rid' ns cts r).alts x.1 Q rid') :=
            List.mem_filter.2 ⟨he, _root_.decide_eq_true fun g => pd (sl.2 (by rw [ee] at g; exact g))⟩
          obtain ⟨J, _, _, _, f, _⟩ := F.says.join
          have ex : ∃ a', look z.Γ e.1 = some a' := by
            rw [ee, F.gam hd hc b]
            have := jn_val f (fcalls_nodup F.fst.st.ok Q.pk Q.rk F.says.rk.1) hd
            cases b
            · exact let ⟨a', g, _⟩ := this.1; ⟨a', g⟩
            · exact let ⟨a', g, _⟩ := this.2; ⟨a', g⟩
          obtain ⟨a', g⟩ := ex
          have hs := E.has e fr a' g
          refine ⟨eu ▸ List.mem_append_left _ (List.mem_map_of_mem fr), a', eΓ ▸ g, ?_, ?_⟩
          · rw [ee] at hs ⊢; cases b <;> exact fun n => (if_neg pd).trans (hs n)
          · show look (r ++ σ.rest) _ = _; rw [fi_look_append, E.rest.1 e fr a' g]; rfl
      · obtain ⟨g1, g2⟩ := E.pre.old Q' b
        have pin : ∀ y, Reads Q'.i (kix σ.alts x.1 Q') y → Hon (c.U.par Q.hd) y → p.s y = true := g1
        refine ⟨fun y g h1 h2 ne => ?_, fun e he => ?_⟩
        · simp only [Pin.need, Bool.or_eq_true]; exact .inl (pin y ((F.reads_old b (e1 ▸ h1) (e1 ▸ h2) ne).1 g) ⟨h1, h2, ne⟩)
        · rw [F.plan_old b] at he
          obtain ⟨g3, a', g4, g5, g6⟩ := g2 e he
          obtain ⟨y, sl, g, h1, h2, ne⟩ := planS_slot B b.1 he
          exact ⟨M.used _ g3, a', eΓ ▸ g4, keep sl (pin y g ⟨e1 ▸ h1, e1 ▸ h2, ne⟩) g5, (rest_old E g3).trans g6⟩
    · have b : Two σ Q' rid' := (F.two_cases a).resolve_left fun g => q g.2
      obtain ⟨g0, ω', p', t', g1, g2, g3⟩ := I.eng Q' rid' b
      refine ⟨M.runAt B g0, ω', p', t', by rw [F.num_old g0.1, F.at_old E g0.1 q]; exact g1,
        fun y g h1 h2 ne => g2 y ((F.reads_old b h1 h2 ne).1 g) h1 h2 ne, fun e he => ?_⟩
      rw [F.plan_old b] at he
      obtain ⟨g4, a', g5, g6, g7⟩ := g3 e he
      exact ⟨M.used _ g4, a', eΓ ▸ g5, g6, (rest_old E g4).trans g7⟩
  · rcases F.at_cases E a e with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨_, b, e⟩
    · refine ⟨fun y pd h1 h2 ne => ?_, E.pre.join⟩
      simp only [Pin.need, Bool.or_eq_true, decide_eq_true_eq] at pd
      rcases pd with pd | pd
      · obtain ⟨Q', b, g⟩ := E.pre.back y pd ⟨h1, h2, ne⟩
        have e1 := (F.hd_old b).1
        exact ⟨Q', two_old b, (F.reads_old b (e1 ▸ h1) (e1 ▸ h2) ne).2 g⟩
      · exact ⟨eraseP Q, F.two_new, (rd y ⟨h1, h2, ne⟩).1 pd⟩
    · obtain ⟨g1, g2⟩ := I.pins rid' b R ω' p' t' e
      refine ⟨fun y pd h1 h2 ne => ?_, g2⟩
      obtain ⟨Q', b', g⟩ := g1 y pd h1 h2 ne
      obtain ⟨_, _, _, _, g3, _⟩ := I.eng Q' rid' b'
      rw [e] at g3; cases g3
      exact ⟨Q', two_old b', (F.reads_old b' h1 h2 ne).2 g⟩
  · obtain ⟨⟨P', m', ρ, o, a1, a2, a3, a4⟩, b⟩ := I.blk rid' i l a
    obtain ⟨_, co⟩ := o.core
    have hr : rid' ∈ s.rids := a1 ▸ (I.says co).rid.2.1
    refine ⟨⟨P', m', ρ, H.opn o, a1, a2, a3, a4⟩, fun R ω' p' t' e w hw => ?_⟩
    rcases F.at_cases E (M.ext.rid hr) e with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨_, _, e⟩
    · obtain ⟨f1, f2, val, f3, f4, f5⟩ := b _ _ _ _ (E.old hr) w hw
      refine ⟨M.used _ f1, f2, val, eΓ ▸ f3, ?_, (rest_old E f1).trans f5⟩
      obtain ⟨d, sl⟩ := slb co (a4 ▸ hw)
      rw [sl, a2] at f4 ⊢; exact fun n => (if_pos f2).trans (f4 n)
    · obtain ⟨f1, f2, val, f3, f4, f5⟩ := b _ _ _ _ e w hw
      exact ⟨M.used _ f1, f2, val, eΓ ▸ f3, f4, (rest_old E f1).trans f5⟩
  · obtain ⟨f1, b⟩ := I.wides P m ρ (H.opn' o) b w hw
    obtain ⟨_, co⟩ := (H.opn' o).core
    have hr := (I.says co).rid.2.1
    refine ⟨M.used _ f1, fun R ω' p' t' e => ?_⟩
    rcases F.at_cases E (M.ext.rid hr) e with ⟨q, rfl, rfl, rfl, rfl⟩ | ⟨_, _, e⟩
    · obtain ⟨f2, val, f3, f4, f5⟩ := b _ _ _ _ (q ▸ E.old (q ▸ hr))
      refine ⟨f2, val, eΓ ▸ f3, ?_, (rest_old E f1).trans f5⟩
      obtain ⟨d, sl⟩ := slb co hw
      rw [sl] at f4 ⊢; exact fun n => (if_pos f2).trans (f4 n)
    · obtain ⟨f2, val, f3, f4, f5⟩ := b _ _ _ _ e
      exact ⟨f2, val, eΓ ▸ f3, f4, (rest_old E f1).trans f5⟩
  · rw [eu] at a
    rcases List.mem_append.1 a with a | a
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 a
      exact .inr (.inl ⟨eraseP Q, rid, F.two_new, List.mem_map_of_mem (List.mem_filter.1 he).1⟩)
    · rcases I.used k a with b | ⟨Q', rid', b, d⟩ | b | ⟨P', m', ρ, o, b⟩
      · exact .inl ⟨M.known _ b.1, b.2.imp_right fun ⟨Q', rid', n, g, w⟩ => ⟨Q', rid', n, two_old g, w⟩⟩
      · exact .inr (.inl ⟨Q', rid', two_old b, by rw [F.plan_old b]; exact d⟩)
      · exact .inr (.inr (.inl b))
      · exact .inr (.inr (.inr ⟨P', m', ρ, H.opn o, b⟩))
  · rw [ek] at a
    rcases E.more.2.2 k a with a | ⟨d, hd, b, rfl, nr⟩
    · rcases I.known k a with g | g | g | ⟨Q', rid', b, g, w⟩
      · exact .inl (M.used _ g)
      · exact .inr (.inl g)
      · exact .inr (.inr (.inl g))
      · exact .inr (.inr (.inr ⟨Q', rid', b, two_old g, w⟩))
    · have hd := List.mem_filter.1 hd
      cases w : x.1.name d.1 with
      | val y =>
        rw [w] at nr; unfold gkey at nr ⊢; dsimp only at nr ⊢
        cases o : x.1.owner y (fcall rid b d.2.1 d.2.2.1 d.2.2.2) with
        | none => rw [o] at nr; cases nr
        | some n =>
          obtain ⟨g, g1, rfl⟩ := Option.map_eq_some_iff.1 o
          exact .inr (.inl (.inl (by show (look x.1.opened g.1).isSome; rw [(I.sound.own g (List.mem_of_find?_eq_some g1)).1]; rfl)))
      | _ => exact .inr (.inr (.inr ⟨eraseP Q, rid, b, F.two_new, d, hd.1, hd.2, by rw [w]; rfl⟩))
  · rw [eu] at a
    rcases List.mem_append.1 a with a | a
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 a
      have he := List.mem_filter.1 he
      cases F.plan_run he.1 o
      exact absurd (F.burnt_used b e he.1) (of_decide_eq_true he.2)
    · exact M.known _ (I.taught.1 rid' b k a o)
end FiCx

end E2E.AR
