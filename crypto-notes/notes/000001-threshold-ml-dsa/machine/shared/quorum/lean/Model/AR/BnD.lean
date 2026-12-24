import Model.AR.BnC
import Model.AR.FmD
import Model.AR.AvA
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {cur : Option (RProc K)} {s : RWorld K} {x : SB K} {σ σ' : Sh K} {z v : RW K} {P Q : RProc K} {rid : Y}
  {ω ω₀ : Om} {p p₀ : Pin} {t t₀ : RunSt} {u : Msg} {ρ : Rec K} {R : Par} {m : Inner}

theorem bn_keyB (I : Inv0 c cur s x σ z) (h : Core c s x P u ρ) {e : GK K × Sl} (he : e ∈ planB x.1 ρ) (o : OfRun e.1 rid) :
    ρ.rid = rid ∧ ρ.seed = none := by
  have sy := I.says h
  unfold planB at he; split at he
  · rename_i d q
    have dr : ∀ {P rid th r wd ω}, Drawn x.1 P rid th r wd (some d) ω → ∃ n th i, x.1.name d = .der n (.seed th i 0) := fun q => by
      unfold Drawn at q; split at q
      · obtain ⟨_, _, a, _, b, _⟩ := q; cases a; exact ⟨_, _, _, b⟩
      · cases q.1
    have nm : ∃ n th i, x.1.name d = .der n (.seed th i 0) := by
      cases h with
      | run _ t | pass _ t => dsimp only at q; exact dr (q ▸ t.drawn)
      | _ => cases q
    obtain ⟨_, _, _, nm⟩ := nm
    rw [List.mem_singleton.1 he] at o
    rcases o with ⟨_, _, _, o⟩ | ⟨_, _, _, o⟩
    · rw [show x.1.name d = _ from nm] at o; cases o
    · cases o
  · rename_i q
    split at he
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
      obtain ⟨_, _, _, _, _, _, _, _, sd, _⟩ := sy.rid
      rw [sy.entry] at ha
      rcases o with ⟨_, _, _, o⟩ | ⟨_, _, _, o⟩
      · rw [show x.1.name a.1 = _ from (sd.2 a.2 a.1 (List.mem_zipIdx_iff_getElem?.1 ha)).2] at o; cases o
      · cases o; exact ⟨rfl, q⟩
    · cases he
theorem bn_keyS (I : Inv0 c cur s x σ z) {r : Y} (T : Two σ P r) {e : GK K × Sl} (he : e ∈ planS c.U σ.alts x.1 P r) (o : OfRun e.1 rid) :
    r = rid := by
  obtain ⟨d, hd, _, _, _, _, _, q⟩ := bn_mem_plan (bn_rk I T).1 he
  have o' : ∃ n l h, x.1.name d.1 = .der n (.run rid l h) := by
    rcases q with rfl | rfl <;> rcases o with o | ⟨_, _, _, o⟩ <;> first | exact o | (unfold fcall at o; dsimp only at o; split at o <;> cases o)
  obtain ⟨n, l, h, o'⟩ := o'
  obtain ⟨P₀, _, ρ, sy, _, _, er, eq⟩ := I.ground.two_says T
  rcases List.mem_append.1 hd with a | a
  · obtain ⟨k, hk, a⟩ := List.mem_flatMap.1 a
    have : d.1 = k.2 := by
      rcases List.mem_append.1 a with a | a
      · obtain ⟨_, _, a⟩ := List.mem_flatMap.1 a
        simp only [List.mem_cons, List.not_mem_nil, or_false] at a; rcases a with rfl | rfl <;> rfl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 a; rfl
    have dn := (sy.rk.2 k (by rw [eq] at hk; exact hk)).2
    rw [← this, o'] at dn; unfold DerN at dn; split at dn
    · obtain ⟨_, _, dn⟩ := dn; cases dn
    · cases dn; exact er.symm
  · split at a
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 a
      have ka := (sy.pk j (by rw [eq] at hj; exact S_others (List.mem_filter.1 hj).1 (_root_.of_decide_eq_true (List.mem_filter.1 hj).2))).2.2
      rw [eq] at o'
      rcases ka with ka | ⟨_, _, _, _, _, _, _, ka⟩ <;> rw [show x.1.name (P₀.pk j) = _ from o'] at ka <;> cases ka
    · cases a
theorem bn_early (I : Inv0 c cur s x σ z) {r : Y} (T : Two σ P r) {e : GK K × Sl} (he : e ∈ planS c.U σ.alts x.1 P r) (o : OfRun e.1 rid) :
    notLate e = true := by
  obtain ⟨d, hd, he⟩ := List.mem_flatMap.1 he
  have hd := (List.mem_filter.1 hd).1
  by_cases l : d.2.1 = .late
  case neg =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [notLate, fcall, l]
  have o' : ∃ n l h, x.1.name d.1 = .der n (.run rid l h) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rcases o with o | ⟨_, _, _, o⟩ <;> first | exact o | (unfold fcall at o; dsimp only at o; split at o <;> cases o)
  obtain ⟨n, l', h, o'⟩ := o'
  obtain ⟨P₀, _, ρ, sy, _, _, er, eq⟩ := I.ground.two_says T
  rcases List.mem_append.1 hd with a | a
  · obtain ⟨k, _, a⟩ := List.mem_flatMap.1 a
    rcases List.mem_append.1 a with a | a
    · obtain ⟨l₁, g, a⟩ := List.mem_flatMap.1 a
      simp only [List.mem_cons, List.not_mem_nil, or_false] at a
      rcases a with rfl | rfl <;> exact absurd (show l₁ = .late from l) fun q => labelsL.2.2.2.1 (q ▸ g)
    · obtain ⟨l₁, g, rfl⟩ := List.mem_map.1 a
      exact absurd (show l₁ = .late from l) fun q => labelsL.2.2.2.2 (q ▸ g)
  · split at a
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 a
      have ka := (sy.pk j (by rw [eq] at hj; exact S_others (List.mem_filter.1 hj).1 (_root_.of_decide_eq_true (List.mem_filter.1 hj).2))).2.2
      rw [eq] at o'
      rcases ka with ka | ⟨_, _, _, _, _, _, _, ka⟩ <;> rw [show x.1.name (P₀.pk j) = _ from o'] at ka <;> cases ka
    · cases a
theorem bn_gkey {b : ISt K} (so : ∀ e ∈ b.opened, look b.opened e.1 = some e.2) {n : KN K} {q : KCall K} (h : readable (gkey b n q) = false) :
    (look b.opened (gkey b n q).1).isSome ∨ gkey b n q = (n, q) := by
  cases n with
  | val w =>
    unfold gkey at h ⊢; dsimp only at h ⊢
    cases e : b.owner w q with
    | none => exact .inr rfl
    | some n' =>
      unfold ISt.owner at e
      obtain ⟨a, f, rfl⟩ := Option.map_eq_some_iff.1 e
      exact .inl (by rw [Option.getD_some, so a (List.mem_of_find?_eq_some f)]; rfl)
  | _ => exact .inr rfl

section
variable (H : BPre c s x σ z Q rid ω₀ p₀ t₀) (B : BL c x σ z rid (c.U.par Q.hd) ω₀ p₀ t₀ [] σ' v ω p t)
include H B
theorem bn_other {n : Nat} (h : n ≠ σ.num rid) : v.w.2.2.2[n]? = z.w.2.2.2[n]? := by rw [B.eng]; exact List.getElem?_set_ne (Ne.symm h)
theorem bn_mono : Mono s x σ z s x { σ with hs := σ'.hs, burnt := rid :: σ.burnt } v :=
  { Mono.refl s x σ z with
    hs := B.hs_old, burnt := fun _ h => List.mem_cons_of_mem _ h, used := fun _ h => B.rest.2.1 ▸ h, known := B.known.1
    runs := by rw [B.world]; exact fun _ _ h => h
    ptags := by rw [B.world]; exact fun _ h => h
    etags := fun n R ω' p' t' h => by
      by_cases e : n = σ.num rid
      · subst e; rw [H.eng] at h; cases h; exact ⟨_, _, _, B.at H.eng, B.tags⟩
      · exact ⟨ω', p', t', (bn_other H B e).trans h, fun _ h => h⟩
    disk := by rw [B.world, B.vault.1]; exact fun _ _ h => ⟨h, rfl⟩
    mark := by rw [B.world]; exact fun _ h => h
    appr := by rw [B.world]; exact ⟨fun _ h => h, fun _ h => h⟩
    ilog := by rw [B.world]; exact fun _ h => h }
theorem bn_invS : InvS c none s x { σ with hs := σ'.hs, burnt := rid :: σ.burnt } v := by
  have I := H.inv; have M := bn_mono H B; have G := I.ground
  have F : Hold c none s x σ z s x _ v := ⟨I, M, I.base, rfl⟩
  have S := seals_keep (cur' := none) I M I.base (.inl rfl) rfl rfl rfl rfl rfl fun _ _ _ _ _ h => h
  refine { same := B.same I.same, sound := I.sound, rids := I.rids, stat := I.stat, two := I.two, recs := S.recs, vk := S.vk, pend := S.pend
           waits := S.waits, fvk := S.fvk, link := S.link, expo := S.expo, src := S.src, ps := ⟨S.precs, S.pvk, S.ppend, fun k i j th a h =>
             (I.ps.tag k i j th a h).imp_right fun ⟨P, κ, t', m, b, d⟩ => ⟨P, κ, t', m, M.psent G b, d.imp_right (M.bound G)⟩⟩
           ftag := I.ftag, felt := I.felt, shown := I.shown
           true_msg := fun n m h => (I.true_msg n m h).imp_left fun ⟨P, hs, ρ, r⟩ => ⟨P, hs, ρ, M.reg G r⟩
           line := fun r a th => (I.line r a th).trans
             ⟨fun ⟨P, m, ρ, o, q⟩ => ⟨P, m, ρ, F.opn o, q⟩, fun ⟨P, m, ρ, o, q⟩ => ⟨P, m, ρ, F.opn' o, q⟩⟩
           vtag := fun k i j th a h => (I.vtag k i j th a h).imp_right fun ⟨P, m, hs, ρ, b, q⟩ => ⟨P, m, hs, ρ, M.knownS G (.inl rfl) b, q⟩
           echo := fun k nm i j th a b h => (I.echo k nm i j th a b h).imp_right fun g => g.imp
             (fun ⟨P, m, hs, ρ, d, q⟩ => ⟨P, m, hs, ρ, M.knownS G (.inl rfl) d, q⟩) (M.aside G)
           logged := fun P m ρ o e he => ⟨(I.logged P m ρ (F.opn' o) e he).1, fun a b =>
             M.logged ((I.logged P m ρ (F.opn' o) e he).2 a fun q => b (List.mem_cons_of_mem _ q))⟩
           burnt := fun r h => (List.mem_cons.1 h).elim (fun e => by subst e; exact ⟨Q, H.line, H.two, H.kind, H.all⟩) (I.burnt r) }
theorem bn_invG : InvG c s x { σ with hs := σ'.hs, burnt := rid :: σ.burnt } v := by
  have I := H.inv; have M := bn_mono H B; have G := I.ground
  have F : Hold c none s x σ z s x _ v := ⟨I, M, I.base, rfl⟩
  have ne : ∀ {r}, r ∈ s.rids → r ≠ rid → σ.num r ≠ σ.num rid := fun a b e => b (num_inj G a H.mem e)
  refine { alts := I.alts, eng := fun Q' r T => ?_, pins := fun r hr R ω' p' t' e => ?_, blk := fun r i l h => ?_
           blk_of := fun P m ρ o a b => I.blk_of P m ρ (F.opn' o) a fun q => b (List.mem_cons_of_mem _ q)
           wides := fun P m ρ o a e he => ?_
           used := fun k h => (I.used k (B.rest.2.1 ▸ h)).imp (fun g => ⟨B.known.1 _ g.1, g.2⟩) fun a => a.imp_right fun a => a.imp_right fun ⟨P, m, ρ, o, q⟩ => ⟨P, m, ρ, F.opn o, q⟩
           known := fun k h => ?_, taught := ⟨fun r hr k hk o => ?_, fun r i a l au h e he q =>
             B.known.1 _ (I.taught.2 r i a l (F.aud' au) h e he q)⟩ }
  · obtain ⟨a, ω', p', t', b, d, e⟩ := I.eng Q' r T
    refine ⟨M.runAt G a, ?_⟩
    rw [B.rest.2.1, B.rest.2.2]
    by_cases q : r = rid
    · subst q
      have hd := (bn_hd I H.two T).1
      have b' := b; rw [hd, H.eng] at b'; cases b'
      exact ⟨ω, p, t, hd ▸ B.at H.eng, fun y r1 r2 r3 r4 => (B.s_old y (d y r1 r2 r3 r4)).1, fun k hk =>
        let ⟨f1, a, f2, f3, f4⟩ := e k hk; ⟨f1, a, f2, B.has (bn_pinned I T H.eng hk) f3, f4⟩⟩
    · exact ⟨ω', p', t', (bn_other H B (ne a.1 q)).trans b, d, e⟩
  · by_cases q : r = rid
    · subst q
      have e' := (B.at H.eng).symm.trans e; cases e'
      refine ⟨fun y a r1 r2 r3 => (B.s_new y a).elim (fun g => (I.pins r hr _ _ _ _ H.eng).1 y g r1 r2 r3) fun ⟨i, hi, g⟩ => ?_, B.join⟩
      obtain ⟨_, Q', T, rfl⟩ := H.all i hi
      have hd := (bn_hd I H.two T).1
      refine ⟨Q', T, g.1, g.2.trans (bn_kix I T (hd ▸ H.kind) ?_ ?_).symm⟩
      · rw [hd]; split; exact r2; exact r1
      · split
        · rename_i e; exact fun q => r3 (e.trans q.symm)
        · assumption
    · obtain ⟨a, b⟩ := I.pins r hr R ω' p' t' ((bn_other H B (ne hr q)).symm.trans e)
      refine ⟨a, fun i => ⟨(b i).1.trans ⟨fun g => twSome (B.hs_old _) g, fun g => ?_⟩, (b i).2⟩⟩
      obtain ⟨h, g⟩ := Option.isSome_iff_exists.1 g
      rw [(B.hs_new _ _ _ g).resolve_right fun a => q a.1]; rfl
  · obtain ⟨⟨P, m, ρ, o, a1, a2⟩, b⟩ := I.blk r i l h
    refine ⟨⟨P, m, ρ, F.opn o, a1, a2⟩, fun R ω' p' t' e d hd => ?_⟩
    rw [B.rest.2.1, B.rest.2.2]
    by_cases q : r = rid
    · subst q
      have e' := (B.at H.eng).symm.trans e; cases e'
      obtain ⟨f1, f2, a, f3, f4, f5⟩ := b _ _ _ _ H.eng d hd
      obtain ⟨n, en⟩ := bn_blk I h hd
      exact ⟨f1, (B.b_old _ f2).1, a, f3, B.has (by rw [en]; exact f2) f4, f5⟩
    · obtain ⟨_, co⟩ := o.core
      exact b R ω' p' t' ((bn_other H B (ne (a1 ▸ (I.says co).rid.2.1) q)).symm.trans e) d hd
  · have o' := F.opn' o
    obtain ⟨f1, b⟩ := I.wides P m ρ o' a e he
    obtain ⟨_, co⟩ := o'.core
    refine ⟨B.rest.2.1 ▸ f1, fun R ω' p' t' en => ?_⟩
    rw [B.rest.2.2]
    by_cases q : ρ.rid = rid
    · subst q
      have e' := (B.at H.eng).symm.trans en; cases e'
      obtain ⟨f2, w, f3, f4, f5⟩ := b _ _ _ _ H.eng
      obtain ⟨n, ea⟩ := bn_planB he
      rw [(I.says co).entry] at ea
      exact ⟨(B.b_old _ f2).1, w, f3, B.has (by rw [ea]; exact f2) f4, f5⟩
    · exact b R ω' p' t' ((bn_other H B (ne (I.says co).rid.2.1 q)).symm.trans en)
  · rw [B.rest.2.1]
    rcases B.known.2 k h with a | a | ⟨Q', T, e, he, b, rfl, rd⟩
    · exact (I.known k a).imp_right fun a => a.imp_right fun a => a.imp_left fun ⟨r, a, b⟩ => ⟨r, List.mem_cons_of_mem _ a, b⟩
    · exact .inl a
    · rcases bn_gkey (fun e h => (I.sound.own e h).1) rd with a | a
      · exact .inr (.inl (.inl a))
      · exact .inr (.inr (.inr ⟨Q', rid, b, T, e, (List.mem_filter.1 he).1, (List.mem_filter.1 he).2, a⟩))
  · rw [B.rest.2.1] at hk
    rcases List.mem_cons.1 hr with rfl | hr
    · refine (I.used k hk).elim (fun g => B.known.1 _ g.1) fun g => ?_
      rcases g with ⟨Q', r', T, a⟩ | ⟨⟨r', i⟩, l, a, b⟩ | ⟨P, m, ρ, o', a, b⟩ <;> obtain ⟨e, he, rfl⟩ := List.mem_map.1 ‹_›
      · cases bn_keyS I T he o
        exact (B.done Q'.i ((bn_hd I H.two T).1 ▸ (bn_rk I T).2) nofun).1 Q' T rfl e he (bn_early I T he o)
      · obtain ⟨P, m, ρ, o', e1, e2, _, e3⟩ := (I.blk _ _ _ a).1
        obtain ⟨_, co⟩ := o'.core
        have er := (bn_keyB I co (e3 ▸ he) o).1
        have st := (I.says co).static
        cases e1.symm.trans er
        exact (B.done i (by rw [← H.hd_of co er, ← e2]; exact tw_mem_hon.2 ⟨st.place, st.hon⟩) nofun).2 l a e he
      · obtain ⟨_, co⟩ := o'.core
        exact absurd (bn_keyB I co he o).2 a
    · exact B.known.1 _ (I.taught.1 r hr k hk o)
theorem bn_invI : InvI c s x { σ with hs := σ'.hs, burnt := rid :: σ.burnt } v := by
  have I := H.inv; have M := bn_mono H B; have G := I.ground
  have F : Hold c none s x σ z s x _ v := ⟨I, M, I.base, rfl⟩
  have w := B.world
  refine { ridok := av_ridok I M, hs := fun r i h e => ?_, iproc := fun h P' e => ?_, top := fun P m ρ tp b => ?_, fin := fun r i h => ?_
           marked := by rw [w]; exact I.marked
           runs := by rw [w, B.vault.1, B.eng, List.length_set]; exact I.runs
           unused := fun n a b => (bn_other H B fun e => ?_).trans (I.unused n a b)
           kgs := by rw [w]; exact I.kgs
           bats := by rw [w]; exact I.bats
           names := fun a t n h => M.nameAt G (I.names a t n h), disk := fun p d h => (I.disk p d h).imp (fun g => ⟨g.1, av_was M g.2⟩) (M.diskOk G)
           idisk := by rw [w]; exact I.idisk
           marks := by rw [w]; exact I.marks
           quiet := by rw [w]; exact I.quiet
           appr := I.appr, said := M.heard G I.said rfl (by rw [w])
           wrote := by rw [w]; exact I.wrote }
  · rcases B.hs_new _ _ _ e with a | ⟨rfl, Q', P', a1, a2, a3, a4⟩
    · obtain ⟨Q', P', a1, a2, a3, a4, a5⟩ := I.hs _ _ _ a
      exact ⟨Q', P', a1, a2, B.old _ _ a3, a4, a5.imp (List.mem_cons_of_mem _) fun ⟨P, m, ρ, o, q⟩ => ⟨P, m, ρ, F.opn o, q⟩⟩
    · exact ⟨Q', P', a1, a2, a3, a4, .inl List.mem_cons_self⟩
  · rcases B.new _ _ e with a | a
    · exact (I.iproc _ _ (B.back e a)).imp (fun ⟨n, ns, r, b, d, f⟩ => ⟨n, ns, r, b, M.runs _ _ d, f⟩) fun ⟨r, q⟩ => ⟨r, B.hs_old _ _ q⟩
    · exact .inr ⟨_, a⟩
  · have b' : ρ.rid ≠ rid ∧ ρ.rid ∉ σ.burnt := by simpa using b
    obtain ⟨a, P', d, e⟩ := I.top P m ρ (F.top' tp) b'.2
    obtain ⟨_, co⟩ := (F.top' tp).1.core
    have sy := I.says co
    have ne : σ.num ρ.rid ≠ σ.num rid := fun q => b'.1 (num_inj G sy.rid.2.1 H.mem q)
    exact ⟨twSome (B.hs_old _) a, P', by rw [M.proc a]; exact B.old _ _ d, M.curr G e sy.rid.2.1 sy.static (B.vault.2 _ _ ne)
      (fun _ => by rw [B.vault.1]) (fun R ω p t q => ⟨ω, p, t, (bn_other H B ne).trans q, .refl ..⟩) id⟩
  · obtain ⟨a, P, m, ρ, b, d⟩ := I.fin r i h
    exact ⟨fun q => (List.mem_cons.1 q).elim (fun e => H.nofin i (e ▸ h)) a, P, m, ρ, F.top b, d⟩
  · have := List.idxOf_lt_length_of_mem (I.rids ▸ H.mem : rid ∈ σ.w.rids)
    rw [I.rids] at this; unfold Sh.num at e; rw [I.rids] at e; omega
end

end E2E.AR
