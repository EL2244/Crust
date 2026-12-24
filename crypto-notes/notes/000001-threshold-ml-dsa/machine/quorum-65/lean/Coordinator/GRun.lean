import Coordinator.GRunA
/-! An honest place takes a reply of the engine. -/
namespace Threshold.Moulin.Out.G
open E2E hiding Head PartySlot
open E2E.RO Fields Spec Hon L Classical
variable {o : Ops} {x : Mixed} {n : Nat} {i j : Place} {t : Text}

/-- The text of a message of the engine has its form. -/
theorem send_text (g : Ctx o x) (h : i ∈ x.c.R.places) (v : View) (k : E2E.Vec) {tr : List E2E.Reply} (l : tr.length < 17)
    (w : tr.length = 2 → ((tr.map E2E.Reply.com).getD 1 Common.nil).word = (sd o x).wd 1) {s : List Bytes} (hs : s.length = x.c.seedNo i ∧ ∀ z ∈ s, Octs 64 z)
    {tg : List (Place × Bytes)} (ht : tg.map (·.1) = (runForm x.c.R tr.length i).to ∧ ∀ z ∈ tg, Octs 32 z.2) : let m := x.c.R.send v k i tr
    (runForm x.c.R tr.length i).Fits ⟨if m.seeds = [] then [] else (audOf x.c.R (tr.map (·.com))).map (s.getD · []), { m with seeds := [] }, tg⟩ := by
  intro m
  obtain ⟨-, kb, p, -, -, i17, -, -, -, ka, np, -⟩ := g.par
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := Hon.send_fits g.ok v k h (tr := tr) rfl (by omega)
  have sd' := SR.send_seeds (R := x.c.R) (i := i) (v := v) k tr
  refine ⟨?_, fun z hz => ?_, m1, m2, m3, m4, m5, rfl, m6, ht⟩
  · show List.length (ite _ _ _) = ite _ _ _
    by_cases a : x.c.R.pk ∧ tr.length = 2 ∧ i ∈ x.c.R.D
    · have l : (x.c.R.pDraw (tr.map (·.com))).1.length = _ := fc_draw (by rw [w a.2.1]; exact g.words.2)
      have e : m.seeds = _ := Hon.seeds_two p v k a.2.2 a.2.1
      have ne : m.seeds ≠ [] := fun z => by rw [z] at e; have := congrArg List.length e; rw [List.length_map, l, ka] at this; cases this
      rw [if_neg ne, if_pos a, List.length_map, audOf, if_pos p, l]
    · rw [if_neg a, if_pos (sd'.elim id fun z => (a ⟨p, z.2.2.1, z.2.1⟩).elim)]; rfl
  · dsimp only at hz
    split at hz
    · cases hz
    · next ne =>
      obtain ⟨-, b, -, -, d⟩ := sd'.resolve_left ne
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
      have := d c hc
      have l := hs.1
      rw [Lot.seedNo, if_pos b] at l
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact hs.2 _ (List.getElem_mem _)
theorem run_step (g : Ctx o x) (h : 2 ≤ n ∧ n ≤ 18) (r : Read o x n) (e : x.Test o n) (a : Hears x.c.R n i) (b : x.hon i) (s : Heard o x n i) :
    (∃ t, Sat o x (n + 1) i (proc o x (n + 1) i) t) ∨ ∃ j, Denied o x n i j := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hk : k < 17 := by omega
  obtain ⟨q, kb, p, k10, k32, i17, gS, -, -, -, -, -⟩ := g.par
  obtain ⟨me, lt⟩ := ((hears_iff g.ok (r := k) (by omega) i).2).1 a
  have rv := s.receive g h.1 a.1
  obtain ⟨e1, e2⟩ := took (o := o) (n := k + 2) (by omega) a b
  have tl : x.told o (k + 2 + 1) i = outOf (call o x.c.U (proc o x (k + 2 + 1) i) .close [] []).1 := if_pos b
  obtain ⟨S, -⟩ := s
  obtain ⟨c1, c2, c3, c4, J, c5, c6, c7⟩ := S.eng h.2
  obtain ⟨d1, d2, d3, d4, -⟩ := S.more h.2
  obtain rfl := Option.some.inj (d1.symm.trans c5)
  have k1 := (g.keeps (n := k + 2) (by omega)).2.2.1
  have k2 := (g.keeps (n := k + 2 + 1) (by omega)).2.2.1
  rw [show min (k + 2 - 2) 17 = k by omega] at k1
  rw [show min (k + 2 + 1 - 2) 17 = k + 1 by omega] at k2
  generalize proc o x (k + 2) i = P at *
  generalize proc o x (k + 2 + 1) i = P' at *
  have eR : x.c.U.par P.hd = x.c.R := by rw [S.hd, q]
  have kp : P.hd.kind = .batch := by rw [S.hd]; exact g.kind
  obtain rfl : (P.t.tr i).length = k := by rw [← List.length_map (·.com), c3, k1, Hon.SF.ltab]
  generalize et : P.t.tr i = tr at *
  have live : ¬ (P.t.dead i = true ∨ x.c.R.stop i ≤ tr.length) := by rw [c2]; rintro (z | z); cases z; omega
  have plan : stepPlan x.c.U P = some (runPlan x.c.R i tr.length x.c.R.places.length) := by
    simp only [stepPlan, S.rid, c1, S.hd, q, S.me, S.round, et, live, if_false, g.listed, show ¬ 18 < tr.length + 2 by omega]
  have cl : call o x.c.U P (entryAt (tr.length + 2 - 1)) ((x.run o (tr.length + 2)).2.2.2 i) [] =
      Spec.run o x.c.U P (x.rs o 2).rid (x.got o (tr.length + 2) i).1 (x.got o (tr.length + 2) i).2.1 (x.got o (tr.length + 2) i).2.2 := by
    rw [g.reply h.1 (pl := runPlan x.c.R i tr.length x.c.R.places.length) (decide_eq_false fun z => z.2.2 p), entryAt, if_neg (by omega)]
    unfold call
    simp only [S.alive, Bool.false_eq_true, if_false, plan, Option.bind_some, read_wire (small_run g.ok ..) (run_fits g hk r a), Spec.reply, S.rid, c1]
  rw [cl] at e1 e2
  obtain ⟨p1, p2, p3, p4, p5, p6, -⟩ := run_parts g hk a
  have ax := congrArg Common.aux (g.kept h i)
  have fm := run_form g hk r a (kept o x (tr.length + 2)).aux (Spec.runChecks o x.c.R P tr.length (x.got o (tr.length + 2) i).1)
  have ts : x.c.R.test (tr.map (·.com)) (kept o x (tr.length + 2)) := by
    unfold Mixed.Test at e
    dsimp only at e
    rw [if_neg (by omega), if_neg (by omega)] at e
    rw [c3]; exact e.1
  have un : ∀ j, under o x (tr.length + 2) i j = (x.got o (tr.length + 2) i).1.x.com.ents j := fun j => if_neg (by omega)
  have w0 : (sd o x).wd 0 = .salt (x.C.salt 0) := rfl
  have w1 : (sd o x).wd 1 = auditOf (nAud x.c.R) (nPairs x.c.R) (x.C.salt 1) (o.ro (.pub (.audit (x.rs o 2).rid (x.C.salt 1)))).byte := rfl
  have cs' : ∀ v, (tr ++ [(⟨kept o x (tr.length + 2), v⟩ : E2E.Reply)]).map (·.com) = (x.rs o (tr.length + 2 + 1)).cs := fun v => by
    rw [k2, E2E.Hon.tab_succ, List.map_append, c3, k1]; rfl
  have tr' : tr ++ [⟨kept o x (tr.length + 2), { (x.got o (tr.length + 2) i).1.x.prv with ok := okAt x.c.R tr.length i }⟩] =
      tab (tr.length + 1) fun r => ⟨kept o x (r + 2), { (x.got o (r + 2) i).1.x.prv with ok := okAt x.c.R r i }⟩ := by
    rw [E2E.Hon.tab_succ]; exact congrArg (· ++ _) d2
  generalize hJ : (⟨fun _ => true, Spec.fetch o x.c.R i (x.rs o 2).rid P.pk P.rk, P.share⟩ : Join) = J at *
  unfold Denied
  simp only [un]
  dsimp only at rv ax p1 p2 p3 p4 p5 p6
  generalize x.got o (tr.length + 2) i = y at *
  generalize kept o x (tr.length + 2) = c at *
  have wd : Word.outer y.1.x.com.word = true ∧ Spec.innerWord o x.c.R P (x.rs o 2).rid tr.length y.1.x.com.word = c.word := by
    rw [p3]
    by_cases a1 : tr.length = 1
    · rw [if_pos a1, p4 (by omega), a1, w1]
      exact ⟨rfl, if_pos ⟨kp, rfl⟩⟩
    rw [if_neg a1]
    by_cases a0 : tr.length = 0
    · rw [p4 (by omega), a0, w0]
      exact ⟨rfl, if_neg fun z => nomatch z.2⟩
    · rcases p5 (by omega) with z | ⟨_, z⟩ | ⟨_, z⟩ <;> rw [z] <;> exact ⟨rfl, rfl⟩
  have eu : Spec.innerCom P tr.length { y.1.x.com with aux := [y.2.2] } (Spec.innerWord o x.c.R P (x.rs o 2).rid tr.length y.1.x.com.word) = c := by
    rw [wd.2]
    unfold Spec.innerCom
    dsimp only
    rw [p1, p2, c4, if_neg (show ¬ (P.hd.kind = .reshare ∧ _) from fun z => by rw [kp] at z; cases z.1)]
    simp only [show tr.length + 2 = 2 ↔ tr.length = 0 by omega] at ax
    rw [← ax]
  have om : tr.length ≠ 0 → Spec.newOm o P (x.rs o 2).rid (x.rs o (tr.length + 2 + 1)).th tr.length y.1.x.com.word = P.ω := fun z => by
    unfold Spec.newOm
    rw [if_neg fun u => by rw [kp] at u; cases u.1]
    split
    · exact if_neg fun u => z u.2
    · rfl
  have cn : Clean (((x.c.R.lst tr.length).map (·.snd)).getD []) y.1.x.com := fun j z => by
    rw [p2, p6]
    cases u : x.c.R.lst tr.length with
    | none => rfl
    | some L => rw [u] at z; exact if_neg z
  rcases es_run (u := ⟨c, { y.1.x.prv with ok := Spec.runChecks o x.c.R P tr.length y.1 }⟩) eR S.me et kb c5 c2 lt rv wd.1 cn rfl (by rw [eu]) fm
    (fun L u m => by
      have z : tr.length ≠ 0 := fun z => by rw [z, Par.lst, if_pos p] at u; cases u
      rw [om z, c7 (by omega)]
      show c.ents i = _
      rw [p6, u]; exact if_pos m) ts with ⟨j, m, z⟩ | ⟨s1, s2, s, v, d, z⟩ | ⟨s1, nf, s, s2, s3, s4, z⟩
  · rw [z] at e1 e2
    obtain ⟨f1, f2⟩ := es_false p S.me rfl m
    refine .inr ⟨j, e2, f1, ?_, by rw [← S.pk, ← S.th]; exact f2⟩
    rw [tl, e1]
    unfold call Spec.close
    simp [S.alive, S.rid, c1, S.me, E2E.upd, Spec.still, outOf]
  · have l16 : tr.length = 16 ∧ i ∈ x.c.R.S := by
      have m : i ∈ x.c.R.S := Classical.byContradiction fun u => s2.2 ⟨p, u⟩
      rw [Par.stop, if_neg (by rw [kb]; decide), if_neg fun u => u.2 m] at s1
      exact ⟨by omega, m⟩
    unfold Spec.passed at z
    simp only [kp] at z
    generalize hv : E2E.form o.E v P.share.sec (.load (rhoAt P.hd.kh) P.hd.K) = V at z
    have lv : V.Len (2816, 1536 * x.c.R.K) := by rw [← hv, S.hd]; exact PB.form_len _ _ _ _ nofun
    have fa : formAt x.c.R (tr.length + 2 + 1) i = { ent := (2816, 1536 * x.c.R.K), to := x.c.R.S.filter (· ≠ i) } := by
      rw [formAt, l16.1, i17, gS, if_neg (by decide)]
      unfold Hon.post
      rw [kb]; rfl
    have eG : ∀ Q : SP, Q.hd = P.hd → (Q.at x.c.U).G = x.c.R.S := fun Q u => by
      show (if Q.hd.kind = _ then _ else (x.c.U.par Q.hd).S) = _
      rw [u, kp, if_neg (by decide), eR]
    unfold Spec.tagsFor at z
    rw [eG _ (by rfl), eR] at z
    dsimp only at z
    rw [show List.filter (fun u => decide (u ≠ P.i)) = List.filter (fun u => decide (u ≠ i)) by rw [S.me]] at z
    rw [z] at e1 e2
    have o' := fun Q u => es_emit (n := tr.length + 2) (i := i) g (Q := Q) u
    have z0 := Hon.SF.z
    refine .inl ⟨⟨[], { ent := V }, mkTags o P (x.rs o (tr.length + 2 + 1)).th
      ((x.c.R.S.filter (· ≠ i)).map fun j => (Tn.load, j, syms x.c.R.f V j))⟩, ?_⟩
    subst e1
    refine ⟨S.hd, S.me, S.rid, S.pk, S.alive, congrArg (· + 1) S.round, rfl, ?_, ?_, ?_, S.run, S.binds, fun _ => by omega,
      fun _ => ⟨rfl, _, rfl, ?_⟩, fun _ => by omega, fun _ => by omega⟩
    rotate_left 2
    · rw [if_neg (by omega)]
      exact ⟨e2.trans (congrArg outOf (o' _ (by exact ⟨S.hd, S.me, S.round⟩) _ _).1), (o' _ (by exact ⟨S.hd, S.me, S.round⟩) _ _).2⟩
    · rw [List.length_map, List.length_append]; rfl
    · rw [fa]
      exact ⟨rfl, nofun, z0, lv, z0, z0, fun _ => ⟨z0, z0⟩, rfl, rfl, fc_mk ..⟩
    · rw [fa, l16.1]; rfl
  · have l15 : tr.length < 16 := by
      rcases stop_cases g.ok i with u | ⟨-, -, -, ⟨m, u⟩ | ⟨-, u, -⟩⟩ | u
      · rw [kb] at u; cases u.1
      · have : tr.length + 1 ≠ 17 := fun w => s1 ⟨by omega, .inl (by rw [kb]; decide), fun v => v.2 m⟩
        omega
      · omega
      · rw [kb] at u; cases u.1
    rw [← es_ok S.me rfl nf] at tr'
    generalize hu : (⟨c, { y.1.x.prv with ok := Spec.runChecks o x.c.R P tr.length y.1 }⟩ : E2E.Reply) = u at z s4 tr'
    have eω : Spec.newOm o P (x.rs o 2).rid (x.rs o (tr.length + 2 + 1)).th tr.length y.1.x.com.word =
        omOf (P.seeds.zipIdx.map fun c => o.ro (.key c.1 (.dither (x.rs o 2).rid (x.C.salt 0) i c.2))) := by
      by_cases a0 : tr.length = 0
      · rw [p3, if_neg (by omega), p4 (by omega), a0, w0, Spec.newOm, if_neg fun u => nomatch u.2]
        rw [if_pos ⟨kp, rfl⟩, S.me]
      · rw [om a0, d3, if_neg (by omega)]
    have cu : (tr ++ [u]).map (·.com) = _ := hu ▸ cs' _
    have lu : (tr ++ [u]).length = tr.length + 1 := List.length_append
    rw [es_tags p c6] at z
    generalize Spec.newOm o P _ _ _ _ = ω at z eω
    have fa : formAt x.c.R (tr.length + 2 + 1) i = runForm x.c.R (tr ++ [u]).length i := by rw [formAt, if_pos (by omega), lu]; rfl
    have ft := send_text g me (view (alone x.c.R i).C ω i J) J.key (tr := tr ++ [u]) (by omega) (fun w => by
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (show tr.length = 1 by omega)
      rw [← hu]; exact p4 (Nat.le_refl 1)) S.run.2
      (fc_mk (o := o) P (x.rs o (tr.length + 2 + 1)).th _ (Mixed.label ((tr ++ [u]).length + 2)) fun _ =>
        (x.c.R.send (view (alone x.c.R i).C ω i J) J.key i (tr ++ [u])).ent)
    rw [z] at e1 e2
    have o' := es_emit (n := tr.length + 2) (i := i) g (Q := { P with th := (x.rs o (tr.length + 2 + 1)).th, ω := ω, t := s }) ⟨S.hd, S.me, S.round⟩
    subst e1
    refine .inl ⟨_, S.hd, S.me, S.rid, S.pk, S.alive, congrArg (· + 1) S.round, rfl, (congrArg (Hon.Form.Fits · _) fa).mpr ft, ?_, ?_, S.run, S.binds,
      fun _ => ⟨c1, (congrFun s3 i).trans c2, (congrArg _ s4).trans cu, c4, J, (congrFun s2 i).trans c5, c6, fun _ => ?_⟩, fun _ => by omega,
      fun _ => ?_, fun _ => by omega⟩
    · rw [fa, lu]
      simp only [show ¬ tr.length + 2 + 1 = 19 by omega, if_false]
      rfl
    · rw [if_neg (by omega)]
      exact ⟨e2.trans (congrArg outOf (o' _ _).1), (o' ({}, []) []).2⟩
    · show (x.c.R.send _ _ _ (s.tr i)).ent = _
      rw [s4]; rfl
    · subst hJ
      refine ⟨(congrFun s2 i).trans c5, s4.trans tr', eω.trans (if_neg (by omega)).symm, d4, ?_⟩
      rw [← s4]
      exact ⟨rfl, rfl⟩
end Threshold.Moulin.Out.G
