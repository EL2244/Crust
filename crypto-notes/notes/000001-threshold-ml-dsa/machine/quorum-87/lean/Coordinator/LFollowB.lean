import Coordinator.LFollowA
/-! The coordinator's record follows the process. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Lang Classical
variable {o : Ops} {c : Lot} {B B' : Ledger} {P : SP} {x y : Bytes} {f : File}

theorem note_frame (h : note o c B x = some B') : B'.round = B.round + 1 ∧ B.round ≤ 20 ∧ (∀ n, n ≠ B.round + 1 → B'.ths n = B.ths n) ∧
    (B.round ≠ 1 → B'.rid = B.rid ∧ B'.ns = B.ns) := by
  unfold note at h
  dsimp only at h
  split at h
  · next e =>
    split at h <;> cases h
    exact ⟨by rw [e], by omega, fun n a => if_neg (by omega), fun a => absurd e a⟩
  split at h
  · cases h
  · obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨rfl, by omega, fun n a => if_neg a, fun _ => ⟨rfl, rfl⟩⟩
theorem Follows.facts (h : Follows o c B P) : c.U.par P.hd = c.R ∧ c.R.Ok ∧ P.hd.kind = .batch ∧ c.R.kind = .batch ∧ c.R.pk ∧ c.R.k = 10 ∧ P.hd.K = 32 ∧
    ¬ Stuck P ∧ (P.at c.U).G = c.R.S ∧ (P.at c.U).f = c.R.f := by
  have e : c.U.par P.hd = c.R := congrArg _ h.task.1
  have b : P.hd.kind = .batch := h.task.1 ▸ h.task.2.2.1
  have k := Hon.kind_bt (e ▸ h.inv.ok) (show c.R.kind = .batch from h.task.2.2.1)
  have n : ¬ P.hd.kind = .reshare := by rw [b]; decide
  exact ⟨e, e ▸ h.inv.ok, b, h.task.2.2.1, k.1, k.2.1, h.task.1 ▸ k.2.2, fun s => s.elim (fun d => by rw [h.live.1] at d; cases d) (fun d => by
    rw [h.live.2] at d; cases d.2), e ▸ if_neg n, e ▸ if_neg n⟩
theorem fo_word {n : Nat × Nat} {w : Word} (h : wordForm w n) : (n.1 = 2 → ∃ l, w = .wrnd l) ∧ (n.1 ≠ 2 → ∀ l, w ≠ .wrnd l) := by
  cases w <;> simp only [wordForm] at h
  case wrnd l => exact ⟨fun _ => ⟨l, rfl⟩, fun a => absurd (by rw [h]) a⟩
  case salt => rw [h.1]; exact ⟨nofun, fun _ => nofun⟩
  all_goals rw [h]; exact ⟨nofun, fun _ => nofun⟩
theorem fo_wpub (A : Mat) (R : Par) {cs : List Common} (v : Common) (h : 5 < cs.length) : wpub A R (cs ++ [v]) = wpub A R cs := by
  unfold wpub; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
/-- The coordinator's record after the record g. -/
theorem fo_note {g : Got} (a : 2 ≤ B.round ∧ B.round ≤ 20) (h : (c.bare B.round).read x = some (⟨⟨g.1.x.com, Hon.noPriv⟩, fun _ => []⟩, [], g.2.2)) :
    ∃ B', note o c B x = some B' ∧ B'.ths (B.round + 1) = pubH o (.view (B.ths B.round) (comOf g)) ∧
      (B.round ≠ 20 → (∀ l, g.1.x.com.word = .wrnd l → B'.w = (l.getD · 0)) ∧ ((∀ l, g.1.x.com.word ≠ .wrnd l) → B'.w = B.w)) ∧
      (B.round = 20 → FitAll ptQ c.R.f c.R.S (fun j => (g.1.x.com.ents j).q) 0 c.lens.2 → B'.ok = true ∧
        B'.w = fun t => B.w t + (readLong ptQ c.R.f c.R.S (fun j => (g.1.x.com.ents j).q) 65536).getD t 0) := by
  unfold note
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), h]
  refine ⟨_, rfl, upd_at .., fun n => ?_, fun n t => ⟨decide_eq_true ⟨n, t⟩, if_pos ⟨n, t⟩⟩⟩
  dsimp only
  rw [if_neg fun z => n z.1]
  refine ⟨fun l e => by rw [e], fun e => ?_⟩
  split
  · next l z => exact absurd z (e l)
  · rfl
theorem fo_make (h : Follows o c B P) (e : note o c B x = some B') (a : 2 ≤ B.round) {Q : SP} {msg : Bytes} (q : Q = (call o c.U P .step y msg).2.1)
    (d : Q.dead = false) (t : Frame P Q) (r : Q.round = min (B.round + 1) 20 ∧ ∀ cs, Q.cs = some cs → B.round + 1 = cs.length + 2)
    (th : Q.th = B'.ths (B.round + 1)) (w : ∀ a t, a < 32 → t < 2048 → let A := o.E.xa c.x.key.ρ; let cs := Q.cs.getD (pub Q).tr
      (7 ≤ B.round → B.round ≤ 19 → B'.w (2048 * a + t) = wpub A c.R cs a t) ∧ (B.round = 20 → B'.ok = true ∧ B'.w (2048 * a + t) = wFull A c.R cs Q.wh a t)) :
    Follows o c B' Q := by
  obtain ⟨n1, -, -, n4⟩ := note_frame e
  obtain ⟨-, k2, k3, k4, k5, -, -, k8, -⟩ := call_keeps (o := o) h.inv .step y msg
  rw [← q] at k2 k3 k4 k5 k8
  have i := h.ids a; have n5 := n4 (by omega); have k9 := (k8 nofun).trans i.1
  refine ⟨⟨k2.trans h.task.1, k3.trans h.task.2.1, h.task.2.2⟩, q ▸ sinv_call h.inv .., ⟨d, by rw [t.2.2.1, k4]; exact h.live.2⟩,
    ⟨n1 ▸ r.1, by omega, ⟨fun z => by omega, fun z => by rw [k9] at z; cases z⟩, n1 ▸ r.2⟩,
    fun _ => ⟨n5.1 ▸ k9, n1 ▸ th, by rw [k4, k5, ← i.2.2, Lot.nonce, n5.2]; rfl⟩, fun a t u v => ?_⟩
  exact ⟨fun z z' => (w a t u v).1 (by omega) (by omega), fun z => (w a t u v).2 (by omega)⟩
theorem fo_live {r : Spec.Res} {n : Nxt} (g : Goes c.U P .step r n) (k : n.2.1 ≠ .report) (i : r.2.1.i = P.i) : r.2.1.dead = false ∧ ¬ Stuck r.2.1 := by
  have d : r.2.1.dead = false := g.dead.trans (decide_eq_false fun z => z.elim nofun k)
  exact ⟨d, fun s => s.elim (fun z => by rw [d] at z; cases z) fun z => by rw [i, g.live z.1] at z; cases z.2⟩
attribute [local irreducible] readLong Par.codes in
theorem fo_step (h : Follows o c B P) (a : 2 ≤ B.round) (msg : Bytes) : let r := call o c.U P .step y msg
    r = still P ∨ r.2.2 = none ∧ (Dies P r ∨ Frame P r.2.1 ∧ 3 ≤ r.2.1.round) ∧
      (Noted c (B.round - 1) y x → ∃ B', note o c B x = some B' ∧ (Dies P r ∨ Follows o c B' r.2.1)) := by
  intro r
  obtain ⟨eR, ok, hb, kb, pk, k10, K32, hS, eG, ef⟩ := h.facts
  obtain ⟨hr, ht, -⟩ := h.ids a
  have u := up h.inv hS (by rw [hr]; rfl)
  have ki := (call_keeps (o := o) h.inv .step y msg).2.2.2.1
  have er : r = match (stepPlan c.U P).bind (·.read y) with | some g => reply o c.U P g.1 g.2.1 g.2.2 | none => still P := if_neg (by rw [h.live.1]; decide)
  have rd := h.round.1
  have ls : ∀ n, listed c.U P.hd n = if 18 < n then c.R.S else c.R.places := fun n => by unfold RO.listed; simp only [eR, hb, k10, true_and]
  have nt : Noted c (B.round - 1) y x → ∃ v u rc, ComOk v ∧ y = encC v ++ u ++ rc ∧ x = encC v ++ .replicate 24 0 ++ rc ∧
      rc.length = 64 * (listed c.U P.hd P.round).length := fun n => by
    unfold Noted at n
    rw [if_neg (by omega)] at n
    rw [ls]
    by_cases z : 18 < P.round
    · rw [if_neg (show ¬ B.round - 1 < 18 by omega)] at n; rwa [if_pos z]
    · rw [if_pos (show B.round - 1 < 18 by omega)] at n; rwa [if_neg z]
  unfold stepPlan reply at er
  cases hc : P.cs with
  | none =>
    simp only [hr, hc] at er
    by_cases hn : P.t.dead P.i = true ∨ (c.U.par P.hd).stop P.i ≤ (P.t.tr P.i).length
    · rw [if_pos hn] at er; exact .inl er
    rw [if_neg hn, Option.bind_some] at er
    cases hg : (runPlan (c.U.par P.hd) P.i (P.t.tr P.i).length (listed c.U P.hd P.round).length).read y with
    | none => rw [hg] at er; exact .inl er
    | some g =>
    rw [hg] at er
    dsimp only at er
    have st : c.R.stop P.i ≤ 17 := by unfold Par.stop; rw [k10]; repeat' split
                                      all_goals omega
    have l := ((h.inv.run (by rw [hr]; rfl)).2 hc).1
    have lt : (P.t.tr P.i).length < 17 := by rw [eR] at hn; omega
    have ca := run_cases (o := o) h.inv u hr hc hn g
    have fr := fo_run (o := o) (rid := B.rid) u hc hb hn g
    rw [← er] at ca fr
    have pl : (pub P).tr.length = (P.t.tr P.i).length := List.length_map ..
    have nx : ∃ v, (∀ l, g.1.x.com.word = .wrnd l → v.word = .wrnd l) ∧ let n := runNext o c.U (pub P) B.rid g
        n.2 = (.sealed, none) ∧ n.1.th = pubH o (.view P.th (comOf g)) ∧ n.1.round = P.round + 1 ∧ n.1.tr = (pub P).tr ++ [v] ∧
        (n.1.cs = none ∨ n.1.cs = some n.1.tr) := by
      refine ⟨Spec.innerCom (pub P).sp (pub P).tr.length (comOf g) (Spec.innerWord o (c.U.par P.hd) (pub P).sp B.rid (pub P).tr.length (comOf g).word),
        fun l e => by rw [show (comOf g).word = .wrnd l from e]; rfl, ?_⟩
      unfold runNext
      dsimp only
      rw [if_neg (show ¬ (pub P).hd.kind = .reshare by rw [show (pub P).hd.kind = .batch from hb]; decide)]
      split
      · exact ⟨rfl, rfl, rfl, rfl, .inr rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, .inl hc⟩
    obtain ⟨v, wv, n1, n2, n3, n4, n5⟩ := nx
    have go := fun z : Goes c.U P .step r _ => fo_live z (by rw [n1]; nofun) ki
    refine .inr ⟨ca.elim (·.2.1) fun z => Option.map_eq_none_iff.1 (z.file.trans (by rw [n1])), ca.imp_right fun z => ⟨fr.resolve_left (go z).2, by
      rw [← z.pub] at n3; have : r.2.1.round = P.round + 1 := n3; omega⟩, fun n => ?_⟩
    obtain ⟨v', u', rc, c1, c2, c3, c4⟩ := nt n
    have e2 : B.round - 2 = (P.t.tr P.i).length := by omega
    have nr : ∀ i n rc, (runPlan c.R i n rc).roots = false := fun _ _ _ => decide_eq_false fun z => z.2.2 pk
    rw [eR] at hg
    obtain ⟨B', e, b1, b2, -⟩ := fo_note (o := o) (c := c) (g := g) ⟨a, by omega⟩ (fo_read (Hon.small_run ok ..) hg c1 c2 c3 c4
      (by rw [Lot.bare, if_pos (by omega)]; exact ⟨nr .., nr (c.R.S.headD 0) _ 0⟩)
      (by rw [Lot.bare, if_pos (by omega), e2, ls, if_neg (by omega)]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      fun j => by rw [Lot.bare, if_pos (by omega), e2]; exact ⟨rfl, if_neg fun z => z.2.1 pk, if_neg fun z => z.2.1 pk, rfl, id⟩)
    refine ⟨B', e, ca.imp_right fun z => ?_⟩
    rw [← z.pub] at n2 n3 n4 n5
    have ec : r.2.1.cs.getD (pub r.2.1).tr = (pub P).tr ++ [v] := by
      rcases n5 with s | s <;> rw [show r.2.1.cs = _ from s] <;> exact n4
    refine fo_make h e a rfl (go z).1 (fr.resolve_left (go z).2) ⟨n3.trans (by omega), fun cs s => ?_⟩ (by rw [b1, ← ht]; exact n2) fun a t u w => ?_
    · rw [s] at ec
      rw [show cs = _ from ec, List.length_append, pl]; show _ = _ + 1 + 2; omega
    refine ⟨fun z1 z2 => ?_, fun z => by omega⟩
    have wf := fo_word (fo_some hg).1.2.2.1
    have wp : (runPlan c.R P.i (P.t.tr P.i).length (listed c.U P.hd P.round).length).word.1 = 2 ↔ (P.t.tr P.i).length = 5 := by
      show (wordPlan _ _).1 = 2 ↔ _
      unfold wordPlan
      rw [if_neg (not_not.2 kb), if_neg (by omega)]
      repeat' split
      all_goals simp [*]
    rw [ec]
    by_cases s : B.round = 7
    · obtain ⟨l', el⟩ := wf.1 (wp.2 (by omega))
      rw [(b2 (by omega)).1 l' el, wpub, List.getD_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_right (by omega),
        show 5 - (pub P).tr.length = 0 by omega, List.getElem?_cons_zero, Option.getD_some, wv l' el]
    · have := (h.w a t u w).1 (by omega) (by omega)
      rw [hc] at this
      rw [(b2 (by omega)).2 (wf.2 fun z => by have := wp.1 z; omega), fo_wpub _ _ _ (by omega)]; exact this
  | some cs =>
    have l := h.round.2.2.2 cs hc
    have sm : c.lens.1 < 2 ^ 32 ∧ c.lens.2 < 2 ^ 32 := by
      have := ok.f_le
      exact ⟨Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by omega), Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by omega)⟩
    simp only [hr, hc, hb, eR, k10, K32, ef] at er
    by_cases hl : ¬ (cs.length = 17 ∨ cs.length = 18)
    · rw [if_neg (by omega), if_neg (by omega)] at er; exact .inl er
    have pl : ∃ p : Plan, Hon.Small p ∧ (r = match p.read y with | some g => Spec.batch o c.U P cs g.1 g.2.1 g.2.2 | none => still P) ∧ p.roots = false ∧
        p.sum = (0, 0) ∧ p.word = (0, 0) ∧ p.rc = (listed c.U P.hd P.round).length ∧ ∀ j, on c.R.S (if B.round = 19 then (0, 0) else c.lens) j = p.ent j := by
      by_cases s : cs.length = 17
      · rw [if_pos s] at er
        exact ⟨_, Hon.small_spread _ P sm 64 _, er, rfl, rfl, rfl, rfl, fun j => by rw [if_pos (by omega)]; exact ite_self _⟩
      · rw [if_neg s, if_pos (by omega)] at er
        exact ⟨_, Hon.small_echo _ P sm 64 _, er, rfl, rfl, rfl, rfl, fun j => by rw [if_neg (by omega), ← eG]; rfl⟩
    clear er
    obtain ⟨p, p1, er, p2, p3, p4, p5, p6⟩ := pl
    cases hg : p.read y with
    | none => rw [hg] at er; exact .inl er
    | some g =>
    rw [hg] at er
    dsimp only at er
    have k9 : ¬ (c.U.par P.hd).k + 9 ≤ cs.length := by rw [eR]; omega
    have ca := batch_cases (o := o) u k9 (h.inv.idle fun ⟨_, s, _, t⟩ => by rw [hc] at s; cases s; omega).2 g
    have fr := fo_batch (o := o) k9 g
    rw [← er] at ca fr
    have nx : ∃ v, let n := batchNext o c.U (pub P) cs g
        n.2.1 ≠ .report ∧ n.2.2 = none ∧ n.1.th = pubH o (.view P.th (comOf g)) ∧ n.1.round = 20 ∧ n.1.cs = some (cs ++ [v]) ∧
        (cs.length = 18 → n.1.wh = readLong ptQ c.R.f c.R.S (fun j => (g.1.x.com.ents j).q) 65536) := by
      unfold batchNext
      dsimp only
      rw [show c.U.par (pub P).hd = c.R from eR, k10]
      split
      · exact ⟨_, nofun, rfl, rfl, by show P.round + 1 = 20; omega, rfl, fun _ => by omega⟩
      · exact ⟨_, nofun, rfl, rfl, by show P.round = 20; omega, rfl, fun _ => by rw [← eG, ← ef, show (pub P).hd.K = 32 from K32]; rfl⟩
    obtain ⟨v, n0, n1, n2, n3, n4, n5⟩ := nx
    have go := fun z : Goes c.U P .step r _ => fo_live z n0 ki
    refine .inr ⟨ca.elim (·.2.1) fun z => Option.map_eq_none_iff.1 (z.file.trans n1), ca.imp_right fun z => ⟨(fr.resolve_left (go z).2).1, by
      rw [← z.pub] at n3; have : r.2.1.round = 20 := n3; omega⟩, fun n => ?_⟩
    obtain ⟨v', u', rc, c1, c2, c3, c4⟩ := nt n
    obtain ⟨B', e, b1, b2, b3⟩ := fo_note (o := o) (c := c) (g := g) ⟨a, by omega⟩ (fo_read p1 hg c1 c2 c3 (p5 ▸ c4)
      (by rw [Lot.bare, if_neg (by omega)]; exact ⟨p2, rfl⟩)
      (by rw [p3, p4, p5, ls, if_pos (show 18 < P.round by omega)]; unfold Lot.bare; rw [if_neg (show ¬ B.round ≤ 18 by omega)]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      fun j => by rw [Lot.bare, if_neg (by omega)]; exact ⟨p6 j, rfl, rfl, rfl, id⟩)
    refine ⟨B', e, ca.imp_right fun z => ?_⟩
    rw [← z.pub] at n2 n3 n4 n5
    replace n4 : r.2.1.cs = _ := n4
    replace fr := fr.resolve_left (go z).2
    refine fo_make h e a rfl (go z).1 fr.1 ⟨n3.trans (by omega), fun cs s => ?_⟩ (by rw [b1, ← ht]; exact n2) fun a t u w => ?_
    · cases n4.symm.trans s
      rw [List.length_append]; show _ = _ + 1 + 2; omega
    have old := (h.w a t u w).1 (by omega) (by omega)
    rw [hc] at old
    rw [n4]
    dsimp only [Option.getD_some] at old ⊢
    unfold wFull
    rw [fo_wpub _ _ _ (by omega)]
    refine ⟨fun _ _ => by rw [(b2 (by omega)).2 ((fo_word (fo_some hg).1.2.2.1).2 (by rw [p4]; decide)), old], fun s => ?_⟩
    have fit := fr.2 (by rw [eR]; omega)
    rw [eG, ef, K32] at fit
    rw [(b3 s fit).2, show r.2.1.wh = _ from n5 (by omega), ← old]
    exact ⟨(b3 s fit).1, Lean.Grind.Semiring.add_comm ..⟩
end Threshold.Moulin.Out.L
