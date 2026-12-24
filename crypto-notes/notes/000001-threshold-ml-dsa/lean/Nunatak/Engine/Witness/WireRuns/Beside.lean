import Nunatak.Engine.Witness.WireRuns.Honest
/-! # Beside a corrupt signer over bytes

The corrupt signer's exchange mirrors the honest run, so each end of the link unwraps what the other end wrapped. The engine
then takes the steps that it takes over the ideal link, on states that differ in the forger's keys alone. -/
noncomputable section
namespace Nunatak.Engine.Wire.Carried
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Delivery Nunatak.Engine.Wire.Witness
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000
attribute [local irreducible] Ex.tr Ex.trc turn Ex.T
variable {W : World} {F : Field₂} {M : EtaMac} {L : ℕ} (C : Code F M L) (H : (y : Hash) → y.Reply) (Pd : Party → Sid → Pads L)
  [EarlyRule] {G : Ctx F M} (o : (x : Call F M) → Call.Reply F M x)

omit [EarlyRule] in
theorem plain_digests (I : Inputs F M) (P : Part F M) : Plain (I.digests P) := by
  cases P
  · trivial
  · repeat refine ⟨rfl, fun _ => ?_⟩
    trivial
/-- The corrupt signer's exchange `st` mirrors the honest run `r`. -/
structure Mirror (I : Inputs F M) (gs : Fin 6 → B64) (st : RunState F M) (r : Run F M) : Prop where
  (me : r.me = 1 - I.me) (request : r.request = some I.rq) (sid : r.sid = some I.sid) (gs : r.gs = some gs)
  (mine : r.st.mine = st.theirs) (theirs : r.st.theirs = st.mine)
section Loop
variable {I : Inputs F M} {P : Part F M} {gs : Fin 6 → B64} (key : (I.seedC I.sid).exchangeMac = linkKey G I.rq.plan I.sid)
include key
theorem serve_hear {st : RunState F M} {out : Option (Body F)} (short : st.theirs.length < 1024)
    (law : ∀ b ∈ out, Lawful C I.rq.plan (1 - I.me) st.theirs b) (z : RState F M) (s f) : ∃ z', clear z' = clear z ∧
    (hear C I gs (Pd (I.rq.plan.roles 0)) st (out.map (sealed C H (linkKey G I.rq.plan I.sid) (Pd (I.rq.plan.roles 0))
      (linkAt I.sid (1 - I.me) I.rq.plan gs st.theirs st.mine)))).serve (realHost W C H Pd G) ((z, s), f) =
      pure ({ st with theirs := st.theirs ++ out.toList }, ((z', s), f)) := by
  rcases out with _ | b
  · exact ⟨z, rfl, by rw [Option.toList_none, List.append_nil]; rfl⟩
  obtain ⟨z', e, h⟩ := serve_unwrap C H Pd G (W := W) (I.seedC I.sid).exchangeMac (Pd (I.rq.plan.roles 0)) (linkOf I gs st)
    (sealed C H (linkKey G I.rq.plan I.sid) (Pd (I.rq.plan.roles 0)) (linkAt I.sid (1 - I.me) I.rq.plan gs st.theirs st.mine) b) z s f
  refine ⟨z', e, ?_⟩
  rw [Option.map_some, hear, serve_map, h, key,
    opened_sealed (v := linkAt I.sid (1 - I.me) I.rq.plan gs st.theirs st.mine) (w := linkOf I gs st)
      ⟨rfl, rfl, (other_other _).symm, rfl, rfl, rfl, short⟩ (law b rfl)]
  rfl
/-- **The wrapped bodies follow the plain ones.** -/
theorem on_bodies (hc : G.c.At I.rq.plan.roles (roleOf I.me)) (ok : I.rq.plan.Ok) {i : ℕ}
    {Φ : RState F M × Protocol.State M → Prop} (n : ℕ) : ∀ {st z z' s r} {f : Prop}, clear z = clear z' → z.runs[i]? = some r →
    Mirror I gs st r → st.mine.length + st.theirs.length + 2 * n ≤ 1000 →
    On o (fun x => x.1 = true ∧ Φ x.2) ((Delivery.bodies (W := W) I P (fun _ _ b => b) i n st).serve (G.eng W) (z', s)) →
    On o (fun x => x.1.1 = true ∧ (∃ y, clear x.2.1.1 = clear y ∧ Φ (y, x.2.1.2)) ∧ (x.2.2 → f) ∧
        ∃ r, x.2.1.1.runs[i]? = some r ∧ Mirror I gs x.1.2 r)
      ((bodies C I P gs (Pd (I.rq.plan.roles 0)) i n st).serve (realHost W C H Pd G) ((z, s), f)) := by
  induction n with
  | zero => exact fun _ _ _ _ h => nomatch h.1
  | succ n ih =>
    intro st z z' s r f e hi m len h
    have hc' : G.c.At I.rq.plan.roles (roleOf (1 - r.me)) := by rwa [m.me, other_other]
    have pl : r.plan = I.rq.plan := (request_plan m.request).symm
    obtain ⟨z₁', e', h'⟩ := on_hash_iff G o (W := W) (plain_nextBody I P st) z' s
    rw [Delivery.bodies, serve_seq, on_bind, h', serve_seq, Net.ask, serve_call] at h
    simp only [engine, clear_runs (e'.trans e.symm), hi, m.request, if_pos hc'] at h
    by_cases live : r.st.part.isSome ∧ r.st.failed = false ∧ r.done = false
    swap; · rw [takeBody_dead G live] at h; exact nomatch h.1
    obtain ⟨z₁, e₁, h₁⟩ := on_hash_iff G o (W := W) (plain_nextBody I P st) z s
    rw [bodies, serve_seq, serve_pass C (aloof_hash _), on_bind, on_map, h₁]
    have law : Lawful C I.rq.plan I.me st.mine (ev o (I.nextBody P st)) := Layout.leaves_ev o (C.sends I P st ok)
    generalize ev o (I.nextBody P st) = b at h law ⊢
    obtain ⟨z₂, e₂, h₂⟩ := serve_wrap C H Pd G (W := W) (I.seedC I.sid).exchangeMac (Pd (I.rq.plan.roles 0)) (linkOf I gs st) b z₁ s f
    have hi₂ : z₂.runs[i]? = some r := by rw [clear_runs (e₂.trans e₁), hi]
    dsimp only
    rw [serve_seq, h₂, pure_bind, serve_seq, ask, serve_call, host_bytes C H Pd G hi₂ m.sid m.gs live.2.1 live.2.2, key]
    simp only [pl, m.mine, m.theirs, bind_assoc, bind_map_left, opened_sealed (v := linkOf I gs st)
      (w := linkAt I.sid r.me I.rq.plan gs st.theirs st.mine) ⟨rfl, rfl, m.me, rfl, rfl, rfl, show st.mine.length < 1024 by omega⟩ law]
    refine on_seq o (on_and o (on_takeBody_clear G o (e₂.trans (e₁.trans (e.trans e'.symm))) ((on_bind o).1 h))
      (on_took G o C b s m.request m.sid ok)) ?_
    rintro ⟨_ | ⟨seen, done⟩, z₃, s₃⟩ ⟨⟨y, e₃, go⟩, t⟩
    · exact nomatch go.1
    obtain ⟨r', out, hr, t, hs⟩ := t _ rfl
    simp only [if_pos hc', Option.map_id'] at hs
    subst hs
    dsimp only at e₃ go hr ⊢
    have hi₃ : z₃.runs[i]? = some r' := by rw [hr, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hi₂).1]
    rw [answer_eq C H Pd G hi₃ (t.sid.trans m.sid) (t.gs.trans m.gs) t.mine rfl, pure_bind, t.plan, t.me, t.theirs, pl, m.me, m.mine,
      m.theirs]
    obtain ⟨z₄, e₄, h₄⟩ := serve_hear C H Pd (W := W) key (gs := gs) (st := { st with mine := st.mine ++ [b] }) (out := seen)
      (show st.theirs.length < 1024 by omega) (fun x hx => by have := t.law x hx; rwa [pl, m.me, m.mine] at this) z₃ s₃
      (f ∨ (¬ G.c.At I.rq.plan.roles (roleOf (1 - (1 - I.me))) ∧ ¬ Sent z₂ (linkAt I.sid (1 - I.me) I.rq.plan gs st.theirs st.mine) b))
    dsimp only at h₄ ⊢
    rw [serve_seq, h₄, pure_bind]
    have m' : Mirror I gs ⟨st.part, st.mine ++ [b], st.theirs ++ seen.toList, st.failed⟩ r' :=
      ⟨t.me.trans m.me, t.request.trans m.request, t.sid.trans m.sid, t.gs.trans m.gs, by rw [t.mine, m.mine], by rw [t.theirs, m.theirs]⟩
    have hi₄ : z₄.runs[i]? = some r' := by rw [clear_runs e₄, hi₃]
    have back (g : Prop) : f ∨ (¬ G.c.At I.rq.plan.roles (roleOf (1 - (1 - I.me))) ∧ g) → f :=
      fun x => x.elim id fun x => absurd (m.me ▸ hc') x.1
    cases done
    · refine on_mono o (ih (e₄.trans e₃) hi₄ m' ?_ go) fun x hx => ⟨hx.1, hx.2.1, fun q => back _ (hx.2.2.1 q), hx.2.2.2⟩
      have := Option.length_toList_le (o := seen)
      simp only [List.length_append, List.length_singleton]
      omega
    · exact ⟨rfl, ⟨y, e₄.trans e₃, go.2⟩, back _, r', hi₄, m'⟩
end Loop

/-! ## The first steps -/
omit [EarlyRule] in
theorem beside_split (me : Signer) (A : Mat) (seedD seedC : Sid → Seed F M) (g n change plan i) :
    Delivery.beside (W := W) me A seedD seedC g n change plan i = headBeside me seedD n plan i >>= fun x =>
      x.elim (pure none) fun y => afterMessage ⟨A, y.1, y.2.1, me, seedD, seedC, g⟩ change i y.2.2 := by
  rw [beside_eq, headBeside, bind_assoc]
  refine bind_congr' _ ?_
  rintro (_ | ⟨rq, t⟩); · rfl
  dsimp only [Option.elim_some, afterOpen]
  rw [bind_assoc]
  refine bind_congr' _ fun sd => ?_
  rw [bind_map_left]
  refine bind_congr' _ ?_
  rintro (_ | m) <;> rfl
omit [EarlyRule] in
theorem aloof_headBeside (me : Signer) (seedD : Sid → Seed F M) (n plan i) : Aloof (headBeside (W := W) me seedD n plan i) := by
  refine aloof_bind ?_ ?_
  · unfold opening
    split
    · exact aloof_map _ (aloof_ask rfl)
    refine aloof_bind (aloof_ask rfl) ?_
    rintro (_ | n₁)
    exacts [trivial, aloof_map _ (aloof_ask rfl)]
  rintro (_ | ⟨rq, t⟩)
  exacts [trivial, aloof_bind (aloof_hash _) fun _ => aloof_map _ (aloof_ask rfl)]
variable {me : Signer} {plan : Plan} {z : RState F M} {st : Protocol.State M} (hG : G.c = ⟨plan.roles (roleOf me), true⟩)
  (run : Runs G.Fpr G.key z st plan (1 - me)) (n : B32)
include hG run
theorem on_headBeside : On o (fun r => r.2.2 = st ∧ ∃ rq sd, rq.plan = plan ∧ sd = o (.sid rq) ∧ r.1 = some (rq, sd, (G.deal 0 rq sd).msg o) ∧
      r.2.1.runs = z.runs ++ [(G.exTrue o rq sd).run (1 - me) blank false none])
    ((headBeside (W := W) me (seedOf F M G.Fpr G.key plan.roles (pieceOf me)) n plan z.runs.length).serve (G.eng W) (z, st)) := by
  have hh : ¬ G.c.At plan.roles (roleOf (1 - me)) := hG ▸ Ctx.signer_alone _ _ (Ctx.role_ne me).2
  have tk := Ctx.takes_of_runs run
  have first : On o (fun r => ∃ rq, rq.plan = plan ∧ r = (some (rq, (G.seeds rq (o (.sid rq)) (pieceOf (1 - me))
      (o (.sid rq))).requestTag (1 - me)), G.zOpen me z rq (o (.sid rq)), st))
      ((opening (W := W) me n plan z.runs.length).serve (G.eng W) (z, st)) := by
    unfold opening
    rcases signer_cases me with rfl | rfl
    · rw [if_pos rfl, serve_map, Net.ask, serve_call, G.eng_join W st n hh tk, on_map]
      exact fun m => (on_map o).2 ((on_call o).2 ⟨⟨plan, n, m⟩, rfl, rfl⟩)
    · rw [if_neg one_ne_zero, serve_seq, Net.ask, serve_call, G.eng_start W st hh tk, bind_map_left]
      intro m
      have hi : (Ctx.zOne z ⟨plan, m, n⟩).runs[z.runs.length]? = some (Ctx.runOne z plan m) := by simp [Ctx.zOne_runs]
      refine (congrArg (On o _) (serve_map ..)).mpr ((on_map o).2 ?_)
      rw [Net.ask, serve_call]
      exact (congrArg (On o _) (G.eng_adopt W st n hi rfl rfl)).mpr ((on_map o).2 ((on_call o).2 ⟨⟨plan, m, n⟩, rfl, rfl⟩))
  rw [headBeside, serve_seq]
  refine on_seq o first ?_
  rintro _ ⟨rq, rfl, rfl⟩
  dsimp only
  rw [serve_seq, Net.hash, ask', via_call, serve_call, Ctx.eng_call, on_bind, on_map, on_call, serve_map, on_map, Net.ask, serve_call]
  have t₁ : (if me = 0 then (G.prf rq (pieceOf me) (o (.sid rq))).requestTag me else
      (G.seeds rq (o (.sid rq)) (pieceOf (1 - me)) (o (.sid rq))).requestTag (1 - me)) =
      (G.seeds rq (o (.sid rq)) 0 (o (.sid rq))).requestTag 0 := by
    rcases signer_cases me with rfl | rfl
    · rw [if_pos rfl, Ctx.seeds_here]; rfl
    · rw [if_neg one_ne_zero, sub_self]; rfl
  have t₂ : (if me = 0 then (G.seeds rq (o (.sid rq)) (pieceOf (1 - me)) (o (.sid rq))).requestTag (1 - me) else
      (G.prf rq (pieceOf me) (o (.sid rq))).requestTag me) = (G.seeds rq (o (.sid rq)) 1 (o (.sid rq))).requestTag 1 := by
    rcases signer_cases me with rfl | rfl
    · rw [if_pos rfl, sub_zero]; rfl
    · rw [if_neg one_ne_zero, Ctx.seeds_here]; rfl
  dsimp only
  rw [t₁, t₂]
  exact (G.on_deal W o known st (hG ▸ Ctx.signer_alone _ _ (Ctx.role_ne me).1) run.1 (G.deal 0 rq (o (.sid rq))) rfl).2
    ⟨rfl, rq, _, rfl, rfl, rfl, (named_runs ..).trans ((named_runs ..).trans
      (G.zOpen_runs me z (G.exTrue o rq (o (.sid rq))) (Ctx.kept_true fun x hx => (run.2 x hx).1).symm))⟩
/-- Over the ideal link the batch is delivered, and the honest run ends with the last exchange of two honest signers. -/
theorem on_ideal : On o (fun r => ∃ rq sd ok, r.1 = some (rq, sd, ok) ∧ (Unused z sd → ok = true ∧
      DeliveredTo G.Fpr G.key G.a.2 G.piece (1 - me) rq sd z st r.2.1 r.2.2 ∧
      ∀ x ∈ r.2.1.runs[z.runs.length]?, x.st = (G.exTrue o rq sd).last o (1 - me)))
    ((Delivery.beside (W := W) me G.a.2 (seedOf F M G.Fpr G.key plan.roles (pieceOf me)) (seedOf F M G.Fpr G.key plan.roles 2)
      (trueRoundings G.Fpr G.key plan) n (fun _ _ b => b) plan z.runs.length).serve (G.eng W) (z, st)) := by
  refine Ctx.on_beside o W known n hG run ?_
  rintro rq sd z' rfl hz kz nz
  by_cases hu : Unused z sd
  swap; · exact on_mono o (on_true o _) fun x _ => ⟨rq, sd, x.1, rfl, fun h' => absurd h' hu⟩
  refine on_mono o (on_and o (Ctx.on_bodies_same o W known hG run hu hz kz nz)
    (P' := fun x => ∀ y ∈ x.2.1.runs[z.runs.length]?, y.st = (G.exTrue o rq sd).last o (1 - me)) ?_)
    fun x hx => ⟨rq, sd, x.1, rfl, fun _ => ⟨hx.1.1, hx.1.2, hx.2⟩⟩
  have hc : G.c.At rq.plan.roles (roleOf me) := hG ▸ Ctx.signer_at _ _
  have E := Ctx.honest_ex o known run.1 (Ctx.trueOld_true (G := G) rq sd)
  obtain ⟨out, res, -⟩ := Ctx.result_final o (me := me) known E
  have hw : who me.val = me := by rcases signer_cases me with rfl | rfl <;> rfl
  obtain ⟨m, k, hm, hn, hk⟩ : ∃ m k, (G.exTrue o rq sd).T + 11 - me.val = me.val + 2 * m ∧ 22 = k + 1 + m ∧
      who (me.val + 2 * m) = me := by
    rcases (G.exTrue o rq sd).T_cases with e | e <;> rw [e] <;> rcases signer_cases me with rfl | rfl
    exacts [⟨21, 0, rfl, rfl, rfl⟩, ⟨20, 1, rfl, rfl, rfl⟩, ⟨13, 8, rfl, rfl, rfl⟩, ⟨12, 9, rfl, rfl, rfl⟩]
  rw [hm] at res
  rw [hn]
  refine Ctx.on_until o W (change := fun _ _ b => b) hc (fun _ _ => rfl) m _ _ z' hw (by omega)
    (fun k hk' hj => (Ex.takenc_of_eq hj (Ctx.trc_same o _ k)).2 (Ex.takes_body known E
      (show k ≤ (G.exTrue o rq sd).T + 11 by omega))) hz fun z₁ h1 _ _ =>
    Ctx.on_bodies_succ o W (change := fun _ _ b => b) hc hk h1 st fun z₂ h2 _ _ => ?_
  rw [congrArg Prod.fst res]
  intro y hy
  rw [Ctx.afterBody, Ctx.after_runs, h2, h1, res] at hy
  simp only [List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero, List.getElem?_concat_length, Option.mem_def,
    Option.some.injEq] at hy
  rw [← hy]; rfl

/-- **The schedule over bytes beside a corrupt signer delivers.** The corrupt signer holds the part and the halves of an
honest one, and its exchange mirrors the honest run's. -/
theorem on_mirror (f : Prop) : On o (fun r => ∃ ok rq sd x, r.1 = some (ok, G.liar me rq sd, (G.exTrue o rq sd).P me, x) ∧
      rq.plan = plan ∧ sd = o (.sid rq) ∧ (Unused z sd → (ok = true ∧
        DeliveredTo G.Fpr G.key G.a.2 G.piece (1 - me) rq sd z st r.2.1.1 r.2.1.2 ∧
        (r.2.2 → f) ∧ Inputs.halvesOf x true = (G.exTrue o rq sd).hs (G.exTrue o rq sd).T me ∧
        Inputs.halvesOf x false = (G.exTrue o rq sd).hs (G.exTrue o rq sd).T (1 - me)) ∧
        ∃ y ∈ r.2.1.1.runs.getLast?, x.mine = y.st.theirs ∧ x.theirs = y.st.mine))
    ((beside C me G.a.2 (seedOf F M G.Fpr G.key plan.roles (pieceOf me))
      (fun s => (G.Fpr (G.key (plan.roles 0)) s, Pd (plan.roles 0) s)) (trueRoundings G.Fpr G.key plan) n plan
        z.runs.length).serve (realHost W C H Pd G) ((z, st), f)) := by
  have h := on_ideal (W := W) o hG run n
  rw [beside_split, serve_seq, on_bind] at h
  rw [beside, serve_seq, serve_pass C (aloof_headBeside ..), bind_map_left]
  refine on_seq o (on_and o h (on_headBeside o hG run n)) ?_
  clear h
  rintro ⟨_, z₁, s⟩ ⟨h, q, rq, sd, rfl, named, rfl, hz⟩
  obtain rfl : s = st := q
  have hr := Ctx.msg_restrict o known (G := G) 0 rq sd
  have hP : (if me = 0 then .inl ((((G.deal 0 rq sd).msg o).1.1 - (G.prf rq (pieceOf me) sd).padOne).restrict rq) else
      .inr ((((G.deal 0 rq sd).msg o).2.1 - (G.prf rq (pieceOf me) sd).padTwo (toCount rq.plan.fresh)
        (toCount rq.plan.attempts.length)).restrict rq) : Part F M) = (G.exTrue o rq sd).P me := by
    rcases signer_cases me with rfl | rfl
    · rw [if_pos rfl, Ctx.msg_one o known, Ctx.plainOne, Ctx.seeds_here,
        show ((G.deal 0 rq sd).msg o).1.1.restrict rq = _ from congrArg (·.1.1) hr]; rfl
    · rw [if_neg one_ne_zero, Ctx.msg_two o known, Ctx.plainTwo, Ctx.seeds_here,
        show ((G.deal 0 rq sd).msg o).2.1.restrict rq = _ from congrArg (·.2.1) hr]; rfl
  simp only [Option.elim_some, afterMessage] at h
  dsimp only at h hz ⊢
  rw [hP] at h ⊢
  change On o _ ((Net.ask _ >>= fun first => Delivery.bodies (G.liar me rq sd) _ _ _ _ _ >>= _).serve _ _) at h
  change On o _ ((ask _ >>= fun first => pass (Net.hash ((G.liar me rq sd).digests _)) >>= fun gs => hear C (G.liar me rq sd) gs
    (Pd (rq.plan.roles 0)) _ _ >>= fun x => bodies C (G.liar me rq sd) _ gs (Pd (rq.plan.roles 0)) _ _ x >>= _).serve _ _)
  by_cases hu : Unused z sd
  swap
  · simp only [serve_seq]
    exact on_seq o (on_true o _) fun _ _ => on_seq o (on_true o _) fun _ _ => on_seq o (on_true o _) fun _ _ =>
      on_seq o (on_true o _) fun r _ => ⟨r.1.1, rq, sd, r.1.2, rfl, rfl, named, fun h => absurd h hu⟩
  have hc : G.c.At rq.plan.roles (roleOf me) := hG ▸ Ctx.signer_at _ _
  have E := Ctx.honest_ex o known run.1 (Ctx.trueOld_true (G := G) rq sd)
  have hi : z₁.runs[z.runs.length]? = some ((G.exTrue o rq sd).run (1 - me) blank false none) := by simp [hz]
  have hl := (List.getElem?_eq_some_iff.1 hi).1
  have dig : On o (fun y => ∀ x ∈ y.2.1.runs[z.runs.length]?, x.gs = some ((G.deal 0 rq sd).fs o).2.1) (G.eng W (.inr (.part
      z.runs.length (if me = 0 then .inr ((G.deal 0 rq sd).msg o).2.1 else .inl ((G.deal 0 rq sd).msg o).1.1)
      (if me = 0 then ((G.deal 0 rq sd).msg o).2.2 else ((G.deal 0 rq sd).msg o).1.2))) (z₁, s)) := by
    rcases signer_cases me with rfl | rfl
    · refine on_mono o (G.on_part_two W o (rq := rq) (sd := sd) s hi (Ex.run_request ..) rfl rfl rfl _ _) fun y hy x hx => ?_
      rw [hy.2.2.2.2.2.2.1, if_pos (by exact Ctx.good_two o known 0 rq sd), List.getElem?_set_self hl, Ctx.inputs_true,
        ← Ctx.msg_two o known 0 rq sd fun _ => trueRoundings G.Fpr G.key rq.plan] at hx
      rw [← Option.some.inj hx]
      exact congrArg some (Deal.digests_two o _ _ known (Deal.onPlan_zero _))
    · refine on_mono o (G.on_part_one W o (rq := rq) (sd := sd) s hi (Ex.run_request ..) rfl rfl rfl _ _) fun y hy x hx => ?_
      rw [hy.2.2.2.2.2.2.2.1, if_pos (by exact Ctx.good_one o known 0 rq sd), List.getElem?_set_self hl, Ctx.inputs_true,
        ← Ctx.msg_one o known 0 rq sd fun _ => trueRoundings G.Fpr G.key rq.plan] at hx
      rw [← Option.some.inj hx]
      rfl
  have own : ev o ((G.liar me rq sd).digests ((G.exTrue o rq sd).P me)) = ((G.deal 0 rq sd).fs o).2.1 := by
    rcases signer_cases me with rfl | rfl
    · rfl
    · rw [← Deal.digests_two o (G.seeds rq sd 2) (fun _ => trueRoundings G.Fpr G.key rq.plan) known (Deal.onPlan_zero _)]
      refine congrArg (fun k => ev o ((⟨G.a.2, rq, sd, 1, fun _ => k, G.prf rq 2, 0⟩ : Inputs F M).digests
        ((G.exTrue o rq sd).P 1))) (G.seeds_here rq sd 1).symm
  rw [serve_seq, Net.ask, serve_call, on_bind] at h
  rw [serve_seq, ask, serve_call, host_part, bind_assoc]
  refine on_seq o (on_and o h (on_and o dig (on_part o C s hi (Ex.run_request ..) rfl rfl run.1 _ _))) ?_
  clear h dig
  rintro ⟨y, z₂, s₂⟩ ⟨h, dig, q, -, r, hr, t⟩
  obtain rfl : s = s₂ := q.symm
  clear q
  have hi₂ : z₂.runs[z.runs.length]? = some r := by rw [show z₂.runs = _ from hr, List.getElem?_set_self hl]
  have gs := dig r hi₂
  obtain ⟨out, e₁, e₂, law, ans⟩ : ∃ out : Option (Body F), y.bind (·.1) = out ∧ r.st.mine = [] ++ out.toList ∧
      (∀ b ∈ out, Lawful C rq.plan (1 - me) [] b) ∧ ∃ x, answer C (G.hk W) (fun y => pure (H y)) (fun p nm i j => pure (Pd p nm i j))
        z.runs.length y (z₂, s) = pure (x, (z₂, s)) ∧ x.bind (·.1) = out.map (sealed C H (linkKey G rq.plan sd)
          (Pd (rq.plan.roles 0)) (linkAt sd (1 - me) rq.plan ((G.deal 0 rq sd).fs o).2.1 [] [])) := by
    rcases t.mine with ⟨rfl, e⟩ | ⟨_, out, -, rfl, e, -, law⟩
    · exact ⟨none, rfl, e, fun _ q => (nomatch q), none, rfl, rfl⟩
    refine ⟨out, ?_, e, law, _, answer_eq C H Pd G hi₂ t.sid gs e Option.isSome_map _ _, ?_⟩
    · show out.map _ = out
      simp only [show ((G.exTrue o rq sd).run (1 - me) blank false none).me = 1 - me from rfl, other_other,
        show (G.exTrue o rq sd).rq = rq from rfl, if_pos hc, Option.map_id']
    · rw [t.plan, t.me, t.theirs]; rfl
  obtain ⟨x, ans, hx⟩ := ans
  obtain ⟨z₃, e₃, h₃⟩ := on_hash_iff G o (W := W) (plain_digests (G.liar me rq sd) ((G.exTrue o rq sd).P me)) z₂ s
  obtain ⟨z₄, e₄, h₄⟩ := serve_hear C H Pd (W := W) (I := G.liar me rq sd) rfl (gs := ((G.deal 0 rq sd).fs o).2.1)
    (st := ⟨some ((G.exTrue o rq sd).P me), [], [], false⟩) (out := out) (by simp) law z₃ s f
  dsimp only at h ⊢
  rw [ans, map_pure, pure_bind, serve_seq, serve_pass C (aloof_hash _), on_bind, on_map, h₃, own, serve_seq, hx]
  refine (congrArg (fun p => On o _ (p >>= _)) h₄).mpr ?_
  rw [pure_bind, serve_seq]
  rw [e₁, serve_seq, on_bind] at h
  refine on_seq o (on_bodies C H Pd o (I := G.liar me rq sd) rfl hc run.1 22 (e₄.trans e₃) (by rw [clear_runs (e₄.trans e₃), hi₂])
    ⟨t.me, t.request.trans (Ex.run_request ..), t.sid, gs, e₂, t.theirs⟩
    (by have := Option.length_toList_le (o := out); simp only [List.length_nil, List.nil_append]; omega)
    (Φ := fun u => DeliveredTo G.Fpr G.key G.a.2 G.piece (1 - me) rq sd z s u.1 u.2 ∧
      ∀ x ∈ u.1.runs[z.runs.length]?, x.st = (G.exTrue o rq sd).last o (1 - me)) (on_mono o h ?_)) ?_
  · rintro r ⟨_, _, _, e, hr⟩
    obtain ⟨rfl, rfl, rfl⟩ : rq = _ ∧ sd = _ ∧ r.1 = _ := by simpa using e
    exact hr hu
  rintro ⟨⟨ok, x⟩, ⟨z₅, s₅⟩, f₅⟩ ⟨rfl, ⟨y, e₅, d, last⟩, back, r, hr, m⟩
  have hs := Ex.last_halves known E (1 - me)
  rw [← last r (clear_runs e₅ ▸ hr), other_other] at hs
  refine ⟨true, rq, sd, x, rfl, rfl, named, fun _ => ⟨⟨rfl, ?_, back, ?_, ?_⟩, r, ?_, m.theirs.symm, m.mine.symm⟩⟩
  · obtain ⟨K, rfl⟩ : ∃ K, z₅ = { y with forgerKeys := K } := ⟨z₅.forgerKeys, by cases z₅; cases y; simpa [clear] using e₅⟩
    exact ⟨d.run, d.settled, d.records, d.fresh, d.old, d.slips⟩
  · rw [← hs.2]; exact congrArg (List.flatMap _) m.theirs.symm
  · rw [← hs.1]; exact congrArg (List.flatMap _) m.mine.symm
  · obtain ⟨r', e, -⟩ := d.run
    replace e : z₅.runs = z.runs ++ [r'] := (clear_runs e₅).trans e
    dsimp only at hr ⊢
    rw [e, List.getElem?_concat_length] at hr
    rw [e, List.getLast?_concat, hr]
    rfl
/-- The same without the mirror. -/
theorem on_beside (f : Prop) : On o (fun r => ∃ ok rq sd x, r.1 = some (ok, G.liar me rq sd, (G.exTrue o rq sd).P me, x) ∧
      rq.plan = plan ∧ sd = o (.sid rq) ∧ (Unused z sd → ok = true ∧
        DeliveredTo G.Fpr G.key G.a.2 G.piece (1 - me) rq sd z st r.2.1.1 r.2.1.2 ∧
        (r.2.2 → f) ∧ Inputs.halvesOf x true = (G.exTrue o rq sd).hs (G.exTrue o rq sd).T me ∧
        Inputs.halvesOf x false = (G.exTrue o rq sd).hs (G.exTrue o rq sd).T (1 - me)))
    ((beside C me G.a.2 (seedOf F M G.Fpr G.key plan.roles (pieceOf me))
      (fun s => (G.Fpr (G.key (plan.roles 0)) s, Pd (plan.roles 0) s)) (trueRoundings G.Fpr G.key plan) n plan
        z.runs.length).serve (realHost W C H Pd G) ((z, st), f)) :=
  on_mono o (on_mirror C H Pd o hG run n f) fun _ ⟨ok, rq, sd, x, e₁, e₂, e₃, h⟩ => ⟨ok, rq, sd, x, e₁, e₂, e₃, fun u => (h u).1⟩
omit hG run [EarlyRule] in
/-- A corrupt signer with the part and the halves of an honest one holds the values of the records that join signing. -/
theorem holds_true {rq : Request} {sd : Sid} (ok : rq.plan.Ok) {x : RunState F M} {z' : RState F M}
    (h₁ : Inputs.halvesOf x true = (G.exTrue o rq sd).hs (G.exTrue o rq sd).T me)
    (h₂ : Inputs.halvesOf x false = (G.exTrue o rq sd).hs (G.exTrue o rq sd).T (1 - me))
    (h₃ : ∃ y ∈ z'.runs.getLast?, x.mine = y.st.theirs ∧ x.theirs = y.st.mine) :
    HoldsTrue (G.liar me rq sd, (G.exTrue o rq sd).P me, x) z' st (joined G.a.2 G.piece G.Fpr G.key rq sd z st) := by
  obtain ⟨r₁, r₂⟩ := Ctx.rounds_at o known ok (Ctx.trueOld_true (G := G) rq sd) me h₁ h₂
  have tags : Part.tags F M ((G.exTrue o rq sd).P me) = some (keyTags (G.prf rq (verifierPiece me) sd).batchKey
      (keyPieceAt G.piece rq.plan.roles (pieceOf me)), fun a => if a.val < rq.plan.attempts.length then
      (signingTags G.a.2 rq sd (G.prf rq (pieceOf me)) (G.prf rq (verifierPiece me)) (pieceOf me)
        (keyPieceAt G.piece rq.plan.roles (pieceOf me))).2 a else 0) := by
    refine Eq.trans ?_ (congrArg (fun x => some (x.1, fun a : Fin cap => if a.val < rq.plan.attempts.length then x.2 a else 0))
      (G.tags_seeds rq sd (pieceOf me) (verifierPiece me) (pieceOf me) _))
    rcases signer_cases me with rfl | rfl
    exacts [Deal.tags_one o _ _ known, Deal.tags_two o _ _ known]
  refine ⟨h₃, fun k hk => ?_, fun a ha => ?_⟩
  · dsimp only [Ctx.liar] at hk
    simp only [joined, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_range hk, Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left', noncePiece, oldAt_fresh hk,
      toCap_fin]
    exact r₁ k hk
  · dsimp only [Ctx.liar] at ha
    simp only [joined, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_range ha, Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left', toCap_fin, tags, if_pos ha,
      newAttempt, newBatch, macKeys_self, not_at, if_false]
    exact ⟨r₂ a ha, rfl, known.sameTags.2.1 F M G.a.2 rq sd _ _ me (keyPieceAt G.piece rq.plan.roles (pieceOf me)) a _⟩
end Nunatak.Engine.Wire.Carried
