import Selection.Proof.Threshold.OuterRel
/-! The signers against the outer layer of the simulator. -/
namespace Selection.Thr
open Faest
open Faest.Prog hiding pure bind
open Faest.Thr (samples_random)
open Protocol
namespace Out
variable {G : Protocol} (F : G.S.Functions) (pk : G.S.PK) (w : G.S.Key)

def Step (q : Call G) : Prop := ∀ s T o c, Rel F pk s T o c →
  ∀ (U : G.Api.R q × State G → G.Outputs → Rat) (U' : G.Api.R q × Outer G → Office G → Rat),
  (∀ r s T o c, Rel F pk s T o c → U (r, s) T ≤ U' (r, o) c) →
  X (S := G.PrfSig) F G.idealPrf (G.oracles pk w q s) T U ≤ X (S := G.TicketApi) F (office pk w) (G.outer pk q o) c U'

theorem X_fn {α : Type} (p : Prog G.S.All α) (c U) : X (S := G.TicketApi) F (office pk w)
    (p.lift (S := G.S.All) fun q => ask (S := G.TicketApi) (.fn q)) c U = ex F p (U · c) :=
  X_lift (S := G.TicketApi) F (office pk w) (g := fun q => ask (S := G.TicketApi) (.fn q)) (fun _ _ _ => rfl) p c U

variable {F pk} in
theorem Rel.hash {s : State G} {T o c} (h : Rel F pk s T o c) (msg) : Rel F pk { s with hashed := msg :: s.hashed } T o c :=
  ⟨h.owned, fun m hm => List.mem_cons_of_mem _ (h.ownedHashed m hm), h.sessions, h.table, h.net, h.released,
    fun v hv => ⟨List.mem_cons_of_mem _ (h.valid v hv).1, (h.valid v hv).2⟩,
    fun e he => ⟨List.mem_cons_of_mem _ (h.log e he).1, (h.log e he).2⟩⟩

theorem step_sign (msg) : Step F pk w (.sign msg) := fun s T o c h U U' hU => by
  simp only [oracles, outer, X_query, office, bind_eq, pure_eq, X_bind, X_pure, X_call F passes_ideal, ex_bind, ex_pure]
  have h' := h.hash msg
  exact ex_mono F _ fun σ => hU _ _ _ _ _ ⟨congrArg _ h.owned, List.forall_mem_cons.2 ⟨List.mem_cons_self, h'.ownedHashed⟩,
    h.sessions, h.table, h.net, h.released, h'.valid, h'.log⟩

theorem step_round2 (hG : G.Valid) (sid i msg a m) : Step F pk w (.round2 sid i msg a m) := by
  intro s T o c h U U' hU
  have same (r) := hU r _ _ _ _ h
  have h' := h.hash msg
  rcases h.sessions sid with ⟨e1, e2, -⟩ | ⟨⟨pub, a', x'⟩, x, y, z, e1, e2, e3, fit⟩
  · simp only [oracles, outer, e1, e2]; exact same _
  simp only [oracles, outer, e1, e2, X_ite, bind_eq, pure_eq, X_bind, X_pure, X_call F passes_ideal, X_fn, ex_digest F hG,
    X_query, office, e3]
  refine ite_le (fun _ => same _) fun hi => ?_
  have hi : i ∈ sid.signers ∧ i ∉ G.corrupt := ⟨Classical.not_not.1 fun e => hi (.inr e), fun e => hi (.inl e)⟩
  obtain ⟨-, hp, hm⟩ := fit i hi.1 hi.2
  rw [hm, hp]
  by_cases e : m = G.mac z[i] a (digestOf F pk msg)
  · rw [ite_eq_right (not_not_intro e), ite_eq_left ⟨hi, e⟩]
    simp only [ex_bind, ex_pure, ex_mu F hG, ex_challenge, phi_addMul]
    exact hU _ _ _ _ _ ⟨h.owned, h'.ownedHashed, h.sessions, h.table, h.net, h.released, h'.valid,
      List.forall_mem_cons.2 ⟨⟨List.mem_cons_self, rfl⟩, h'.log⟩⟩
  · rw [ite_eq_left e, ite_eq_right fun h => e h.2]; exact hU _ _ _ _ _ h'

theorem step_round1 (hG : G.Valid) {v : Fin (G.t - 1) → G.K} (hz : Van v) (ht : 0 < G.t) (sid i Q msg known) :
    Step F pk w (.round1 sid i Q msg known) := by
  intro s T o c h U U' hU
  have same (r) := hU r _ _ _ _ h
  have h' := h.hash msg
  rcases h.sessions sid with ⟨e1, e2, -⟩ | ⟨pre, x, y, z, e1, e2, e3, fit⟩
  · simp only [oracles, outer, e1, e2]; exact same _
  simp only [oracles, outer, e1, e2, X_ite, bind_eq, pure_eq, X_bind, X_pure, X_call F passes_ideal, X_fn, ex_digest F hG,
    X_masks]
  generalize hm : digestOf F pk msg = Y
  refine ite_le (fun _ => same _) fun hi => ?_
  simp only [not_or, Classical.not_not, quorum_iff] at hi
  have mem : i ∈ G.members Q := mem_members.2 hi.2.1
  simp only [answer_eq (fit i (hi.2.2.2 i mem) hi.1).1]
  exact part_le F pk w hG hz ht h.net (v := ⟨sid, Q, msg, i, Y⟩) e3 hi.2.2.1 mem hi.1
    (fun u M => U (some (G.answer y[i] i Q Y [known, u]),
      { s with votes := ⟨sid, Q, msg, i, Y⟩ :: s.votes, hashed := msg :: s.hashed }) (T.1, M)) _
    fun u M P rel lg net hr hl => hU _ _ _ _ _ ⟨h.owned, h'.ownedHashed, h.sessions, h.table, net,
      fun e he => (hr e he).elim (fun m => (h.released e m).cons _) id,
      List.forall_mem_cons.2 ⟨⟨List.mem_cons_self, hm.symm⟩, h'.valid⟩,
      fun e he => (hl e he).elim (h'.log e) fun q => q ▸ ⟨List.mem_cons_self, hm.symm⟩⟩

theorem avg_ex {α β : Type} [Enum β] (p : Prog G.S.All α) (f : α → β → Rat) :
    (avg fun b => ex F p fun a => f a b) = ex F p fun a => avg (f a) := (expect_avg_comm _ _).symm

theorem step_presign {v : Fin (G.t - 1) → G.K} (hz : Van v) (sid given) : Step F pk w (.presign sid given) := by
  intro s T o c h U U' hU
  have same (r) := hU r _ _ _ _ h
  rcases (h.sessions sid).symm with ⟨pre, x, y, z, e1, e2, -⟩ | ⟨e1, e2, e3⟩
  · simp only [oracles, outer, e1, e2, Option.isSome_some, true_or, ite_true]; exact same _
  simp only [oracles, outer, e1, e2, X_ite, Option.isSome_none]
  refine ite_le (fun _ => same _) fun wf => ?_
  have nd : sid.signers.Nodup := (of_decide_eq_true (Classical.not_not.1 fun e => wf (.inr e))).1
  obtain ⟨tb, htb, eq⟩ := X_expand' F pk sid nd given T fun e he hs => by
    have := h.table e he; rw [hs, e1] at this; cases this
  simp only [ite_false, bind_eq, pure_eq, X_bind, X_pure, X_call F passes_ideal, X_query, office, e3, Option.isSome_none,
    Bool.false_eq_true, ex_bind, ex_pure, ex_samples F (samples_coins.vec _), X_samples _ _ (samples_coins.vec _), X_masked, eq]
  rw [avg_ex]
  refine ex_mono F _ fun ⟨pub, a, tbl⟩ => ?_
  dsimp only
  rw [avg_mix (fun z => G.ticket a (G.merge sid z given)) (fun _ _ => ticket_merge _ _ _) tbl]
  clear eq wf same
  refine avg_mono fun z => avg_mono fun d => ?_
  rw [ticket_merge a sid (x := mix _ _ z d) (y := z) given fun i => by simp only [mix, get_ofFn, and_self]]
  have fit := merge_mix hz (sid := sid) (G.ticket a (G.merge sid z given)) tbl z d given
  generalize mix _ _ z d = f at fit ⊢
  replace htb := htb f
  generalize tb f = tb, G.merge sid f given = x, G.merge sid d given = d, G.merge sid z given = z at fit htb ⊢
  have rel : Rel F pk { s with sessions := (sid, (pub, a, tbl), x) :: s.sessions } (tb, T.2)
      { o with sessions := (sid, d) :: o.sessions } { c with sessions := (sid, (pub, a, tbl), z) :: c.sessions } := by
    refine ⟨h.owned, h.ownedHashed, fun id => ?_, fun e he => ?_, ⟨fun r i u e => ?_, h.net.edges⟩, h.released, h.valid, h.log⟩
    · simp only [lookup_cons]
      by_cases e : id = sid
      · simp only [e, ite_true]
        exact .inr ⟨_, x, d, z, rfl, rfl, rfl, fun i hi _ => by rw [fit i hi]; exact ⟨rfl, rfl, rfl⟩⟩
      · simp only [ite_eq_right e]; exact h.sessions id
    · simp only [lookup_cons]
      split
      · rfl
      · exact h.table e ((htb e he).resolve_right ‹_›)
    · obtain ⟨a, b, y, ⟨u, hu, hy⟩, hw⟩ := h.net.parts r i u e
      refine ⟨a, b, y, ⟨u, ?_, hy⟩, hw⟩
      simp only [lookup_cons]
      rwa [ite_eq_right fun e => by rw [e, e3] at hu; cases hu]
  replace hU := fun r => hU r _ _ _ _ rel
  clear rel
  generalize State.mk _ s.votes _ _ = s', Outer.mk _ o.parts = o', Office.mk _ c.owned _ _ = c' at hU ⊢
  refine masked_le hz sid.signers (G.ticket a z) (p := fun i => x[i].s) (p' := fun i => d[i].s) (fun i hi => by rw [fit i hi])
    (fun sh => avg fun r => U (some ⟨pub, sh, sid.signers.map fun i => plus (G.shareOf tbl r i) x[i].p⟩, s') (tb, T.2))
    (fun sh => avg fun r => U' (some ⟨pub, sh, sid.signers.map fun i => plus (G.shareOf zeros r i) d[i].p⟩, o') c') fun sh => ?_
  exact masked_le hz sid.signers tbl (p := fun i => x[i].p) (p' := fun i => d[i].p) (fun i hi => by rw [fit i hi])
    (fun kh => U (some ⟨pub, sh, kh⟩, s') (tb, T.2)) (fun kh => U' (some ⟨pub, sh, kh⟩, o') c') fun kh => hU _

theorem wins {s T o c W} (h : Rel F pk s T o c) (hw : WinsReal F pk s W) : WinsOffice F c W := by
  obtain ⟨su, nc, hW⟩ := hw
  have full {e} (he : e ∈ c.released) :
      ∃ v ∈ s.votes, v.sid = e.1 ∧ v.msg = e.2.1 ∧ v.digest = e.2.2 ∧ G.complete s.votes v = true := by
    obtain ⟨v, hv, a, b, d, all⟩ := h.released e he
    refine ⟨v, hv, a, b, d, List.all_eq_true.2 fun i hi => ?_⟩
    by_cases hc : i ∈ G.corrupt
    · simp [hc]
    obtain ⟨u, hu, q, p⟩ := all i hi hc
    simp only [req, Prod.mk.injEq] at q
    have m : u.msg = v.msg := nc _ (h.valid u hu).1 _ (h.valid v hv).1 (by rw [← (h.valid u hu).2, ← (h.valid v hv).2, q.2.2])
    exact Bool.or_eq_true_iff.2 (.inr (List.any_eq_true.2 ⟨u, hu, decide_eq_true ⟨q.1, q.2.1, m, p⟩⟩))
  refine ⟨⟨fun x hx y hy e => ?_, fun x hx y hy e => ?_⟩, fun L hL => hW L fun μ hμ => ?_⟩
  · obtain ⟨u, hu, a, -, b, d⟩ := full hx
    obtain ⟨v, hv, a', -, b', d'⟩ := full hy
    rw [← b, ← b']
    exact of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 su u hu) v hv) ⟨d, d', by rw [a, a', e]⟩
  · exact nc _ (h.log x hx).1 _ (h.log y hy).1 (by rw [← (h.log x hx).2, ← (h.log y hy).2, e])
  · obtain ⟨msg, hm, e⟩ := hL μ hμ
    refine ⟨msg, ?_, e⟩
    rcases hm with hm | ⟨x, hx, rfl⟩
    · rw [← h.owned] at hm; exact ⟨h.ownedHashed _ hm, .inl hm⟩
    · obtain ⟨v, hv, -, b, -, d⟩ := full hx
      exact ⟨b ▸ (h.valid v hv).1, .inr (List.any_eq_true.2 ⟨v, hv, decide_eq_true ⟨b, d⟩⟩)⟩

end Out

open Out in
theorem outerHop {G : Protocol} (hG : G.Valid) (hc : G.corrupt.length < G.t) : OuterHop G := by
  intro α F pk w A W
  obtain ⟨v, hz⟩ := exists_van hG hc
  have step (q) : Step F pk w q := by
    cases q with
    | fn q => exact fun s T o c h U U' hU => hU (F q) s T o c h
    | sign => exact step_sign F pk w _
    | presign => exact step_presign F pk w hz _ _
    | round1 => exact step_round1 F pk w hG hz (Nat.zero_lt_of_lt hc) _ _ _ _ _
    | round2 => exact step_round2 F pk w hG _ _ _ _ _
  rw [ex_withRandom]
  suffices ∀ s T o c, Rel F pk s T o c →
      X (S := G.PrfSig) F G.idealPrf (A.simulate (G.oracles pk w) s) T (fun r _ => ind (WinsReal F pk r.2 (W r.1))) ≤
      X (S := G.TicketApi) F (office pk w) (A.simulate (G.outer pk) o) c fun r c => ind (WinsOffice F c (W r.1)) from
    this {} ([], []) {} {} ⟨rfl, nofun, fun _ => .inl ⟨rfl, rfl, rfl⟩, nofun, ⟨nofun, nofun⟩, nofun, nofun, nofun⟩
  induction A with
  | pure a => exact fun s T o c h => ind_mono (wins F pk h)
  | unif n f ih => intro s T o c h; simp only [simulate_unif, X_unif]; exact avg_mono fun i => ih i s T o c h
  | query q f ih => intro s T o c h; simp only [simulate_query, X_bind]; exact step q s T o c h _ _ ih

end Selection.Thr
