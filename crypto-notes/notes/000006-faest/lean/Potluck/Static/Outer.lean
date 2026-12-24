import Potluck.Static.OuterRel
/-! Hop 2: the signers against the outer layer of the simulator. -/
namespace Faest.Static
open Prog hiding pure bind
open Group (Sid Coins Request lazily)
open Thr (ex val ex_bind ex_pure)
open Run LinAlg
open Thr.Hid (get_ofFn vext Van)
set_option linter.unusedSectionVars false
variable {G : Group} (E : Setup G) [GF.IsField G.C.P.lam]
namespace Out
variable (H : Query → G.C.Ans) (k : G.C.Key) (pk : PK G.C.P) (lbl : G.C.Mu) (share : G.Party → G.Triple)

def Step (q : Call G) : Prop := ∀ s T o c, Rel E H k pk lbl s T o c →
  ∀ (F : (Api G).R q × State G → Outputs G → Rat) (F' : (Api G).R q × Outer G → Thr.Core G → Rat),
  (∀ r s T o c, Rel E H k pk lbl s T o c → F (r, s) T ≤ F' (r, o) c) →
  X (S := PrfSig G) H idealPrf (oracles1 E k pk lbl share q s) T F ≤ X (S := TicketApi G) H (office E k pk) (outer E pk share q o) c F'

theorem ite_le {p : Prop} {i j : Decidable p} {a b c d : Rat} (h : p → a ≤ c) (h' : ¬p → b ≤ d) : @ite _ p i a b ≤ @ite _ p j c d := by
  by_cases e : p
  · rw [ite_eq_left e, ite_eq_left e]; exact h e
  · rw [ite_eq_right e, ite_eq_right e]; exact h' e

theorem ex_digest (msg F) : ex H (G.C.digest pk msg) F = F (val H (G.C.digest pk msg)) := rfl
theorem X_digest (msg c F) : X (S := TicketApi G) H (office E k pk)
    ((G.C.digest pk msg).lift fun q => ask (S := TicketApi G) (.ro q)) c F = F (val H (G.C.digest pk msg)) c := rfl

theorem step_sign (msg rho) : Step E H k pk lbl share (.sign msg rho) := fun s T o c h F F' hF => by
  simp only [oracles1, oracles, outer, X_query, office, bind_eq, pure_eq, X_bind, X_pure, X_hashing, ex_bind, ex_pure]
  exact expect_mono _ fun σ => hF _ _ _ _ _ ⟨h.checks, h.votes, congrArg _ h.signed, h.sessions, h.table, h.net, h.released⟩

theorem step_check (first shares) : Step E H k pk lbl share (.check first shares) := fun s T o c h F F' hF => by
  simp only [oracles1, outer, X_ite, bind_eq, pure_eq, X_bind, X_pure, X_samples _ _ (Thr.samples_random _)]
  refine ite_le (fun _ => hF _ _ _ _ _ h) fun _ => ite_le (fun _ => ?_) fun _ => avg_mono fun _ => ?_
  all_goals exact hF _ _ _ _ _ ⟨by simp [h.checks], h.votes, h.signed, h.sessions, h.table, h.net, h.released⟩

theorem step_round2 (hs : ∀ sid, (E.code sid).Safe) (sid i msg a m) : Step E H k pk lbl share (.round2 sid i msg a m) := by
  intro s T o c h F F' hF
  have same (r) := hF r _ _ _ _ h
  rcases h.sessions sid with ⟨e1, e2, -⟩ | ⟨pre, x, y, z, e1, e2, e3, fit⟩
  · simp only [oracles1, oracles, outer, e1, e2]; exact same _
  simp only [oracles1, oracles, outer, e1, e2, X_ite, bind_eq, pure_eq, X_bind, X_pure, X_hashing, X_digest, ex_digest, X_query, office, e3]
  refine ite_le (fun _ => same _) fun hi => ?_
  have hi : i ∈ sid.signers ∧ i ∉ E.corrupt := ⟨Classical.not_not.1 fun e => hi (.inr e), fun e => hi (.inl e)⟩
  obtain ⟨-, hp, hm⟩ := fit i hi.1 hi.2
  rw [hm, hp]
  generalize val H (G.C.digest pk msg) = mu
  by_cases e : m = G.mac z[i] a mu
  · rw [ite_eq_right (not_not_intro e), ite_eq_left ⟨hi, e⟩, ex_bind, Thr.ex_val H (Thr.noCoin_challenge G.C pre.pub.ch2 a mu), Thr.ex_val H (Thr.noCoin_challenge G.C pre.pub.ch2 a mu)]
    have adm {r} (f : val H (G.C.challenge pre.pub.ch2 a mu) = some r) := Thr.Hid.grind_adm H _ _ _ _ _ f
    generalize val H (G.C.challenge pre.pub.ch2 a mu) = found at adm
    cases found with
    | none => exact same _
    | some r =>
      rw [Option.elim_some, release_congr _ (hs sid r.1 (G.nodesOf pre) (adm rfl))]
      exact same _
  · rw [ite_eq_left e, ite_eq_right fun h => e h.2]; exact same _

theorem step_round1 {v} (hz : Van E.corrupt v) (ht : 0 < G.t) (hn : G.n < 2 ^ G.C.P.lam) (sid i Q msg known) :
    Step E H k pk lbl share (.round1 sid i Q msg known) := by
  intro s T o c h F F' hF
  have same (r) := hF r _ _ _ _ h
  rcases h.sessions sid with ⟨e1, e2, -⟩ | ⟨pre, x, y, z, e1, e2, e3, fit⟩
  · simp only [oracles1, oracles, outer, e1, e2]; exact same _
  simp only [oracles1, oracles, outer, e1, e2, X_ite, bind_eq, pure_eq, X_bind, X_pure, X_hashing, X_digest, ex_digest, X_masks, h.votes]
  generalize hm : val H (G.C.digest pk msg) = mu
  refine ite_le (fun _ => same _) fun hi => ite_le (fun _ => same _) fun _ => ?_
  simp only [not_or, Classical.not_not, Group.isQuorum, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hi
  have mem : i ∈ G.members Q := List.mem_filter.2 ⟨List.mem_finRange _, hi.2.1⟩
  simp only [round1_eq E (fit i (hi.2.2.2 i mem) hi.1).1]
  exact part_le E H k pk lbl hz ht hn h.net (r := ⟨sid, Q, mu⟩) e3 hi.2.2.1 mem hi.1 hm
    (fun w M => F (some (G.round1 y[i] i Q mu [known, w]), { s with votes := ⟨⟨sid, Q, mu⟩, i, msg⟩ :: o.votes }) (T.1, M)) _
    fun w M P rel net hr => hF _ _ _ _ _ ⟨h.checks, rfl, h.signed, h.sessions, h.table, net,
      fun e he => (hr e he).elim (fun m => (h.released e m).cons _) id⟩

theorem merge_mix {v} (hz : Van E.corrupt v) {sid : Sid G} (tk nodes) (z d given : CV G) (i : G.Party) (hi : i ∈ sid.signers) :
    (E.merge sid (mix E tk nodes z d) given)[i] = ⟨G.addMul (E.merge sid d given)[i].s (G.vanishing E.corrupt i) tk,
      (E.merge sid z given)[i].δ, (E.merge sid z given)[i].β, G.addMul (E.merge sid d given)[i].pad (G.vanishing E.corrupt i) nodes⟩ := by
  simp only [Setup.merge, mix, get_ofFn, hi, true_and]
  by_cases e : i ∈ E.corrupt
  · simp only [e, not_true, ite_false, hz.zero i e, Thr.Hid.addMul_zero]
  · simp only [e, not_false_eq_true, ite_true]

theorem step_presign {v} (hz : Van E.corrupt v) (b sid given) : Step E H k pk lbl share (.presign b sid given) := by
  intro s T o c h F F' hF
  have same (r) := hF r _ _ _ _ h
  rcases (h.sessions sid).symm with ⟨pre, x, y, z, e1, e2, -⟩ | ⟨e1, e2, e3⟩
  · simp only [oracles1, oracles, outer, e1, e2, Option.isSome_some, true_or, ite_true]; exact same _
  have ck : s.checks.getD b none = if o.passed.getD b false then some k else none := by
    rw [h.checks, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases o.passed[b]? <;> rfl
  simp only [oracles1, oracles, outer, e1, e2, X_ite, ck, Option.isSome_none]
  refine ite_le (fun _ => same _) fun wf => ?_
  have nd : sid.signers.Nodup := (of_decide_eq_true (Classical.not_not.1 fun e => wf (.inr e))).2.1
  cases o.passed.getD b false
  · simp only [Bool.false_eq_true, ite_false, not_false_eq_true, ite_true, bind_eq, pure_eq, X_bind, X_pure, X_samples _ _ (Thr.samples_bits _)]
    exact avg_mono fun _ => same _
  simp only [ite_true, not_true, ite_false, bind_eq, pure_eq, X_bind, X_pure, X_hashing, X_query, office, e3, Option.isSome_none,
    Bool.false_eq_true, ex_bind, ex_pure, (Thr.samples_coins.vec _).ex, X_samples _ _ (Thr.samples_coins.vec _), X_masked,
    X_samples _ _ ((Thr.samples_random _).vec _)]
  refine expect_mono _ fun pre => ?_
  obtain ⟨tb, htb, eq⟩ := X_expand' E H lbl sid nd given T fun e he hs => by
    have := h.table e he; rw [hs, e1] at this; cases this
  rw [eq, avg_mix E (fun z => G.ticket pre.a (E.merge sid z given)) (fun _ _ => ticket_merge E _ _ _) ((E.code sid).encode (G.nodesOf pre))]
  clear eq ck wf same
  refine avg_mono fun z => avg_mono fun d => ?_
  rw [ticket_merge E pre.a sid (x := mix E _ _ z d) (y := z) given fun i => by simp only [mix, get_ofFn, and_self]]
  have fit := merge_mix E hz (sid := sid) (G.ticket pre.a (E.merge sid z given)) ((E.code sid).encode (G.nodesOf pre)) z d given
  generalize mix E _ _ z d = f at fit ⊢
  replace htb := htb f
  generalize tb f = tb, E.merge sid f given = x, E.merge sid d given = d, E.merge sid z given = z at fit htb ⊢
  have rel : Rel E H k pk lbl { s with sessions := (sid, pre, x) :: s.sessions } (tb, T.2) { o with sessions := (sid, d) :: o.sessions }
      { c with base.sessions := (sid, pre, z) :: c.base.sessions } := by
    refine ⟨h.checks, h.votes, h.signed, fun id => ?_, fun e he => ?_, ⟨fun r i w e => ?_, h.net.edges⟩, h.released⟩
    · simp only [lookup_cons]
      by_cases e : id = sid
      · simp only [e, ite_true]
        exact .inr ⟨pre, x, d, z, rfl, rfl, rfl, fun i hi _ => by rw [fit i hi]; exact ⟨rfl, rfl, rfl⟩⟩
      · simp only [ite_eq_right e]; exact h.sessions id
    · simp only [lookup_cons]
      split
      · rfl
      · exact h.table e ((htb e he).resolve_right ‹_›)
    · obtain ⟨a, b, y, ⟨u, hu, hy⟩, hw⟩ := h.net.parts r i w e
      refine ⟨a, b, y, ⟨u, ?_, hy⟩, hw⟩
      simp only [lookup_cons]
      rwa [ite_eq_right fun e => by rw [e, e3] at hu; cases hu]
  replace hF := fun r => hF r _ _ _ _ rel
  clear rel
  generalize State.mk s.checks _ _ _ = s', Outer.mk o.passed _ _ _ = o', Thr.Core.mk _ c.released = c' at hF ⊢
  refine masked_le E hz sid.signers (G.ticket pre.a z) (p := fun i => x[i].s) (p' := fun i => d[i].s) (fun i hi => by rw [fit i hi])
    (fun sh => avg fun r => avg fun p => F (.ok ⟨pre.pub, sh, sid.signers.map fun i =>
      G.plus (G.shareOf ((E.code sid).encode (G.nodesOf pre)) r i) x[i].pad⟩ (G.plus pre.a p), s') (tb, T.2))
    (fun sh => avg fun r => avg fun p => F' (.ok ⟨pre.pub, sh, sid.signers.map fun i => G.plus (G.shareOf G.zeros r i) d[i].pad⟩ p, o') c') fun sh => ?_
  refine masked_le E hz sid.signers ((E.code sid).encode (G.nodesOf pre)) (p := fun i => x[i].pad) (p' := fun i => d[i].pad) (fun i hi => by rw [fit i hi])
    (fun kh => avg fun p => F (.ok ⟨pre.pub, sh, kh⟩ (G.plus pre.a p), s') (tb, T.2)) (fun kh => avg fun p => F' (.ok ⟨pre.pub, sh, kh⟩ p, o') c') fun kh => ?_
  conv => rhs; rw [← reg_left pre.a]
  exact avg_mono fun p => hF _

theorem wins {s T o c W} (h : Rel E H k pk lbl s T o c) (w : Thr.WinsMid pk H ⟨E.corrupt, s.sessions, s.signed⟩ s.votes W) :
    Thr.WinsCore pk H c W := by
  have up {sid mu} : (∃ msg, (sid, msg, mu) ∈ c.released) → ∃ r ∈ G.complete E.corrupt s.votes, r.sid = sid ∧ r.mu = mu :=
    fun ⟨_, m⟩ => h.votes ▸ (h.released _ m).2
  refine ⟨fun e he => (h.released e he).1, fun sid a b ha hb => w.1 sid a b (up ha) (up hb), fun L hL => w.2 L fun x hx => ?_⟩
  rcases hL x hx with m | ⟨sid, e, he, r, f⟩
  · exact .inl (h.signed ▸ m)
  rcases h.sessions sid with ⟨-, -, e3⟩ | ⟨pre, x, y, z, e1, -, e3, -⟩ <;> rw [e3] at he <;> cases he
  exact .inr ⟨sid, (pre, x), e1, up r, f⟩

end Out

open Out in
theorem outerHop (hc : E.corrupt.length < G.t) (hn : G.n < 2 ^ G.C.P.lam) (hs : ∀ sid, (E.code sid).Safe) : OuterHop E := by
  intro α H k pk lbl share A W
  obtain ⟨v, hz⟩ := exists_van E hc hn
  have step (q) : Step E H k pk lbl share q := by
    cases q with
    | ro q => exact fun s T o c h F F' hF => hF (H q) s T o c h
    | sign => exact step_sign E H k pk lbl share _ _
    | check => exact step_check E H k pk lbl share _ _
    | presign => exact step_presign E H k pk lbl share hz _ _ _
    | round1 => exact step_round1 E H k pk lbl share hz (Nat.zero_lt_of_lt hc) hn _ _ _ _ _
    | round2 => exact step_round2 E H k pk lbl share hs _ _ _ _ _
  rw [ex_withRandom]
  suffices ∀ s T o c, Rel E H k pk lbl s T o c →
      X (S := PrfSig G) H idealPrf (A.simulate (oracles1 E k pk lbl share) s) T
        (fun r _ => ind (Thr.WinsMid pk H ⟨E.corrupt, r.2.sessions, r.2.signed⟩ r.2.votes (W r.1))) ≤
      X (S := TicketApi G) H (office E k pk) (A.simulate (outer E pk share) o) c fun r c => ind (Thr.WinsCore pk H c (W r.1)) from
    this {} ([], []) {} {} ⟨rfl, rfl, rfl, fun _ => .inl ⟨rfl, rfl, rfl⟩, nofun, ⟨nofun, nofun⟩, nofun⟩
  induction A with
  | pure a => exact fun s T o c h => ind_mono (wins E H k pk lbl h)
  | unif n f ih => intro s T o c h; simp only [simulate_unif, X_unif]; exact avg_mono fun i => ih i s T o c h
  | query q f ih => intro s T o c h; simp only [simulate_query, X_bind]; exact step q s T o c h _ _ ih

end Faest.Static
