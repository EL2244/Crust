import Refine.MoulinSealedBound.Inner.Stands
open Common MoulinMajority
/-! # The two programs, from round 2 to the check -/
noncomputable section
namespace Refine.Moulin.Shut
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Moulin.Prep
variable {G : Setup} {X : Tables} {CA : engine.Engine → Here G → ℕ → CheckRest G → Prop} {t : MoulinMajority.Task G} {key : KeyInfo}
  {H H' : Here G} {x : Cut G} {common : Bytes} {e : prepare.Early} {d : wire.Landed} {k : EarlyRest G}

theorem Goes.imp {P : Type} {A B : P → Here G → EarlyRest G → Prop} {out f r} (i : ∀ p H k, A p H k → B p H k) (h : Goes X .live A out H f r) :
    Goes X .live B out H f r := by
  cases f with
  | send s k =>
    simp only [Goes] at h ⊢
    split_ifs at h ⊢
    · exact h
    · obtain ⟨m, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
      exact ⟨m, a1, a2, a3, a4, a5, a6, a7, i _ _ _ a8⟩
  | ask x => exact nomatch x
  | _ => exact h
theorem Runs.bound {p} (h : Runs CA t p H k) : H.l.task = t ∧ H.l.n < lockAt t := by
  obtain ⟨q, -, z, a⟩ | ⟨q, -, z, a⟩ := h
  · exact ⟨a.1, by rw [lockAt, if_pos z]; cases a.2 <;> omega⟩
  · exact ⟨a.task, by rw [lockAt, if_neg z]; exact a.bound⟩
theorem plain_step (hC : Checks X .live CA) {K} (hp : Plain.IsPlain t K) {p} (h : Plain.At .live CA K t p H k) (hl : LandedIs .live H.l d x common)
    (hT : Took X H x common H') (he : EarlyIs X .live e H') : plain.Plain.step (X := X.ext) p e d ⦃
      Goes X .live (Plain.At .live CA K t) plain.Plain.impl.outputs H' (k (H.landingAt X x common).r (H.landingAt X x common).lst) ⦄ := by
  obtain ⟨ht, h⟩ := h
  subst ht
  rw [← hT.t] at hp
  cases h with
  | first hn h hb => rw [← hT.party, ← hT.t]; exact Plain.deal_step hp hT he hn (hT.t ▸ h) hb
  | dealt hn h ho hb => rw [← hT.party, ← hT.t]; exact Plain.square_step hp hT he hn hl (hT.t ▸ h) ho hb
  | squared hn h hb => rw [← hT.party, ← hT.t]; exact Plain.sign_step hp hT he hn hl (by rw [hT.t, hT.party]; exact h) hb _
  | shows s D a seen hs hn h =>
    rw [← hT.party, ← hT.t, ← (h.took hp hT he hn).1]
    rcases (by omega : s ≤ 5 ∨ s = 6) with c | rfl
    · exact Plain.show_step hp hT he hl c hn h _
    · exact Plain.keep_step hp hT he hC hl hn h _
  | checks j kc out hj hn h ho =>
    rw [← (Plain.reply_took hT he.early.2.2.2).1 3 (by omega) (by omega), ← hT.t]
    exact Plain.check_step hp hT he hC hl hj hn h ho
/-- A step past the first. -/
theorem runs_step (hC : Checks X .live CA) (T : Sound t) (hb : IsBatch t key) {p} (h : Runs CA t p H k) (hl : LandedIs .live H.l d x common)
    (hT : Took X H x common H') (he : EarlyIs X .live e H') : (either X).step p e d ⦃
      Goes X .live (Runs CA t) (either X).outputs H' (k (H.landingAt X x common).r (H.landingAt X x common).lst) ⦄ := by
  obtain ⟨S, K, et⟩ := hb
  obtain ⟨q, rfl, z, a⟩ | ⟨q, rfl, z, a⟩ := h
  · exact spec_bind (plain_step hC (Plain.isPlain T et z) a hl hT he) fun ⟨r, q'⟩ h => (spec_ok _).2
      (Goes.imp (fun p H k ⟨q, e, a⟩ => .inl ⟨q, e, z, a⟩) (Goes.lift .Plain (fun _ => rfl) h))
  · exact spec_bind ((Packed.programs X .live t z).step q H k e d x common H' a hl hT he) fun ⟨r, q'⟩ h => (spec_ok _).2
      (Goes.imp (fun p H k ⟨q, e, a⟩ => .inr ⟨q, e, z, a⟩) (Goes.lift .Packed (fun _ => rfl) h))
open Plain in
theorem plain_first {K} (hp : IsPlain H'.l.task K) (he : EarlyIs X .live e H') (n1 : H'.l.n = 1) {p : plain.Plain}
    (h : Undealt p.engine H'.l.task.plan) (hb : p.outputs.attempts.val = []) :
    plain.Plain.step (X := X.ext) p e d ⦃ Goes X .live (At .live CA K H'.l.task) plain.Plain.impl.outputs H' (afterFirst H'.l.task H'.l.party) ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := sent_l H' (s := dealSent H'.l.task H'.l.party) rfl
  have fl : H'.l.fields = [.deal false, .deal true, .octets H'.l.task.partyList, .word 64] := by rw [fields_at he, hp.rounds, n1]; rfl
  unfold plain.Plain.step
  simp only [round_at he, n1, Nat.reduceAdd]
  refine spec_bind (engine_deal he.ch (fun _ => he.named (by omega)) hp.small h) fun ⟨m, e1⟩ ⟨h1, ⟨o0, o1, eo, q0, q1⟩, h3⟩ => (spec_ok _).2 ?_
  rw [afterFirst_eq _ _ hp.k hp.new]
  refine goes_send rfl ?_ rfl (not_last he hp (by omega) rfl) (fun _ => back_of_quiet X rfl) (by simp [fl, isTagged])
    ⟨a1, .dealt (a3.trans n1) h1 ⟨o0, o1, eo, q0.congr a1 a2 rfl, q1.congr a1 a2 rfl⟩ hb⟩
  rw [programFields, if_pos n1, fl]; exact h3 _ _ a1 a2 a4 rfl
open Packed MoulinMajority.Packed in
theorem deal_first {γ o} {p : packed.Packed} (E : EarlyIs X .live e H') (n : H'.l.n = 1) (later : Later H' γ o)
    (S : State H'.l.task H'.l.party γ o .live 0 p) : packed.Packed.deal (X := X.ext) p e.ch ⦃ Sends X .live 2 H' γ o ⦄ := by
  have h := S.all.layout
  have c : Role.live ≠ .follower := nofun
  unfold packed.Packed.deal
  simp only [empty_eq, bind_tc_ok]
  refine spec_bind E.ch.is_party fun b hb => ?_
  refine spec_bind (Pₘ := fun z : packed.Packed × alloc.vec.Vec U8 => State H'.l.task H'.l.party γ o .live 1 z.1 ∧ (Role.live ≠ .follower →
    bytes z.2.val = (packing H'.l.task H'.l.party 2 (dealBody H'.l.task H'.l.party o)).flatMap fun x => MoulinMajority.pack [x.1] x.2)) ?_ fun ⟨p', y⟩ ⟨S', hy⟩ => ?_
  · rw [if_pos (by simp [hb])]
    refine spec_bind (Packed.send_spec E.ch c (E.named (by omega)) h (later.keys (by omega))) fun ⟨z0, z1, z2, z3, z4⟩ ⟨y0, y1, y2, y3⟩ =>
      (spec_ok _).2 ⟨?_, fun _ => y0⟩
    have P := S.plain c
    refine ⟨⟨h, by omega, fun _ => S.all.fresh (by omega), by omega, by omega, fun _ => S.all.parts (by omega), fun _ => S.all.folded (by omega)⟩,
      fun a => absurd a c, fun _ => ⟨fun _ => y1, fun _ _ => y2, by omega, fun _ => ?_, by omega, by omega, by omega, by omega,
        fun _ => P.unmixed (by omega), by omega, by omega, by omega, by omega, by omega, by omega⟩, fun _ k => ?_, fun k => ?_⟩
    · refine (P.given (by omega)).cast ?_
      simp [place, Finset.sum_range_succ, gives_false]
    · have K := S.held c k
      rw [if_pos k] at y3
      exact ⟨fun _ => y3, by omega, by omega, by omega, fun _ => K.before (by omega), by omega, by omega, by omega, by omega,
        fun _ => K.untied (by omega), by omega, by omega, by omega, by omega, by omega, by omega⟩
    · have U := S.helper k
      rw [if_neg k] at y3
      exact ⟨y3.1, y3.2, U.nonces, U.tied, U.correlations, U.second⟩
  refine spec_bind (S'.all.layout.field_spec E.ch.group 2#usize (by simp) (by simp) (L := (H'.sent' (Packed.sentAt H'.l.task γ H'.l.party 2)).l) rfl) fun c hc =>
    spec_bind (single_spec c y) fun m ⟨m1, m2⟩ => (spec_ok _).2 ⟨fun _ _ => ?_, S'⟩
  rw [programFields, if_pos n, Plain.fields_at E, n, rounds_eq h.ok.packed]
  exact ⟨m1 ▸ .cons hc .nil, m2 ▸ .cons (fun a _ => hy a) .nil⟩
open Packed MoulinMajority.Packed in
theorem packed_first {p : packed.Packed} (hk : H'.l.task.slots ≠ 0) (E : EarlyIs X .live e H') (n : H'.l.n = 1)
    (S : ∀ γ o, State H'.l.task H'.l.party γ o .live 0 p) : packed.Packed.step (X := X.ext) p e d ⦃
      Goes X .live (Packed.At .live H'.l.task) packed.Packed.impl.outputs H' (afterFirst H'.l.task H'.l.party) ⦄ := by
  have ok : Packed.Ok H'.l.task := ⟨E.ch.group.sound.setup, E.ch.group.sound.task, hk⟩
  have hr : e.ch.round.val = 2 := by have := Plain.round_at E; omega
  have f (γ : ℕ → Broadcast G) : (H'.l.task.plan.party H'.l.task H'.l.party).after (Frame.heardTo γ 0) = .send {} fun _ _ => afterFirst H'.l.task H'.l.party := by
    rw [member_eq]; rfl
  unfold packed.Packed.step
  simp only [hr]
  refine spec_bind (spec_all (A := fun y : (ℕ → Broadcast G) × PartyState G => Later H' y.1 y.2) (a₀ := (H'.reply, H'.own)) (Later.self H')
    (P := fun y z => Sends X .live 2 H' y.1 y.2 z) fun y hy => deal_first E n hy (S _ _)) fun ⟨q, s⟩ hz => (spec_ok _).2 ?_
  have F := flow_step ok (show 0 < 17 by omega) (f H'.reply)
  rw [if_pos (test_other (by omega))] at F
  obtain ⟨e1, k', e2, e3⟩ := F
  have P := hz (H'.reply, H'.own) (Later.self H')
  obtain ⟨p1, p2⟩ := sent_plain (t := H'.l.task) (γ := H'.reply) (i := H'.l.party) (n := 2) (by omega) (by omega)
  have h0 := E.early.2.1
  rw [show afterFirst H'.l.task H'.l.party = _ from e1, e2, Goes, if_neg (by rw [p1]; simp)]
  refine ⟨q, rfl, p1, P.1 rfl rfl, p2, not_last ok.packed h0 (by omega) (by omega) _ p1, fun _ => ?_, ?_, ?_⟩
  · have := reads_back (X := X) (γ := H'.reply) E.ch.group.sound ok.packed h0 (by omega) (by omega); rwa [n] at this
  · have := echoes (γ := H'.reply) ok.packed h0 (by omega) (by omega); rwa [n] at this
  · refine ⟨rfl, show H'.l.n < 17 by omega, fun _ => p2, ⟨Packed.sentAt H'.l.task H'.reply H'.l.party 2, ?_⟩, fun γ o y => ?_⟩
    · show PartySteps.after _ (Frame.heardTo H'.reply H'.l.n) = _; rw [n]; exact e3
    · show State _ H'.l.party γ o .live H'.l.n s; rw [n]; exact (hz (γ, o) y.sent).2
/-- The first step, which reads the channel alone. -/
theorem runs_first (hb : IsBatch H'.l.task key) {p} (h : ∀ H₀ : Here G, H₀.l.task = H'.l.task → H₀.l.n = 0 → H₀.handed = 0 →
      Runs CA H'.l.task p H₀ fun _ _ => afterFirst H'.l.task H₀.l.party) (he : EarlyIs X .live e H') (n1 : H'.l.n = 1) :
    (either X).step p e d ⦃ Goes X .live (Runs CA H'.l.task) (either X).outputs H' (afterFirst H'.l.task H'.l.party) ⦄ := by
  obtain ⟨S, K, et⟩ := hb
  obtain ⟨q, rfl, z, a⟩ | ⟨q, rfl, z, a⟩ := h { H' with l := { H'.l with n := 0 }, handed := 0 } rfl rfl rfl
  · have b := a.2
    generalize ek : (fun (_ : Broadcast G) (_ : Party G → Vals) => afterFirst H'.l.task H'.l.party) = k0 at b
    have : Undealt q.engine H'.l.task.plan ∧ q.outputs.attempts.val = [] := by
      cases b with
      | first _ h hb => exact ⟨h, hb⟩
      | dealt hn => cases hn
      | squared hn => cases hn
      | shows s _ _ _ _ hn => exact absurd hn (by show ¬ 0 = 3 + s; omega)
      | checks j _ _ _ hn => exact absurd hn (by show ¬ 0 = 9 + j; omega)
    exact spec_bind (plain_first (CA := CA) (Plain.isPlain he.ch.group.sound et z) he n1 this.1 this.2) fun ⟨r, q'⟩ h => (spec_ok _).2
      (Goes.imp (fun p H k ⟨q, e, a⟩ => .inl ⟨q, e, z, a⟩) (Goes.lift .Plain (fun _ => rfl) h))
  · refine spec_bind (packed_first z he n1 fun γ o => a.state γ o ⟨fun _ a b => absurd (a.trans b) (by simp), fun c => absurd rfl c,
      fun c => absurd c (by simp), fun b y c => absurd c ?_⟩) fun ⟨r, q'⟩ h => (spec_ok _).2
      (Goes.imp (fun p H k ⟨q, e, a⟩ => .inr ⟨q, e, z, a⟩) (Goes.lift .Packed (fun _ => rfl) h))
    show ¬ y < MoulinMajority.Packed.place H'.l.task b (0 + 1)
    simp [MoulinMajority.Packed.place, MoulinMajority.Packed.gives]
end Refine.Moulin.Shut
