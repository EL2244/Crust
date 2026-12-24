import Graupel.Reshare.Refused.Witness.Spec
import Graupel.Reshare.Refused.Proof.Foretold
import Graupel.Witness.Resharing.Claims
import Common.Threshold.Proof.Idle
/-! # Proofs of the witness and the control -/
noncomputable section
namespace Graupel.Reshare.Refused.Witness
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused.Proof
open Common.Hop (leaves_bind leaves_true)
open Common.Threshold.Witness (leaves_mono)
open _root_.Graupel.Reshare.Control (breaker)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C B B' : Finset (Seat L)} {i : Seat L}

theorem agreed {w : Log (scheme F)} {new aux} (b : Beside C B i) (s : w.Started i 0 (.reshare (home w.pub) new aux))
    (bad : ∀ j ∈ C, w.Corrupt j) : (model F).Agreed w true (home w.pub) new := by
  refine ⟨aux, ?_⟩
  rw [if_pos rfl]
  show L.t 0 ≤ _
  refine (b.2.2.2.symm.trans (card_insert_of_notMem fun m => b.2.1 (b.1 m)).symm).le.trans <| card_le_card fun j hj =>
    mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, b.2.2.1 j hj⟩, ?_⟩
  rcases mem_insert.1 hj with rfl | c
  · exact .inl ⟨j, rfl, 0, s⟩
  · exact .inr fun a => a.2 ⟨j, rfl, bad j (b.1 c), fun b => b.1⟩
theorem allowed (pub h new aux) : (model F).allows ⟨pub, C.toList.map .corrupt⟩ i 0 (.inl (.reshare h new aux)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [blocks, Log.add, List.map_map, Function.comp_def]
  · have : attempts (F := F) (Log.add ⟨pub, C.toList.map .corrupt⟩ (.step i 0 (.inl (.reshare h new aux)) (Sum.inr Reply.refused) [])) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun _ ⟨j, r, q, I, ⟨o, n, m⟩, _⟩ => ?_
      rcases List.mem_cons.1 m with m | m
      · cases m
      · obtain ⟨_, -, b⟩ := List.mem_map.1 m; cases b
    exact (congrArg Set.ncard this).trans_le (by simp)
  · simp [requests, Log.add, List.map_map, Function.comp_def]
theorem grows (x) (g : Config (scheme F)) :
    Leaves (fun r => r.2.log.pub = g.log.pub ∧ ∀ e ∈ g.log.events, e ∈ r.2.log.events) ((model F).answer x g) := by
  cases x with
  | oracle z => exact fun _ => ⟨rfl, fun _ a => a⟩
  | step j r x =>
    rw [answer_step]; split_ifs
    · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ⟨rfl, fun _ a => List.mem_cons_of_mem _ a⟩
    · exact ⟨rfl, fun _ a => a⟩
  | corrupt j =>
    unfold Model.answer; dsimp only; split_ifs with c
    · exact c.1.elim
    · exact ⟨rfl, fun _ a => a⟩
  | ideal c x => exact x.elim
variable (C i) in
/-- The command was logged with a reply that meets N. -/
def Sent (N : (scheme F).Out × List (Note (types L kem.EK)) → Prop) (pub : (types L kem.EK).Pub) (t : Command (types L kem.EK))
    (g : Config (scheme F)) : Prop :=
  g.log.pub = pub ∧ (∃ o n, .step i 0 (.inl t) o n ∈ g.log.events ∧ N (o, n)) ∧ ∀ j ∈ C, g.log.Corrupt j
theorem Sent.stays {N pub t} (x) (g : Config (scheme F)) (s : Sent C i N pub t g) :
    Leaves (fun y => Sent C i N pub t y.2) ((model F).answer x g) := by
  obtain ⟨e, ⟨o, n, m, u⟩, c⟩ := s
  exact leaves_mono _ (grows x g) fun y ⟨e', k⟩ => ⟨e'.trans e, ⟨o, n, k _ m, u⟩, fun j a => k _ (c j a)⟩
theorem honest_start (hi : i ∉ C) (pub) : ¬ (⟨pub, C.toList.map .corrupt⟩ : Log (scheme F)).Corrupt i := fun m => by
  obtain ⟨j, a, b⟩ := List.mem_map.1 m
  cases b; exact hi (Finset.mem_toList.1 a)
theorem sent_first (hi : i ∉ C) {N pub state shared h new aux}
    (u : ∀ c, Leaves (fun r => N r.1.1) (Config.step (S := scheme F) ⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩ i 0 (.inl (.reshare h new aux)) c)) :
    Leaves (fun y => Sent C i N pub (.reshare h new aux) y.2)
      ((model F).answer (.step i 0 (.inl (.reshare h new aux))) ⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩) := by
  rw [answer_step, if_pos ⟨honest_start hi pub, allowed .., fun _ t ⟨o, n, m⟩ => by obtain ⟨_, -, b⟩ := List.mem_map.1 m; cases b⟩]
  exact leaves_bind (leaves_true _) fun c _ => leaves_bind (u c) fun y a => ⟨rfl, ⟨_, _, List.mem_cons_self .., a⟩,
    fun j c => List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, Finset.mem_toList.2 c, rfl⟩)⟩
theorem forged_needs (P) (f) (g : Config (scheme F)) (h : ¬ (model F).Protects g.log true f.origin) :
    Leaves (fun v => ¬ v) ((model F).forged 4 P f g) :=
  leaves_bind (P := fun v => ¬ v) (leaves_bind (leaves_true _) fun _ _ a => h a.2) fun _ a b => a b.1
attribute [local irreducible] Model.answer rings dealt Prog.via Named Sent in
theorem ends_sent {N} {new : _ → Committee (types L kem.EK)} {aux : _ → (types L kem.EK).Aux} (A : Adversary F)
    (first : ∀ pub state shared, Named (F := F) (dealtName F) ⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩ →
      Leaves (fun y => Sent C i N pub (.reshare (home pub) (new pub) (aux pub)) y.2) ((model F).answer
        (.step i 0 (.inl (.reshare (home pub) (new pub) (aux pub)))) ⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩)) :
    Leaves (fun z => ∃ pub, z.1.origin = home pub ∧ Sent C i N pub (.reshare (home pub) (new pub) (aux pub)) z.2)
      ((model F).play C (after F i (fun p => .reshare (home p) (new p) (aux p)) A)) := by
  unfold Model.play
  refine leaves_bind (named_setup C) fun d nm => ?_
  refine leaves_bind (p := (model F).answer _ _) (first d.1 d.2.1 d.2.2 nm) fun y s => ?_
  suffices key : ∀ p : Prog (Move (scheme F)) Move.Reply (Forgery (types L kem.EK)),
      Leaves (fun z => ∃ pub, z.1.origin = home pub ∧ Sent C i N pub (.reshare (home pub) (new pub) (aux pub)) z.2)
      ((p.bind fun f => .ret { f with origin := home d.1 }).serve (model F).answer y.2) from key _
  exact fun p => leaves_mono _ (Witness.Idle.lv_serve (P := fun f : Forgery (types L kem.EK) => f.origin = home d.1) _
    (model F).answer Sent.stays (p.bind fun f => .ret { f with origin := home d.1 }) y.2
    (leaves_bind (p := p) (leaves_true _) fun _ _ => rfl) s) fun z a => ⟨d.1, a⟩
attribute [local irreducible] Model.play Model.forged in
theorem spoilt (b : Beside C B i) (moment) (A : Adversary F) : Reshare.forge F moment C (after F i away A) = 0 := by
  unfold Reshare.forge Model.adv goal Model.game
  apply Witness.Idle.pr_zero
  refine leaves_bind (ends_sent (N := fun _ => True) A fun _ _ _ _ => sent_first b.2.1 fun _ => leaves_true _)
    fun y ⟨pub, o, e, ⟨o', n, m, _⟩, c⟩ => forged_needs _ _ _ fun p => ?_
  subst e
  rw [o] at p
  exact Nat.not_lt_zero _ (p.2 ⟨_, ⟨0, ∅, 0⟩⟩ (.next .first (agreed b ⟨o', n, m⟩ c)))
theorem willing_start (pub) {r : L.Place} {S : Finset Party} (i0 : i.1 = 0) (iS : i.2 ∈ S)
    (adm : (∀ j ∈ S, j.val < L.n 0) ∧ L.t 0 ≤ #S ∧ 0 < r) : Willing (F := F) (dealtName F pub.1)
      ⟨pub, C.toList.map .corrupt⟩ i (home pub) (committee r) (.inr (S, dealtName F pub.1)) := by
  have e : request (kem := kem) (home pub) (committee r) S (dealtName F pub.1) = ⟨0, dealtName F pub.1, S, r⟩ := by
    simp [request, home, committee]
  unfold Willing
  dsimp only
  rw [e, shown_start]
  exact ⟨⟨rfl, rfl⟩, adm, .inl ⟨i0, iS, if_pos i0⟩⟩
attribute [local irreducible] Model.play Model.forged in
theorem stays : Stays := fun E L kem F C B B' i r S moment A b iS inS many later sub inside unfit => by
  unfold forge Model.adv goal Model.game
  apply Witness.Idle.pr_zero
  refine leaves_bind (ends_sent (N := (· ≠ (Sum.inr Reply.refused, []))) A fun pub _ _ nm => sent_first b.2.1 fun u =>
      (Named.foretold _ nm).accepts i 0 _ _ _ u (honest_start b.2.1 pub) fun t =>
        t (willing_start pub (b.2.2.1 i (mem_insert_self ..)).1 iS ⟨inS, many, later⟩))
    fun y ⟨pub, o, e, ⟨o', n, m, u⟩, c⟩ => forged_needs _ _ _ fun p => ?_
  subst e
  rw [o] at p
  have bad (j) (a : j ∈ C) : (y.2.log.heeded (Sum.inr Reply.refused)).Corrupt j := (mem_heeded.2 ⟨c j a, id⟩ :)
  have := p.2 ⟨_, committee r⟩ (.next .first (agreed (w := y.2.log.heeded _) b
    ⟨o', n, mem_heeded.2 ⟨m, fun e => u (Prod.ext e.1 e.2)⟩⟩ bad))
  refine this.not_ge (unfit.trans (card_le_card fun j hj => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, inside j hj⟩, ?_⟩))
  exact fun a => a.2 ⟨j, rfl, bad j (sub hj), fun b => b.1⟩
theorem sieved (pos : ∀ r, 0 < L.t r) (msg y) : ((model F).sieve (refusal F) C).run (after F i away fun y => breaker F y.1.1.pk msg) y =
    breaker F y.1.1.pk msg := by
  have told (w : Log (scheme F)) : (refusal F).Told w i 0 (.inl (away y.1)) := fun a =>
    (pos _).ne (congrArg Committee.T a.1.2)
  obtain ⟨v, e⟩ : ∃ v, host (model F) (refusal F) (.step i 0 (.inl (away y.1))) ⟨y.1, C.toList.map .corrupt⟩ = pure v := by
    simp only [host, Model.sieve, told, if_true]
    split_ifs <;> exact ⟨_, rfl⟩
  rw [run_eq]
  show Prod.fst <$> (host _ _ _ _ >>= _) = _
  rw [e]
  rfl
attribute [local irreducible] Model.adv Reshare.forge in
theorem won : Won := fun E L kem F C moment S r fits a b c d e msg i =>
  ⟨((exact _ _ _ _ _ (model F) (refusal F) C (foretold E L kem F C) _ _ _).trans
      (congrArg ((model F).adv _ C _) (funext (sieved (fun r => (fits.2 r).1) msg)))).trans
    (by have := (Control.won E L kem F C moment S r fits a b c d e msg).1; unfold Reshare.forge at this; exact this),
    fun _ u => spoilt u moment _⟩
theorem met : Met := by
  refine ⟨⟨⟨(card_le_one.2 fun a ha b hb => ?_).trans_lt (by decide), fun _ => by simp⟩, by simp [Beside]⟩, fun E kem F moment A =>
    stays E pair kem F _ {(0, 2)} {(1, 0), (1, 1)} _ _ _ moment A (by simp [Beside]) (by simp) (by simp) (by simp) (by decide)
      (by intro j; simp; tauto) (by simp) (by simp)⟩
  obtain ⟨_, -, u⟩ := (mem_filter.1 ha).2; obtain ⟨_, -, v⟩ := (mem_filter.1 hb).2
  exact (congrArg (·.2) (mem_singleton.1 u)).trans (congrArg (·.2) (mem_singleton.1 v)).symm
end Graupel.Reshare.Refused.Witness
