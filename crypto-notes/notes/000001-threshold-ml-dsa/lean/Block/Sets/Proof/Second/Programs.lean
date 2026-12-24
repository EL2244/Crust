import Block.Proof.Second.Programs
import Block.Sets.Statement
import Block.Sets.Proof.Second.Calls
/-! # All calls, and programs of calls -/
noncomputable section
namespace Block.Sets.Middle.OnCore
open Block.Middle Block.Middle.OnCore
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open _root_.Block.Core (Secrets Public KeyingStage BatchStage TryStage)
open MoulinTracked.Signer (noise lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]
variable {g : Table} {bad : ℕ → Prop} {Q : Caps} {J : Joint} {s : Said} {α : Type}

theorem agree_passes (hQ : Q.names = 1) (F : J.Inv g bad Q s) (c) (a : rounds.At) :
    Agree (onCore g Q J ((shadow Q).ideal bad c (.inl (.inr (.inl (.passes a)))) J.sh))
      (fixed g ((middle g Q).ideal bad c (.inl (.inr (.inl (.passes a)))) J.mid)) (Good g bad Q s J c (.inr (.inl (.passes a)))) := by
  by_cases h : ∀ i ∈ c, bad i
  · refine .pure (a := False) (J' := J) ?_ ?_ ⟨F, .refl c, rfl, False.elim⟩
    · simp only [onCore, Joint.sh]; erw [if_pos h]; exact PMF.pure_map ..
    · exact congrArg PMF.pure (if_neg fun q => q.1 h)
  obtain ⟨n', p', run, af, asked⟩ := F.checks hQ a
  by_cases ok : J.B.leave (c.getD 0) = some a ∧ ∃ x ∈ check g bad J.u J.b J.B a, ∀ j ∈ honest bad a.2, ∃ σ ∈ J.B.counted a j, σ + x = 0
  · let B' : Board rounds := { J.B with heads := J.B.heads ++ [.passes a] }
    obtain ⟨i1, i2⟩ := af.inv.surface (B' := B') ⟨rfl, rfl, rfl, rfl⟩ c
    refine .pure (a := True) (J' := ⟨J.b, n', B', p', J.u⟩) ?_ ?_ ⟨i1, (af.grows c).trans i2, rfl, fun _ e nm => i2.passed _ ?_⟩
    · simp only [onCore, Joint.sh]; erw [if_neg h, srv_bind, run, PMF.pure_bind, srv_pure, if_pos ok]; exact PMF.pure_map ..
    · exact congrArg PMF.pure (if_pos ⟨h, ok⟩)
    · obtain ⟨x, hx, all⟩ := ok.2
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hx
      have kn : Memo.Known J.b a := ⟨e, nm⟩
      obtain ⟨a, S⟩ := a
      obtain rfl : S = a.task.S := congrArg Prod.snd e
      have cm : (J.B.check bad a.at).isSome := by rw [show J.B.check bad a.at = _ from hv]; rfl
      have m := Task.Fit.honest (F.started.fit _ _ nm)
      obtain ⟨σ, h1, h2⟩ := all _ m
      refine ⟨⟨(F.board.vowed _ _ (F.board.vowed_of cm m)).2.1.1, cm, asked kn cm⟩, ?_⟩
      show (J.B.counted a.at _).getD 0 + (J.B.check bad a.at).getD 0 + _ = 0
      rw [show J.B.counted a.at _ = _ from h1, show J.B.check bad a.at = _ from hv, Option.getD, Option.getD, add_assoc, ← h2, if_pos kn]
  · refine .pure (a := False) (J' := ⟨J.b, n', J.B, p', J.u⟩) ?_ ?_ ⟨af.inv, af.grows c, rfl, False.elim⟩
    · simp only [onCore, Joint.sh]; erw [if_neg h, srv_bind, run, PMF.pure_bind, srv_pure, if_neg ok]; exact PMF.pure_map ..
    · exact congrArg PMF.pure (if_neg fun q => ok q.2)

theorem agree_act (F : J.Inv g bad Q s) (c) (y : Act rounds Val Moulin.F) (legal : ∀ i ∈ c, bad i ∨ J.May g bad s i y)
    (post : ∀ i, Post (Q := Q) g bad J c (.inr (.inl y)) (J.B.act bad i y).1 { J with B := (J.B.act bad i y).2 })
    (idle : Post (Q := Q) g bad J c (.inr (.inl y)) (Act.idle (τ := τ) y) J) :
    let r := if ∀ i ∈ c, bad i then (Act.idle (τ := τ) y, J.B) else J.B.act bad (c.getD 0) y
    Good g bad Q s J c (.inr (.inl y)) r.1 { J with B := r.2 } := by
  intro r
  by_cases h : ∀ i ∈ c, bad i
  · simp only [r, if_pos h]; exact ⟨F, .refl c, idle⟩
  · simp only [r, if_neg h]
    obtain ⟨i, rfl, hon⟩ : ∃ i, c = some i ∧ ¬ bad i := by simpa using h
    obtain ⟨a, b⟩ := F.act hon y ((legal i rfl).resolve_left hon)
    exact ⟨a, b, post i⟩

theorem agree (hQ : Q.names = 1) (F : J.Inv g bad Q s) (c) (y : (scheme Q).Ask) (legal : Legal g bad s J c y) :
    Agree (onCore g Q J ((shadow Q).ideal bad c (.inl y) J.sh)) (fixed g ((middle g Q).ideal bad c (.inl y) J.mid)) (Good g bad Q s J c y) := by
  have act (y : Act rounds Val Moulin.F) (np : ∀ a, y ≠ .passes a) (legal : ∀ i ∈ c, bad i ∨ J.May g bad s i y)
      (post : ∀ i, Post (Q := Q) g bad J c (.inr (.inl y)) (J.B.act bad i y).1 { J with B := (J.B.act bad i y).2 })
      (idle : Post (Q := Q) g bad J c (.inr (.inl y)) (Act.idle (τ := τ) y) J) :
      Agree (onCore g Q J ((shadow Q).ideal bad c (.inl (.inr (.inl y))) J.sh)) (fixed g ((middle g Q).ideal bad c (.inl (.inr (.inl y))) J.mid))
        (Good g bad Q s J c (.inr (.inl y))) := by
    refine .pure ?_ ?_ (agree_act F c y legal post idle)
    all_goals
      cases y <;> first | exact absurd rfl (np _) | skip
      all_goals simp only [onCore, Joint.sh, Joint.mid]; split_ifs <;> first | rfl | exact PMF.pure_map ..
  rcases y with (⟨sid, t, N⟩ | ⟨sid, t, new⟩ | sid | sid) | y | y
  · obtain ⟨a, b⟩ := F.name sid t N c
    exact .pure (a := ()) (by cases c <;> exact PMF.pure_map ..) (by cases c <;> rfl) ⟨a, b, rfl⟩
  · exact agree_fetch F c sid t new legal
  · exact agree_join F c sid legal
  · exact agree_coin F c sid
  · cases y with
    | passes a => exact agree_passes hQ F c a
    | send a x =>
      refine act _ nofun legal (fun i a' j h => ?_) fun _ _ => .inr
      simp only [Board.act] at h
      split_ifs at h
      exacts [(put_some h).imp_left And.left, .inr h]
    | commit a δ => exact act _ nofun legal (fun _ => rfl) rfl
    | follow n => exact act _ nofun legal (fun _ => rfl) rfl
    | release a =>
      refine act _ nofun legal (fun i => ?_) rfl
      show (J.B.act bad i (.release a)).2.sent = _
      simp only [Board.act]; split; exacts [by split_ifs <;> rfl, rfl]
  · cases y with
    | sum a =>
      obtain ⟨n', p', run, af⟩ := F.sum a
      refine .pure (J' := ⟨J.b, n', J.B, p', J.u⟩) ?_ rfl ⟨af.inv, af.grows c, rfl⟩
      simp only [onCore, Joint.sh, srv_map, run, PMF.pure_map]; rfl
    | check a =>
      obtain ⟨n', p', run, af, -⟩ := F.checks hQ a
      refine .pure (J' := ⟨J.b, n', J.B, p', J.u⟩) ?_ rfl ⟨af.inv, af.grows c, rfl⟩
      simp only [onCore, Joint.sh, srv_map, run, PMF.pure_map]; rfl
    | heads =>
      obtain ⟨a, b⟩ := F.surface (B' := (J.B.look bad .heads).2) ⟨rfl, rfl, rfl, rfl⟩ c
      exact .pure (PMF.pure_map ..) rfl ⟨a, b, rfl⟩
    | offer i σ p =>
      obtain ⟨a, b⟩ := F.surface (B' := (J.B.look bad (.offer i σ p)).2) ⟨rfl, rfl, rfl, rfl⟩ c
      exact .pure (PMF.pure_map ..) rfl ⟨a, b, rfl⟩
/-- A list lacks the same on both sides, once the first check passed on its seed. -/
def Joint.Lists (g : Table) (bad : ℕ → Prop) (J : Joint) (sid : ℕ) (sd : LateSeed) : Prop :=
  ∃ t D x db, t.receivers.isSome ∧ J.Passed g bad ⟨sid, t, none, [.seed sd, .sums D x db]⟩
theorem Joint.Inv.lack (F : J.Inv g bad Q s) {sid sd} (h : J.Lists g bad sid sd) (j) : J.n.lack bad J.b sid j = truthList g bad J.u J.b sid sd j := by
  obtain ⟨t, D, x, db, r, q⟩ := h
  rcases (F.keyed _ _ q.1.1 r).stage with c | ⟨_, _, _, _, c, m⟩
  · exact nomatch c.1.symm.trans q.1.2.2
  · cases F.place_eq q.1.1.1 c.1.1 q.1.2.1 c.2.1 rfl rfl
    rw [Memo.lack, (m.resolve_left (not_not.2 q.2)).1]; rfl

/-! ## A party's program -/
/-- Each call of the program may be made when it is made, and its result meets `P`. -/
def Safe (g : Table) (bad : ℕ → Prop) (Q : Caps) (s : Said) (i : ℕ) (P : α → Joint → Prop) : Party α → Joint → Prop
  | .ret a, J => P a J
  | .draw _ k, J => ∀ b, Safe g bad Q s i P (k b) J
  | .ask (.inl (.inl z)) k, J => Safe g bad Q s i P (k (g z)) J
  | .ask (.inl (.inr y)) k, J => Legal (Q := Q) g bad s J (some i) (.inl y) ∧
      ∀ r J', Good g bad Q s J (some i) (.inl y) r J' → Safe g bad Q s i P (k r) J'
  | .ask (.inr y) k, J => Legal (Q := Q) g bad s J (some i) (.inr (.inl y)) ∧
      ∀ r J', Good g bad Q s J (some i) (.inr (.inl y)) r J' → Safe g bad Q s i P (k r) J'
theorem Agree.bind {β : Type} {p p'} {P : α → Joint → Prop} {P' : β → Joint → Prop} (a : Agree p p' P) {k : α → Joint → PMF (β × Joint)}
    {k' : α → _ → PMF _} (h : ∀ x J', P x J' → Agree (k x J') (k' x J'.mid) P') :
    Agree (p.bind fun r => k r.1 r.2) (p'.bind fun r => k' r.1 r.2) P' := by
  refine ⟨?_, fun r hr => ?_⟩
  · rw [← a.1, PMF.bind_map, PMF.map_bind]
    refine PMF.ext fun x => tsum_congr fun r => ?_
    by_cases z : p r = 0
    · simp only [z, zero_mul]
    · exact congrArg (fun w : PMF _ => p r * w x) (h r.1 r.2 (a.2 r z)).1
  · obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact (h x.1 x.2 (a.2 x hx)).2 r hr
theorem onCore_bind {β : Type} (q : Cored (α × (Prep × Memo) × Board rounds)) (k : α × (Prep × Memo) × Board rounds → Cored (β × _)) :
    onCore g Q J (q >>= k) = (onCore g Q J q).bind fun r => onCore g Q r.2 (k (r.1, r.2.sh)) := by
  simp only [onCore, srv_bind, PMF.map_bind, PMF.bind_map]; rfl
/-- The calls of a party's program, in the two games. -/
def inShadow (Q : Caps) (p : Party α) : Prog (Core.Call ⊕ (shadow Q).Ask) (Two Core.Call.Reply (shadow Q).Ans) α :=
  (p.via (protocol Q).route).via fun | .inl z => .ask (.inl (.oracle z)) .ret | .inr y => .ask (.inr (.inl y)) .ret
def inMiddle (g : Table) (Q : Caps) (p : Party α) : Prog (Oracle ⊕ (middle g Q).Ask) (Two Oracle.Answer (middle g Q).Ans) α :=
  (p.via (protocol Q).route).via fun | .inl z => .ask (.inl z) .ret | .inr y => .ask (.inr (.inl y)) .ret
theorem Safe.agree (hQ : Q.names = 1) {i} {P : α → Joint → Prop} (p : Party α) : ∀ {J : Joint}, J.Inv g bad Q s → Safe g bad Q s i P p J →
    Agree (onCore g Q J ((inShadow Q p).serve ((shadow Q).link bad i) J.sh))
      (fixed g ((inMiddle g Q p).serve ((middle g Q).link bad i) J.mid)) fun a J' => J'.Inv g bad Q s ∧ J.Grows g bad (some i) J' ∧ P a J' := by
  induction p with
  | ret a => exact fun F h => .pure (PMF.pure_map ..) rfl ⟨F, .refl _, h⟩
  | draw d k ih =>
    intro J F h
    refine ⟨?_, fun r hr => ?_⟩
    · show PMF.map _ (PMF.map _ (d.bind _)) = d.bind _
      rw [PMF.map_bind, PMF.map_bind]; exact congrArg _ (funext fun b => (ih b F (h b)).1)
    · have e : onCore g Q J ((inShadow Q (.draw d k)).serve ((shadow Q).link bad i) J.sh) =
          d.bind fun b => onCore g Q J ((inShadow Q (k b)).serve ((shadow Q).link bad i) J.sh) := PMF.map_bind d _ _
      obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 (e ▸ hr)
      exact (ih b F (h b)).2 r hr
  | ask y k ih =>
    intro J F h
    have one (w : (scheme Q).Ask) (k : (scheme Q).Ans w → Party α) (legal : Legal g bad s J (some i) w)
        (ih : ∀ r J', Good g bad Q s J (some i) w r J' → Agree (onCore g Q J' ((inShadow Q (k r)).serve ((shadow Q).link bad i) J'.sh))
          (fixed g ((inMiddle g Q (k r)).serve ((middle g Q).link bad i) J'.mid))
          fun a J'' => J''.Inv g bad Q s ∧ J'.Grows g bad (some i) J'' ∧ P a J'') :
        Agree (onCore g Q J ((shadow Q).ideal bad (some i) (.inl w) J.sh >>= fun r => (inShadow Q (k r.1)).serve ((shadow Q).link bad i) r.2))
          (fixed g ((middle g Q).ideal bad (some i) (.inl w) J.mid >>= fun r => (inMiddle g Q (k r.1)).serve ((middle g Q).link bad i) r.2))
          fun a J' => J'.Inv g bad Q s ∧ J.Grows g bad (some i) J' ∧ P a J' := by
      rw [onCore_bind, fix_bind]
      exact (OnCore.agree hQ F (some i) w legal).bind
        (k' := fun r σ => fixed g ((inMiddle g Q (k r)).serve ((middle g Q).link bad i) σ)) fun r J' q =>
        (ih r J' q).mono fun a J'' w => ⟨w.1, q.2.1.trans w.2.1, w.2.2⟩
    rcases y with (z | y) | y
    · exact ih _ F h
    · exact one (.inl y) k h.1 fun r J' q => ih r q.1 (h.2 r J' q)
    · exact one (.inr (.inl y)) k h.1 fun r J' q => ih r q.1 (h.2 r J' q)
end Block.Sets.Middle.OnCore
