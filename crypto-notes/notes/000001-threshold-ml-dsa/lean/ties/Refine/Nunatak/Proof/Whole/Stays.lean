import Refine.Nunatak.Proof.Whole.Sem
import Refine.Nunatak.Proof.Game.Count
/-! # Signing through the engine, and what stays lost -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Call Plan Request Sid B32 B64 PairKey hiddenKey RState RandState Seed Part toCap toCount verifierPiece
  Body View RAsk Bad Hook records)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Honest Sim Listed Alive)
open nunatak (Abort)
open Refine.Nunatak.Code (leaves_bind leaves_true leaves_map leaves_mono leaves_serve leaves_serve_inv forged_step)

variable {α β : Type} (Y : Scene) (B : Books) (u : U)
/-- The asks of signing, apart from those of the ideal preparation. -/
def OnlineAsk : world.Q ⊕ Protocol.Ask etaMac → Prop
  | .inr (.batch ..) | .inr (.nonce ..) | .inr (.prepare ..) => False
  | _ => True
/-- Signing makes no ask of the ideal preparation. -/
def Online : Below α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Online (k b)
  | .ask x k => OnlineAsk x ∧ ∀ r, Online (k r)
def withProto (u : U) (st : MState) : U := ((u.1.1, { u.1.2 with proto := st }), u.2)
theorem via_closed (g : (x : world.Q) → world.Prog (world.R x)) (p : world.Prog α) : p.via g = p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x => exact x.elim
theorem host_sign {x : Protocol.Ask etaMac} (h : OnlineAsk (.inr x)) : Y.host (.inr (.pass (.sign x) rfl)) u =
    (fun r => (r.1, withProto u r.2)) <$> model Y.c Y.K (.inr x) u.1.2.proto := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  cases x <;> first
    | exact h.elim
    | (show _ <$> (_ <$> (_ <$> Prog.via _ _)) = _
       rw [via_closed, Functor.map_map, Functor.map_map]; rfl)
theorem serve_signing {q : Below α} (h : Online q) : (signing q).serve Y.host u =
    (fun r => (r.1, withProto u r.2)) <$> q.serve (model Y.c Y.K) u.1.2.proto := by
  induction q generalizing u with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b u (h b))
  | ask x k ih =>
    cases x with
    | inl y => exact y.elim
    | inr x =>
      show (Y.host (.inr (.pass (.sign x) rfl)) u >>= fun r => (signing (k r.1)).serve Y.host r.2) =
        _ <$> (model Y.c Y.K (.inr x) u.1.2.proto >>= fun r => (k r.1).serve (model Y.c Y.K) r.2)
      rw [host_sign Y u h.1, bind_map_left, _root_.map_bind]
      exact congrArg _ (funext fun r => ih r.1 _ (h.2 _))

/-! ## A slip stays -/

section
open _root_.Nunatak.Engine
variable {z : Z}
theorem bad_slip' (h : Bad z) (k P) : Bad (z.slip k P) := by
  unfold RState.slip; split
  · exact List.append_ne_nil_of_left_ne_nil h _
  · exact h
theorem bad_named (h : Bad z) (rq sd) : Bad (z.named rq sd) := by
  refine bad_slip' (z := if rq.plan.Ok then z.reads rq.plan else z) ?_ _ _
  split <;> exact h
theorem bad_check (h : Bad z) (l) : Bad (z.keyCheck l) := bad_slip' h _ _
theorem bad_fail (h : Bad z) (i r) : Bad (z.failRun i r) := by unfold RState.failRun; dsimp only; split <;> exact h
variable {Q σ : Type} {R : Q → Type} (H : Hook gfField etaMac world Q R σ)
theorem bad_seeds (h : Bad z) (c rq sd s) : Leaves (fun r => Bad r.2.1) (H.seedsZ c rq sd z s) :=
  leaves_bind (leaves_true _) fun _ _ => bad_check (z := z.known c rq sd _) h _
theorem bad_take (h : Bad z) (A c piece i r b s) : Leaves (fun r => Bad r.2.1) (z.takeBody H A c piece i r b s) := by
  unfold RState.takeBody
  split
  · split
    · refine leaves_bind (bad_seeds H h ..) fun x hx => leaves_bind (leaves_true _) fun y _ => ?_
      obtain ⟨seed, z', s'⟩ := x
      obtain ⟨⟨out, st⟩, s''⟩ := y
      have := fun a b d e f g => bad_slip' (bad_slip' (bad_slip' hx a b) d e) f g
      cases out
      · show Bad (if _ then _ else _)
        split <;> exact this _ _ _ _ _ _
      · dsimp only
        repeat' first | exact this _ _ _ _ _ _ | refine leaves_bind (leaves_true _) fun _ _ => ?_ | split
    · exact h
  · exact h
theorem slip_ne {k P} (h : z.slips ≠ []) : (z.slip k P).slips ≠ [] := bad_slip' h _ _
theorem fail_ne {i r} (h : z.slips ≠ []) : (z.failRun i r).slips ≠ [] := bad_fail h _ _
theorem seeds_bind {γ : Type} {P : γ → Prop} {c rq sd s f} (h : Bad z) (hf : ∀ x : _ × Z × σ, x.2.1.slips ≠ [] → Leaves P (f x)) :
    Leaves P (H.seedsZ c rq sd z s >>= f) := leaves_bind (bad_seeds H h ..) hf
theorem leaves_pure {γ : Type} {P : γ → Prop} {a : γ} (h : P a) : Leaves P (pure a : Prog Q R γ) := h
theorem bad_engine (h : Bad z) (A c piece x s) : Leaves (fun r => Bad r.2.1) (engine H A c piece x (z, s)) := by
  cases x with
  | inl y =>
    refine leaves_bind (leaves_true _) fun r _ => bad_check ?_ _
    split
    exacts [bad_named h _ _, h, h, h]
  | inr x =>
    cases x with
    | sign x => cases x <;> first | exact h | exact leaves_map (leaves_mono (leaves_true _) fun _ _ => h)
    | _ =>
      have h' : z.slips ≠ [] := h
      simp only [engine]
      repeat' first
        | (with_reducible refine leaves_pure ?_
           dsimp only [Bad, RState.setRun, RState.reads]
           with_reducible first | exact h' | exact hx | exact slip_ne hx | exact slip_ne h' | exact fail_ne h')
        | with_reducible exact bad_take H h _ _ _ _ _ _ _
        | with_reducible refine seeds_bind H h fun _ hx => ?_
        | with_reducible refine seeds_bind H (bad_named h _ _) fun _ hx => ?_
        | with_reducible refine seeds_bind H (bad_named (bad_slip' h _ _) _ _) fun _ hx => ?_
        | with_reducible refine leaves_bind (leaves_true _) fun _ _ => ?_
        | split
theorem bad_answer {L : ℕ} (C : Wire.Code gfField etaMac L) (hash pad i y) {v : Z × σ} (h : Bad v.1) :
    Leaves (fun r => Bad r.2.1) (Wire.answer C H hash pad i y v) := by
  unfold Wire.answer
  split
  · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => h
  · exact h
theorem off_host {L : ℕ} (C : Wire.Code gfField etaMac L) (hash pad A c piece x) {v : (Z × σ) × Prop} (h : Bad v.1.1 ∨ v.2) :
    Leaves (fun r => Bad r.2.1.1 ∨ r.2.2) (Wire.host C H hash pad A c piece x v) := by
  obtain ⟨⟨z, s⟩, f⟩ := v
  have one {γ : Type} {p : Prog Q R (γ × Z × σ)} {f' : Prop} (a : Bad z → Leaves (fun r => Bad r.2.1) p) (b : f → f') :
      Leaves (fun r => Bad r.2.1 ∨ f') p :=
    h.elim (fun x => leaves_mono (a x) fun _ => .inl) fun x => leaves_mono (leaves_true _) fun _ _ => .inr (b x)
  have two {γ : Type} {p : Prog Q R (Option (Option (Body gfField) × Bool) × Z × σ)} {f' : Prop} (i)
      (a : Leaves (fun r => Bad r.2.1 ∨ f') p) : Leaves (fun r => Bad r.2.1.1 ∨ r.2.2)
        (p >>= fun y => (fun r => (r.1, (r.2, f'))) <$> Wire.answer C H hash pad i y.1 y.2) :=
    leaves_bind a fun y hy => leaves_map (hy.elim (fun x => leaves_mono (bad_answer H C hash pad i _ x) fun _ => .inl)
      fun x => leaves_mono (leaves_true _) fun _ _ => .inr x)
  rcases x with y | y | ⟨x, _⟩ | ⟨i, x, mac⟩ | ⟨i, x⟩
  · exact leaves_map (one (bad_engine H · A c piece _ s) id)
  · refine leaves_bind (leaves_true _) fun _ _ => h.imp_left fun b => ?_
    cases y
    exacts [b, bad_check (z := { z with forgerKeys := z.forgerKeys ++ [_] }) b _]
  · exact leaves_map (one (bad_engine H · A c piece _ s) id)
  · exact two (γ := Unit) i (one (bad_engine H · A c piece (.inr (.part i x mac)) s) id)
  · simp only [Wire.host]
    split
    · split
      · refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun o _ => ?_
        cases o
        · exact h.imp_left (bad_fail · _ _)
        · exact two (γ := Unit) i (one (bad_take H · A c piece _ _ _ _) .inl)
      · exact h
    · exact h
end
theorem off_stays (x) (h : Off u) : Leaves (fun r => Off r.2) (Y.host x u) :=
  off_host Y.hook (crateCode Y.h) (fun y => pure (Y.T.2 y))
    (fun p s i j => pure ((Y.C.Fw (if hiddenKey Y.c p then Y.k p else Y.keys p) s).2 i j)) Y.K.a.2 Y.c Y.K.piece x (v := u) h

/-! ## A forgery stays noted -/

/-- The program keeps a noted forgery. -/
def Noted (prog : Act α) : Prop := ∀ B : Books, B.notes.forged = true → Leaves (·.2.notes.forged = true) (prog.run.run B)
theorem Noted.bind {x : Act α} {f : α → Act β} (h : Noted x) (hf : ∀ a, Noted (f a)) : Noted (x >>= f) := fun B i => by
  rw [ex_bind]
  refine leaves_bind (h B i) fun r j => ?_
  rcases r with ⟨_ | a, B'⟩
  exacts [j, hf a B' j]
theorem Noted.tryCatch {x : Act α} {f : Option Abort → Act α} (h : Noted x) (hf : ∀ e, Noted (f e)) :
    Noted (tryCatch x f) := fun B i => by
  show Leaves _ (x.run.run B >>= _)
  refine leaves_bind (h B i) fun r j => ?_
  rcases r with ⟨e | a, B'⟩
  exacts [hf e B' j, j]
theorem noted_asks (x) : Noted (asks x) := fun _ i _ => i
theorem noted_nameOf (x) : Noted (nameOf x) := fun _ i _ => i
theorem noted_given (o : Option α) : Noted (given o) := by cases o <;> exact fun _ i => i
theorem noted_holdsOld (p plan) : Noted (holdsOld p plan) :=
  Noted.bind (fun _ i => i) fun _ => by split <;> exact fun _ i => i
theorem noted_idle (p) : Noted (Batch.idle p) := Noted.bind (fun _ i => i) fun _ => by split <;> exact fun _ i => i
theorem noted_unseen (p rq) : Noted (unseen p rq) :=
  (noted_nameOf rq).bind fun _ => Noted.bind (fun _ i => i) fun _ => by split <;> exact fun _ i => i
theorem noted_after (p run plan rq sid out) : Noted (after p run plan rq sid out) := by
  unfold after
  repeat' first | exact noted_asks _ | exact noted_given _ | exact fun _ i => i | refine Noted.bind ?_ fun _ => ?_ | split | dsimp only
theorem noted_calls (tr p) : (∀ plan, Noted (begin p plan)) ∧ (∀ x, Noted (Batch.ask tr p x)) ∧ (∀ ρ x, Noted (deal tr p ρ x)) ∧
    (∀ x, Noted (dealt p x)) ∧ (∀ ρ x, Noted (Batch.join p ρ x)) ∧ ∀ x, Noted (Batch.exchange p x) := by
  unfold begin Batch.ask deal dealt Batch.join Batch.exchange
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ _ => ?_, fun _ => ?_, fun _ _ => ?_, fun _ => ?_⟩ <;>
  repeat' first
    | exact noted_asks _ | exact noted_given _ | exact noted_holdsOld _ _ | exact noted_idle _ | exact noted_unseen _ _
    | exact noted_after _ _ _ _ _ _ | exact fun _ i => i | refine Noted.bind ?_ fun _ => ?_ | refine Noted.tryCatch ?_ fun _ => ?_
    | split | dsimp only
theorem leaves_via {Q Q' : Type} {S : Q → Type} {S' : Q' → Type} {P : α → Prop} {p : Prog Q S α} (h : Leaves P p)
    (g : (x : Q) → Prog Q' S' (S x)) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (leaves_true _) fun r _ => ih r (h r)
theorem forged_relay (c mac k) (m : Move) (i : B.notes.forged = true) : Leaves (·.2.notes.forged = true) (relay c mac k m B) := by
  have play' {γ : Type} (p len) {prog : Act γ} (h : Noted prog) : Leaves (·.2.notes.forged = true) (play c k p len B prog) := by
    unfold play; split
    exacts [leaves_map (h B i), i]
  have spare' {γ : Type} (r : γ × Books) (h : r.2.notes.forged = true) : Leaves (·.2.notes.forged = true) (spare B r) := by
    unfold spare; split
    exacts [fun _ => h, h]
  have n := noted_calls (trOf k.1 k.2)
  cases m with
  | begin p => exact leaves_bind (leaves_map (play' _ _ ((n p).1 _))) spare'
  | ask p => exact leaves_map (play' _ _ ((n p).2.1 _))
  | deal p => exact leaves_map (play' _ _ ((n p).2.2.1 _ _))
  | dealt p => exact leaves_map (play' _ _ ((n p).2.2.2.1 _))
  | join p => exact leaves_bind (leaves_map (play' _ _ ((n p).2.2.2.2.1 _ _))) spare'
  | exchange p => exact leaves_map (play' _ _ ((n p).2.2.2.2.2 _))
  | step m =>
    simp only [relay]
    cases long m
    exacts [leaves_bind (leaves_via (forged_step mac c k.1.1 m i) _) fun _ x => x, i]
  | oracle => exact fun _ => i
  | hash => exact fun _ => i
theorem lost_stays (m : Move) (h : Lost B u) : Leaves (fun r => Lost r.1.2 r.2) (Y.above m B u) := by
  rcases h with h | h
  · exact leaves_mono (leaves_serve (forged_relay B _ _ _ m h) Y.host u) fun _ => .inl
  · exact leaves_mono (leaves_serve_inv (I := Off) (fun x s => off_stays Y s x) _ h) fun _ => .inr

end Refine.Nunatak.Whole
