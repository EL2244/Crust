import Stateless.Steps.Proof.Realizes.Ops
import Common.Tools.Prog
/-! # The code over operations is that of the statement

Each part of the parties' code over operations, with its operations run as a hook runs them, is the same part of
`Statement.Party`. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Nunatak.Engine (B32 B64)
open Stateless.Sessions (Index Item Pieces)

/-! ## Programs that may refuse, under a host with no state -/
section Through
variable {Q Q' α β ι : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x))
/-- `Prog.via` for a program that may refuse. -/
def through (p : OptionT (Prog Q R) α) : OptionT (Prog Q' R') α := OptionT.mk (p.run.via g)
theorem through_run (p : OptionT (Prog Q R) α) : p.run.via g = (through g p).run := rfl
theorem through_pure (a : α) : through g (pure a) = pure a := rfl
theorem through_fail : through g (failure : OptionT (Prog Q R) α) = failure := rfl
theorem through_mk (p : Prog Q R (Option α)) : through g (OptionT.mk p) = OptionT.mk (p.via g) := rfl
theorem through_bind (p : OptionT (Prog Q R) α) (f : α → OptionT (Prog Q R) β) :
    through g (p >>= f) = through g p >>= fun a => through g (f a) := by
  refine (via_bind g p.run _).trans (congrArg _ (funext fun o => ?_))
  cases o <;> rfl
theorem through_lift (p : Prog Q R α) : through g (OptionT.lift p) = OptionT.lift (p.via g) := via_bind g p _
theorem through_map (f : α → β) (p : OptionT (Prog Q R) α) : through g (f <$> p) = f <$> through g p := by
  rw [← bind_pure_comp, through_bind, ← bind_pure_comp]; rfl
theorem through_ite (c : Prop) [Decidable c] (p p' : OptionT (Prog Q R) α) :
    through g (if c then p else p') = if c then through g p else through g p' := by split <;> rfl
theorem through_need (c : Prop) : through g (need c) = need c := by unfold need; split <;> rfl
theorem through_some (o : Option α) : through g (some' o) = some' o := rfl
theorem through_each {n : ℕ} (f : Fin n → OptionT (Prog Q R) α) : through g (each n f) = each n fun i => through g (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, through_bind, ih, through_pure]
theorem through_forM (l : List ι) (f : ι → OptionT (Prog Q R) Unit) : through g (l.forM f) = l.forM fun i => through g (f i) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.forM, through_bind, ih]
theorem through_foldlM (l : List ι) (f : α → ι → OptionT (Prog Q R) α) (a : α) :
    through g (l.foldlM f a) = l.foldlM (fun a i => through g (f a i)) a := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => simp only [List.foldlM_cons, through_bind, ih]
theorem via_mapM (l : List ι) (f : ι → Prog Q R α) : (l.mapM f).via g = l.mapM fun i => (f i).via g := by
  induction l with
  | nil => simp only [List.mapM_nil, via_pure]
  | cons i l ih => simp only [List.mapM_cons, via_bind, via_pure, ih]
theorem lift_pure (a : α) : OptionT.lift (pure a : Prog Q R α) = pure a := rfl
theorem lift_bind (p : Prog Q R α) (f : α → Prog Q R β) :
    OptionT.lift (p >>= f) = OptionT.lift p >>= fun a => OptionT.lift (f a) := by
  apply OptionT.ext; simp
theorem lift_map (f : α → β) (p : Prog Q R α) : OptionT.lift (f <$> p) = f <$> OptionT.lift p := by
  rw [← bind_pure_comp, lift_bind, ← bind_pure_comp]; rfl
theorem lift_ite (c : Prop) [Decidable c] (p p' : Prog Q R α) :
    OptionT.lift (if c then p else p') = if c then OptionT.lift p else OptionT.lift p' := by split <;> rfl
end Through

variable {P : Setup} {Q Memo : Type} {R : Q → Type} (h : Hook P Q R Memo) (A : Mat) (s : Sess) (l : Dig)
theorem via_core (x : Core P) : Prog.via (α := no_index (Core.Reply P x)) (Op.run h) (core x) = x.run h.ro h.draw :=
  via_call _ _
theorem via_ext (x : Ext P Memo) : Prog.via (α := no_index (Ext.Reply P x)) (Op.run h) (ext x) = x.run h := via_call _ _
theorem through_body (inbox : Place → Option (Payload P)) (x : Place) :
    through (Op.run h) (bodyFrom inbox x) = bodyFrom inbox x := by unfold bodyFrom; split <;> rfl
theorem prove_bare : prove (bare h.ro h.draw) = prove h := rfl
theorem verifyTwo_bare : verifyTwo (bare h.ro h.draw) = verifyTwo h := rfl
theorem weightsAt_bare : weightsAt (bare h.ro h.draw) = weightsAt h := rfl
theorem through_checkMac (x : Mac P) (t : B32) :
    through (Op.run h) (checkMac x t) = OptionT.lift (x.read h.draw) >>= fun v => need (t = v) := by
  simp only [checkMac, through_bind, through_lift, via_core, Core.run, through_need, lift_map, bind_map_left]
theorem through_firstOf (k : KeyName) (VP : B64) (c : Coins P) (T : Side) :
    through (Op.run h) (firstOf k VP c T) = verifyOne h k VP c T := by
  simp only [firstOf, verifyOne, through_bind, through_lift, via_core, Core.run, through_need, lift_bind, weightsAt_bare,
    lift_pure]

/-! ## Links and views -/
theorem via_encrypt (n : ℕ) (V : B64) (x y : Place) (m : Payload P) :
    (encrypt s n V x y m).via (Op.run h) = Steps.encrypt h s n V x y m := by
  cases m <;> simp only [encrypt, Steps.encrypt, via_bind, via_map, via_pure, via_core, Core.run, Mac.read, Functor.map_map]
theorem through_decrypt (n : ℕ) (V : B64) (x y : Place) (w : Wire P) :
    through (Op.run h) (decrypt s n V x y w) = Steps.decrypt h s n V x y w := by
  obtain ⟨m, t⟩ := w
  cases m <;> simp only [decrypt, Steps.decrypt, through_bind, through_checkMac, through_need, through_lift, through_pure,
    via_core, Core.run, Mac.read, lift_map, bind_map_left, bind_assoc]
theorem via_slotOf (w : Option (Wire P)) : (slotOf w).via (Op.run h) = Steps.slotOf h w := by
  cases w <;> simp only [slotOf, Steps.slotOf, via_map, via_pure, via_core, Core.run]
theorem through_openDelivery (y : Place) (n : ℕ) (d : Delivery P) (z : Run P Memo) :
    through (Op.run h) (openDelivery s y n d z) = Steps.openDelivery h s y n d z := by
  simp only [openDelivery, Steps.openDelivery, through_bind, through_need, through_each, through_lift, through_pure, via_core,
    Core.run, openFrom, through_ite, via_slotOf]
  congr; funext _; congr; funext x
  cases d.from' x <;> simp only [through_map, through_decrypt, through_pure]
theorem via_sendAll (y : Place) (n : ℕ) (V : B64) (out : Place → Option (Payload P)) :
    (sendAll s y n V out).via (Op.run h) =
      each 3 fun x => (out x).elim (pure none) fun m => some <$> Steps.encrypt h s n V y x m := by
  simp only [sendAll, via_each]
  congr; funext x
  cases out x <;> simp only [Option.elim, via_pure, via_map, via_encrypt]

/-! ## The rounds -/
theorem through_dealerRound (n : ℕ) (inbox : Place → Option (Payload P)) (z : Run P Memo) :
    through (Op.run h) (dealerRound h.pieces A s l n inbox z) = Steps.dealerRound h A s l n inbox z := by
  simp only [dealerRound, Steps.dealerRound, dealerPart, dealerVerdict, through_ite, through_pure, through_lift, through_bind,
    through_body, through_firstOf, via_bind, via_pure, via_each, via_ite, via_core, via_ext, Core.run, Ext.run, prove_bare,
    bind_assoc, bind_map_left, pure_bind]
  rfl
variable (g : Index → Vec 5 (ZMod 8)) (y : Place) (n : ℕ) (inbox : Place → Option (Payload P)) (z : Run P Memo)
theorem through_early (hn : n ≤ s.C.E + 2) :
    through (Op.run h) (early h.pieces A s l (publicPart A s l h.pieces g) y n inbox z) =
      evaluatorRound h A s l g y n inbox z := by
  unfold early evaluatorRound
  by_cases h₀ : n = 0
  · simp only [if_pos h₀, through_pure]
  by_cases h₁ : n ≤ s.C.E + 1
  · simp only [if_neg h₀, if_pos h₁, opener, through_ite, through_pure, through_lift, through_bind, through_body,
      via_bind, via_pure, via_core, Core.run, prove_bare, bind_assoc, bind_map_left, pure_bind]
    rfl
  · simp only [if_neg h₀, if_neg h₁, if_pos (show n = s.C.E + 2 by omega), verifier, through_ite, through_pure, through_lift,
      through_bind, through_body, through_need, through_firstOf, via_core, Core.run, verifyTwo_bare, lift_bind,
      lift_map, bind_assoc, bind_map_left]
    rfl
theorem through_late (hn : ¬ n ≤ s.C.E + 2) :
    through (Op.run h) (late h.pieces h.settle A s l g y n inbox z) = evaluatorRound h A s l g y n inbox z := by
  unfold late evaluatorRound
  simp only [if_neg (show n ≠ 0 by omega), if_neg (show ¬ n ≤ s.C.E + 1 by omega), if_neg (show n ≠ s.C.E + 2 by omega),
    unmasker, rounder, through_ite, through_pure, through_lift, through_bind, through_map, through_body, through_need,
    through_some, through_mk, via_core, via_ext, Core.run, Ext.run, lift_map, bind_map_left]
  refine ite_congr rfl (fun _ => rfl) fun _ => bind_congr fun memo => ite_congr rfl (fun _ => rfl) fun _ => ?_
  unfold signer
  rcases inbox (across y) with _ | _ | _ | _ | _ <;>
    simp only [through_pure, through_fail, through_bind, through_need, through_mk, via_ext, Ext.run] <;> rfl
/-- The early replies do not read the message. -/
theorem dealerRound_blank (F : Pieces) : dealerRound (P := P) (Memo := Memo) F A s.blank l = dealerRound F A s l := rfl
theorem early_blank (F : Pieces) :
    early (P := P) (Memo := Memo) F A s.blank l (publicPart A s.blank l F g) = early F A s l (publicPart A s l F g) := rfl
theorem streams_blank : streams (P := P) (Memo := Memo) s.blank = streams s := rfl
theorem sendAll_blank : sendAll (P := P) (Memo := Memo) s.blank = sendAll s := rfl
theorem openDelivery_blank : openDelivery (P := P) (Memo := Memo) s.blank = openDelivery s := rfl
theorem through_speak : through (Op.run h) (speak h.pieces h.settle A s l g y n inbox z) =
    if y = 0 then (·, z) <$> Steps.dealerRound h A s l n inbox z else evaluatorRound h A s l g y n inbox z := by
  simp only [speak, dealerRound_blank, early_blank, through_ite, through_map, through_dealerRound]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  split
  · exact through_early h A s l g y n inbox z ‹_›
  · exact through_late h A s l g y n inbox z ‹_›
theorem through_round (V : B64) :
    through (Op.run h) (round h.pieces h.settle A s l g y n V inbox z) = Steps.round h A s l g y n V inbox z := by
  rw [round, streams_blank, sendAll_blank]
  simp only [Steps.round, streams, through_bind, through_lift, through_pure, through_speak, via_sendAll, via_ite, via_bind,
    via_pure, via_core, Core.run]
  split <;> split <;> split <;> simp only [lift_bind, lift_pure, bind_assoc, pure_bind]

/-! ## A request -/
theorem through_holds (f : Given) : through (Op.run h) (holds s l y f) = Steps.holds h s l y f := by
  obtain ⟨k, c | ⟨a, b⟩⟩ := f <;>
    simp only [holds, Steps.holds, through_bind, through_checkMac, Mac.read, bind_assoc]
theorem through_start (rq : Request P) : through (Op.run h) (start l rq) = Steps.start h l rq := by
  simp only [start, Steps.start, through_bind, through_need, through_some, through_ite, through_pure, through_forM,
    through_holds]
  rfl
theorem through_rounds (rq : Request P) :
    through (Op.run h) (rounds h.pieces h.settle A l rq y g) = Steps.rounds h A l rq y g := by
  simp only [rounds, Steps.rounds, step, report, openDelivery_blank, through_bind, through_need, through_lift, through_pure,
    through_foldlM, through_round, through_openDelivery, via_mapM, via_bind, via_each, via_ite, via_pure, via_core, Core.run,
    Mac.read]
  rfl
/-- **The code is that of the statement.** -/
theorem sameCode : SameCode := by
  intro P Z V Memo h H A pk J x z
  rcases x with x | rq
  · simp only [host, Steps.host, via_map, via_core, Core.run]
  · simp only [host, Steps.host, via_ite, via_pure, via_bind, through_run, through_start]
    refine ite_congr rfl (fun _ => rfl) fun _ => bind_congr fun o => ?_
    rcases o with _ | ⟨y, g⟩
    · rfl
    · simp only [via_bind, via_pure, through_run, through_rounds]; rfl
end Stateless.Steps.Ops
