import Block.Active.Proof.Played.Top
import MoulinUnaided.Proof.Active.KeysPath
/-! # The path of the relay, at the keys that were drawn -/
set_option maxRecDepth 8000
noncomputable section
namespace Block.Active.Played
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Suite MoulinBlock.Active
open Block.Joined (Params kit Members Job Entry rules keyingOf dealtOf pubOf Slot Lives Takes enrol handed taskOf Live layout)
open MoulinBlock.Engine (Crs Piece Kept Tossed scene)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.EngineWire.Played (nonces)
open Block.Joined.Layout (coinOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Played Block.Middle
open Block.Witness (mem_pure mem_unif One set_set set_runs lift_zero table sig0 accepts_table pick0)
open Block.Joined.Path (two two_zero two_one two_set shift_eq fixed_map' Tried)
open MoulinUnaided.Joined.Path (upto liftVec_neg phase_neg unpack_pack)
open MoulinTracked.Signer (row)
open MoulinBlock.EngineWire.Played (Ends Holds top trimmed)
set_option linter.unusedSectionVars false
variable [Params]
open MoulinUnaided.Active.Played (unvia only no_extra read_walk bare)
variable {T : Tools G₃} {α K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
attribute [local irreducible] MoulinBlock.Engine.crs MoulinBlock.EngineWire.matrix Common.each in
theorem active_walk (hF : MoulinBlock.EngineWire.Forgets) (hR : Readers) [AddCommGroup (Octets 32)] {a b : Fin σ.n}
    {win : Goal (heard caps T limits 4).onBoard α} {win' : Goal (Flat.opened caps T limits 4).onBoard α}
    (e : ∀ a w, (MoulinBlock.Active.logged win a w).via (MoulinBlock.Active.forget T) = Flat.logged win' a (across w)) {p : Moves T α}
    (h : Reaches table (Flat.logged win').onWire p) (ct G) : Walk (Crossed.onPath (π := plan T) (Z := X) (K := Octets 32) table (flat T)
      ((made, nonces made 0), 0, 1) a b ct G) (MoulinBlock.Active.game (κ := κ) win (handing a b p)) 0 True 2 := by
  let s : (plan T).S := ((made, nonces made 0), 0, 1)
  obtain ⟨old, name, w⟩ := h (fun y => (G (isStored (T := T) (.inl y.1)) (.inl y.2)).1) fun y => (G (isStored (keyFor T y.1)) (.inr (T.suite.hashed y.2))).2
  replace w := w (fun k => k = first ∨ k = stored old) _ (.inl rfl) (.inr rfl) fun _ => id
  let g : (y : Crossed.Asks (plan T) κ σ X) → y.Ans (plan T) κ σ X (Octets 32)
    | .inl .keys => fun _ => κ.keygen.support_nonempty.some.1 | .inl (.send t) => ct t | .inl (.half ..) => 0 | .inr _ => ()
  have eq := read_forget (C := {2}) hF hR e g fun _ => p
  replace w := only (only (unvia (Eq.mpr (congrArg (fun D => Walk _ D () True ()) eq) w)) ((hR τ _ _ _ _ _ rounds _ T.suite (MoulinBlock.Active.board caps T limits 4) {2} _).2 _)) no_extra
  have root {k : PairKey T} (q : k = .inl first ∨ k = .inl (stored old)) : (sessions T).root k = some (s, isStored k) := by
    rcases q with rfl | rfl
    exacts [rfl, by show some ((T.name old, _), true) = _; rw [name]; rfl]
  refine Walk.via ?_
  let q : Prog (Crossed.Asks (plan T) κ σ X) (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) Unit :=
    .ask (.inl (.send a)) fun c => .ask (.inl (.send b)) fun c' => .ask (.inr ((s, false), a, σ.host b, c')) fun _ =>
      .ask (.inr ((s, true), b, σ.host a, c)) .ret
  refine Eq.mpr (congrArg (fun A => Walk _ (readGame (τ := τ) (MoulinBlock.Active.board caps T limits 4) {2} (MoulinBlock.Active.logged win) A) 0 True 2) (funext fun i => ?_))
    (read_walk (τ := τ) (A := fun _ => p.via MoulinBlock.Active.up) (q := q) (b := ()) (s₁ := 2) ?_ ?_ ?_)
  · refine congrArg (Prog.ask _) (funext fun _ => congrArg (Prog.ask _) (funext fun _ => congrArg (Prog.ask _) (funext fun _ =>
      congrArg (Prog.ask _) (funext fun _ => ?_))))
    show (p.via _).via _ = (p.via _).via _
    rw [via_via, via_via]
    exact congrArg p.via (funext fun x => via_call ..)
  · refine Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ _ => trivial) fun _ => trivial
    exact Prog.Calls.via (o := fun _ => false) (k := 0) (fun x => by cases x <;> first | trivial | exact fun _ => trivial) (.none _ 0)
  · exact .ask (ct a) 0 (.call ⟨rfl, rfl⟩) (.ask (ct b) 0 (.call ⟨rfl, rfl⟩) (.ask () 1 (.call (.inl ⟨rfl, rfl, rfl⟩))
      (.ask () 2 (.call (.inr ⟨rfl, rfl, rfl⟩)) (.ret _ _))))
  suffices ∃ u, Walk _ _ 2 True u ∧ u = 2 by obtain ⟨_, m, rfl⟩ := this; exact m
  refine w.sim (I := fun _ u => u = 2) ?_ 2 rfl
  rintro (((z | (_ | _) | y) | y) | ⟨i, k, x⟩) _ r _ _ rfl ⟨extra, fits, m⟩ <;> refine ⟨2, ?_, rfl⟩
  · cases m with | ask y _ hy m => cases m; exact .ask _ 2 ⟨hy, rfl⟩ (.ret _ _)
  · exact .ret _ _
  · cases m; exact .ret _ _
  · cases m with | ask y' _ hy m =>
      cases m; obtain ⟨ok, rfl⟩ := hy
      exact .ask _ 2 ⟨rfl, rfl, _, root (ok.imp (congrArg _) (congrArg _)), rfl⟩ (.ret _ _)
  · cases extra
  · obtain rfl : k = T.suite.handle x.2.1 x.2.2.1 x := (not_not.1 (of_decide_eq_false fits)).1
    cases m with | ask y' _ hy m =>
      cases m; obtain ⟨ok, rfl⟩ := hy
      exact .ask _ 2 ⟨rfl, rfl, _, root ok, rfl⟩ (.ret _ _)
end Block.Active.Played
