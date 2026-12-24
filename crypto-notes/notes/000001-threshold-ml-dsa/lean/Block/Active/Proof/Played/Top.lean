import Block.Active.Proof.Played.Counts
import Block.Active.Proof.Engine
import MoulinUnaided.Proof.Active.Played
import Common.Channels.Apart
/-! # A path of the open game is a path under an active network -/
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
theorem active_pos (hF : MoulinBlock.EngineWire.Forgets) (hR : Readers) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] {party : Fin σ.U → Fin 3}
    (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ) {a b} (ha : party (σ.host a) = 1) (hb : party (σ.host b) = 0)
    (hf : κ.failure < 1 / 2) {win : Goal (heard caps T limits 4).onBoard α} {win' : Goal (Flat.opened caps T limits 4).onBoard α}
    (e : ∀ a w, (MoulinBlock.Active.logged win a w).via (MoulinBlock.Active.forget T) = Flat.logged win' a (across w)) {p : Moves T α}
    (h : Reaches table (Flat.logged win').onWire p) : 0 < MoulinBlock.Active.chance party F₀ Ψ win (handing a b p) := by
  let s : (plan T).S := ((made, nonces made 0), 0, 1)
  refine Crossed.chance_pos (π := plan T) (o := table) (s := s) (a := a) (b := b) F₀ Ψ.prf (fun z => by cases z <;> exact mem_unif _) ha hb
    (fun q => by rw [q, hb] at ha; cases ha) (Crossed.right_of a b hf) fun ct G => ⟨2, ?_⟩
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
theorem signed_eq (a) (w : Log (heard caps T limits 4).onBoard) :
    (MoulinBlock.Active.logged signed a w).via (MoulinBlock.Active.forget T) = Flat.logged signed' a (across w) := by
  have := delivered_eq w a
  simp only [MoulinBlock.Active.logged, Flat.logged, onLog] at this
  simp only [MoulinBlock.Active.logged, Flat.logged, onLog, signed, signed', via_bind, via_pure, this, (alike w).answered, noted_eq w]
theorem plays (hA : Accepts row (2 ^ 41) 0) : Plays := fun _ _ msg _ _ _ _ _ _ _ _ F₀ Ψ _ _ c ha hb hf =>
  have p := paths MoulinBlock.EngineWire.Played.plays c (fine0 hA msg) (values hA) origin0
  ⟨active_pos MoulinBlock.EngineWire.Join.forgets named_readers F₀ Ψ ha hb hf signed_eq p.1,
    active_pos MoulinBlock.EngineWire.Join.forgets named_readers F₀ Ψ ha hb hf (fun a w => unanswered_eq w a) p.2⟩
omit [Params] in
theorem passes : Passes := ⟨@plays .small (@Joined.Path.admitted .small).1, @plays .large (@Joined.Path.admitted .small).2⟩
theorem bounded {p : Moves T α} (a b : Fin σ.n) (ho : Orderly (mark κ σ X) p ∅) (h : ∀ (c : Step T → Bool) k s h a b j, Weighs c k s h →
    (∀ i n old, (c (.step i n (.inl (.other (.coin 2 old))))).toNat ≤ j) → (∀ t o (v : Piece → Entry), Weighed c a b t o fun d => (o, v d)) →
    p.Calls c (6 * k + 34 * s + 3 * h + 122 * a + 600 * b + 2 * j)) :
    MoulinBlock.Active.Bounded (handing (κ := κ) (X := X) a b p) 8 64 4 256 1024 1024 2 := by
  have lift {o : Step T ⊕ Crossed.Asks (plan T) κ σ X → Bool} {m n} (e : ∀ y, o (.inr y) = false) (h : p.Calls (o <| .inl ·) m) (le : m ≤ n) (x) :
      (handing (κ := κ) (X := X) a b p x).Calls o n := by
    have z (y) (k : ℕ) : (o (.inr y)).toNat ≤ k := by rw [e]; exact Nat.zero_le _
    refine ⟨z .., fun _ => ⟨z .., fun _ => ⟨z .., fun _ => ⟨z .., fun _ => ?_⟩⟩⟩⟩
    simp only [e, Bool.toNat_false, Nat.sub_zero]
    exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) h).mono ((one_mul _).le.trans le)
  have one (x : Bool) : x.toNat ≤ 1 := Bool.toNat_le x
  have z {t o v} {c : Step T → Bool} (e : ∀ x, c (.ideal none (.inl (.engine (.inl x)))) = false) : Weighed c 0 0 t o v := fun x _ => by rw [e]; exact Nat.zero_le _
  refine ⟨lift (fun _ => rfl) (h _ 1 0 0 0 0 0 ⟨fun _ => one _, fun _ _ _ _ => le_rfl, fun _ => le_rfl, rfl⟩ (fun _ _ _ => le_rfl) fun _ _ _ => z fun _ => rfl) (by decide),
    lift (fun _ => rfl) (h _ 0 1 0 0 0 1 ⟨fun _ => le_rfl, fun _ _ _ _ => one _, fun _ => le_rfl, rfl⟩ (fun _ _ _ => one _) fun _ _ _ => z fun _ => rfl) (by decide),
    lift (fun _ => rfl) (h _ 0 0 1 0 0 0 ⟨fun _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ => one _, rfl⟩ (fun _ _ _ => le_rfl) fun _ _ _ => z fun _ => rfl) (by decide),
    lift (fun _ => rfl) (h _ 0 0 0 1 0 0 ⟨fun _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ => le_rfl, rfl⟩ (fun _ _ _ => le_rfl)
      fun _ _ _ x _ => by cases x <;> first | exact one _ | exact le_rfl) (by decide),
    lift (fun _ => rfl) (h _ 0 0 0 0 1 0 ⟨fun _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ => le_rfl, rfl⟩ (fun _ _ _ => le_rfl)
      fun _ _ _ x _ => by cases x <;> first | exact one _ | exact le_rfl) (by decide),
    lift (fun _ => rfl) (h _ 0 0 0 0 1 0 ⟨fun _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ => le_rfl, rfl⟩ (fun _ _ _ => le_rfl)
      fun _ _ _ x _ => by cases x <;> first | exact one _ | exact le_rfl) (by decide), fun j x => ?_,
    lift (fun _ => rfl) (h _ 0 0 0 0 0 1 ⟨fun _ => le_rfl, fun _ _ x q => ?_, fun _ => le_rfl, rfl⟩ (fun _ _ _ => one _) fun _ _ _ x _ => ?_) (by decide),
    fun x => ⟨nofun, nofun, fun _ => ⟨nofun, fun _ _ => nofun, fun _ => ⟨nofun, fun _ _ => nofun, fun _ => ⟨nofun, fun _ _ => nofun, fun _ =>
      Orderly.via (κ := mark κ σ X) (fun y => by exact only_ask (.inl rfl) fun _ => trivial) (ho.mono ?_)⟩⟩⟩⟩, le_rfl⟩
  · exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨(Bool.toNat_le _).trans one_le_two, fun _ =>
      ⟨(Bool.toNat_le _).trans (Nat.le_sub_of_add_le (Nat.add_le_add_left (Bool.toNat_le _) 1)), fun _ => Prog.Calls.mono (a := 0)
        (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)) (Nat.zero_le _)⟩⟩⟩⟩
  · rcases x with (_ | _ | _ | _ | _ | (_ | _ | _ | _ | _)) | _ <;> first | exact le_rfl | exact q.elim
  · rw [ite_self]
    cases x with
    | pass => simp only [onWire]; split_ifs <;> exact le_rfl
    | _ => exact le_rfl
  · rintro c ((((q | q) | q) | q) | q) <;> first | exact q | cases q
omit [Params] in
theorem meets : Meets := by
  intro _
  obtain ⟨name, num, hn⟩ := numbers G₃ 1
  have e : Nonempty (Piece ≃ Octets 64) := ⟨Fintype.equivOfCardEq (by
    rw [MoulinUnaided.EngineWire.card_piece, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (256 : ℕ) ^ 64 = (2 ^ 8) ^ 64 from rfl, ← pow_mul])⟩
  refine ⟨trio_ok, ⟨2, by (first | decide | exact of_decide_eq_true rfl)⟩, by simp [AtCaps, caps, limits],
    ⟨⟨Piece, .refl _, e.some, 0, fun _ _ => default, name⟩, num, hn, ⟨⟨fun k _ => (default, k), fun _ _ => rfl⟩⟩⟩,
    MoulinUnaided.Active.Played.meets.2.2.2.2.2.1, fun T num msg K₀ X κ σ a b => ⟨?_, ?_⟩⟩
  exacts [bounded a b (orderly_both num msg).1 fun _ _ _ _ _ _ _ W hj ha => (calls_both W hj ha num msg le_rfl).1,
    bounded a b (orderly_both num msg).2 fun _ _ _ _ _ _ _ W hj ha => (calls_both W hj ha num msg le_rfl).2]
end Block.Active.Played
