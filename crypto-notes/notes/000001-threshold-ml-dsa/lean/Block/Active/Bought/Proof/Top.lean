import Block.Active.Bought.Proof.Whole
import MoulinUnaided.Proof.Pick
/-! # The counts, the order of moves and the claims -/
set_option maxRecDepth 8000
noncomputable section
namespace Block.Active.Bought
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Suite MoulinBlock.Active
open Block.Joined (Params kit Members Job Entry rules keyingOf batchOf dealtOf pubOf trim Slot Lives Takes enrol handed taskOf Live layout)
open MoulinBlock.Engine (Crs Piece Kept Tossed scene)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.EngineWire.Played (nonces)
open Block.Joined.Layout (coinOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Played Block.Middle
open Block.Witness (mem_pure mem_unif One set_set set_runs lift_zero table sig0 accepts_table pick0)
open Block.Joined.Path (two two_zero two_one two_set shift_eq fixed_map')
open MoulinUnaided.Joined.Path (upto liftVec_neg phase_neg unpack_pack)
open MoulinTracked.Signer (row)
open MoulinBlock.EngineWire.Played (Ends Holds top trimmed)
open Block.Active.Played hiding loaded request keygen sign opening signing relay signed Plays Passes Meets taking
set_option linter.unusedSectionVars false
variable [Params]
variable {T : Tools G₃} {c : Step T → Bool} {k s h a b : ℕ}
section
variable (W : Weighs c k s h)
include W
theorem few_ask (z) : Few c (OptionT.lift (oracle (T := T) z)) k := (few_ora W z).bind (b := 0) fun _ => trivial
theorem few_keygen (sid me) : Few c (keygen (T := T) sid me) (2 * k + 16 * s + 2 * h) :=
  Prog.Calls.mono (Few.bind (few_round W) fun _ => (few_round W).bind fun _ => (few_vow W).bind fun _ => (few_ask W _).bind fun _ => (few_ask W _).bind fun _ =>
    (few_round W).bind fun _ => (few_vow W).bind fun _ => .need fun _ => .need fun _ => (few_both W).bind (b := 0) fun _ => trivial) (by omega)
attribute [local irreducible] Moulin.pick in
theorem few_open (pk msg) (y : Attempt) (d A w) : Few c (OptionT.mk (Prog.via (oracle (T := T)) (digest (call <| Oracle.hash ·) pk msg >>= fun mu =>
    y.openV false (call <| Oracle.hash ·) row d A mu w))) (34 * k) :=
  (Prog.Calls.via (k := k) (o := fun _ => true) (fun z => (few_ora W z).mono (by simp)) (Prog.Calls.bind
    (Prog.Calls.digest (k := 1) (fun _ => Prog.Calls.call_one _) _ _) fun _ => Prog.Calls.bind (b := 0)
      (MoulinUnaided.calls_pick (a := 1) (fun _ => Prog.Calls.call_one _) _ _ _) fun _ => .pure _ 0)).mono (by omega)
theorem few_summed {n x v w} (q : Still (T := T) (x.map id (·, .none)) := by trivial) : Few c (summed (T := T) n x v w) s :=
  (few_go W q).bind (b := 0) fun _ => .need fun _ => trivial
theorem few_checked {n x v w} : Few c (checked (T := T) n x v w) (s + (h + (s + s))) := (few_go W).bind fun _ => .need fun _ =>
  Few.bind (p := .mk (resource _)) ⟨W.hash _, fun _ => trivial⟩ fun _ => (few_go W).bind fun _ => .need fun _ => (few_go W).bind (b := 0) fun _ => trivial
theorem few_sign (key old y me sh sq msg) : Few c (sign (T := T) key old y me sh sq msg) (35 * k + 18 * s + h) :=
  Prog.Calls.mono (Few.bind (few_ask W _) fun _ => (few_summed W).bind fun _ => (few_checked W).bind fun _ => (few_summed W).bind fun _ =>
    (few_open W ..).bind fun _ => (few_summed W).bind fun _ => (few_summed W).bind fun _ => (few_summed W).bind fun _ => (few_go W).bind fun _ =>
    (few_go W).bind (b := 0) fun _ => trivial) (by omega)
theorem few_opening {num} (ha : ∀ v : Piece → Entry, Weighed c a b made 0 fun d => (0, v d)) :
    Few c (opening T num) (2 * k + 16 * s + 2 * h + 70 * a + 348 * b) :=
  Prog.Calls.mono (Few.bind (p := .mk (resource _)) (a := 0) ⟨by rw [W.crs]; exact le_rfl, fun _ => trivial⟩ fun _ =>
    (few_session (ha _) _ 21).bind fun _ => .need fun _ => (few_keygen W ..).bind (b := 0) fun _ => trivial) (by omega)
theorem few_block {key old u sh sq msg} (ha : ∀ v : Piece → Entry, Weighed c a b (loaded old) 2 fun d => (2, v d)) :
    Few c (block (T := T) key old u sh sq msg) (35 * k + 18 * s + h + 52 * a + 252 * b) := fun _ _ =>
  Prog.Calls.mono ((few_session (ha fun _ => _) _ 15).bind fun _ => .need fun _ => .need fun _ => (few_sign W ..).bind (b := 0) fun _ => trivial) (by omega)
end
theorem few_take {j} (hj : ∀ i n old, (c (.step i n (.inl (.other (.coin 2 old))))).toNat ≤ j) (old) :
    Few c (go (T := T) 0 1 (.inl (.other (.coin 2 old))) .none) j := Prog.Calls.map ⟨hj .., fun _ => trivial⟩
theorem calls_relay {j} (W : Weighs c k s h) (hj : ∀ i n old, (c (.step i n (.inl (.other (.coin 2 old))))).toNat ≤ j)
    (ha : ∀ t o (v : Piece → Entry), Weighed c a b t o fun d => (o, v d)) (num msg) :
    (relay T num msg).Calls c (37 * k + 34 * s + 3 * h + 122 * a + 600 * b + 2 * j) :=
  (Prog.Calls.map (Few.bind (few_opening W (ha _ _)) fun x => (few_take hj _).bind fun _ => few_block W (ha _ _))).mono (by omega)
variable {α K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
theorem orderly_relay (num msg) : Orderly (mark κ σ X) (relay T num msg) ∅ := by
  have op : Few (stops (mark (T := T) κ σ X) (some 2)) (opening T num) 0 :=
    few_opening (still_stops _) fun _ => engine_stops fun n hn => by rw [crowd_made]; cases hn; rfl
  refine Orderly.map (orderly_then (c := some 2) (p := (opening T num).run) op (fun _ _ => id) fun r D hD => ?_)
  rcases r with _ | ⟨key, old, u, sh, sq⟩
  · trivial
  refine Orderly.bind (m := .join 2) (p := (go 0 1 (.inl (.other (.coin 2 old))) .none).run) (few_take (j := 0) (fun _ _ _ => (congrArg Bool.toNat (off_same rfl)).le) old) nofun
    (fun n hn e => hD 2 rfl (by cases e; exact hn)) fun r => ?_
  cases r with
  | none => trivial
  | some _ => exact orderly_free (p := (block key old u sh sq msg).run) (few_block (still_stops none) fun _ => engine_stops nofun)
theorem bounded {p : Moves T α} (a b : Fin σ.n) (ho : Orderly (mark κ σ X) p ∅) (h : ∀ (c : Step T → Bool) k s h a b j, Weighs c k s h →
    (∀ i n old, (c (.step i n (.inl (.other (.coin 2 old))))).toNat ≤ j) → (∀ t o (v : Piece → Entry), Weighed c a b t o fun d => (o, v d)) →
    p.Calls c (37 * k + 34 * s + 3 * h + 122 * a + 600 * b + 2 * j)) :
    MoulinBlock.Active.Bounded (handing (κ := κ) (X := X) a b p) 64 64 4 256 1024 1024 2 := by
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
theorem signed_eq (a) (w : Log (heard caps T limits 4).onBoard) :
    (MoulinBlock.Active.logged signed a w).via (MoulinBlock.Active.forget T) = Flat.logged signed' a (across w) := by
  have := delivered_eq w a
  simp only [MoulinBlock.Active.logged, Flat.logged, onLog] at this
  simp only [MoulinBlock.Active.logged, Flat.logged, onLog, signed, signed', via_bind, via_pure, this, (alike w).answered, noted_eq w, corrupt_eq w]
theorem plays (hA : Accepts row (2 ^ 41) 0) : Plays := fun _ _ msg _ _ _ _ _ _ _ _ F₀ Ψ _ _ c ha hb hf =>
  active_pos MoulinBlock.EngineWire.Join.forgets named_readers F₀ Ψ ha hb hf signed_eq
    (path MoulinBlock.EngineWire.Played.plays c (fine0 hA msg) values origin0)
omit [Params] in
theorem passes : Passes := ⟨@plays .small (@Joined.Path.admitted .small).1, @plays .large (@Joined.Path.admitted .small).2⟩
omit [Params] in
theorem meets : Meets := fun {_} => ⟨by simp [AtCaps, caps, limits], fun _ num msg _ _ _ _ a b =>
  bounded a b (orderly_relay num msg) fun _ _ _ _ _ _ _ W hj ha => calls_relay W hj ha num msg⟩
end Block.Active.Bought
