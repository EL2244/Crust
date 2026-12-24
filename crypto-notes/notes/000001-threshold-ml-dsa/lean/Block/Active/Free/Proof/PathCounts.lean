import Block.Active.Bought.Proof.Top
import Block.Active.Free.Witness
/-! # The counts of the relay and the forger with no command -/
set_option maxRecDepth 8000
noncomputable section
namespace Block.Active.Bought.Freed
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
set_option linter.all false
variable [Params]
variable {T : Tools G₃} {α K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
theorem few {p : Moves T α} (a b : Fin σ.n) (h : ∀ (c : Step T → Bool) k s h a b, Weighs c k s h →
    (∀ t o (v : Piece → Entry), Weighed c a b t o fun d => (o, v d)) →
    p.Calls c (37 * k + 34 * s + 3 * h + 122 * a + 600 * b)) :
    MoulinBlock.Active.Keyed.Few (handing (κ := κ) (X := X) a b p) 64 64 4 256 1024 1024 2 := by
  have lift {o : Step T ⊕ Crossed.Asks (plan T) κ σ X → Bool} {m n} (e : ∀ y, o (.inr y) = false) (h : p.Calls (o <| .inl ·) m) (le : m ≤ n) (x) :
      (handing (κ := κ) (X := X) a b p x).Calls o n := by
    have z (y) (k : ℕ) : (o (.inr y)).toNat ≤ k := by rw [e]; exact Nat.zero_le _
    refine ⟨z .., fun _ => ⟨z .., fun _ => ⟨z .., fun _ => ⟨z .., fun _ => ?_⟩⟩⟩⟩
    simp only [e, Bool.toNat_false, Nat.sub_zero]
    exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) h).mono ((one_mul _).le.trans le)
  have one (x : Bool) : x.toNat ≤ 1 := Bool.toNat_le x
  have z {t o v} {c : Step T → Bool} (e : ∀ x, c (.ideal none (.inl (.engine (.inl x)))) = false) : Weighed c 0 0 t o v := fun x _ => by rw [e]; exact Nat.zero_le _
  refine ⟨lift (fun _ => rfl) (h _ 1 0 0 0 0 ⟨fun _ => one _, fun _ _ _ _ => le_rfl, fun _ => le_rfl, rfl⟩ fun _ _ _ => z fun _ => rfl) (by decide),
    lift (fun _ => rfl) (h _ 0 1 0 0 0 ⟨fun _ => le_rfl, fun _ _ _ _ => one _, fun _ => le_rfl, rfl⟩ fun _ _ _ => z fun _ => rfl) (by decide),
    lift (fun _ => rfl) (h _ 0 0 1 0 0 ⟨fun _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ => one _, rfl⟩ fun _ _ _ => z fun _ => rfl) (by decide),
    lift (fun _ => rfl) (h _ 0 0 0 1 0 ⟨fun _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ => le_rfl, rfl⟩
      fun _ _ _ x _ => by cases x <;> first | exact one _ | exact le_rfl) (by decide),
    lift (fun _ => rfl) (h _ 0 0 0 0 1 ⟨fun _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ => le_rfl, rfl⟩
      fun _ _ _ x _ => by cases x <;> first | exact one _ | exact le_rfl) (by decide),
    lift (fun _ => rfl) (h _ 0 0 0 0 1 ⟨fun _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ => le_rfl, rfl⟩
      fun _ _ _ x _ => by cases x <;> first | exact one _ | exact le_rfl) (by decide), fun j x => ?_, le_rfl⟩
  · exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨(Bool.toNat_le _).trans one_le_two, fun _ =>
      ⟨(Bool.toNat_le _).trans (Nat.le_sub_of_add_le (Nat.add_le_add_left (Bool.toNat_le _) 1)), fun _ => Prog.Calls.mono (a := 0)
        (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)) (Nat.zero_le _)⟩⟩⟩⟩
omit [Params] in
theorem meets : MoulinBlock.Active.Free.Meets := fun {_} => ⟨by simp [AtCaps, caps, limits], fun T num msg _ _ _ _ a b => ⟨
  few a b fun _ _ _ _ _ _ W ha => (Prog.Calls.map (Few.bind (few_opening W (ha _ _)) fun x => few_block W (ha _ _))).mono (by omega),
  few a b fun _ _ _ _ _ _ W ha => Prog.Calls.bind_le (few_opening W (ha _ _))
    (fun _ => few_bet W (fun key y => (⟨⟨key, com⟩, msg, take 48 y, offsetVec 0, fun _ => false⟩ : Forgery τ)) _ msg) (by omega)⟩⟩
end Block.Active.Bought.Freed
