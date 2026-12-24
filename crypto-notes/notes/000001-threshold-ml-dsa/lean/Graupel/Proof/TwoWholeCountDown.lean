import Graupel.Proof.TwoWholeCountDownSpec
import Graupel.Proof.TwoWholeWideMoreCount
import Graupel.Proof.WholeCountDown
open Common.Hop Graupel.Proof.Commit Graupel.Reductions
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Counts calls_lot calls_opens calls_then handle steps_of)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Whole
export Graupel.Proof.Whole (steps_empty)
end Graupel.Proof.Two.Whole
noncomputable section
namespace Graupel.Proof.Two.Whole
open Classical Finset Function Graupel.Proof.Games Common Graupel.Proof.Two.Up
open Common (Gains Layer Sends onBelow onSide)
open Common.Hop (Weigh)
open Graupel.Proof.Sign (Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Two.Up.Held (Rosters Look)
variable {I Q α I' Q' α' β Z : Type} {E : Engine} {S : Up.Setup E}
  {d d' e g k m n s w : ℕ}

variable (T : Rosters S) (N : Wide.Links S) (C : Caps)
attribute [local irreducible] Wide.Late.look in
theorem side_toHanded : (toHanded T N C α).Steps Wide.Op.isOra (onSide fun _ => true) (fun _ => True) 128 := by
  have below {γ : Type} (x : Held.Ask S) (f : _ → Wide.Lower C S γ) {j} (u : ∀ y, Law.Calls (onSide fun _ => true) (f y) j) :
      Law.Calls (onSide fun _ => true) (call (Sum.inl x) >>= f : Wide.Lower C S γ) j := ⟨j.zero_le, u⟩
  have look (s : Wide.Late C S) (st y) : Law.Calls (onSide fun _ => true) (s.look st y) 1 := by
    rcases Classical.em (∃ x h, s.lots.stage h = .opened st (y, x)) with h | h
    · rw [Wide.Late.look, dif_pos h]; trivial
    · rw [Wide.Late.look, dif_neg h]; exact calls_one _
  have looks (s : Wide.Late C S) (P st L) : Law.Calls (onSide fun _ => true) (s.looks P st L) 128 := by
    unfold Wide.Late.looks
    exact calls_each (n := 1) fun k => calls_ite (look ..) trivial
  have opening (s : Wide.Late C S) (h x) : Law.Calls (onSide fun _ => true) (s.opening h x) 0 := Law.calls_map.2 (calls_opens ..)
  refine steps_of (fun _ => below _ _ fun _ => below _ _ fun _ => below _ _ fun _ => trivial) (fun x s hx => Law.calls_map.2 ?_)
    fun _ _ => trivial
  rcases x with z | ⟨r, j, U⟩ | ⟨r, j, U, L⟩ | ⟨st, y, u⟩ | ⟨t, B⟩ | ⟨t, W, m⟩ | _ | _ | x
  · exact (hx rfl).elim
  all_goals simp only [Wide.imitating]
  · cases Option.filter _ (handle (C := C) (E := E) none r)
    exacts [trivial, calls_then (calls_lot ..) (Nat.zero_le _)]
  · cases handle (C := C) (E := E) none r
    · trivial
    · exact calls_add (m := 0) (calls_ite (calls_add (m := 0) (looks ..) fun _ => below _ _ fun _ _ _ => trivial)
        (Law.calls_map.2 (calls_sample _))) fun _ => opening ..
  · refine Law.calls_map.2 ?_
    unfold State.test State.read
    split_ifs
    · trivial
    · refine Law.calls_map.2 ?_
      cases s.2.lots.place st u
      exacts [trivial, Law.calls_mono (n := 2) ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ (by omega)]
  · cases t.handle (C := C)
    exacts [trivial, calls_then (calls_lot ..) (Nat.zero_le _)]
  · cases t.handle (C := C)
    · trivial
    · exact calls_add (m := 0) (calls_ite (calls_add (m := 0) (looks ..) fun _ => below _ _ fun _ => trivial) (calls_sample _))
        fun _ => opening ..
  · exact Law.calls_map.2 (calls_ite (below _ _ fun _ => trivial) (calls_sample _))
  · exact Law.calls_map.2 (calls_ite (fun _ _ => below _ _ fun _ => trivial) fun _ _ _ _ => trivial)
  · exact below _ _ fun _ => trivial
theorem side_toHeld (look : Look S α β) : (toHeldWith T look).Steps Held.Ask.isOra (onSide fun _ => true) (fun _ => True) 128 := by
  have bare (q : Held.Step S) (D) : Law.Calls (onSide fun _ => true) (Held.bare T q D) 128 := by
    have read (cell hidden known) : Law.Calls (onSide fun _ => true)
        (Offsets.streams (fun z => (call (Sum.inr z) : Held.Under S _)) cell hidden known) 128 :=
      calls_each (n := 1) fun _ => calls_ite (calls_one _) trivial
    cases q <;> simp only [Held.bare, Offsets.Setting.answer] <;> try trivial
    all_goals split <;> try trivial
    · exact calls_ite (calls_add (m := 0) (read ..) fun _ _ _ => trivial) trivial
    · exact calls_ite (calls_add (m := 0) (read ..) fun _ => trivial) trivial
  refine steps_of (fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ _ _ => trivial⟩⟩⟩) (fun x s hx => ?_)
    fun _ _ => trivial
  rcases x with e | ⟨x, r, name⟩ | q | ⟨p, ρ⟩
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · cases x <;> first | exact ⟨Nat.zero_le _, fun _ => trivial⟩ | exact calls_ite ⟨Nat.zero_le _, fun _ => trivial⟩ trivial
  · exact calls_ite trivial (Law.calls_map.2 (bare ..))
  · refine calls_ite (calls_add (m := 0) (bare ..) ?_) trivial
    rintro ⟨_ | ⟨k, i, v⟩, D⟩
    · trivial
    · refine Law.calls_map.2 ?_
      cases s.y k
      exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
def HeldCounts : Prop := ∀ (E : Sign.Engine) (S : Up.Setup E) (T : Rosters S),
  (∀ (α β : Type) (look : Look S α β), Counts (toHeldWith T look) Held.Ask.isOra Held.Call.isOra id 3 1) ∧
  ∀ C H α, Counts (toSign T C H α) Held.Call.isOra Sign.Call.isOra id 133 1
theorem layered_of (held : HeldCounts) : Layered := fun C E S T N H α _ look =>
  have a := Wide.counts_control T N C α; have b := Wide.counts_toHanded T N C α
  have c := (held E S T).1 _ _ look; have d := (held E S T).2 C H α
  ⟨⟨a.profile, a.calls, a.sends, @steps_empty _ _ _ _ _ _ _ _ _ _ (inferInstanceAs (IsEmpty Empty))⟩,
    ⟨b.profile, b.calls, b.sends, side_toHanded ..⟩, ⟨c.profile, c.calls, c.sends, side_toHeld ..⟩,
    d.profile, d.calls, d.sends, @steps_empty _ _ _ _ _ _ _ _ _ _ (inferInstanceAs (IsEmpty Empty))⟩
end Graupel.Proof.Two.Whole
