import Rime.Counted.Proof.Kem.Calls
import Rime.Counted.Proof.Kem.Tries
import Rime.Counted.Proof.Steering.StubHash
open Cost Rime.Counted.KeyBox
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 100000
namespace Rime.Counted.Kem
open Classical Function Common Cost.Val Rime.Keygen
open Rime
open Common (Prog call Pair)
open Cost.Data (code)
open Rime.Counted.Library.Programs (asking size_le_of_lt)
open Rime.Counted.Library.Programs.Safe
open Rime.Counted.KeyBox (boxAt key dig)
open scoped ENNReal
variable {x : Caps} {Q α : Type} {E : Library} {δ : ℝ≥0∞} {θ : Ghost x} {φ : Fees} {a t v w : Val} {b j m m' n : ℕ}
  {c c' : Code} {s : Box' x.T}
open Rime.Counted.Protocol (redo)

abbrev prfLow (θ : Ghost x) (φ : Fees) := asking (hiddenPort x φ) (lowPort θ φ)
theorem label_made (x : Caps) : Made 100 fun c => ∀ E φ [Lends E x φ] (θ : Ghost x) δ (sid : Dig) (r : Fin 64),
    _root_.Cost.Ex E δ (prfLow θ φ) (pair (code sid) (code r)) (kemSide (base (T := x.T) (.h (.piece sid x.U r)))) _root_.Cost.dig c (φ.call + 540 * φ.bit + 34100) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ sid r => ?_, ?_⟩
  · have F := rowed E
    have : Has _root_.Cost.dig sid (code sid) := ⟨tight rfl⟩
    have : Has (sized 7) r (code r) := ⟨tight rfl⟩
    exact exLe (ex_side (e := 0) (ex_hash (z := .piece sid x.U r) (f := (inner φ 0).call) Ev.wantCode fun _ => tight rfl)) (by simp only [inner]; omega)
  · exact Sized.out.trans (by decide +kernel)
abbrev stringCode : Code := .comp .ask (.pair (.num 0) (.pair (.num 1) (.pair (.pair (.num 2) (.num 0)) (.pair (.num 6) .snd))))
theorem ex_string (y : Dig) : _root_.Cost.Ex E δ (prfLow θ φ) (pair v (code y)) (call (Sum.inl (Sum.inr (Sum.inr ()), Use.piece y))) (exact (α := Strings))
    stringCode (320 * φ.op + 560) :=
  have s : (pair (num 1) (pair (pair (num 2) (num 0)) (pair (num 6) (code y)))).size ≤ 535 := by
    have := size_tagged 6 (code y); have : (code y).size ≤ 514 := Small.out y; have : Nat.size 2 = 2 := by decide +kernel
    simp only [Val.size, Nat.size_one, Nat.size_zero] at *; omega
  exLe (below (U := hiddenPort x φ) (z := (Sum.inr (Sum.inr ()), Use.piece y)) (s := 535) (f := 320 * φ.op) (n := 16) (y := ())
    (r := fun _ w => w = pair (num 1) (pair (pair (num 2) (num 0)) (pair (num 6) (code y)))) ⟨_, _, rfl, rfl, by decide +kernel⟩
    fun _ g => ⟨⟨_, rfl, ⟨g, trivial⟩, by rw [g]; exact iff_of_false nofun nofun⟩, g ▸ s, le_rfl⟩) (by omega)
theorem with_eq {G : Setting} {T : Signer G} {Z : Type} {V : Z → Type} (ld : Party G) (f : ℕ → Dig → OptionT (Prog Z V) (Option (Fin 64 × Pair))) (s : Box' T) :
    triesWith ld f s = if s.lost ∨ s.won then pure (none, s) else
      (fun o => (o.map (·.1), (o.map (·.2)).getD { s with lost := true })) <$> if s.piece = none then (starAt s ld).elim (pure none) fun k =>
        s.seen.elim (pure none) fun y => (fun o => o.map fun r => (r.map (·.1), { s with piece := some r })) <$> (f k y.2.2.1).run else pure none := by
  unfold triesWith
  split_ifs with h g
  · rfl
  · rw [g]
    cases starAt s ld with
    | none => rfl
    | some k =>
      cases s.seen with
      | none => rfl
      | some y => exact ((bind_bind _ _ _).trans (congrArg _ (funext fun o => by cases o <;> rfl))).symm
  · obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 g
    rw [e]; rfl
def triesPrice (x : Caps) : Price :=
  { a := redo x * (pieceSteps + Protocol.redraw x + 37700) + 2000, call := redo x, bit := 540 * redo x, op := 320 * redo x }
theorem tries_made (x : Caps) : Made 112000 fun c => ∀ E φ [Lends E x φ] (θ : Ghost x) δ a j (s : Box' x.T) w t, boxAt a j s t →
    _root_.Cost.Ex E δ (prfLow θ φ) (pair w t) (prfAnswer (T := x.T) x.U x.dl .tries s) (both (exact (α := Option (Option (Fin 64)))) (boxAt a j)) c
                  ((triesPrice x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ a j s w t hs => ?_, ?_⟩
  · have F := rowed E
    have : Has _ s t := ⟨hs⟩
    dsimp only [prfAnswer]
    rw [with_eq]
    apply exLe
    · apply exInto (r := both (maybe (coded fun _ => True)) (boxAt a j)) fun _ _ g => ⟨(exact_of_maybe g.1).1, g.2⟩
      apply ex_refuse hs
      apply exIte inferInstance
      on_goal 2 => exact fun _ => exPure evNone
      intro _
      apply exElim (cnt) Ev.want (exPure evNone)
      intro k
      apply exElim (seenRep) Ev.want (exPure evNone)
      intro y
      apply exMap (r := tried)
      · exact Ex.from (Ev.want (e := y.a.2.2.1) (r := _root_.Cost.dig)) fun _ g => g.1 ▸
          ex_tries (fun r => (label_made x).spec E φ θ δ _ r) fun l => ex_string l
      · intro o
        apply Ev.caseOption (r := maybe (both (sized 7) (pairs 9)))
          (fun o : Tried => o.map fun r => (r.map (·.1), ({ s with piece := some r } : Box' x.T))) (ev_snd o.ok) evNone
        intro r
        change Ev E _ (some (r.a.map (·.1), { s with piece := some r.a })) _ _ _
        exact (evPair (r := coded fun _ => True) ((Ev.want (e := r.a.map (·.1)) (r := maybe (sized 7))).encoded) (Ev.want (r := boxAt a j))
          (fun _ g => ⟨g.1, trivial⟩) fun _ => id).tag 1 fun _ g => ⟨rfl, g⟩
    · simp only [triesPrice, Price.at, Nat.size_one]; ring_nf; omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Kem
