-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.PkDealView`.
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyDeal
import MoulinMajority.Adaptive.Static.Proof.Packed.Plan
import MoulinMajority.Adaptive.Static.Proof.Packed.SizeForms
open Cost MoulinMajority.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.PkDeal
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Adaptive.Code.Early
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}

structure PView (t : Task G) (w : Val) : Prop where
  ok : Ok t
  d : upto 63 (deg t) (Code.place 0 w)
  c : upto 128 (polysPerUnit t) (Code.place 1 w)
  T : upto 16 (attemptGroups t) (Code.place 2 w)
  B : upto 45056 (polysPerVector t) (Code.place 3 w)
  width : upto 128 (Packed.width t) (Code.place 4 w)
  mixing : upto 11264 (Packed.mixing t) (Code.place 5 w)
  tied : upto 15048 (Packed.tied t) (Code.place 6 w)
  rest : sides (upto (2 ^ 18)) (Packed.rest t) (Code.place 7 w)
  count : sides (_root_.Cost.both (upto (2 ^ 21)) (upto (2 ^ 17))) (Packed.count t) (Code.place 8 w)
  k1 : upto 2048 ((plan t).k1) (Code.place 9 w)
  k2 : upto 2049 ((plan t).k2) (Code.place 10 w)
  place : sides (lower 12 (upto (2 ^ 22))) (Packed.place t) (Code.place 11 w)
  start : lower 13 (upto (2 ^ 21)) (Packed.start t) (Code.place 12 w)
  zeroed : lower 12 (upto (2 ^ 20)) (Packed.zeroed t) (Code.place 13 w)
  coverings : upto (2 ^ 19) (coverDealings t) (Code.place 14 w)
  seats : sides (many (seatOf t) 128) (holders t) (Code.place 15 w)
  degree : sides (upto 63) (Packed.degree t) (Code.place 16 w)
  roots : upto (2 ^ 20) (Packed.roots t) (Code.place 17 w)
def pview : _root_.Cost.Rep (Task G) := PView
section
variable {t : Task G} [h : Ev E v t pview c m]
scoped instance : Ev E v (deg t) (upto 63) (.comp (placeCode 0) c) (m + (2 * 0 + 1) + 1) := h.place 0 fun _ u => u.d
scoped instance : Ev E v (polysPerUnit t) (upto 128) (.comp (placeCode 1) c) (m + (2 * 1 + 1) + 1) := h.place 1 fun _ u => u.c
scoped instance : Ev E v (attemptGroups t) (upto 16) (.comp (placeCode 2) c) (m + (2 * 2 + 1) + 1) := h.place 2 fun _ u => u.T
scoped instance : Ev E v (polysPerVector t) (upto 45056) (.comp (placeCode 3) c) (m + (2 * 3 + 1) + 1) := h.place 3 fun _ u => u.B
scoped instance : Ev E v (Packed.width t) (upto 128) (.comp (placeCode 4) c) (m + (2 * 4 + 1) + 1) := h.place 4 fun _ u => u.width
scoped instance : Ev E v (mixing t) (upto 11264) (.comp (placeCode 5) c) (m + (2 * 5 + 1) + 1) := h.place 5 fun _ u => u.mixing
scoped instance : Ev E v (tied t) (upto 15048) (.comp (placeCode 6) c) (m + (2 * 6 + 1) + 1) := h.place 6 fun _ u => u.tied
scoped instance : Ev E v (rest t) (sides (upto (2 ^ 18))) (.comp (placeCode 7) c) (m + (2 * 7 + 1) + 1) := h.place 7 fun _ u => u.rest
scoped instance : Ev E v (count t) (sides (_root_.Cost.both (upto (2 ^ 21)) (upto (2 ^ 17)))) (.comp (placeCode 8) c) (m + (2 * 8 + 1) + 1) := h.place 8 fun _ u => u.count
scoped instance : Ev E v ((plan t).k1) (upto 2048) (.comp (placeCode 9) c) (m + (2 * 9 + 1) + 1) := h.place 9 fun _ u => u.k1
scoped instance : Ev E v (Packed.place t) (sides (lower 12 (upto (2 ^ 22)))) (.comp (placeCode 11) c) (m + (2 * 11 + 1) + 1) := h.place 11 fun _ u => u.place
scoped instance : Ev E v (start t) (lower 13 (upto (2 ^ 21))) (.comp (placeCode 12) c) (m + (2 * 12 + 1) + 1) := h.place 12 fun _ u => u.start
scoped instance : Ev E v (zeroed t) (lower 12 (upto (2 ^ 20))) (.comp (placeCode 13) c) (m + (2 * 13 + 1) + 1) := h.place 13 fun _ u => u.zeroed
scoped instance : Ev E v (coverDealings t) (upto (2 ^ 19)) (.comp (placeCode 14) c) (m + (2 * 14 + 1) + 1) := h.place 14 fun _ u => u.coverings
scoped instance : Ev E v (holders t) (sides (many (seatOf t) 128)) (.comp (placeCode 15) c) (m + (2 * 15 + 1) + 1) := h.place 15 fun _ u => u.seats
scoped instance : Ev E v (degree t) (sides (upto 63)) (.comp (placeCode 16) c) (m + (2 * 16 + 1) + 1) := h.place 16 fun _ u => u.degree
scoped instance : Ev E v (roots t) (upto (2 ^ 20)) (.comp (placeCode 17) c) (m + (2 * 17 + 1) + 1) := h.place 17 fun _ u => u.roots
end

def pk0 : _root_.Cost.Rep (Ctx G) := fun x w => ctx0 x w ∧ pview x.t (place 3 w)
def pk : _root_.Cost.Rep (Ctx G) := fun x w => pk0 x w ∧ sides vals (Packed.points x.t x.i x.o) (place 4 w)
section
variable {x : Ctx G}
scoped instance : _root_.Cost.Sub (pk : _root_.Cost.Rep (Ctx G)) ctx0 := ⟨fun _ _ u => u.1.1⟩
scoped instance (priority := 430) [h : Ev E v x pk c m] : Ev E v x pk0 c m := h.as fun _ u => u.1
scoped instance (priority := 430) [h : Ev E v x pk0 c m] : Ev E v x ctx0 c m := h.as fun _ u => u.1
scoped instance [h : Ev E v x pk0 c m] : Ev E v x.t pview (.comp (placeCode 3) c) (m + (2 * 3 + 1) + 1) := h.place 3 fun _ u => u.2
scoped instance [h : Ev E v x pk c m] : Ev E v (Packed.points x.t x.i x.o) (sides vals) (.comp (placeCode 4) c) (m + (2 * 4 + 1) + 1) :=
  h.place 4 fun _ u => u.2
theorem pk0.ok (h : pk0 x w) : Ok x.t := h.2.ok
theorem pk.ok (h : pk x w) : Ok x.t := h.1.2.ok
end
end MoulinMajority.Adaptive.Code.PkDeal
