import RobustTools.Statement.Keys
import Common.Tools.Law
/-! # Tools for robust signers on seeds: words

A *word* hides the messages of a set `P` of senders at one place, and vanishes on a set `σ` of slots. It comes from the seeds of all
holders, so any set of senders has words with no set-up of its own. This file holds Lemma W: the distribution of the hidden part, and
the game in which places are sent, packed or unpacked, under labels that stand for views. -/
noncomputable section
namespace RobustTools
open Finset Function Classical Common
open SeedEngine (Points Sets Slots lagrange)
open scoped Polynomial ENNReal

/-- The coefficients that a stream gives for a polynomial `r_U`. -/
abbrev Coeffs (H R : Type) [Fintype H] := Fin (Fintype.card H) → R

section Words
variable {H R S : Type} [Fintype H] [CommRing R] {π : Points H R} (T : Slots π S) {f : ℕ} (P : Finset H) (σ : Finset S)
/-- `z_U(z)`, for the monic polynomial with zeros on `σ` and on `U ∩ P`, and at no holder outside `P`. -/
def zeros (U : Finset H) (z : R) : R := (∏ s ∈ σ, (z - T.a s)) * ∏ u ∈ U ∩ P, (z - π.x u)
/-- The number of coefficients of `r` for which `z_U r` has degree under `|P|`. -/
def room (U : Finset H) : ℕ := #P - #σ - #(U ∩ P)
/-- The piece `z_U(p_j) r_U(p_j)` of the word of `j`. -/
def wordPiece (r : Sets H f → Coeffs H R) (j : H) (U : Sets H f) : R :=
  zeros T P σ U.1 (π.x j) * ∑ i with i.val < room P σ U.1, r U i * π.x j ^ i.val
/-- The word `w_j`. With `only F r` for `r` it is the part that the family `F` gives. -/
def word (r : Sets H f → Coeffs H R) (j : H) : R := ∑ U : Sets H f with j ∉ U.1, wordPiece T P σ r j U
/-- The point of holder `l` on the wire whose value at `p_j` is the word of `j`. -/
def wordPoint (r : Sets H f → Coeffs H R) (j l : H) : R := π.point (π.x j) (wordPiece T P σ r j) l
/-- The values `w` of the senders lie on a polynomial of degree under `|P|` that is zero on `σ`, and they are zero on `C`. -/
def IsWord (C : Finset H) (w : H → R) : Prop := (∀ s ∈ σ, T.decode P w s = 0) ∧ ∀ l ∈ C ∩ P, w l = 0
/-- `I_s(z)`, with the value 1 at the slot `s` and zeros at the other slots of `σ`. -/
def basis (s : S) (z : R) : R := ∏ t ∈ σ.erase s, (z - T.a t) * Ring.inverse (T.a s - T.a t)
/-- The value at `p_j` of the polynomial with the values `τ` on `σ` and `y` on the holders of `E`. -/
def extend (τ : S → R) (E : Finset H) (y : H → R) (j : H) : R := lagrange (Sum.elim T.a π.x) (σ.disjSum E) (Sum.elim τ y) (π.x j)
end Words

/-- **Words are linear, read the own seeds only, and vanish on the slots.** The points of the wire of a word read seeds without `j`
and without their holder, and share the word at `p_j`. -/
def WordForm : Prop := ∀ (H R S : Type) [Fintype H] [CommRing R] (π : Points H R) (T : Slots π S) (f : ℕ) (P : Finset H) (σ : Finset S)
    (r r' : Sets H f → Coeffs H R),
  word T P σ (r + r') = word T P σ r + word T P σ r' ∧ IsWord T P σ ∅ (word T P σ r) ∧
  ∀ j, ((∀ U : Sets H f, j ∉ U.1 → r U = r' U) → word T P σ r j = word T P σ r' j) ∧
    (∀ l, (∀ U : Sets H f, j ∉ U.1 → l ∉ U.1 → r U = r' U) → wordPoint T P σ r j l = wordPoint T P σ r' j l) ∧
    π.Shares (π.x j) Set.univ f (wordPoint T P σ r j) (word T P σ r j)

/-- **A hidden family gives each word that is zero on `C`,** and no other. -/
def WordSpan : Prop := ∀ (H R S : Type) [Fintype H] [CommRing R] (π : Points H R) (T : Slots π S) (f : ℕ) (C P : Finset H) (σ : Finset S)
    (F : Finset (Sets H f)), Hides C F → 2 * f + #σ ≤ #P → ∀ w,
  IsWord T P σ C w ↔ ∃ r : Sets H f → Coeffs H R, ∀ j ∈ P, word T P σ (only F r) j = w j

/-- **`D` honest values are free, and fix the rest,** for `D = |P| - |σ| - |C ∩ P|`. -/
def WordFree : Prop := ∀ (H R S : Type) [Fintype H] [CommRing R] (π : Points H R) (T : Slots π S) (C P E : Finset H) (σ : Finset S),
  E ⊆ P \ C → #σ + #(C ∩ P) ≤ #P →
    (#E ≤ room P σ C → ∀ y : H → R, ∃ w, IsWord T P σ C w ∧ ∀ l ∈ E, w l = y l) ∧
    (room P σ C ≤ #E → ∀ w, IsWord T P σ C w → ∀ j ∈ P, w j = extend T σ 0 (C ∩ P ∪ E) w j)

/-- **The hidden part is uniform among the words that are zero on `C ∩ P`** (Lemma W, first sentence). -/
def WordLaw : Prop := ∀ (H R S : Type) [Fintype H] [CommRing R] [Fintype R] (π : Points H R) (T : Slots π S) (f : ℕ) (C P : Finset H)
    (σ : Finset S) (F : Finset (Sets H f)), Hides C F → 2 * f + #σ ≤ #P →
  (unif (Sets H f → Coeffs H R)).map (fun r j => if j ∈ P then word T P σ (only F r) j else 0) =
    given (unif (H → R)) fun w => IsWord T P σ C w ∧ ∀ j ∉ P, w j = 0

/-- **What the coordinator reads.** Packed on `σ`, messages `Σ_s I_s(p_j) y_s(j) + w_j` decode to the values that the `y_s` share with
degree `2f`. Unpacked, messages `Σ_s L_{j,s} φ_s(j) + L_{j,1} w_j` add up to the sum of the values of the parts `φ_s`. -/
def WordDecodes : Prop := ∀ (H R S : Type) [Fintype H] [CommRing R] [Fintype S] (π : Points H R) (T : Slots π S) (f : ℕ) (P : Finset H)
    (r : Sets H f → Coeffs H R) (y : S → H → R) (τ : S → R),
  (∀ σ : Finset S, 2 * f + #σ ≤ #P → (∀ s ∈ σ, π.Shares (T.a s) P (2 * f) (y s) (τ s)) → ∀ s ∈ σ,
    T.decode P (fun j => ∑ t ∈ σ, basis T σ t (π.x j) * y t j + word T P σ r j) s = τ s) ∧
  ∀ s₁ d, d < #P → (∀ s, π.Shares (T.a s) P d (y s) (τ s)) →
    ∑ j ∈ P, (∑ s, π.weight (T.a s) P j * y s j + π.weight (T.a s₁) P j * word T P {s₁} r j) = ∑ s, τ s

/-- **A later message follows from true replies, the terms of `C` and earlier messages.** Here `t` holds the terms of all senders, and `m` the
messages of the honest senders in `E`. Packed, the term of `j` plus the point of the word through the earlier ones is a Lagrange sum over the
slots, the terms of `C` and these messages. Unpacked, it is the sum of all terms, less those of `C` and these messages. -/
def WordLater : Prop := ∀ (H R S : Type) [Fintype H] [CommRing R] (π : Points H R) (T : Slots π S) (C P E : Finset H) (σ : Finset S)
    (t m : H → R) (j : H), E ⊆ P \ C → j ∈ P →
  (room P σ C ≤ #E → t j + extend T σ 0 (C ∩ P ∪ E) (fun l => if l ∈ C then 0 else m l - t l) j =
    extend T σ (T.decode P t) (C ∩ P ∪ E) (fun l => if l ∈ C then t l else m l) j) ∧
  (E = (P \ C).erase j → j ∉ C → t j - ∑ l ∈ E, (m l - t l) = ∑ l ∈ P, t l - ∑ l ∈ C ∩ P, t l - ∑ l ∈ E, m l)

/-- **The count for a completion** (Lemma W, last sentence). A place completes at the honest message number `D + 1`. This is
`2f + 1 - |C|` or more, and at an unpacked place it is the number of honest senders. -/
def WordCount : Prop := ∀ (H S : Type) (f : ℕ) (C P : Finset H) (σ : Finset S), #C ≤ f → 2 * f + #σ ≤ #P →
  2 * f + 1 ≤ room P σ C + 1 + #C ∧ (#σ = 1 → room P σ C + 1 = #(P \ C))

/-! ## The game -/

/-- Labels, which stand for a name, a round and a digest, and positions, each with its ring, points and slots. -/
structure Wording (H : Type) (f : ℕ) where
  (Label Pos S : Type)
  R : Pos → Type
  [labels : Fintype Label] [places : Fintype Pos] [ring : ∀ p, CommRing (R p)] [fin : ∀ p, Fintype (R p)]
  pts : ∀ p, Points H (R p)
  slots : ∀ p, Slots (pts p) S
  corrupt : Finset H
  hidden : Finset (Sets H f)

attribute [instance] Wording.labels Wording.places Wording.ring Wording.fin

/-- The senders of a place, and its slots: a set if it is packed, and slot 1 if it is not. -/
structure Shape (H S : Type) where (P : Finset H) (how : Finset S ⊕ S)
/-- The zeros of the words. -/
def Shape.σ {H S : Type} (a : Shape H S) : Finset S := a.how.elim id fun s => {s}

namespace Wording
variable {H : Type} [Fintype H] {f : ℕ} (G : Wording H f)
/-- An element for each position. -/
abbrev Msg := (p : G.Pos) → G.R p
/-- The streams of words. -/
abbrev Table := G.Label → (p : G.Pos) → Sets H f → Coeffs H (G.R p)
/-- Holder `j` sends under the label `g` at each position whose senders hold it. Its term `t` holds all but the hidden part of the word.
A position with no sender is not in use. A holder sends at all its positions of a label in one act. -/
structure Send where (g : G.Label) (j : H) (frame : G.Pos → Shape H G.S) (t : G.Msg)
/-- What each holder has sent under each label, and whether the caller has fouled. -/
structure Log where (sent : G.Label → H → Option ((G.Pos → Shape H G.S) × G.Msg × G.Msg)) (foul : Prop)
def Log.start : G.Log := ⟨fun _ _ => none, False⟩
variable {G}
/-- The honest step: the term plus the hidden part of `w_j`, or of `L_{j,1} w_j` at an unpacked place. -/
def real (w : G.Table) (c : G.Send) : G.Msg := fun p =>
  let a := c.frame p
  if c.j ∈ a.P then c.t p + a.how.elim (fun _ => 1) (fun s => (G.pts p).weight ((G.slots p).a s) a.P c.j) *
    word (G.slots p) a.P a.σ (only G.hidden (w c.g p)) c.j else 0
namespace Log
variable (L : G.Log) (c : G.Send)
/-- The honest senders of a place that have sent under this label. -/
def earlier (p : G.Pos) : Finset H := {l ∈ (c.frame p).P \ G.corrupt | L.sent c.g l ≠ none}
/-- Message less term. -/
def gap (p : G.Pos) (l : H) : G.R p := ((L.sent c.g l).map fun y => y.2.2 p - y.2.1 p).getD 0
/-- The simulated message. The first `D` messages are the uniform values `u`. A later packed one is its term plus the point of the word
through the earlier ones, and the last unpacked one makes the honest messages sum to the honest terms. -/
def message (u : G.Msg) : G.Msg := fun p =>
  let a := c.frame p
  if c.j ∈ a.P then
    if #(L.earlier c p) < room a.P a.σ G.corrupt then u p else c.t p + a.how.elim
      (fun σ => extend (G.slots p) σ 0 (G.corrupt ∩ a.P ∪ L.earlier c p) (L.gap c p) c.j) fun _ => -∑ l ∈ L.earlier c p, L.gap c p l
  else 0
/-- The promises: an honest sender, one message for each label, one frame for each label, and `|P| - |σ| ≥ 2f` where it sends. -/
def Fouls : Prop := c.j ∈ G.corrupt ∨ L.sent c.g c.j ≠ none ∨ (∃ l y, L.sent c.g l = some y ∧ y.1 ≠ c.frame) ∨
  ∃ p, c.j ∈ (c.frame p).P ∧ #(c.frame p).P < 2 * f + #(c.frame p).σ
end Log
/-- The simulation. -/
def ideal (c : G.Send) (L : G.Log) : PMF (G.Msg × G.Log) := (unif G.Msg).map fun u =>
  let m := L.message c u
  (m, ⟨update L.sent c.g (update (L.sent c.g) c.j (some (c.frame, c.t, m))), L.foul ∨ L.Fouls c⟩)
end Wording

/-- **Places under words** (Lemma W, second sentence: the claims on covers and on pads, for any senders and slots). Off a foul, each caller
gets one distribution from the honest steps on a uniform table and from the simulation. The simulation is written with the terms of
honest senders, and `WordLater` shows that it reads only true replies and the terms of `C`. -/
def Words : Prop := ∀ (H : Type) [Fintype H] (f : ℕ) (G : Wording H f), Hides G.corrupt G.hidden →
  ∀ (α : Type) (A : Prog G.Send (fun _ => G.Msg) α),
    Within ((unif G.Table).bind fun w => fixed (Wording.real w) A) (lawWith Wording.ideal A (.start G)) (·.foul) 0

end RobustTools
