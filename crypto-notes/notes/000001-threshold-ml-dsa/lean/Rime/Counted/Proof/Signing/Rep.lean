import Cost.Proof.ShapeDep
import Rime.Counted.Proof.Base
import Rime.Counted.Proof.Library.ShapeRec
open Cost Rime.Masked
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog PK call sample unif each)
open Cost.Data (code)
open scoped ENNReal
variable {x : Caps} {E : Library} {v w : Val} {c c' c'' : Code} {b j j' m m' m'' : ℕ}

abbrev Records (x : Caps) := List (Party x.G × Note x.G)
abbrev Log (x : Caps) := List (Dig × Party x.G × Note x.G)
def isOffer : Note x.G → Bool | .offer => true | _ => false
def isCommit : Note x.G → Bool | .commit => true | _ => false
def tally (l : Records x) : ℕ × ℕ × ℕ × Finset Dig := (l.countP (isOffer ·.2), l.countP (isCommit ·.2), #(sessionIds l), sessionIds l)
abbrev tallied (j : ℕ) : _root_.Cost.Rep (ℕ × ℕ × ℕ × Finset Dig) := both (upto j) (both (upto j) (both (upto j) asSet))
def tallyAt (j : ℕ) : _root_.Cost.Rep (Records x) := fun l w => l.length ≤ j ∧ tallied j (tally l) w
def logAt (j : ℕ) : _root_.Cost.Rep (Log x) := fun l w =>
  l.length ≤ j ∧ both (upto j) (table (tallyAt j)) (l.countP (isOffer ·.2.2), Rime.under l) w
def boundOn (l : Records x) (msg : Bytes) : List (SignerSet x.G × Dig) :=
  l.filterMap fun p => match p.2 with | .bind S ct y => if y = msg then some (S, ct) else none | _ => none
def gave (l : Records x) : Set (Bytes × Dig × ℕ × Party x.G) := {z | ∃ pts, (z.2.2.2, .answer z.2.1 pts) ∈ l ∧ (z.2.2.1, z.1) ∈ pts}
def recordAt (j : ℕ) : _root_.Cost.Rep (Records x) := fun l w => (∀ z ∈ gave l, z.2.2.1 < x.ρ.K) ∧ tallyAt j l w.fst ∧
  both (table (many (sized 530) j)) asSet (boundOn l, gave l) w.snd
class Counts (r : _root_.Cost.Rep (Records x)) (j : outParam ℕ) (d : outParam Code) : Prop where
  out : ∀ E l w, r l w → Ev E w l (tallyAt j) d 1
instance : Counts (x := x) (tallyAt j) j .id := ⟨fun _ _ _ h => ev_id h⟩
instance : Counts (x := x) (recordAt j) j .fst := ⟨fun _ _ _ h => ⟨_, _, rfl, h.2.1, le_rfl⟩⟩

theorem tallyAt.mono {l : Records x} (h : tallyAt j l w) (e : j ≤ j') : tallyAt j' l w :=
  ⟨h.1.trans e, ⟨h.2.1.1, h.2.1.2.trans e⟩, ⟨h.2.2.1.1, h.2.2.1.2.trans e⟩, ⟨h.2.2.2.1.1, h.2.2.2.1.2.trans e⟩, h.2.2.2.2⟩
theorem logAt.mono {l : Log x} (h : logAt j l w) (e : j ≤ j') : logAt j' l w :=
  ⟨h.1.trans e, ⟨h.2.1.1, h.2.1.2.trans e⟩, fun g => (h.2.2 g).mono e⟩
theorem recordAt.mono {l : Records x} (h : recordAt j l w) (e : j ≤ j') : recordAt j' l w :=
  ⟨h.1, h.2.1.mono e, fun y => (h.2.2.1 y).le ((h.2.2.1 y).1.trans e), h.2.2.2⟩
instance : Blank (tallyAt (x := x) j) [] := ⟨Nat.zero_le _, Blank.out (x := (0, 0, 0, ∅))⟩
instance : Blank (logAt (x := x) j) [] :=
  ⟨Nat.zero_le _, Blank.out (x := 0), fun g => (get_zero _).symm ▸ Blank.out (r := tallyAt j) (x := [])⟩
instance : Blank (recordAt (x := x) j) [] := ⟨fun _ ⟨_, h, _⟩ => (nomatch h), Blank.out (r := tallyAt j) (x := []),
  fun y => (get_zero _).symm ▸ many_nil.2 rfl, asSet_zero fun _ ⟨_, h, _⟩ => nomatch h⟩
instance [h : Fact (j ≤ j')] : _root_.Cost.Sub (tallyAt (x := x) j) (tallyAt j') := ⟨fun _ _ u => u.mono h.out⟩
instance [h : Fact (j ≤ j')] : _root_.Cost.Sub (logAt (x := x) j) (logAt j') := ⟨fun _ _ u => u.mono h.out⟩
instance [h : Fact (j ≤ j')] : _root_.Cost.Sub (recordAt (x := x) j) (recordAt j') := ⟨fun _ _ u => u.mono h.out⟩

def binder : _root_.Cost.Rep (Dig → Bool) := fun f w => ∃ (free : Prop) (s : Finset Dig), both (sized 2) asSet (free, s) w ∧ ∀ d, f d = true ↔ d ∈ s ∨ free
def roomParts (r : Room) := (r.offer, r.commit, r.bind)
abbrev roomAt : _root_.Cost.Rep Room := via roomParts (both (sized 2) (both (sized 2) binder))
section
variable {r : Room}
instance {ρ} [h : Ev E v r (via roomParts ρ) c m] : Ev E v (roomParts r) ρ c m := h.as fun _ => id
instance {ρ x₁ x₂ x₃} [h : Ev E v (x₁, x₂, x₃) ρ c m] : Ev E v (⟨x₁, x₂, x₃⟩ : Room) (via roomParts ρ) c m := h.as fun _ => id
instance {s} [h : Ev E v (roomParts r).1 s c m] : Ev E v r.offer s c m := h
instance {s} [h : Ev E v (roomParts r).2.1 s c m] : Ev E v r.commit s c m := h
instance {s} [h : Ev E v (roomParts r).2.2 s c m] : Ev E v r.bind s c m := h
instance {d : Dig} [h : Ev E v r.bind binder c m] [h' : Ev E v d (sized b) c' m'] :
    Ev E v (r.bind d) (sized 2) (.comp (.ite (ap .get (.comp .snd .fst) .snd) (.num 1) (.comp .fst .fst)) (.pair c c'))
      (m + m' + 1 + 1040 + 1) :=
  (h.two h').comp (m' := 1040) fun _ ⟨u, t, e, ⟨free, s, g, g'⟩, p⟩ => by
    subst e
    have h1 : Ev E (pair u t) s asSet (.comp .snd .fst) 3 := ⟨_, _, rfl, g.2, le_rfl⟩
    have h2 : Ev E (pair u t) free (sized 2) (.comp .fst .fst) 3 := ⟨_, _, rfl, g.1, le_rfl⟩
    have h3 : Ev E (pair u t) d (sized 514) .snd 1 := ev_snd ⟨p.1, p.1 ▸ Small.out d⟩
    have h4 : Ev E (pair u t) (d ∈ s ∨ free) _ _ _ := inferInstance
    exact (h4.bool (g' d)).le (by omega)
end

abbrev content : _root_.Cost.Rep (Session x.ρ x.W) := coded (·.mu.length = 64)
abbrev token : _root_.Cost.Rep (Option ((Dig × Key) × Option (Session x.ρ x.W))) := maybe (both (both (sized 514) (sized 258)) (maybe content))
def linked : _root_.Cost.Rep (Masked.Link x.ρ x.W) := fun l => both (maybe (sized 514)) token (l.offer, l.other)
instance : Blank (linked (x := x)) x.T.empty := ⟨rfl, rfl⟩
abbrev brief : _root_.Cost.Rep (List (Note x.G)) := coded (·.length ≤ 2)
def fine (b : ℕ) : _root_.Cost.Rep (List (Note x.G)) := fun l w => sized b l w ∧ l.length ≤ 2 ∧
  ∀ ct pts, .answer ct pts ∈ l → pts.length ≤ x.ρ.K ∧ ∀ p ∈ pts, p.1 < x.ρ.K ∧ p.2.length = 832
instance : _root_.Cost.Sub (fine (x := x) b) brief := ⟨fun _ _ h => ⟨h.1.1, h.2.1⟩⟩
instance : _root_.Cost.Sub (fine (x := x) b) (sized b) := ⟨fun _ _ h => h.1⟩
abbrev stepped (β : ℕ) (y : Masked.Req x.ρ x.W) : _root_.Cost.Rep (Option y.Rep × Masked.Link x.ρ x.W × List (Note x.G)) :=
  both (sized (2 ^ 23 - 2 ^ 17)) (both linked (fine (β + 2 ^ 21)))

theorem Made.lent {s : ℕ} {P : Code → Library → Fees → Prop} (hs : 1 ≤ s) (h : ∀ E φ, Lends E x φ → Made s fun c => ∀ E φ [Lends E x φ], P c E φ) :
    Made s fun c => ∀ E φ [Lends E x φ], P c E φ := by
  by_cases e : ∃ E φ, Lends E x φ
  · obtain ⟨E, φ, L⟩ := e; exact h E φ L
  · exact ⟨.id, fun E φ L => absurd ⟨E, φ, L⟩ e, hs⟩
end Rime.Counted
