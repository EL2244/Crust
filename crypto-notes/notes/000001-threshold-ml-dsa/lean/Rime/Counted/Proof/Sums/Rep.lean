import Rime.Counted.Proof.Library.Tables.KeyRead
import Rime.Counted.Proof.Library.Tables.Thin
import Rime.Counted.Proof.Plan
import Rime.Counted.Proof.Signing.Pt
import Rime.Counted.Proof.Sums.Base
open Cost Rime.Counted.Library.Tables Rime.Counted.Signing
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Sums
open Classical Finset Cost.Val Common
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Cost.Data (code)
open scoped ENNReal
open Rime.Share (Above Tok Entry Stem)
open Rime.Counted.Library.Tables (Tab Since)
open Function (update)
variable {E : Library} {v w a : Val} {c c' d d' : Code} {b j j' k m m' n N : ℕ} {ρ : Row} {W : World ρ.n} {x : Caps} {φ : Fees}

abbrev Cells (x : Caps) := Stem x.ρ × Seed → Option (Dig × Masked.Wraps x.ρ)
def top (g : Option (Group x.G)) (f : Cells x) := (g, f)
def front (a : Val) (j : ℕ) : _root_.Cost.Rep (Option (Group x.G) × Cells x) := fun y w =>
  cellsAt x j ⟨0, 0, 0, none, fun _ => none, y.1, fun _ => ⟨none, none⟩, [], y.2, []⟩ w ∧ (y.1 = none → w.snd.snd = num 0) ∧ Since 400 a w.snd
instance : _root_.Cost.Sub (front (x := x) a j) (front a (j + 1)) :=
  ⟨fun _ _ ⟨⟨h1, ⟨⟨i, l, e⟩, h2⟩, h3⟩, h4⟩ => ⟨⟨h1, ⟨⟨i, l.trans (Nat.le_succ j), e⟩, h2⟩, h3⟩, h4⟩⟩
theorem front_zero : front (x := x) (num 0) 0 (none, fun _ => none) (num 0) :=
  ⟨⟨rfl, ⟨⟨0, le_rfl, rfl⟩, Thin.lean_zero _, fun _ => ⟨0, get_zero _, Nat.zero_le _⟩, Lat.since_zero⟩,
    fun _ _ _ h => absurd rfl h, fun _ h => nomatch h⟩, fun _ => rfl, Lat.since_zero⟩
theorem front_name {f : Cells x} (g : Group x.G) (h : front a j (none, f) w) : front a j (some g, f) (pair (code (some g.gid)) w.snd) := by
  obtain ⟨⟨-, h2, h3, -⟩, h4, h5⟩ := h
  have e (p) : f p = none := by_contra fun e => nomatch h3 p.1.1 p.1.2 p.2 e
  refine ⟨⟨rfl, h2, fun _ _ _ u => absurd (e _) u, fun g _ i d => ?_⟩, nofun, h5⟩
  change Flags ((f _).map _) (w.snd.snd.get _)
  rw [e, h4 rfl, get_zero]; rfl
theorem cm_le (h : x.ρ ∈ Rime.rows) : cmBits x ≤ 3748354 := by
  obtain ⟨-, -, -, h1, -⟩ := row_facts _ h
  have := Nat.mul_le_mul (show bits 1 ≤ 10 by decide) h1; simp only [cmBits, mul_assoc]; omega
abbrev writeCode : Code := .pair (.comp .fst .fst) (.pair (ap .add (.comp .fst (.comp .snd .fst)) (.num 1))
  (ap .put (.comp .snd (.comp .snd .fst)) (.pair (.comp .fst .snd) (ap .add (ap .shl (.comp .snd .snd) (.num 1)) (.num 1)))))
theorem front_put [H : Fact (x.ρ ∈ Rime.rows)] [F : Fact (j < 2 ^ 290)] {g : Group x.G} {f : Cells x} {i sd r u} (h : front a j (some g, f) w)
    (p : sized (cmBits x) (Whole.packMasked (W := x.W) (.commit g.gid i sd) r) u) :
    Ev E (pair w (pair (code (i, sd)) u)) (top (some g) (update f ((g.gid, i), sd) (some r))) (front a (j + 1)) writeCode 7501000 := by
  obtain ⟨⟨h1, ⟨⟨n, l, e⟩, h2, h3, h4⟩, h5, h6⟩, -, h7⟩ := h
  have s : (code (i, sd)).size ≤ 391 := by
    have := party_size (n := x.ρ.n) i; have := b_size sd; rw [size_two]; omega
  obtain ⟨N, rfl⟩ : ∃ N, u = num N := ⟨_, p.1⟩
  have t : N.size + 1 ≤ cmBits x := p.2
  have t' : (N * 2 ^ 1).size ≤ N.size + 1 := Nat.size_le.2 (by have := Nat.lt_size_self N; rw [pow_succ 2 N.size]; omega)
  have t'' : (N * 2 ^ 1 + 1).size ≤ N.size + 1 := Nat.size_le.2 (by have := Nat.lt_size_self N; rw [pow_succ 2 N.size]; omega)
  have := cm_le H.out; have := F.out
  have : w.snd.fst.nat.size ≤ 290 := by rw [e]; exact Nat.size_le.2 (show n < _ by omega)
  refine ⟨pair w.fst (pair (num (w.snd.fst.nat + 1)) (w.snd.snd.put (code (i, sd)).path (num (N * 2 ^ 1 + 1)))), _, rfl,
    ⟨⟨h1, ⟨⟨_, by rw [e]; exact Nat.succ_le_succ l, rfl⟩, h2.put _ (by simp), fun k => ?_, Lat.since_put h4 (by omega)⟩, fun g' i' d' q => ?_,
      fun g' q i' d' => ?_⟩, nofun, Lat.since_put h7 (by omega)⟩, by simp only [Val.fst, Val.snd, Val.nat, Nat.size_one] at *; omega⟩
  · change ∃ i, (w.snd.snd.put _ _).get _ = _ ∧ _
    rw [get_put]; split_ifs; exacts [⟨_, rfl, by omega⟩, h3 k]
  · by_cases z : ((g', i'), d') = ((g.gid, i), sd)
    · cases z; rfl
    · exact h5 g' i' d' (fun u => q ((Function.update_of_ne z _ _).trans u))
  · cases q
    change Flags ((update f _ _ _).map _) ((w.snd.snd.put _ _).get _)
    rw [get_put]
    by_cases z : (i', d') = (i, sd)
    · cases z; rw [if_pos rfl, Function.update_self]; change _ = num _; rw [← p.1, mul_comm]; rfl
    · rw [if_neg fun e => z (Inj.out e), Function.update_of_ne fun e => z (by cases e; rfl)]; exact h6 g rfl i' d'
def tokParts (y : Tok ρ) := (y.cm, y.sw)
section
variable {y : Tok ρ}
instance {r} [h : Ev E v y (via tokParts r) c m] : Ev E v (tokParts y) r c m := h.as fun _ => id
instance {r x₁ x₂ x₃ x₄ x₅} [h : Ev E v (x₄, x₅) r c m] :
    Ev E v (⟨x₁, x₂, x₃, x₄, x₅⟩ : Tok ρ) (via tokParts r) c m := h.as fun _ => id
instance {r} [h : Ev E v (tokParts y).1 r c m] : Ev E v y.cm r c m := h
instance {r} [h : Ev E v (tokParts y).2 r c m] : Ev E v y.sw r c m := h
end
abbrev tok : _root_.Cost.Rep (Tok ρ) := via tokParts (both (sized 514) wraps)
def linkParts (y : Share.Link ρ W) := (y.offer, y.other)
section
variable {y : Share.Link ρ W}
instance {r} [h : Ev E v y (via linkParts r) c m] : Ev E v (linkParts y) r c m := h.as fun _ => id
instance {r x₁ x₂} [h : Ev E v (x₁, x₂) r c m] :
    Ev E v (⟨x₁, x₂⟩ : Share.Link ρ W) (via linkParts r) c m := h.as fun _ => id
instance {r} [h : Ev E v (linkParts y).1 r c m] : Ev E v y.offer r c m := h
instance {r} [h : Ev E v (linkParts y).2 r c m] : Ev E v y.other r c m := h
end
abbrev tied : _root_.Cost.Rep (Share.Link x.ρ x.W) :=
  via linkParts (both (maybe (sized 514)) (maybe (both (both (sized 514) tok) (maybe content))))
def entryParts (y : Share.Entry ρ W) := (y.ct, y.pads, y.sent)
section
variable {y : Share.Entry ρ W}
instance {r} [h : Ev E v y (via entryParts r) c m] : Ev E v (entryParts y) r c m := h.as fun _ => id
instance {r x₁ x₂ x₃} [h : Ev E v (x₁, x₂, x₃) r c m] :
    Ev E v (⟨x₁, x₂, x₃⟩ : Share.Entry ρ W) (via entryParts r) c m := h.as fun _ => id
instance {r} [h : Ev E v (entryParts y).1 r c m] : Ev E v y.ct r c m := h
instance {r} [h : Ev E v (entryParts y).2.1 r c m] : Ev E v y.pads r c m := h
instance {r} [h : Ev E v (entryParts y).2.2 r c m] : Ev E v y.sent r c m := h
end
abbrev entry : _root_.Cost.Rep (Share.Entry ρ W) :=
  via entryParts (both (sized 514) (both (table (withDefault 0 wraps)) (table (table (withDefault 0 (both five' five'))))))
def fresh (ct : Dig) : Share.Entry ρ W := ⟨ct, 0, 0⟩
instance evFresh {ct : Dig} [h : Ev E v ct (sized 514) c m] : Ev E v (fresh ct : Share.Entry ρ W) entry (.pair c (.num 0)) (m + 2) :=
  (h.two (ev_num 0 1)).as fun _ ⟨_, _, e, p, q⟩ => by
    rw [e, q.1]
    exact ⟨p, fun _ => (get_zero _).symm ▸ ⟨none, rfl, rfl⟩, fun _ _ => (get_zero _).symm ▸ (get_zero _).symm ▸ ⟨none, rfl, rfl⟩⟩
instance (priority := 1200) evZeroTwo : Ev E v (0 : Vec 5 Fq × Vec 5 Fq) (both five' five') (.comp (.pair .id .id) (zeroVec_made 5).code) 140004 :=
  (evZeroVec (n := 5)).comp (m' := 3) fun _ p => ⟨_, _, rfl, ⟨p, p⟩, le_rfl⟩

def tal (j : ℕ) : _root_.Cost.Rep (Records x) := tallyAt (2 * j)
instance : _root_.Cost.Sub (tal (x := x) j) (tal (j + 1)) := ⟨fun _ _ h => tallyAt.mono h (by omega)⟩
theorem wd_two [F : Fact (j < 2 ^ 290)] : wd (2 * j) ≤ 292 := wd_eq _ ▸ Nat.succ_le_succ (Nat.size_le.2 (by have := F.out; omega))
section
variable [Fact (j < 2 ^ 290)] {l : Records x} [h : Ev E v l (tal j) c m]
instance (priority := 1200) evRoom [Lends E x φ] {g : Dig} : Ev E v (Rime.room (l.map fun p => (g, p)) g) roomAt
    (.comp (.comp (roomBy_made x).code (.pair .fst .id)) (.comp .id c)) (m + 2540) :=
  (roomOne (r := tallyAt (2 * j)) (h := h)).le (by have := wd_two (j := j); omega)
instance (priority := 1200) evTokens : Ev E v (Share.commits (ρ := x.ρ) (W := x.W) l) cnt (.comp (.comp .fst .snd) (.comp .id c)) (m + 6) :=
  (evCommits (r := tallyAt (2 * j)) (h := h)).as fun _ p => sized_le (wd_two.trans (by omega)) (upto_sized p)
instance (priority := 1200) evNoted {i : Party x.G} {ns r} [h' : Ev E v ns r c' m'] [_root_.Cost.Sub r brief] : Ev E v (ns.map (fun n => (i, n)) ++ l) (tal (j + 1))
    (joinCode c' c (.comp bump_made.code (.pair (.comp .snd .fst) .snd))) (m' + m + 6330) :=
  (joinTally (h := h') (h' := h)).le (by have := wd_two (j := j); omega)
end

def aboveParts (y : Above x.ρ x.W) := (top y.group y.cells, y.rho, y.A, y.img, y.keys, y.group, y.links, y.log, y.cells, y.entries)
section
variable {y : Above x.ρ x.W}
instance {r} [h : Ev E v y (via aboveParts r) c m] : Ev E v (aboveParts y) r c m := h.as fun _ => id
instance {r x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₀} [h : Ev E v (top x₆ x₉, x₁, x₂, x₄, x₅, x₆, x₇, x₈, x₉, x₀) r c m] :
    Ev E v (⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₀⟩ : Above x.ρ x.W) (via aboveParts r) c m := h.as fun _ => id
instance {r} [h : Ev E v (aboveParts y).1 r c m] : Ev E v (top y.group y.cells) r c m := h
instance {r} [h : Ev E v (aboveParts y).2.1 r c m] : Ev E v y.rho r c m := h
instance {r} [h : Ev E v (aboveParts y).2.2.1 r c m] : Ev E v y.A r c m := h
instance {r} [h : Ev E v (aboveParts y).2.2.2.1 r c m] : Ev E v y.img r c m := h
instance {r} [h : Ev E v (aboveParts y).2.2.2.2.1 r c m] : Ev E v y.keys r c m := h
instance {r} [h : Ev E v (aboveParts y).2.2.2.2.2.1 r c m] : Ev E v y.group r c m := h
instance {r} [h : Ev E v (aboveParts y).2.2.2.2.2.2.1 r c m] : Ev E v y.links r c m := h
instance {r} [h : Ev E v (aboveParts y).2.2.2.2.2.2.2.1 r c m] : Ev E v y.log r c m := h
instance {r} [h : Ev E v (aboveParts y).2.2.2.2.2.2.2.2.1 r c m] : Ev E v y.cells r c m := h
instance {r} [h : Ev E v (aboveParts y).2.2.2.2.2.2.2.2.2 r c m] : Ev E v y.entries r c m := h
end
abbrev cellTable : _root_.Cost.Rep (Cells x) := table (maybe (both (sized 514) wraps))
abbrev entries (j : ℕ) : _root_.Cost.Rep (List (Share.Entry x.ρ x.W)) := shelf Entry.ct entry j
abbrev above (a : Val) (j : ℕ) : _root_.Cost.Rep (Above x.ρ x.W) := via aboveParts (both (front a j) (both (sized 258) (both exact (both (maybe exact)
  (both (table (maybe (table (sized 258)))) (both (maybe group) (both (table tied) (both (tal j) (both cellTable (entries j))))))))))
end Rime.Counted.Sums
