import Graupel.Adaptive.Keygen.Proof.ManyRounds.Plan
import Graupel.Adaptive.Keygen.Proof.Many.Join
import Graupel.Adaptive.Keygen.Proof.Rounds.Costs
import Graupel.Adaptive.Keygen.Proof.Wire.Costs
import Graupel.Keygen.Links.Proof.ManyCosts
/-! # Many key generations on real messages: the calls of the two layers -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds
open Classical Finset Function Common Common.Threshold Common.Hop MoulinUnaided.EngineWire
open Graupel.Keygen.Whole (Names)
open Graupel.Keygen.Whole.Counting (serve_one calls_aside)
open Graupel.Keygen.Program (netMark reduce)
open Graupel.Keygen.Links.Counts (Weighs weighs_plus)
open Graupel.Proof.Whole (costs_add costs_map costs_ite costs_elim costs_via costs_serve costs_of_calls costs_call)
open Net (Seat rivals)
open Rounds (Toss)
set_option exponentiation.threshold 600
variable {T N : ℕ} {J : Rounds.Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n Q : ℕ} {h : Seat N}

/-! ## The layer for one session -/
section
variable {a b d k : ℕ} (l : 16384 * a + 128 * b ≤ k)
include l in
theorem weighs_answer (x : Wire.Call J.late T N F) (v) :
    Weighs (Wire.cells a b 0 0 0) (Wire.answer J.late T N loads F (.inl x) v) (Wire.rate a b k (.inl x)) := by
  obtain ⟨f, s, w, g, e⟩ := v
  have sign (x : Threshold.Move (scheme F T N)) : Weighs (Wire.cells (Λ := J.late) a b 0 0 0)
      (Wire.onAsk J.late (signing T N F x (g, e))) (a * if x.isOracle then 1 else 16384) :=
    costs_via (w := fun _ => a) (fun _ => costs_call _ le_rfl) (costs_map (costs_via (w := fun _ => a) (fun _ => costs_call _ le_rfl)
      (costs_of_calls (Many.move_calls x g) fun _ => by simp)))
  rcases x with x | z | x | ⟨i, o⟩ | i | z | _
  · refine costs_ite (fun _ => costs_map ((sign x).mono ?_)) trivial
    simp only [Wire.rate, Wire.isOracle, Wire.isHash, Wire.isMessage]
    cases x.isOracle <;> simp; omega
  · exact costs_map (costs_call _ (by simp [Wire.rate, Wire.isOracle, Wire.isHash, Wire.isMessage, Wire.cells]))
  · exact costs_map (costs_call _ (by simp [Wire.rate, Wire.isOracle, Wire.isHash, Wire.isMessage, Wire.cells]))
  · have same : (Wire.paid a b 0 0 0).weight = Keygen.Links.Many.mid (Λ := J.late) a b := funext fun
      | .inl _ => rfl | .inr x => by cases x <;> simp [Wire.paid, Keygen.Links.Counts.Rates.weight, Keygen.Links.Counts.Rates.of, Keygen.Links.Many.mid]
    refine costs_ite (fun _ => trivial) (costs_map (Wire.weighs_running (fun z => costs_call z le_rfl) ?_ ..))
    rw [same]
    exact (Keygen.Links.Many.mid_step ..).mono (by simp [Wire.rate, Wire.isMessage, Wire.isOracle, Wire.isHash]; omega)
  · exact costs_ite (fun _ => trivial) (costs_map ((sign (.corrupt i)).mono (by
      simp [Wire.rate, Wire.isMessage, Wire.isOracle, Wire.isHash, Threshold.Move.isOracle]; omega)))
  · exact costs_ite (fun _ => costs_map (costs_call _ (by rcases z with _ | _ | _ | _ | _ <;> exact Nat.zero_le _))) trivial
  · trivial
theorem weighs_reading (L) (z : Wire.Cell J.late) (t) : Weighs (Wire.rate a b d) (reading T J F L z t) (Wire.cells a b 0 0 0 z) := by
  rcases z with (z | z) | z | z
  iterate 3 exact costs_map (costs_call _ (by simp [Wire.rate, Wire.isOracle, Wire.isHash, Wire.isMessage, Wire.cells, Threshold.Move.isOracle]))
  exact costs_elim (costs_ite (fun _ => costs_map (costs_call _ (by simp [Wire.rate, Wire.isOracle, Wire.isHash, Wire.isMessage])))
    fun _ _ => trivial) fun _ => trivial
/-- A mark on the calls of one session, read on the calls of the later rounds. -/
def spread (o : Wire.Call J.late T N F ⊕ Names → Bool) : Among T J F ⊕ Names → Bool
  | .inl (.within _ x) => o (.inl x) | .inl (.fall i) => o (.inl (.fall i)) | .inl (.name _) => false
  | .inl (.seat _ j x) => o (.inl (.seat j x)) | .inr σ => o (.inr σ)
def rate (a b k : ℕ) (x : Among T J F ⊕ Names) : ℕ := a * (spread (Wire.isOracle J.late T N F) x).toNat +
  b * (spread (Wire.isHash J.late T N F) x).toNat + k * (spread (Wire.isMessage J.late T N F) x).toNat
include l in
theorem weighs_guessing (l' : d ≤ k) (g x u) : Weighs (Wire.rate a b d) (guessing T J loads F Q h g x u) (rate a b k x) := by
  obtain ⟨⟨s, L, e⟩, t⟩ := u
  have run (y : Wire.Call J.late T N F) (v) : Weighs (Wire.rate a b d) ((Wire.answer J.late T N loads F (.inl y) v).serve (reading T J F L) t)
      (Wire.rate a b k (.inl y)) := costs_serve (weighs_reading L) (weighs_answer l y v) t
  have pass (y : Wire.Call J.late T N F ⊕ Names) : Weighs (Wire.rate a b d) (call y : Single T J F _) (Wire.rate a b k y) :=
    costs_call _ (add_le_add_right (Nat.mul_le_mul_right _ l') _)
  rcases x with (⟨s, y⟩ | i | s | ⟨s, j, y⟩) | σ
  · exact costs_ite (fun _ => costs_map (run ..)) (costs_elim trivial fun v => costs_elim (costs_map (pass (.inl y))) fun v => costs_map (run ..))
  · exact costs_ite (fun _ => costs_map (pass (.inl (.fall i)))) trivial
  · trivial
  · exact costs_map (costs_ite (fun _ => pass (.inl (.seat j y))) trivial)
  · exact fun _ _ => costs_map (costs_ite (fun _ => pass (.inr σ)) trivial)
end
theorem atRun_counted {B : (after T J loads F c Q h).Adversary} {qH q M : ℕ} (u₁ : Law.Calls (spread (Wire.isOracle J.late T N F)) (B ()) qH)
    (u₂ : Law.Calls (spread (Wire.isHash J.late T N F)) (B ()) q) (u₃ : Law.Calls (spread (Wire.isMessage J.late T N F)) (B ()) M) (g) :
    Wire.Counted J.late T N F (atRun T J loads F c Q h g B) (qH + 16384 * M) (q + 128 * M) M := by
  have go (a b d k) (l : 16384 * a + 128 * b ≤ k) (l' : d ≤ k) : Weighs (Wire.rate a b d) (atRun T J loads F c Q h g B ()) (a * qH + b * q + k * M) :=
    costs_map (costs_serve (weighs_guessing l l' g) (weighs_plus (weighs_plus (costs_of_calls u₁ fun _ => le_rfl)
      (costs_of_calls u₂ fun _ => le_rfl)) (costs_of_calls u₃ fun _ => le_rfl)) _)
  exact ⟨((go 1 0 0 16384 le_rfl (Nat.zero_le _)).mono (by omega)).calls fun _ => by simp [Wire.rate],
    ((go 0 1 0 128 le_rfl (Nat.zero_le _)).mono (by omega)).calls fun _ => by simp [Wire.rate],
    ((go 0 0 1 1 zero_le_one le_rfl).mono (by omega)).calls fun _ => by simp [Wire.rate]⟩

/-! ## The layer for one party -/
/-- The mark on moves that a mark on the calls of the later rounds gives. -/
def marked (a : Among T J F → Bool) (b : Bool) : Move T J F → Bool
  | .within s x => a (.within s x) | .fall i => a (.fall i) | .pass .. => b | .early _ => false
theorem moves_calls {X : Type} {R : X → Type} {m : X → Bool} {P : Rounds.Parts T J F R} {later enter} {a : Among T J F → Bool} {b : Bool}
    (early : ∀ C x u, Law.Calls m (Rounds.moves n P C x u) 0) (tag : ∀ x, Law.Calls m (P.tag x) 0)
    (up : ∀ x, Law.Calls m (later x) (a x).toNat) (into : ∀ j i s k, Law.Calls m (enter j i s k) b.toNat)
    (order : ∀ s i o o', a (.within s (.order i o)) = a (.within s (.order i o'))) (x u) :
    Law.Calls m (moves n P later enter x u) (marked a b x).toNat := by
  rcases x with ⟨s, x⟩ | i | ⟨j, i, t⟩ | x
  · rcases x with x | x | x | ⟨i, _ | _⟩ | x | x | _
    case order.begin =>
      simp only [moves]
      cases u.went i s
      exacts [trivial, Law.calls_map.2 (Law.calls_mono (up _) (congrArg Bool.toNat (order ..)).le)]
    all_goals exact Law.calls_map.2 (up _)
  · exact Law.calls_map.2 (up _)
  · simp only [moves]
    rcases Option.bind _ _ with _ | ⟨y, k, s⟩
    · trivial
    exact calls_ite trivial (calls_le (n := 0) (Rounds.tested_free tag ..) (fun _ => calls_ite trivial (Law.calls_map.2 (into ..))) (zero_add _).le)
  · cases x <;> first | trivial | exact Law.calls_map.2 (early ..)
theorem cell_calls {a : Among T J F → Bool} {b : Bool} (seat : ∀ s j x, a (.seat s j x) = b) (name : ∀ s, a (.name s) = false)
    (order : ∀ s i o o', a (.within s (.order i o)) = a (.within s (.order i o'))) {A : Adversary T J F} {k : ℕ}
    (u : ∀ s, Law.Calls (marked a b) (A s) k) (y) : Law.Calls (netMark (H := after T J loads F c Q h) a b) (cell T J loads F c n Q h A y) k := by
  let m₁ : Upper T J loads F c Q h → Bool := onBelow (netMark (H := after T J loads F c Q h) a b)
  let m : Upper T J loads F c Q h ⊕ Toss J → Bool := onBelow m₁
  have watch' (i d w y) : Law.Calls m (watch T J loads F c Q h i d w y) 0 := ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have up (x) : Law.Calls m (onward T J loads F c Q h x) (a x).toNat := Law.calls_map.2 ⟨le_rfl, fun _ => trivial⟩
  have last (i) : Law.Calls m (static T J loads F c Q h (.pass i ())) b.toNat := ⟨le_rfl, fun _ => trivial⟩
  have early (s C x v) : Law.Calls m (Rounds.moves n (far T J loads F c Q h s) C x v) 0 := Law.calls_mono
    (Rounds.moves_calls (P := far T J loads F c Q h s) (a := fun _ => false) (b := false) (fun _ => trivial)
    (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ => ⟨le_rfl, fun _ => trivial⟩)
    (fun _ _ _ => calls_ite (fun _ _ => trivial) ⟨le_rfl, fun _ => watch' ..⟩)
    (fun _ _ _ _ _ _ => calls_ite (fun _ _ => trivial) ⟨le_rfl, fun _ => watch' ..⟩) (fun _ _ _ => trivial) (fun _ _ _ => rfl) ..) (by cases x <;> rfl)
  have all (s x v) : Law.Calls m (farMoves T J loads F c n Q h s x v) (marked a b x).toNat := moves_calls (early s)
    (fun _ => ⟨le_rfl, fun _ => trivial⟩) up (fun _ _ _ _ => calls_ite (Law.calls_mono (up _) (congrArg Bool.toNat (seat ..)).le)
      (calls_le (n := 0) (Law.calls_mono (up _) (congrArg Bool.toNat (name _)).le)
        (fun _ => Law.calls_map.2 (last _)) (zero_add _).le)) order ..
  refine calls_aside _ (Law.calls_map.2 (serve_one (o := m) (fun x z => ?_) (serve_one (all _) (u _) _) _))
  rcases x with x | x
  · exact Law.calls_map.2 ⟨le_rfl, fun _ => trivial⟩
  cases x with
  | reveal s j d =>
    rw [tossing]
    split
    exacts [⟨le_rfl, fun _ _ _ => trivial⟩, fun _ _ => trivial]
  | _ => exact fun _ _ => trivial
attribute [local irreducible] Law.Calls reduce cell atRun
theorem within' : Within := fun T N J loads E F c n Q A qH q M m _ _ _ u h g => by
  have go {o : Wire.Call J.late T N F ⊕ Names → Bool} {b k} (e : ∀ σ, o (.inr σ) = b) (seat : ∀ j x, o (.inl (.seat j x)) = b)
      (order : ∀ i x x', o (.inl (.order i x)) = o (.inl (.order i x'))) (v : ∀ s, Law.Calls (marked (spread o ∘ .inl) b) (A s) k) :
      Law.Calls (spread o) (reduce (after T J loads F c Q h) N N (rivals N h) 0 n (cell T J loads F c n Q h A) ()) k := by
    rw [show spread o = Sum.elim (spread o ∘ .inl) fun _ => b from funext fun | .inl _ => rfl | .inr σ => e σ]
    exact Keygen.Program.Main.network_counts _ (after T J loads F c Q h) N N _ 0 n _ _ b _
      (cell_calls (fun _ => seat) (fun _ => rfl) (fun _ => order) v) ()
  refine atRun_counted (go (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun s => ?_)
    (go (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun s => ?_) (go (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun s => ?_) g
  · convert u.oracles s using 2 with x; cases x <;> rfl
  · refine Rounds.fewer (fun x => ?_) (u.hashes s)
    rcases x with ⟨_, _ | _ | _ | _ | _ | _ | _⟩ | _ | _ | _ <;> simp [marked, spread, Wire.isHash]
  · convert u.later s using 2 with x; cases x <;> rfl
theorem costs : Costs := fun T N J loads E F c n Q A qH q M m h1 h2 h3 u h g => by
  have := Wire.bounded (h := h.party) (loads := loads) (c := c) (whole := false) (within' T N J loads E F c n Q A qH q M m h1 h2 h3 u h g)
  rwa [show qH + 16384 * M + 6 * M = qH + 16390 * M by ring] at this
end Graupel.Adaptive.Keygen.ManyRounds
