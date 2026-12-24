import Graupel.Keygen.Links.Proof.Opens
import Graupel.Keygen.Links.Proof.Tidy
/-! # The calls of the simulator and of the solvers, and the figure for the guesses -/
noncomputable section
namespace Graupel.Keygen.Links.Counts
open Classical Finset Function Common Common.Threshold Whole
open Common.Channels (underKeys)
open Common.Channels.Suite (lookup)
open Graupel.Proof.Whole (costs_add costs_le costs_map costs_then costs_ite costs_elim costs_drawn costs_via costs_serve sided)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {a b d e n : ℕ}

section
variable {Q Z α : Type} {R : Q → Type} {V : Z → Type} {w : Q → ℕ}
theorem weighs_lookup {X Y : Type} [Fintype Y] [Nonempty Y] (t : X → Option Y) (x : X) : Weighs w (lookup t x : Prog Q R _) n := by
  unfold lookup; split; exacts [trivial, fun _ _ => trivial]
theorem weighs_keeps (ν : (z : Z) → PMF (V z)) (x t) : Weighs w (keeps (V := R) ν x t) (sided w 0 x) := by
  rcases x with x | z
  · exact ⟨le_rfl, fun _ => trivial⟩
  · unfold keeps; dsimp only; split; exacts [trivial, fun _ _ => trivial]
theorem weighs_aside (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} (h : Weighs (sided w 0) p n) : Weighs w (aside ν p) n :=
  costs_map (costs_serve (weighs_keeps ν) h _)
theorem weighs_tables (x : Prim Λ) (t : Tables Λ) : Weighs w (Tables.answer C x t : Prog Q R _) 0 := by
  cases x <;> try trivial
  · exact costs_ite (fun _ => trivial) (costs_map (weighs_lookup ..))
  · refine costs_ite (fun _ => costs_map ?_) trivial
    split; exacts [costs_map (weighs_lookup ..), trivial]
  · exact costs_ite (fun _ => costs_add (n := 0) (m := 0) (weighs_lookup ..) fun _ => weighs_last (weighs_lookup ..))
      (costs_map (weighs_lookup ..))
end

/-! ## The simulator -/
/-- The weights a for calls of oracles and b for messages in the ideal game. -/
def ideal (a b : ℕ) (x : Whole.Call T N F ⊕ Names) : ℕ := if Whole.isOracle T N F x then a else b
def oracles (a : ℕ) : Rates := ⟨a, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
theorem weighs_running {β : Type} {p : Steps Λ β} (h : Weighs (oracles a).weight p n) (t) : Weighs (ideal a b) (running T N C F p t) n := by
  refine costs_serve (fun x t => ?_) h t
  rcases x with (z | z) | x
  exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, (weighs_tables x t).mono (Nat.zero_le _)]
theorem weighs_tags (s : Seat Λ) (x t) : Weighs (ideal a b) (running T N C F (s.tagsTo N x) t) 0 :=
  weighs_running (((oracles a).rated (T := T) _ 0).tagsTo x) t
theorem weighs_dress (s : Seat Λ) (ι m t) : Weighs (ideal a b) (dress T N C F s ι m t) 0 := by
  unfold dress; dsimp only; split
  · trivial
  · exact costs_drawn fun _ => costs_map (weighs_tags ..)
  · exact costs_drawn fun _ => costs_map (weighs_tags ..)
  · exact costs_ite (fun _ => costs_drawn fun _ => costs_ite (fun _ => costs_map (weighs_tags ..)) trivial)
      (costs_ite (fun _ => costs_map (weighs_tags ..)) trivial)
theorem weighs_relay (i) (o : Order Λ) (s t) : Weighs (ideal a b) (relay T N C F i o s t) (a * 3 + b) := by
  have send (r) : Weighs (ideal a b) (.ask (.inl (.inr (.inr (i, r)))) .ret : Moves T N F _) b := ⟨le_rfl, fun _ => trivial⟩
  have rated := (oracles a).rated (Λ := Λ) (T := T) (N := N) (s i).me 0
  unfold relay; dsimp only; split
  · exact costs_ite (fun _ => trivial) (costs_le (m := 0) (send _) (fun _ => costs_elim trivial fun _ => costs_map (weighs_dress ..)) (by omega))
  split
  · trivial
  next _ e =>
  exact costs_le (n := 0) (weighs_running (rated.hear ..) _) (fun _ => costs_ite (fun _ => trivial) (costs_add
    (weighs_running (rated.take e) _) fun _ => costs_add (m := 0) (send _) fun _ => costs_ite (fun _ => costs_map (weighs_tags ..))
      (costs_elim trivial fun _ => costs_map (weighs_dress ..)))) (zero_add _).le
theorem weighs_simulate {A : Adversary Λ T N C loads F} {qH q M : ℕ} (h : Counted A qH q M) (a b : ℕ) :
    Weighs (ideal a b) (simulate T N C F A ()) (a * qH + 0 * q + (a * 3 + b) * M) := by
  refine costs_drawn fun _ => costs_map (costs_serve (fun x ⟨_, s, t⟩ => ?_) (weighs_counted h ..) _)
  rcases x with (x | z | x | ⟨i, o⟩) | σ
  · refine ⟨?_, fun _ => trivial⟩
    cases x <;> first | exact le_rfl | exact Nat.le_add_left ..
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact costs_map (weighs_tables ..)
  · exact costs_ite (fun _ => trivial) (costs_map (weighs_relay ..))
  · exact ⟨Nat.le_add_left .., fun _ => trivial⟩
theorem _root_.Graupel.Keygen.Links.costs : Costs := fun Λ T N C loads E F A qH q M h => by
  refine ⟨Law.calls_mono ((weighs_simulate h 1 0).calls fun x => ?_) (by simp),
    Law.calls_mono ((weighs_simulate h 0 1).calls fun x => ?_) (by simp)⟩ <;> unfold ideal <;> cases Whole.isOracle T N F x <;> simp

/-! ## The solvers -/
/-- The weights a for oracles, b for streams of pairs, e for errors and d for other coins. -/
def reads {O S D : Type} (a b d e : ℕ) : O ⊕ Λ.Secret S D → ℕ
  | .inl _ => a | .inr (.inl _) => b | .inr (.inr (.errors ..)) => e | .inr (.inr _) => d
/-- What the real store pays for each call. -/
def paid (a b d e : ℕ) : Rates := ⟨a, 128 * b, b, b, b, d, e, 128 * b + (d + a), 0, a⟩
theorem weighs_below (x) (w : Ring Λ) : Weighs (reads a b d e) (below Λ N C x w) ((paid a b d e).weight x) := by
  have stream (i j y) : Weighs (reads a b d e) (w.stream C i j y) b := costs_ite (fun _ => trivial) ⟨le_rfl, fun _ => trivial⟩
  have zero (i ι h) : Weighs (reads a b d e) (w.zeroShare N C i ι h) (128 * b) :=
    costs_map (weighs_among fun _ _ => costs_map (stream ..))
  rcases x with z | x
  · exact ⟨le_rfl, fun _ => trivial⟩
  cases x with
  | link | reveal => trivial
  | pad => exact costs_map (zero ..)
  | masks | errors | coinKey | G => exact ⟨le_rfl, fun _ => trivial⟩
  | vow =>
    simp only [below, Ring.answer]; split
    · trivial
    · exact costs_add (zero ..) fun _ => costs_add ⟨le_rfl, fun _ => trivial⟩ fun _ => ⟨le_rfl, fun _ => trivial⟩
  | _ => exact costs_map (stream ..)
theorem weighs_opened {A : Adversary Λ T N C loads F} {qH q M k : ℕ} (h : Counted A qH q M) (f : (paid a b d e).Fits k n)
    (l : 8960 * a ≤ n) : Weighs (reads a b d e) (opened A) (a * qH + a * q + n * M + a * 4) :=
  below_atop A ▸ costs_map (costs_serve weighs_below (weighs_atop h _ f l) _)
section
variable {O : Type} {RO : O → Type} {X : Reader Λ Λ.Name Λ.Hist RO Prop}
theorem weighs_hashing (h : Weighs (reads a b d e) X n) : Weighs (reads a b d e) (hashing X) n := by
  refine costs_via (fun x => ?_) h
  rcases x with x | x | x <;> (try cases x) <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem weighs_toPair (h : Weighs (reads a b 0 0) X n) : Weighs (sided (fun _ => a) b) (toPair X) n := by
  refine costs_map (costs_serve (w := sided (sided (fun _ => a) b) 0) (fun x t => ?_) (costs_via (fun x => ?_) (weighs_hashing h)) _)
  · rcases x with x | x; exacts [⟨le_rfl, fun _ => trivial⟩, costs_map (weighs_lookup ..)]
  · rcases x with x | x | x <;> (try cases x) <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem weighs_toOwn (h : Weighs (reads a 0 b b) X n) : Weighs (sided (fun _ => a) b) (toOwn X) n := by
  refine weighs_aside _ (costs_via (fun x => ?_) (weighs_hashing h))
  rcases x with x | x | x <;> (try cases x) <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem weighs_toErrors (h : Weighs (reads a 0 0 b) X n) : Weighs (sided (fun _ => a) b) (toErrors X) n := by
  refine weighs_aside _ (costs_via (fun x => ?_) (weighs_hashing h))
  rcases x with x | x | x <;> (try cases x) <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem weighs_toHash (h : Weighs (reads a 0 0 0) X n) : Weighs (fun _ => a) (toHash X) n := by
  refine costs_add (m := 0) (costs_serve (weighs_keeps _) (h.weaken (fun x => ?_) le_rfl) _) fun _ => trivial
  rcases x with x | x; exacts [le_rfl, Nat.zero_le _]
end
theorem makes {Q : Type} {R : Q → Type} {p : Prog (Public ⊕ Q) (Two Public.Ans R) Prop} {k : ℕ} (h : Weighs (sided (fun _ => 1) 0) p k)
    (h' : Weighs (sided (fun _ => 0) 1) p n) : Makes p k n :=
  ⟨h.calls fun x => by cases x <;> exact le_rfl, h'.calls fun x => by cases x <;> exact le_rfl⟩
theorem _root_.Graupel.Keygen.Links.solvers : Solvers := fun Λ T N C loads E F A qH q M h => by
  have o : Weighs (reads 1 0 0 0) (opened A) (qH + q + 8960 * M + 4) := by
    simpa using weighs_opened (a := 1) (k := 1) (n := 8960) h (by simp [Rates.Fits, paid]) le_rfl
  have p {b d e k n} (f : (paid 0 b d e).Fits k n) : Weighs (reads 0 b d e) (opened A) (n * M) := by
    simpa using weighs_opened h f (Nat.zero_le _)
  exact ⟨makes (weighs_toPair o) (weighs_toPair (p (k := 256) (by simp [Rates.Fits, paid]))),
    makes (weighs_toOwn o) (weighs_toOwn (one_mul M ▸ p (k := 1) (by simp [Rates.Fits, paid]))),
    makes (weighs_toErrors o) (weighs_toErrors (one_mul M ▸ p (k := 1) (by simp [Rates.Fits, paid]))),
    (weighs_toHash o).calls fun _ => le_rfl⟩
set_option exponentiation.threshold 600 in
theorem _root_.Graupel.Keygen.Links.figure : Figure := fun q M hq hM => by
  have a : (q : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hq
  have b : (M : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hM
  calc guesses q M ≤ 128 * 2 ^ 64 / 2 ^ 256 + 3 * (2 ^ 180 + 256 * 2 ^ 64) ^ 2 / 2 ^ 512 := by unfold guesses; gcongr
    _ ≤ _ := by norm_num
end Graupel.Keygen.Links.Counts
