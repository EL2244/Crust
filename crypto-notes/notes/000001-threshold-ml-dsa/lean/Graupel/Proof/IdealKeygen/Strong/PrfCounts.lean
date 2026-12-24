import Graupel.Proof.IdealKeygen.Solvers
import Graupel.Proof.Strong.Release.Solvers
import Graupel.Statement.IdealKeygen.Strong.Claim
open Common.Hop Graupel.Proof
/-! # Graupel after the ideal key generation: the counts of the reduction to the PRF, for the strong form by points -/
noncomputable section
namespace Graupel.IdealKeygen.Strong
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Whole (Pays costs_map)
open Graupel.Proof.Solver (oracles)
open Graupel.Marked.Up (steps hosting_grows)
namespace Prf
section
variable {I Q α I' Q' α' D τ ρ : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o : Q → Bool}
  {no : (x : Q) → R x} {c : Q' ⊕ L.Z → Bool} {left : L.σ → ℕ → ℕ} {M n : ℕ} (h : L.Budget o c left M n)
  (stay : ∀ s m, left s m ≤ left s (m + 1))
include h stay
theorem budget_late {lost} {move : D → L.σ → _}
    (moved : ∀ d s m, Law.Spends c (move d s) (left s (m + 1)) fun y j => left y.2 m ≤ j) :
    (Tamper.late L o no lost move).Budget (onBelow o) c (fun s => left s.2) M n :=
  ⟨fun i => Law.spends_map.2 (h.first i), fun x s m hx => Tamper.spends_late (P := fun s j => left s.2 m ≤ j) x s (stay ..)
    (fun x hx => h.host x s.2 m hx) (fun d => moved d s.2 m) hx, fun a s m => Tamper.calls_lastLate a s (h.last a s.2 m)⟩
theorem budget_drawn {first : I' → _} {move : D → τ → L.σ → Prog _ _ (ρ × L.σ)}
    (start : ∀ i, Law.Spends c (first i) n fun y j => left y.2.2 M ≤ j)
    (moved : ∀ d t s m, Law.Spends c (move d t s) (left s (m + 1)) fun y j => left y.2 m ≤ j) :
    (drawn L o no first move).Budget (onBelow o) c (fun s => left s.2) M n := by
  refine ⟨fun i => Law.spends_map.2 (start i), fun x s m hx => ?_, fun a s m => h.last a s.2 m⟩
  rcases x with x | d
  · simp only [drawn]; split_ifs; exacts [Law.spends_map.2 (h.host x s.2 m hx), stay ..]
  · obtain ⟨_ | t, s⟩ := s; exacts [stay .., Law.spends_map.2 (moved d t s m)]
end
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
theorem pays_changed : Pays (Tamper.Strong.toPrf F T N C) (fun _ => 1) 0
    (Sum.elim (fun x => if x.isOracle then 0 else 8960 * 0 + 14504 * 1) fun _ => 0) (0 * 3) 0 := by
  unfold Tamper.Strong.toPrf
  refine Tamper.pays_late ⟨fun i => ?_, fun x s => ?_, fun f s => ?_⟩ fun _ _ => trivial
  · exact costs_map (Tamper.pays_keeping F T N C (fun z => Whole.costs_call (Sum.inr z) le_rfl) i)
  · exact costs_map (costs_map ((Graupel.pays_toPrf F T N .opened C).host x s.1.2))
  · exact (Graupel.Release.Marks.pays_toPrf F T N C).last f (s.1.2, Tamper.Strong.blank s.2)
/-- The reduction before the change is added. -/
def recording := let L := Graupel.toPrf F T N .opened C
  Graupel.Release.recorded (Tamper.keeping F T N C L.ν (fun z => call (Sum.inr z)) () L.host L.last) []
    (fun x s r l => Tamper.Release.entries F T N Tamper.Release.Opens s.1 s.2.1 x r.1 ++ l)
    fun f s l => (Graupel.Release.Marks.toPrf F T N C).last f (s.2, Tamper.Strong.blank l)
theorem budget_recording (M : ℕ) : (recording F T N C).Budget Move.isOracle (oracles fun _ => false)
    (fun s m => 17920 * m + 8960 * steps F T N s.1.2.1.log + 4) M (2 ^ 15 * (M + 2)) := by
  have pay := Graupel.pays_toPrf F T N .opened C (d := 1) (e := 0)
  have mark : ∀ y : PrfCall ⊕ Oracle, (oracles (fun _ => false) y).toNat ≤ Whole.sided (fun _ => 0) 1 y := by
    rintro (_ | _) <;> exact le_rfl
  refine ⟨fun i => ?_, fun x s m hx => ?_, fun f s m => ?_⟩
  · refine Law.spends_map.2 (Out.Mu.spends_more ((Tamper.pays_keeping F T N C (d := 1)
      (fun z => Whole.costs_call (Sum.inr z) le_rfl) i).calls mark) (P := fun y => steps F T N y.2.2.1.log = 0) ?_ (by omega)
      fun y r h e => by dsimp only; omega)
    refine Text.leaves_then (Text.leaves_via (P := fun y => steps F T N y.2.2.log = 0)
      (leaves_map _ fun d => List.countP_eq_zero.2 fun e m => ?_) _) fun _ => id
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact Bool.false_ne_true
  · refine Law.spends_map.2 (Law.spends_map.2 (Out.Mu.spends_more (((pay.host x s.1.2).mono (if_neg hx).le).calls mark)
      (P := fun y => steps F T N y.2.1.log ≤ steps F T N s.1.2.1.log + 1 ∧ y.2.1.log.events.length ≤ s.1.2.1.log.events.length + 1)
      (by dsimp only [Graupel.toPrf]; exact hosting_grows F T N _ _ x s.1.2) (by omega) fun y r h e => ?_))
    have := h.1; dsimp only; omega
  · exact (Graupel.Release.Marks.budget_toPrf F T N C M).last f (s.1.2, Tamper.Strong.blank s.2) m
theorem budget_changed (M : ℕ) : (Tamper.Strong.toPrf F T N C).Budget (Tamper.isOracle F T N) (oracles fun _ => false)
    (fun s m => 17920 * m + 8960 * steps F T N s.2.1.2.1.log + 4) M (2 ^ 15 * (M + 2)) := by
  unfold Tamper.Strong.toPrf
  refine budget_late (budget_recording F T N C M) (fun _ _ => by omega) fun _ s m => ?_
  exact show 17920 * m + 8960 * steps F T N s.1.2.1.log + 4 ≤ _ by omega
end Prf
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
theorem pays_toPrf : Pays (toPrf F T N C) (fun _ => 1) 0
    (Sum.elim (Sum.elim (fun x => if x.isOracle then 0 else 8960 * 0 + 14504 * 1) fun _ => 0) fun _ => 0) (0 * 3) 0 := by
  have p := Prf.pays_changed F T N C
  unfold toPrf
  refine pays_drawn p (fun i => costs_map (p.first i)) ?_
  exact fun _ _ _ _ _ => trivial
/-- The reduction makes at most 2 ^ 15 calls of its own oracles for each message. -/
theorem budget_toPrf (M : ℕ) : (toPrf F T N C).Budget (isOracle F T N) (oracles fun _ => false)
    (fun s m => 17920 * m + 8960 * steps F T N s.2.2.1.2.1.log + 4) M (2 ^ 15 * (M + 2)) := by
  have p := Prf.budget_changed F T N C M
  unfold toPrf
  refine Prf.budget_drawn p (fun _ _ => by omega) (fun i => Law.spends_map.2 (p.first i)) fun _ _ s m _ _ => ?_
  exact show 17920 * m + 8960 * steps F T N s.2.1.2.1.log + 4 ≤ _ by omega
theorem profile_toPrf : (toPrf F T N C).Profile (isOracle F T N) (fun _ => false) fun _ => 1 :=
  profile_drawn <| Tamper.profile_late <| by
    rintro (z | _ | _ | _) s hx <;> try cases hx
    exact ⟨call (Sum.inr z), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem asks_prf (A : Adversary F T N) (M : ℕ) (sends : Sends (isOracle F T N) A M) :
    Asks ((toPrf F T N C).run A ()) (2 ^ 14 * (M + 2)) :=
  Hop.Pass.sends_layer (profile_toPrf F T N C) ((pays_toPrf F T N C).own (k := 2 ^ 14) sends
    (by rintro ((x | _) | _) hx; exacts [(if_neg hx).trans_le (by norm_num), Nat.zero_le _, Nat.zero_le _])
    (by rintro (_ | _) <;> simp) (by omega)) ()
end Graupel.IdealKeygen.Strong
