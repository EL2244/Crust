import Graupel.Adaptive.Keygen.Statement.NetBackCosts
import Graupel.Adaptive.Keygen.Proof.Back.Costs
import Graupel.Adaptive.Keygen.Proof.Net.Join
import Graupel.Adaptive.Keygen.Proof.Net.Pads
/-! # Part (b) on the lattice engine: the calls of the layers and of the solvers -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack
open Classical Finset Function Common Common.Threshold Common.Hop Graupel.Falls Graupel.Proof
open Graupel.Keygen.Whole (Names)
open Graupel.Keygen.Whole.Counting (serve_two serve_one calls_aside)
open Graupel.Keygen.Program (netMark reduce)
open Graupel.Falls.Signer (costs_run)
open Net (Seat rivals)
open Counting After.Exact
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N}

/-! ## One cell -/
section
variable {a : Solo.Call T N F → Bool} {b : Bool} {k k' : ℕ} (play : ∀ x s, Law.Calls (Sum.elim a fun _ => b)
  (playing T N h.party F loads D x s) (if Keygen.isOracle T N F (.inl x) then k else k')) (pass : b.toNat ≤ k')
include play pass
theorem serving_calls (s x u) : Law.Calls (netMark (H := Net.alone T N F c h) a b) (serving T N loads D F c n h s x u)
    (k * (Net.isOracle T N F x).toNat + k' * (Net.isLate T N F x).toNat) := by
  have old := Net.serving_calls (c := c) (n := n) play pass s
  obtain ⟨lost, w, u⟩ := u
  rcases x with x | j | ⟨j, i, r, held⟩ | ⟨e, d⟩ | d | j
  case start | reply =>
    refine Law.calls_map.2 (Law.calls_mono (Net.engine_calls Net.toss_calls (fun _ _ _ => ?_) (fun _ _ _ _ _ _ => ?_) _ _) (Nat.zero_le _)) <;>
      exact calls_ite (fun _ _ => trivial) ⟨le_rfl, fun _ => Net.watch_calls ..⟩
  case pass => exact calls_ite (Law.calls_map.2 ⟨by simpa [netMark, Net.isOracle, Net.isLate] using pass, fun _ => trivial⟩) trivial
  all_goals exact Law.calls_map.2 (old _ _)
variable {A : Net.Padded.Adversary T N D F} {qH M : ℕ}
theorem cell_calls (u : Net.Padded.Counted T N D F A qH M) (y) :
    Law.Calls (netMark (H := Net.alone T N F c h) a b) (cell T N loads D F c n h A y) (k * (qH + 3 * M) + k' * M) :=
  have v := Net.Padded.costs T N D E F A qH M u
  Back.calls_draw fun _ => Back.calls_draw fun _ =>
    calls_add (m := 0) (serve_pair (serving_calls play pass _) (v _).1 (v _).2 _) fun _ => trivial
end
variable {A : Net.Padded.Adversary T N D F} {qH M : ℕ}
variable (T N loads D F c n h A) in
/-- The adversary in the game with one party. -/
def soloist : (solo T N h.party F c).Adversary := reduce (Net.alone T N F c h) N N (rivals N h) 0 n (cell T N loads D F c n h A)
attribute [local irreducible] Law.Calls reduce cell in
theorem soloist_calls {m : Solo.Call T N F ⊕ Names → Bool} {b : Bool} {k k' : ℕ} (e : ∀ σ, m (.inr σ) = b) (play : ∀ x s, Law.Calls m
      (playing T N h.party F loads D x s) (if Keygen.isOracle T N F (.inl x) then k else k')) (pass : b.toNat ≤ k')
    (u : Net.Padded.Counted T N D F A qH M) : Law.Calls m (soloist T N loads D F c n h A ()) (k * (qH + 3 * M) + k' * M) := by
  obtain ⟨a, rfl⟩ : ∃ a, m = Sum.elim a fun _ => b := ⟨m ∘ .inl, funext fun | .inl _ => rfl | .inr σ => e σ⟩
  exact Keygen.Program.Main.network_counts _ (Net.alone T N F c h) N N _ 0 n _ a b _ (cell_calls play pass u) ()
theorem forger_eq : forger T N loads D F c n h A = Solo.forger T N F c h.party (soloist T N loads D F c n h A) := rfl
attribute [local irreducible] soloist Law.Calls in
theorem forger_bounded (u : Net.Padded.Counted T N D F A qH M) : After.Bounded F T N (forger T N loads D F c n h A) (qH + 9 * M) (M + 1) := by
  have := forger_calls (B := soloist T N loads D F c n h A) (soloist_calls (fun _ => rfl) playing_asks (Nat.zero_le _) u)
    (soloist_calls (fun _ => rfl) playing_steps (Nat.zero_le _) u) (soloist_calls (fun _ => rfl) playing_moves (Nat.zero_le _) u)
  rwa [show 1 * (qH + 3 * M) + 3 * M + 3 * (0 * (qH + 3 * M) + 1 * M) = qH + 9 * M by ring,
    show 0 * (qH + 3 * M) + 1 * M + 1 = M + 1 by ring, ← forger_eq] at this
attribute [local irreducible] soloist in
theorem within (u : Net.Padded.Counted T N D F A qH M) : Law.Calls (fun _ => true) (soloist T N loads D F c n h A ()) (qH + 9 * M) :=
  Law.calls_mono (soloist_calls (b := true) (fun _ => rfl) playing_all (by simp) u) (by omega)

/-! ## The run on dummy secrets -/
section
variable {m : After.Call After.ideal F T N → Bool} {k k' : ℕ} (act : ∀ P d b x s,
  Law.Calls (onBelow m) (Back.acting T N loads D F P d b x s) (if isOracle T N F x then k else k'))
include act
theorem later_calls (P d b o x u) : Law.Calls (onBelow (onBelow m)) (later T N loads D F P d b o x u)
    (Sum.elim (fun y => if isOracle T N F y then k else 3 * k + k') (fun _ => 0) x) := by
  have one := Pads.answer_calls (D := D) (c := isOracle T N F) (a := 1)
    (n := Sum.elim (fun y => if isOracle T N F y then 1 else 3) fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun x => by show _ ≤ ite _ _ _; split_ifs; exacts [Bool.toNat_le _, (Bool.toNat_le _).trans (by omega)])
    (fun _ _ _ _ _ => le_rfl) (Back.carry N o) x u.cover
  have two := Pads.answer_calls (D := D) (c := (!isOracle T N F ·)) (a := 0)
    (n := Sum.elim (fun y => (!isOracle T N F y).toNat) fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ _ _ _ _ => le_rfl) (Back.carry N o) x u.cover
  refine Law.calls_map.2 (Law.calls_mono (serve_pair (k := k) (k' := k') (fun y s => ?_) one two _) ?_)
  · rcases y with y | z
    · refine Law.calls_mono (calls_via (k := 1) (act P d b y s) fun z => ⟨(one_mul _).ge, fun _ => trivial⟩) ?_
      simp only [onBelow, Sum.elim_inl]
      cases isOracle T N F y <;> simp
    · exact Law.calls_map.2 ⟨Nat.zero_le _, fun _ => trivial⟩
  · rcases x with y | z
    · simp only [Sum.elim_inl]
      cases isOracle T N F y <;> simp [mul_comm]
    · simp
theorem answer_calls (P d b o s π who x u) : Law.Calls (onBelow (onBelow m)) (answer T N loads D F n P d b o s π who x u)
    (k * (Sum.elim (Net.isOracle T N F) (fun _ => true) x).toNat + (3 * k + k') * (Sum.elim (Net.isLate T N F) (fun _ => false) x).toNat) := by
  have base (x : Call T N F) (u) : Law.Calls (onBelow (onBelow m)) (later T N loads D F P d b o (.inl (.inl x)) u)
      (k * (isOracle T N F (.inl x)).toNat + (3 * k + k') * (!isOracle T N F (.inl x)).toNat) :=
    Law.calls_mono (later_calls act ..) (by simp only [Sum.elim_inl]; cases isOracle T N F (.inl x) <;> simp)
  rcases x with ((x | z | ⟨i, r, O, y⟩ | i) | j | ⟨j, i, r, held⟩ | ⟨e, y⟩ | y | j) | z
  · exact base (.move x) u
  · exact base (.stream z) u
  · exact base (.reply i r O y) u
  · exact Law.calls_map.2 (base (.fall i) _)
  · exact calls_ite (fun _ _ => trivial) trivial
  · refine Law.calls_map.2 (Law.calls_mono (Net.engine_calls (fun _ _ => ?_) (fun _ _ _ => ?_) (fun _ _ _ _ _ _ => ?_) _ _) (Nat.zero_le _))
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial, fun _ _ => trivial]
  · exact calls_ite (Law.calls_map.2 ⟨Nat.zero_le _, fun _ => trivial⟩) trivial
  · trivial
  · trivial
  · exact Law.calls_mono (later_calls act P d b o (.inr z) u) (Nat.zero_le _)
theorem dummy_calls {j : ℕ} (choice : ∀ x, (m (.inr x)).toNat ≤ j) (u : Net.Padded.Counted T N D F A qH M) (s π who keep κ y) :
    Law.Calls m (dummy T N loads D F n s π who keep κ A y) (j + (k * qH + (3 * k + k') * M)) := by
  refine calls_aside _ (calls_aside _ (Back.calls_draw fun P => Back.calls_draw fun _ => Back.calls_draw fun _ => Back.calls_draw fun _ =>
    Hop.calls_add ?_ fun b => Back.calls_draw fun _ => Back.calls_draw fun _ =>
      Hop.calls_add (m := 0) (serve_pair (answer_calls act _ _ _ _ _ _ _) (u s).1 (u s).2 _) fun _ => trivial))
  cases Back.rounding κ.s
  exacts [trivial, ⟨choice _, fun _ => trivial⟩]
end
theorem dummy_bounded (u : Net.Padded.Counted T N D F A qH M) (s π who keep κ) :
    After.Bounded F T N (dummy T N loads D F n s π who keep κ A) (qH + 6 * M) (M + 1) := fun y =>
  ⟨Law.calls_mono (dummy_calls (k := 1) (k' := 3) (j := 0) (Back.acting_calls (j := 0) (fun _ => le_rfl)
      (fun x => by cases x <;> simp [After.isOracle, onBelow, Move.isOracle]) (fun _ => le_rfl) le_rfl) (fun _ => le_rfl) u s π who keep κ y) (by omega),
    Law.calls_mono (dummy_calls (k := 0) (k' := 1) (j := 1) (Back.acting_calls (j := 1) (fun _ => le_rfl)
      (fun x => by cases x <;> simp [After.isOracle, onBelow, Move.isOracle]) (fun _ => le_rfl) le_rfl) (fun _ => le_rfl) u s π who keep κ y) (by omega)⟩
theorem calls_draws {Q α β : Type} {R : Q → Type} {m : Q → Bool} {k : ℕ} (p : Moulin.Engine.M α) {f : α → Prog Q R β}
    (u : ∀ a, Law.Calls m (f a) k) : Law.Calls m (Moulin.Engine.draws p >>= f) k := by
  induction p with
  | ret a => exact u a
  | coin _ _ ih => exact fun i _ => ih i
  | ask x _ ih =>
    cases x
    exacts [ih _, fun z _ => ih z, fun z _ => ih z]
attribute [local irreducible] Law.Calls Whole.Costs firstSome forger dummy in
theorem costs : Costs := fun T N loads D E F c n A qH M t l l' u => by
  refine ⟨fun h => ⟨forger_bounded u, Back.asks_solving .., Back.asks_solving .., fun i => ?_⟩, dummy_bounded u, fun i => ?_⟩
  · have low := After.central_costs After.fronted After.imitated After.paid t l l'
      (forger_bounded (loads := loads) (c := c) (n := n) (h := h) u) 1 0 35
    refine calls_le (Back.asks_tries _ _ _) (fun o => ?_) (Nat.zero_add _).le
    cases o
    · unfold Law.Calls; trivial
    refine Back.calls_draw fun _ => Back.calls_draw fun _ => Back.calls_draw fun _ => Back.calls_draw fun a =>
      Law.calls_mono (Back.asks_forger _ (costs_run (pays_rows _ a _ 1 0 35 0 zero_le_one) low) i) ?_
    rw [Nat.max_zero]; omega
  · refine Back.calls_draw fun κ => calls_draws _ fun s => calls_draws _ fun π => Law.calls_mono (Back.asks_forger _
      (costs_run (After.pays_toCore Back.exactly 1 0 35 0 zero_le_one)
        (Back.central_costs t l l' (Back.reseeded_bounded (dummy_bounded u _ _ _ _ κ)) _ 1 0 35)) i) ?_
    rw [Nat.max_zero]; omega
end Graupel.Adaptive.Keygen.NetBack
