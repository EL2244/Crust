import Graupel.Proof.Tamper.Counts
import Graupel.Proof.Tamper.Plan
import Graupel.Proof.Top.NumSolvers
open Common.Hop Graupel.Proof
/-! # Graupel after a tampered key generation: the calls of the layers below the ideal signer -/
noncomputable section
namespace Graupel.Tamper
open Classical Function Common
open Common (Layer Gains Sends)
open Graupel.Proof.Two
open Graupel.Proof.Solver (oracles messages)
open Graupel.Solver (shaped_profile)
variable {I Q α I' Q' α' D D' X : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o : Q → Bool} {o' : Q' → Bool}
  {no : (x : Q) → R x} {lost : α'} {c : ℕ → ℕ} {w : ℕ}

/-- The weight of a call of an oracle, and the calls of oracles in each other step. -/
def Stepped (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (c : ℕ → ℕ) (w : ℕ) : Prop :=
  L.Profile o o' c ∧ ∃ Inv, L.Steps o (oracles o') Inv w
theorem stepped_late {data : L.σ → X} {Inv} (h : Sign.Shaped L o o' data c Inv w) {move : D → L.σ → Bool × L.σ}
    (keep : ∀ d s, Inv s → Inv (move d s).2) : Stepped (late L o no lost fun d s => pure (move d s)) (onBelow o) o' c w :=
  ⟨profile_late (shaped_profile h), _, steps_late h.2 keep⟩
/-- A layer that passes the change on and keeps its state. -/
theorem stepped_passing {data : L.σ → X} {down : D → D'} (h : Sign.Shaped L o o' data c (fun _ => True) w ∧
    L.Steps o (onBelow (!o' ·)) (fun _ => True) 1) : let L' := passing L o no lost down fun _ s => pure s
    Stepped L' (onBelow o) (onBelow o') c w ∧ L'.Steps (onBelow o) (messages (onBelow o')) (fun _ => True) 1 := by
  refine ⟨⟨profile_passing (shaped_profile h.1), _, steps_passing (b := false) h.1.2 w.zero_le fun _ _ _ => trivial⟩, ?_⟩
  show Layer.Steps _ _ (onBelow fun y => !onBelow o' y) _ _
  rw [not_below]; exact steps_passing (b := true) h.2 le_rfl fun _ _ _ => trivial
/-- Gains pass through a layer whose steps call no oracle. -/
theorem Stepped.gains (h : Stepped L o o' c 0) (s : L.σ) {B} {v : Gains} (b : v.Bounds o B) : (v.under c 0).Bounds o' (L.run B) := by
  obtain ⟨p, Inv, st⟩ := h
  have mine (q : Prog Q R α) : ∀ s, Inv s → L.Mine o (oracles o') q s 0 := by
    induction q with
    | ret a => exact st.last a
    | draw q f ih => exact fun s i b _ => ih b s i
    | ask x f ih =>
      intro s i; by_cases hx : o x = true
      · exact (if_pos hx).mpr fun r => ih r s i
      · exact (if_neg hx).mpr ((st.host x s hx i).imp fun r j l => Pass.mine_mono (ih r.1 r.2 l) j.zero_le)
  exact Pass.bounds_layer s p (Proof.Solver.own_weaker (mark' := oracles o') (by rintro (_ | _) h; exacts [h, rfl])
    fun i => (st.first i).imp fun y j l => Pass.mine_mono (mine _ _ l) j.zero_le) b

theorem core_stepped : Stepped toCore ora ora (max · 1) 0 ∧ toCore.Steps ora (messages ora) (fun _ => True) 1 :=
  stepped_passing (Sign.core_shaped _)
theorem inner_stepped : Stepped toInner ora ora (max · 1) 0 ∧ toInner.Steps ora (messages ora) (fun _ => True) 1 :=
  stepped_passing Sign.inner_shaped
theorem through_core {B} {v : Gains} (b : v.Bounds ora B) : (v.under (max · 1) 0).Bounds ora (toCore.run B) :=
  core_stepped.1.gains (none, ⟨0, 0, 0, 0, 0⟩) b
theorem through_inner {B} {v : Gains} (b : v.Bounds ora B) : (v.under (max · 1) 0).Bounds ora (toInner.run B) :=
  inner_stepped.1.gains (none, fun _ => none) b
theorem opening_stepped : Stepped toOpening ora (fun _ => false) (fun _ => 1) 35 := stepped_late opening_shaped.1 fun _ _ i => i
theorem circular_stepped : Stepped toCircular ora (fun _ => false) (fun _ => 1) 35 := stepped_late circular_shaped.1 fun _ _ i => i
theorem blocks_stepped : Stepped toBlocks ora (fun _ => false) (fun _ => 1) 35 :=
  stepped_late (Sign.profiles caps engine).2.2.2.2.1.1 fun _ _ i => i
theorem lock_stepped : Stepped toLock ora Lock.Call.isOracle id 6 ∧ toLock.Steps ora (messages Lock.Call.isOracle) (fun _ => True) 1 :=
  let ⟨a, b, _⟩ := (Sign.profiles caps engine).2.2.2.2.2.1
  ⟨stepped_late a fun _ _ i => i, steps_late b fun _ _ i => i⟩
theorem forger_stepped : Stepped toForger ora (fun _ => true) (max · 1) 18 := stepped_late forger_shaped fun _ _ i => i

/-! ## Calls to the problems -/
section
open Common.Law (Calls)
variable (C : Sign.Caps) (E : Two.Sign.Engine)
theorem tabled_sends (rows : Sign.Holder → Prog Q R (Sign.Rowed E)) (one : ∀ k, Calls (fun _ => true) (rows k) 1) {no}
    (move : D → (Reductions.tabled C E rows).σ → Bool × (Reductions.tabled C E rows).σ) (B) :
    Sends (fun _ => false) ((late (Reductions.tabled C E rows) Sign.Call.isOra no false fun d s => pure (move d s)).run B) 1 := by
  have b := Sign.planted_counts (R := R) C E (onBelow fun _ => !false) 0 fun _ => le_rfl
  refine Pass.sends_layer (profile_late (shaped_profile (Two.Sign.tabled_shaped C E rows one).1)) ?_
  exact own_late (L := Reductions.tabled C E rows) (move := fun d s => pure (move d s)) (fun _ => 0) (fun i => Law.spends_of_calls (Two.Sign.tabled_first C E rows _ (1 * 1)
      (fun k => calls_via (one k) fun _ => calls_one _) i) le_rfl fun _ _ _ => Nat.zero_le _)
    (fun x s k hx _ => Law.spends_of_calls (Law.calls_map.2 ((b s.1).serve s.1.2.1.pk x hx s.2)) (Nat.zero_le _)
      fun _ _ _ => Nat.zero_le _) (fun _ _ j _ => j.zero_le) (fun o s => (b s.1).forges s.1.2.1.pk o _) B
theorem labelled_sends (make : GeneratorSeed → Prog Q R (Streams × E.Block)) (few : ∀ K, Calls (fun _ => true) (make K) 1) {no}
    (move : D → Sign.Holder × GeneratorSeed → Sign.Holder × GeneratorSeed) (B) : Sends (fun _ => false)
      ((late (Reductions.labelled C E make) Sign.Call.isOra no false fun d s => pure (true, move d s.1, s.2)).run B) C.blocks := by
  refine Pass.sends_layer (profile_late (shaped_profile (Two.Sign.labelled_shaped C E make few).1)) ?_
  exact own_late (L := Reductions.labelled C E make) (move := fun d s => pure (true, move d s.1, s.2)) (fun s => C.blocks - s.2.1.blocks.length) (fun _ _ _ _ _ => le_rfl)
    (fun x s k hx l => Two.Sign.marking_step C E make _ 0 (1 * 1) k (fun _ => le_rfl) (fun K => calls_via (few K) fun _ => calls_one _)
      x hx s (fun s j => C.blocks - s.2.1.blocks.length ≤ j) ⟨Nat.zero_le _, fun s' _ a _ i => by rw [a]; omega⟩
      fun n room => ⟨by omega, fun s' _ a _ i => by rw [a]; omega⟩) (fun _ _ _ l => l)
    (fun o s => Law.calls_mono ((Sign.marking_use C E make _ 0 (fun _ => le_rfl) s.1).forges s.1.1.pk o _) (Nat.zero_le _)) B
end
theorem opening_asks (B) : Asks (toOpening.run B ()) 1 := by
  refine tabled_sends caps engine _ ?_ _ B ()
  exact fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem circular_asks (B) : Asks (toCircular.run B ()) 1 := by
  refine tabled_sends caps engine _ ?_ _ B ()
  exact fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩
theorem blocks_asks (B) : Asks (toBlocks.run B ()) (2 ^ 64) :=
  labelled_sends caps engine _ (fun _ => calls_one _) (fun (d : Near) k => (d.move k.1, k.2)) B ()
end Graupel.Tamper
