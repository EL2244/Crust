import LargeRobust.Fine.Statement
import LargeRobust.Proof.Wire.Join

/-! # The calls of the forger by signing moves -/
noncomputable section
namespace LargeRobust.Fine
open Common Common.KeyOnly Function Classical LargeRobust.Wire
open MoulinCores (Costs costs_iff)
open LargeTables (Profile)
open LargeTables.Signer.Counting (elim_of costs_simHost)
variable {p : Profile} {W : Wires p} {C C' : Finset p.Party} {Q n : ℕ}

/-- The calls of the hash below a call of the vault and below a call of the adversary. -/
def onAsk : Bytes ⊕ Ask W → ℕ | .inl _ => 1 | .inr (.commit ..) => 16 | .inr (.complete _) => 32 | _ => 0
def onCall : Bytes ⊕ Call W → ℕ | .inl _ => 1 | .inr (.commit ..) | .inr (.list ..) | .inr (.number ..) => 34 | _ => 0

theorem adapt_work (x : Bytes ⊕ Ask W) (s : Link W) : Costs LargeTables.Signer.Counting.price (adapt x s) (onAsk x) := by
  have below (y : LargeTables.Ask p) (e : LargeTables.Signer.Counting.price (.inr y) = 0) : Costs LargeTables.Signer.Counting.price (LargeTables.vault y) 0 :=
    Costs.call e.le
  have verdict {a κ e D} : Costs LargeTables.Signer.Counting.price (s.verdict a κ e D) 0 :=
    elim_of (P := (Costs _ · _)) (Costs.map (Costs.call le_rfl)) fun _ => trivial
  rcases x with x | x
  · exact (Costs.call le_rfl).map
  cases x with
  | plus | key | nonce | kit | coin | commit => exact Costs.map (Costs.call le_rfl)
  | complete => exact elim_of (P := (Costs _ · _)) (Costs.map (Costs.call le_rfl)) fun _ => trivial
  | toss => exact elim_of (P := (Costs _ · _)) (Costs.sample _ _).map fun _ => trivial
  | number =>
    exact elim_of (P := (Costs _ · _)) ((Costs.sample _ 0).bind (b := 0) (fun _ => Costs.ite
      ((Costs.map (below (.number ..) rfl)).bind (b := 0) (fun _ => trivial) le_rfl) trivial) le_rfl) fun _ => trivial
  | verdict => exact verdict
  | bit => exact verdict.map
  | _ => trivial
theorem step_work (x : Call W) (B : Book W) : Costs onAsk (B.step C C' Q x) (onCall (.inr x)) := by
  have v {y : Ask W} {n} (e : onAsk (.inr y) ≤ n) {β : Type} {f : y.Reply → β} : Costs onAsk (f <$> vault y) n := Costs.map (Costs.call e)
  have free (y : Ask W) (e : onAsk (.inr y) = 0) : Costs onAsk (vault y) 0 := Costs.call e.le
  have meets {i w c P} {β : Type} {f : Prop → β} : Costs onAsk (f <$> Book.meets (W := W) C' i w c P) 0 := Costs.map (Costs.ite (Costs.call le_rfl) trivial)
  have pk (k l t) : Costs onAsk (pick (W := W) k l t) 34 := by
    have hh (x) : Costs onAsk (hash (W := W) x) 1 := Costs.call le_rfl
    unfold pick
    refine (free _ rfl).bind (b := 34) (fun y => Costs.bind (a := 1 + 1) (b := 16 * (1 + 1)) ?_
      (fun mu => Costs.map (LargeTables.Signer.Counting.costs_each fun _ => Costs.map ?_)) le_rfl) le_rfl
    · exact (hh _).bind (fun _ => (hh _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl
    · exact (hh _).bind (fun _ => (hh _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl
  unfold Book.step
  split
  swap
  · split
    · exact Costs.ite trivial (v le_rfl)
    · trivial
  cases x with
  | nonce | kit | coin => exact Costs.ite trivial (v le_rfl)
  | commit => exact Costs.ite (v (by simp [onAsk, onCall])) trivial
  | pass | finish | help => exact Costs.ite (v le_rfl) trivial
  | plus => exact v le_rfl
  | list => exact Costs.ite (Costs.ite (v (by simp [onAsk, onCall])) trivial) trivial
  | number =>
    refine elim_of (P := (Costs _ · _)) trivial fun o => Costs.ite ((pk ..).bind (b := 0) (fun c => ?_) le_rfl) trivial
    exact elim_of (P := (Costs _ · _)) trivial fun r => elim_of (P := (Costs _ · _)) trivial fun c => Costs.ite (v le_rfl) trivial
  | release => exact elim_of (P := (Costs _ · _)) trivial fun o => elim_of (P := (Costs _ · _)) trivial fun c => Costs.ite meets trivial
  | ask => exact elim_of (P := (Costs _ · _)) trivial fun r => elim_of (P := (Costs _ · _)) trivial fun y => elim_of (P := (Costs _ · _)) trivial fun c =>
      Costs.ite (v le_rfl) trivial
  | burn => exact Costs.ite trivial (elim_of (P := (Costs _ · _)) trivial fun c => elim_of (P := (Costs _ · _)) trivial fun P => Costs.ite meets trivial)
  | dispute =>
    refine Costs.ite (Costs.ite ((free _ rfl).bind (b := 0) (fun _ => Costs.bind (a := 0) (b := 0) ?_ (fun _ => trivial) le_rfl) le_rfl) (v le_rfl)) trivial
    exact elim_of (P := (Costs _ · _)) trivial fun c => Costs.map (Costs.call le_rfl)
  | _ => trivial
theorem forger_work {A : Adversary W (Bytes × Sig)} (h : Costs onCall A n) (k : Public) : Law.Calls (fun _ => true) (forger C C' Q A k) n := by
  have one : Costs onAsk (around C C' Q A) n := by
    refine Costs.serve ?_ h _
    rintro (x | x) B
    exacts [(Costs.call le_rfl).map, (step_work x B).map]
  exact costs_iff.1 (Costs.serve (costs_simHost k) (Costs.serve adapt_work one _).map _).map

theorem signingCalls : SigningCalls := fun _ _ _ _ _ _ _ k =>
  ⟨fun _ hh hw => forger_work (((costs_iff.2 hh).add ((costs_iff.2 hw).times 34)).mono
      (by rintro (x | x); · simp [onCall]
          · cases x <;> simp [onCall]) le_rfl) k,
    fun _ _ hh hw => forger_work (costs_translate (b := 0) onCall _ ((costs_iff.2 hh).add ((costs_iff.2 hw).times 34)) (fun _ => by simp [onCall])
      (fun x y z => by
        cases x <;> first
          | (obtain ⟨rfl, z⟩ := z; rename_i y; cases y <;> first | exact z.elim | simp [onCall])
          | (cases y <;> first | exact z.elim | simp [onCall]))
      (fun _ => le_rfl) fun _ => by simp) k⟩

end LargeRobust.Fine
