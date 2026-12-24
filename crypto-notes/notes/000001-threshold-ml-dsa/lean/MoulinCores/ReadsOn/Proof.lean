import MoulinCores.ReadsOn.Statement
import MoulinCores.Proof.Counts
import Fips204.ReadsOn.Proof.Hosted
noncomputable section
namespace MoulinCores.ReadsOn
open Common Common.KeyOnly SeedEngine SeedEngine.Setting _root_.ReadsOn Wire Run Run.Frame Classical
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {Q Z β α : Type} {A : Q → Type} {B : Z → Type}

/-- The calls of H, among those of the engine and of the private oracles. -/
abbrev onH {Q T : Type} (z : (Q ⊕ Bytes) ⊕ T) : ℕ := (Sum.elim (Sum.elim (fun _ => false) fun _ => true) (fun _ => false) z).toNat
theorem costs_forM {Q γ : Type} {R : Q → Type} {c : Q → ℕ} {f : γ → Prog Q R Unit} (h : ∀ i, Costs c (f i) 0) (l : List γ) : Costs c (l.forM f) 0 := by
  induction l with
  | nil => trivial
  | cons x l ih => exact (h x).bind (fun _ => ih) le_rfl
theorem costs_port (x : Prog Q A α) : Costs onH (port (F := F) x) 0 := by
  refine Costs.via (c := fun _ => 0) ?_ (.zero x 0)
  exact fun _ => Costs.call (le_refl 0)
theorem costs_send {R : Rings p} (D) (σ : Wire.Setting R) (x y j l) : Costs (fun z => (Sum.isLeft z).toNat) (ownSend C D σ x y j l) 0 := by
  cases l with
  | release a v =>
    have k (s m) : Costs (fun z => (Sum.isLeft z).toNat) (Wire.cover (A := fun _ : Bytes => Common.Out) D σ s j (.release a v) m) 0 := by
      simp only [Wire.cover]; split
      exacts [⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, trivial]
    exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => k _ _⟩⟩⟩
  | _ => exact ⟨le_rfl, fun _ => trivial⟩
/-- The price of a move in calls of H. -/
def price : Bytes ⊕ F.Turn Z → ℕ | .inl _ => 1 | .inr (.late ..) => 4 | _ => 0
theorem costs_turn (ν N) (E : Ports F C C' Q A Z β B) (key : Key) (x : F.Turn Z) (t : F.Home C C') :
    Costs onH (turnWith ν N E key x t) (price (.inr x)) := by
  rcases x with z | _ | j | ⟨j, o | o⟩ | _ | _ | ⟨x, marks⟩ | z <;> simp only [turnWith, turn]
  · exact .ite (Costs.map (.call le_rfl)) trivial
  · exact .ite trivial (.ite ((costs_forM (fun _ => costs_port _) _).bind (b := 0) (fun _ => trivial) le_rfl) trivial)
  · exact .ite trivial (costs_port _).map
  · refine .ite ?_ (costs_port _).map
    split
    · trivial
    · exact fun _ _ => (costs_port _).bind (b := 0) (fun _ => by split <;> trivial) le_rfl
  · exact (costs_port _).map
  · split
    · exact .ite ((costs_port _).bind (b := 0) (fun _ => by split <;> trivial) le_rfl) trivial
    · trivial
  · trivial
  · refine .ite (Costs.bind (b := 0) (Costs.via ?_ (step_hashes C N x _)) (fun r => ?_) le_rfl) trivial
    · rintro (z | z)
      exacts [.call le_rfl, trivial]
    · split
      · refine Costs.bind (b := 0) (Costs.via ?_ (costs_send ..)) (fun _ => trivial) le_rfl
        rintro (z | z) <;> exact .call le_rfl
      · trivial
  · exact (costs_port _).map

theorem step : Step := fun p F C C' X N ν P h h' h'' m c => by
  have e : playShown ν N (F.mailPorts C C') P = aside (fun _ => unif Common.Out) (body ν N P) := by
    unfold playShown body
    refine congrArg _ (congrArg _ (congrArg _ (funext fun key => congrArg _ (funext fun w => ?_))))
    congr 2
    funext x s; cases x <;> rfl
  rw [onMessagesShown, e]
  refine ⟨rfl, within_hosted _ alone (calls_aside (costs_iff.1 fun key _ w _ => ?_))⟩
  have a : Costs price (P w) (h + 4 * m) := ((Costs.of_calls (c w).1).add ((Costs.of_calls (c w).2.2.2).times 4)).mono
    (by rintro (z | z | _ | _ | _ | _ | _ | _ | z) <;> simp [price]) le_rfl
  show Costs onH (Prog.serve _ (P w) _ >>= _) _
  refine Costs.bind (b := 4) (Costs.serve ?_ a _) (fun r => Costs.bind (b := 0)
    (.of_calls (Prog.Calls.accepts (k := 1) (fun _ => Prog.Calls.call_one _) ..)) (fun _ => trivial) le_rfl) le_rfl
  rintro (z | x) t
  exacts [Costs.map (.call le_rfl), costs_turn ν N _ key x t]
theorem lead_of (l : JoinedOnEngine) : Lead := fun p F C C' X N d P h h' h'' m a e c =>
  let s := (step p F C C' X N d.draw P h h' h'' m c).2; let y := (l p F C C' X N).2 d P h h' h'' m a e c
  ⟨fun k b ε a₁ a₂ a₃ => s.mono (add_le_add (y.1 k b ε a₁ a₂ a₃) le_rfl),
    fun l a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ => s.mono (add_le_add (y.2.1 l a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉) le_rfl)⟩
end MoulinCores.ReadsOn
