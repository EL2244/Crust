import LowerBounds.Reject.Talk.Block.Choice.Witness.Pieces
import LowerBounds.Reject.Talk.Block.Main
/-! # Blocks with one split

A block of `LowerBounds.Reject.Talk.Block` is the case in which all attempts have the protocol's own widths and split. So the
claim gives the claim on blocks back. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Block.Choice
open MeasureTheory Real Function
open LowerBounds.Reject.Gauss (Vec State Weights level gain discount)
open scoped ENNReal

variable {T R n J M : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]
  {P : Plain T R n J D ((Fin M → Vec R n) × Ω) Msg} {use : Fin T → Fin J → Fin M}

/-- All attempts have the widths and the split of the protocol. -/
def same (P : Plain T R n J D ((Fin M → Vec R n) × Ω) Msg) (use : Fin T → Fin J → Fin M) :
    Plan T R n J ((Fin M → Vec R n) × Ω) := slots (fun _ => P.width) (fun _ => P.share) use

theorem pieces_same (hp : Block.Pieces P) : Pieces (same P use) P := by
  obtain ⟨ν, h⟩ := hp
  have := fun j => (h j).1
  exact in_slots (fun j _ => P.gauss.pieceDist j) ν (fun j => (h j).2) fun _ _ => rfl

theorem chance_same [Countable Msg] (hP : P.Ok) (hp : Block.Pieces P) :
    chance (same P use) P = Block.chance use P := by
  funext j d x tr k s
  have hp' := pieces_same (use := use) hp
  obtain ⟨ν, hν⟩ := hp
  have := (hν j).1
  have := hP.1.2.1 j
  have hs : MeasurableSet {c : Vec R n × (Fin M → Vec R n) × Ω |
      P.Passes d (update x j ((s.1, c.1), (update c.2.1 (use j k) s.2, c.2.2))) tr k} :=
    (measurable_const.prodMk ((measurable_update x).comp ((measurable_put hp' j k).comp measurable_prodMk_left)))
      (Plain.measurableSet_passes hP tr k)
  have hs' : MeasurableSet {c : (Fin M → Vec R n) × Ω | P.Passes d (update x j (swap (use j k) (s, c))) tr k} :=
    (measurable_const.prodMk ((measurable_update x).comp ((measurable_swap (use j k)).comp measurable_prodMk_left)))
      (Plain.measurableSet_passes hP tr k)
  have e := Gauss.lintegral_update (fun _ : Fin M => P.gauss.pieceDist j) (use j k) (P.gauss.pieceDist j)
    (measurable_measure_prodMk_left (ν := ν j) hs')
  rw [update_eq_self_iff.2 rfl] at e
  refine (Measure.prod_apply hs).trans ?_
  unfold Block.chance
  rw [(hν j).2, Measure.prod_apply hs', e]
  refine lintegral_congr fun a => (Measure.prod_apply (measurable_prodMk_left hs)).trans (lintegral_congr fun ys => ?_)
  simp [swap, Set.preimage]

theorem keyFree_same [Countable Msg] (hP : P.Ok) (hp : Block.Pieces P) {ε : ℝ} (hk : Block.KeyFree use P ε) :
    KeyFree (same P use) P ε := fun j => by
  obtain ⟨G, hG, he⟩ := hk j
  exact ⟨G, hG, by rw [simError, chance_same hP hp]; exact he⟩

/-- The claim gives the claim on blocks with one split back. -/
theorem gives_block (H : LowerBound) : Block.LowerBound := by
  intro T R n J M D Ω Msg _ _ _ P use τ ε b₀ K κ w hP hp h hτ hc hw hW hε hk hK hT h0 h2 hb
  exact H T R n J D _ Msg (same P use) P τ ε K κ hτ hε hK hT
    ⟨hP, pieces_same hp, hc, fun _ => ⟨h, h0, h2, w, b₀, hw, hW, hb⟩⟩ (keyFree_same hP hp hk)

end LowerBounds.Reject.Talk.Block.Choice
