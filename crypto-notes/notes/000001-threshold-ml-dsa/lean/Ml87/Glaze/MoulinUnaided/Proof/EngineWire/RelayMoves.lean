import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.RelayPath
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.EnterRound
-- A copy of `MoulinUnaided.Proof.EngineWire.RelayMoves`, cut to what is used here, with no constant changed.
/-! # Paths through the channel code -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Witness
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine.Witness.Enter (Hops Stop landed tagged sentOf crew)
variable {G : Setup} {Γ : Suite G} {α β γ : Type} (ρ : Rules G) (s : Crs G)

variable {ρ s} {h h' h'' : Parties G} {z z' z'' : Tosses.State Γ.plan}
theorem coins_bind {Q : Type} {R : Q → Type} (p : Coin.Prog Q R β) (f : β → Coin.Prog Q R γ) :
    ofCoins (p >>= f) = ofCoins p >>= fun a => ofCoins (f a) := by
  induction p with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.draw _) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem path_stream {N : Named Γ} {i j y} (hj : j ∉ G.C) : Path (fun y => flatStream Γ y.2) (stream N i j y) (flatStream Γ y) := by
  rw [stream, if_neg hj]; exact .ask (.ret _)
def view' (h : Parties G) := h.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1))
/-! ## Messages -/
def echoOf : Stop G (Option (Kept G)) → Option Echo | .inl _ => some .final | .inr (m, _) => m.echo
variable (Γ) in
/-- What party `j` sends at the digest `d`, with the listed entry `x`. -/
def expected (d : Digest G) (j : Party G) (r : Stop G (Option (Kept G))) (x : List ℕ) : Message Γ := match echoOf r with
  | none => ⟨(sentOf r).body, x, [], []⟩
  | some e => ⟨(sentOf r).body, x, (((d.1.old ∪ d.1.new).erase j).sort (· ≤ ·)).map fun i => (flatStream Γ (.inl (e, j, i, between j i d, x))).1,
      if e = .one then ((d.1.new.erase j).sort (· ≤ ·)).map fun i : Party G => (sentOf r).dealing i + (flatStream Γ (.inr (nameOf d, j, i))).2 else []⟩
theorem entryFor_map {S : Finset (Party G)} {j i} (hi : i ∈ S.erase j) (f : Party G → β) (d) :
    entryFor S j i (((S.erase j).sort (· ≤ ·)).map f) d = f i := by
  have := List.idxOf_lt_length_iff.2 ((mem_sort (· ≤ ·)).2 hi)
  rw [entryFor, List.getD, List.getElem?_map, List.getElem?_eq_getElem this, List.getElem_idxOf]; rfl
variable {P : Echo → Coins G × Coin → Prop} {d : Digest G} {i : Party G}
end MoulinUnaided.EngineWire.Witness
