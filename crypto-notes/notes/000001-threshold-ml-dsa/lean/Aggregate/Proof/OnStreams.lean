import Aggregate.Statement.OnStreams
import Aggregate.Proof.Streams
import Aggregate.Proof.Shown
/-! A form of the family, on tables of streams. -/
noncomputable section
namespace Aggregate.Streams.Proof
open Classical Common Finset Form Digest.Family
variable {Γ : Scheme} {p : Params} {Place : Type} [Fintype Place] (S : Source (KeyMatrix p))
  (F : Form Γ (familyDigest p Place)) (names : F.Sub → Finset Place)

theorem faithful (hf : F.Faithful) (hc : Covered F names) : (onStreams S F names).Faithful := by
  intro T s lists o w e ⟨ha, hs⟩ hr he
  obtain ⟨h1, h2, X, hX, hv⟩ := hf (matrices S T) s lists o w e ha hr he
  exact ⟨h1, h2, X, ⟨fun α hα => hs α (hc o e he hα), hX⟩, hv⟩

theorem carried : Carried S F names :=
  ⟨faithful S F names, fun _ hE T s => hE (matrices S T) s, fun _ _ hE T s => hE (matrices S T) s⟩

variable [Inhabited Γ.Sig]
theorem bounds : Bounds S F names := by
  intro hr U n ε A addr hp hf hc hE hA aim uf wide
  have c := carries S (Place := Place)
  have hb := c.1 hr
  have hF := faithful S F names hf hc
  have t := tabled (F := onStreams S F names) A n ε (fun T s => hE (matrices S T) s) hA
  refine ⟨(Aggregate.Proof.paidOnce A.machine addr hp _ hb hF).trans (add_le_add t.1 (sum_le_sum fun u _ => ?_)),
    fun hd => (Aggregate.Proof.flatDigest A.machine addr hp hd _ hb hF).trans (sum_le_sum fun u _ => ?_)⟩
  · exact add_le_add (add_le_add_left (c.2.2.1 _) _) c.2.1
  · exact add_le_add (add_le_add_left (c.2.2.1 _) _) (add_le_add (t.2 _) c.2.1)

theorem quantumBounds : QuantumBounds S F names := by
  intro hr _ _ U W _ K A ext ε q d n addr hp hd hf hc hE hB M Sh aim uf wide
  have c := carries S (Place := Place)
  have hF := faithful S F names hf hc
  have s := (Quantum.shown_claim (onStreams S F names) U W K A ext ε q d n addr hp hd (fun T s => hE (matrices S T) s) hB).2
    _ (c.1 hr) hF
  exact ⟨s.1.trans (add_le_add_right (sum_le_sum fun u _ => add_le_add (add_le_add_left (c.2.2.1 _) _) c.2.1) _),
    s.2.trans (add_le_add_right (sum_le_sum fun u _ => add_le_add (add_le_add_left (c.2.2.1 _) _) c.2.1) _)⟩
end Aggregate.Streams.Proof
