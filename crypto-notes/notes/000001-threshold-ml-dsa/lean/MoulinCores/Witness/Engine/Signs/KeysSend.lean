import MoulinCores.Witness.Engine.Signs.KeysPlan
import MoulinCores.Proof.Engine.Keyed.Terms
import MoulinCores.Witness.Engine.Runs.After

/-! # Second kind on keys: one message under fixed functions -/
noncomputable section
namespace MoulinCores.Run.Signs.Keys
open Common Common.KeyOnly Finset Function Classical SeedEngine Run.Keyed
open MoulinCores.Wire (Label Rings Table With look cover)
open MoulinCores.Wire.Witness (oracles)
open MoulinCores.Wire.Witness.Run (lawWith_each_pure)
variable {p : Profile} {R : Rings p} {C' : Sets p.Party p.f} {Q σ : Type} {A : Q → Type}

/-- Beside a host that gives these pads and pieces, the message on keys is the message on the tables that hold them. -/
theorem send_still (slots : Slotted R) {G : (z : Q ⊕ Table R) → σ → PMF (Two A Table.Val z × σ)} {u : σ} (H : Bytes → Out) {T : (z : Table R) → z.Val}
    {P₀ : Sets p.Party p.f → R.Secrets} {v : R.Secrets} (h₀ : P₀ C' = 0) (c holds lead x y) (j : p.Party) (l : Label) (mk : R.Marks)
    {pad : p.Party → With (R := R) Q A (l.Msg R)} {seed : Sets p.Party p.f → With (R := R) Q A R.Secrets}
    (hl : ∀ z, G (.inr (.hash z)) u = .pure (T (.hash z), u)) (hp : ∀ i, i ≠ j → lawWith G (pad i) u = .pure (T (.pads l) s(j, i), u))
    (hs : ∀ U : Sets p.Party p.f, j ∉ U.1 → lawWith G (seed U) u = .pure (if U = C' then v else P₀ U, u))
    (sec : ∀ a w, l = .release a w → T (.secrets a w) = v + sums c P₀ ∧ mk = marks c P₀) :
    lawWith G (send c holds lead x y j l pad seed) u = (fixed (oracles H T) (ownSend ∅ C'.1 ⟨c, holds, mk, lead⟩ x y j l)).map (·, u) := by
  have pads : lawWith G (each p.N fun i => if i = j then pure 0 else pad i) u = .pure (fun i => if i = j then 0 else T (.pads l) s(j, i), u) :=
    lawWith_each_pure _ _ _ _ fun i => by split; exacts [rfl, hp i ‹_›]
  have sum (O : Finset p.Party) : ∑ i ∈ O.erase j, signed j i (if i = j then 0 else T (.pads l) s(j, i)) = ∑ i ∈ (O \ ∅).erase j, signed j i (T (.pads l) s(j, i)) := by
    rw [sdiff_empty]; exact sum_congr rfl fun i hi => by rw [if_neg (ne_of_mem_erase hi)]
  have look' (z) : lawWith G (look (.hash z)) u = .pure (T (.hash z), u) := (lawWith_call ..).trans (hl z)
  cases l with
  | top a m =>
    simp only [send]
    rw [lawWith_seq, pads, PMF.pure_bind, lawWith_pure]
    simp only [sum]
    exact (PMF.pure_map (·, u) _).symm
  | stage a n w =>
    simp only [send]
    rw [lawWith_seq, pads, PMF.pure_bind, lawWith_pure]
    simp only [sum]
    exact (PMF.pure_map (·, u) _).symm
  | release a w =>
    obtain ⟨e₁, rfl⟩ := sec a w rfl
    have seeds : lawWith G (GyreHelped.Links.eachOf fun U : Sets p.Party p.f => if j ∈ U.1 then pure 0 else seed U) u = .pure (read' C' j P₀ v, u) := by
      rw [GyreHelped.Links.eachOf, lawWith_map, lawWith_each_pure (b := fun k => read' C' j P₀ v ((Fintype.equivFin _).symm k)) _ _ _ fun k => by
        unfold read'; split; exacts [rfl, hs _ ‹_›], PMF.pure_map]
      simp
    simp only [send]
    rw [lawWith_seq, seeds, PMF.pure_bind, lawWith_seq, look', PMF.pure_bind, lawWith_seq, lawWith_seq, pads, PMF.pure_bind, lawWith_pure, PMF.pure_bind]
    simp only [sum, term_eq slots h₀]
    change _ = (fixed (oracles H T) (cover C'.1 ⟨c, holds, marks c P₀, lead⟩ (T (.secrets a w)) j (.release a w) (Label.gather c j (.release a w) fun O =>
      ownTerm C'.1 ⟨c, holds, marks c P₀, lead⟩ x y (T (.secrets a w), T (.hash (.weights a w))) j (.release a w) O +
        ∑ i ∈ (O \ ∅).erase j, signed j i (T (.pads (.release a w)) s(j, i))))).map _
    rw [e₁]
    simp only [MoulinCores.Wire.cover]
    split
    · next h =>
      rw [show (fun t => ∑ U : Sets p.Party p.f with j ∉ U.1, (read' C' j P₀ v U t h.choose).1) = _ from funext (keys_eq h₀ h.choose_spec)]
      erw [lawWith_seq, look', PMF.pure_bind, lawWith_seq, look', PMF.pure_bind, lawWith_pure]
      exact (PMF.pure_map (·, u) _).symm
    · exact (PMF.pure_map (·, u) _).symm

end MoulinCores.Run.Signs.Keys
