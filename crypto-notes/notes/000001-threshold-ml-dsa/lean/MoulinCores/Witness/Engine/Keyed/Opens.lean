import MoulinCores.Proof.Engine.Keyed.Terms
import MoulinCores.Witness.Wire.Opens

/-! # Second kind: messages on keys are the messages on ideal pads, with the known pads added -/
noncomputable section
namespace MoulinCores.Run.Keyed.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine Common.Prog
open MoulinCores.Wire (Label Rings Table Job)
open MoulinCores.Wire.Witness (sent)
variable {p : Profile} {R : Rings p}

theorem map_fixed {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z) (f : α → β) (x : Prog Z V α) : fixed g (f <$> x) = (fixed g x).map f := by
  induction x with
  | ret a => exact (PMF.pure_map ..).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact ih _

/-- Fix the hash, one pad for each pair and the pieces of all seeds, with `v` under the seed of `C⁺`. Let the tables hold these pads and the sums of the
pieces, and let the marks be the points that the known pieces give. Then an honest signer on true points sends the message of the game on ideal pads,
plus its pads with corrupt senders. By hand, the sums of `Witness/Wire/Opens` then hold on keys, once the corrupt senders add their pads. -/
theorem same_message (slots : Slotted R) (C : Finset p.Party) (C' : Sets p.Party p.f) (J : Job R) (H : Bytes → Out) (g : (z : Table R) → z.Val)
    (P₀ : Sets p.Party p.f → R.Secrets) (v : R.Secrets) (h₀ : P₀ C' = 0) (j : p.Party) (l : Label)
    (hm : J.setting.marks = marks J.setting.crew P₀) (hs : ∀ a w, l = .release a w → g (.secrets a w) = v + sums J.setting.crew P₀) :
    fixed (V := Two (fun _ => Out) Table.Val) (fun | .inl x => H x | .inr z => g z)
      (send J.setting.crew J.setting.holds J.setting.lead (J.setting.holds.zip J.values (R.pointOf C'.1 j)) (J.noise j) j l
        (fun i => pure (g (.pads l) s(j, i))) fun U => pure (if U = C' then v else P₀ U)) =
      .pure (sent g C C'.1 J j l + known C J.setting.crew j l fun i => g (.pads l) s(j, i)) := by
  have split (O : Finset p.Party) : ∑ i ∈ O.erase j, signed j i (if i = j then 0 else g (.pads l) s(j, i)) =
      ∑ i ∈ (O \ C).erase j, signed j i (g (.pads l) s(j, i)) + ∑ i ∈ O.erase j ∩ C, signed j i (g (.pads l) s(j, i)) := by
    rw [sum_congr rfl fun i hi => by rw [if_neg (ne_of_mem_erase hi)], ← sum_filter_add_sum_filter_not (O.erase j) (· ∉ C)]
    congr 1 <;> exact sum_congr (by ext i; simp [and_assoc]) fun _ _ => rfl
  have pads : (each p.N fun i => if i = j then pure 0 else pure (g (.pads l) s(j, i)) : MoulinCores.Wire.With (R := R) Bytes (fun _ => Out) _) =
      pure fun i => if i = j then 0 else g (.pads l) s(j, i) := by
    rw [← each_pure]; congr; funext i; split <;> rfl
  have own (sχ O) : ownTerm C'.1 J.setting (J.setting.holds.zip J.values (R.pointOf C'.1 j)) (J.noise j) sχ j l O =
      MoulinCores.Wire.term C'.1 J.setting J.values (J.noise j) sχ j l O := by cases l <;> rfl
  have eta : (⟨J.setting.crew, J.setting.holds, marks J.setting.crew P₀, J.setting.lead⟩ : MoulinCores.Wire.Setting R) = J.setting := by rw [← hm]
  have msg (χ) : (l.gather J.setting.crew j fun O => term J.setting.crew J.setting.holds J.setting.lead (J.setting.holds.zip J.values (R.pointOf C'.1 j))
      (J.noise j) (read' C' j P₀ v) χ j l O + ∑ i ∈ O.erase j, signed j i (if i = j then 0 else g (.pads l) s(j, i))) =
      (l.gather J.setting.crew j fun O => MoulinCores.Wire.term C'.1 J.setting J.values (J.noise j) (v + sums J.setting.crew P₀, χ) j l O +
        ∑ i ∈ (O \ C).erase j, signed j i (g (.pads l) s(j, i))) + known C J.setting.crew j l fun i => g (.pads l) s(j, i) := by
    rw [known, gather_add]
    congr; funext O
    rw [term_eq slots h₀, eta, own, split, add_assoc]
  cases l with
  | top a m => simp only [send, pads, pure_bind]; exact congrArg PMF.pure (msg (Classical.arbitrary _))
  | stage a n w => simp only [send, pads, pure_bind]; exact congrArg PMF.pure (msg (Classical.arbitrary _))
  | release a w =>
    have seeds : (GyreHelped.Links.eachOf fun U : Sets p.Party p.f => if j ∈ U.1 then pure 0 else pure (if U = C' then v else P₀ U) :
        MoulinCores.Wire.With (R := R) Bytes (fun _ => Out) _) = pure (read' C' j P₀ v) := by
      rw [GyreHelped.Links.eachOf, show (fun k => _) = fun k => (pure (read' C' j P₀ v ((Fintype.equivFin _).symm k)) :
        MoulinCores.Wire.With (R := R) Bytes (fun _ => Out) _) from funext fun k => by unfold read'; split <;> rfl, each_pure, map_pure]
      simp
    have e : fixed (V := Two (fun _ => Out) Table.Val) (fun | .inl x => H x | .inr z => g z) ((· + known C J.setting.crew j (.release a w)
        fun i => g (.pads (.release a w)) s(j, i)) <$> MoulinCores.Wire.send C C'.1 J.setting J.values (J.noise j) j (.release a w)) = .pure (sent g C C'.1 J j
          (.release a w) + known C J.setting.crew j (.release a w) fun i => g (.pads (.release a w)) s(j, i)) := by
      rw [map_fixed]
      exact (congrArg (PMF.map _) (by convert MoulinCores.Wire.Witness.fixed_send g C C'.1 J H j (.release a w) using 3)).trans (PMF.pure_map ..)
    rw [← e]
    simp only [send, seeds, pads, pure_bind]
    change fixed _ _ = fixed _ ((· + _) <$> MoulinCores.Wire.cover C'.1 J.setting (g (.secrets a w)) j (.release a w) (MoulinCores.Wire.Witness.inner g C C'.1 J j (.release a w)))
    rw [cover_add, MoulinCores.Wire.Witness.inner, MoulinCores.Wire.Witness.drawn, hs a w rfl, ← msg, ← eta]
    change fixed _ (dite _ _ _) = fixed _ (dite _ _ _)
    split
    · next h => rw [show (fun u => ∑ U : Sets p.Party p.f with j ∉ U.1, (read' C' j P₀ v U u h.choose).1) = _ from funext (keys_eq h₀ h.choose_spec)]
    · rfl

end MoulinCores.Run.Keyed.Witness
