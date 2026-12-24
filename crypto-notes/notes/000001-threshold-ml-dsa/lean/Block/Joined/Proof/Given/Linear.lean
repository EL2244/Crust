import Block.Joined.Statement.Outputs
import MoulinUnaided.Proof.Joined.Linear
/-! # The map from the engine's rows to the scheme's shares is affine -/
noncomputable section
namespace Block.Joined
open Common Moulin MoulinUnaided Finset Classical Function
open MoulinUnaided.Joined (values tags held keyRow auth coefficients attempt held_add tags_add values_add keyRow_add auth_add coefficients_add)
variable [p : Params] {ι : Type}
attribute [local irreducible] basis coords

/-! ## The shares of a session are additive in the outputs -/
section
open Block.Joined.Layout
variable {Z : Members} {C : Finset ℕ} {R : ℕ} (b : Bool) (t : Job Z C R) (sh : Lab → Fp) (f g : Layout.Out → Fp)
theorem held_row (r : RowId) (ix : ι → Fin r.size) (tie : ι → Fp) :
    held b (rowFrom (f + g) r ix tie) = held b (rowFrom f r ix tie) + held false (rowFrom g r ix tie) :=
  held_add b (r := rowFrom f r ix tie) (s := rowFrom g r ix tie) rfl
theorem tags_row (r : RowId) (ix : ι → Fin r.size) (tie : ι → Fp) :
    tags (rowFrom (f + g) r ix tie) = tags (rowFrom f r ix tie) + tags (rowFrom g r ix tie) :=
  tags_add (r := rowFrom f r ix tie) (s := rowFrom g r ix tie) rfl
theorem values_row (r : RowId) (ix : ι → Fin r.size) (tie : ι → Fp) :
    values b (rowFrom (f + g) r ix tie) = values b (rowFrom f r ix tie) + values false (rowFrom g r ix tie) :=
  values_add b (rowFrom f r ix tie) (rowFrom g r ix tie)
theorem keyRow_row (j) : keyRow b ((entryFrom sh (f + g)).key j) =
    keyRow b ((entryFrom sh f).key j) + keyRow false ((entryFrom sh g).key j) :=
  keyRow_add b (r := (entryFrom sh f).key j) (s := (entryFrom sh g).key j) rfl
theorem entry_add : auth (entryFrom sh (f + g)).k = auth (entryFrom sh f).k + auth (entryFrom sh g).k := by
  rw [← auth_add]
  exact congrArg auth (funext fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl)
theorem keyingOf_add : keyingOf b t sh (f + g) = keyingOf b t sh f + keyingOf false t sh g := by
  unfold keyingOf
  cases t.kind with
  | make => exact Prod.ext (add_zero 0).symm (Prod.ext (add_zero 0).symm (Prod.ext (funext fun _ => held_row b f g ..)
      (Prod.ext (funext fun _ => held_row b f g ..) (Prod.ext (held_row b f g ..) (funext fun _ => held_row b f g ..)))))
  | batch => exact (add_zero 0).symm
  | hand => exact Prod.ext (entry_add sh f g) (Prod.ext (funext (keyRow_row b sh f g)) (Prod.ext (funext fun _ => held_row b f g ..)
      (Prod.ext (funext fun _ => held_row b f g ..) (add_zero 0).symm)))
theorem attempt_add (i : Tn) : attempt b (liveFrom sh (f + g) i) = attempt b (liveFrom sh f i) + attempt false (liveFrom sh g i) := by
  refine Prod.ext (Prod.ext (funext fun ρ => ?_) (Prod.ext ?_ (funext fun j => ?_))) (Prod.ext ?_ (funext fun j => ?_))
  · cases ρ with
    | digit => exact tags_row f g ..
    | cell => exact tags_row f g ..
    | test =>
      have e : tags (liveFrom sh (f + g) i).test = tags (liveFrom sh f i).test + tags (liveFrom sh g i).test := tags_row f g ..
      show ((tags _).1, coefficients (tags _).2) = ((tags _).1 + (tags _).1, coefficients (tags _).2 + coefficients (tags _).2)
      rw [e, ← coefficients_add]; rfl
  · exact (congrArg coords.symm (funext fun l => congrFun (values_row b f g ..) ())).trans (map_add coords.symm _ _)
  · have e : tags ((liveFrom sh (f + g) i).cover j) = tags ((liveFrom sh f i).cover j) + tags ((liveFrom sh g i).cover j) :=
      tags_row f g ..
    show ((tags _).1, (tags _).2 ()) = ((tags _).1 + (tags _).1, (tags _).2 () + (tags _).2 ())
    rw [e]; rfl
  · exact (congrArg coefficients (values_row b f g ..)).trans (coefficients_add ..)
  · exact congrFun (values_row b f g ..) _
theorem batchOf_add : batchOf b t sh (f + g) = batchOf b t sh f + batchOf false t sh g := by
  unfold batchOf attemptsOf
  cases t.kind with
  | make => exact (add_zero 0).symm
  | hand => exact (add_zero 0).symm
  | batch =>
    refine Prod.ext (entry_add sh f g) (Prod.ext (funext (keyRow_row b sh f g)) (funext fun a => ?_))
    simp only [blockFrom, Prod.snd_add, Pi.add_apply]
    cases takenBy sh a
    · exact (add_zero 0).symm
    · exact attempt_add b sh f g a
end

/-! ## Whole outputs -/
def batchConv (b : Bool) (z : Box.Block Fp) : BatchShare :=
  (auth z.entry.k, fun j => keyRow b (z.entry.key j), fun a => (z.attempts a).elim 0 (attempt b))
def trimB (live : Slot → Prop) (y : BatchShare) : BatchShare := (y.1, y.2.1, fun a => if live a then y.2.2 a else 0)
/-- The values of a block's rows under the engine's free draw, on the coin `k`. -/
def freeBatch (k : kit.Pub) (d : Box.Free) : Batch :=
  ⟨auth d.1, d.2.1, fun a => let n := d.2.2.2 a
    ⟨kit.source.nonce k d.2.2.1 a, MoulinTracked.Signer.noise n.1.1, n.1.2, 0, fun i => n.2.1 ⟨i / 3, by omega⟩ ⟨i % 3, by omega⟩,
      (fun | .digit g => n.2.2.2.2.1 g | .test => n.2.2.1 | .cell => n.2.2.2.1, n.2.2.2.2.2.2, n.2.2.2.2.2.1)⟩⟩
end Block.Joined
