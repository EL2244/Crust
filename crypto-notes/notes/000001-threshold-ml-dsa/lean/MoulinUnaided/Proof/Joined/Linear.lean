import MoulinUnaided.Statement.Outputs
import MoulinUnaided.Proof.Box.GadgetRows
import MoulinUnaided.Proof.Box.AlgRingMul
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.GadgetBatch
/-! # The map from the engine's rows to the scheme's shares is affine -/
noncomputable section
namespace MoulinUnaided.Joined
open Common Moulin Finset Classical Function
variable {ι : Type}
attribute [local irreducible] basis coords

/-! ## Rows -/
/-- On a row of the values `v` under the key `α`, the least party's map gives the values and their tags. -/
theorem held_plus (t v : ι → Fp) (α : F) : held true ((Box.Row.blank t).plus v α) = Held.whole α (fun k => el (v k)) := by
  rw [Box.Row.blank_plus]
  refine Prod.ext (coords.symm_apply_apply α) (Prod.ext (funext fun k => ?_) (funext fun k => ?_))
  · simp only [held, values, if_true, Pi.sub_apply, sub_add_cancel, Held.whole]
  · simp only [held, tags, Held.whole, Pi.sub_apply]
    have e : coords.symm (fun l => coords α l * (v k - t k)) = (v k - t k) • α := by
      rw [show (fun l => coords α l * (v k - t k)) = (v k - t k) • coords α from funext fun l => mul_comm _ _, map_smul,
        LinearEquiv.symm_apply_apply]
    rw [e, coords.symm_apply_apply, ← add_smul, sub_add_cancel, Algebra.smul_def, mul_comm]
/-- The sum of two shares of one row. -/
def plusRow (r s : Box.Row ι Fp) : Box.Row ι Fp := ⟨r.tie, r.mask + s.mask, r.key + s.key, r.prod + s.prod⟩
section
variable (b : Bool) {r s : Box.Row ι Fp}
theorem values_add (r s : Box.Row ι Fp) : values b (plusRow r s) = values b r + values false s := funext fun k => by
  show r.mask k + s.mask k + _ = r.mask k + _ + (s.mask k + 0)
  rw [add_zero, add_right_comm]; rfl
theorem tags_add (h : s.tie = r.tie) : tags (plusRow r s) = tags r + tags s := by
  refine Prod.ext (map_add coords.symm _ _) (funext fun k => ?_)
  show coords.symm ((r.prod · k) + (s.prod · k)) + r.tie k • coords.symm (r.key + s.key) =
    coords.symm (r.prod · k) + r.tie k • coords.symm r.key + (coords.symm (s.prod · k) + s.tie k • coords.symm s.key)
  rw [map_add, map_add, smul_add, h, add_add_add_comm]
theorem held_add (h : s.tie = r.tie) : held b (plusRow r s) = held b r + held false s := by
  rw [held, tags_add h, values_add]
  exact Prod.ext rfl (Prod.ext (funext fun k => map_add (algebraMap Fp F) _ _) rfl)
end
theorem keyRow_add (b : Bool) {r s : Box.Row ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) Fp} (h : s.tie = r.tie) :
    keyRow b (plusRow r s) = keyRow b r + keyRow false s := by
  have e (x y : (Fin 3 ⊕ Fin 3) ⊕ Fin 3 → F) :
      ![∑ a, basis a * (x + y) (.inl (.inr a)), ∑ a, basis a * (x + y) (.inr a), ∑ a, basis a * (x + y) (.inl (.inl a))] =
      ![∑ a, basis a * x (.inl (.inr a)), ∑ a, basis a * x (.inr a), ∑ a, basis a * x (.inl (.inl a))] +
        ![∑ a, basis a * y (.inl (.inr a)), ∑ a, basis a * y (.inr a), ∑ a, basis a * y (.inl (.inl a))] := by
    simp only [Pi.add_apply, mul_add, sum_add_distrib, Matrix.cons_add_cons, Matrix.empty_add_empty]
  rw [keyRow, held_add b h]
  exact Prod.ext rfl (Prod.ext (e _ _) (e _ _))
theorem auth_add (k k' : Box.Auth Fp) : auth (k + k') = auth k + auth k' :=
  Prod.ext (funext fun _ => map_add coords.symm _ _) (Prod.ext (map_add coords.symm _ _) (funext fun _ => map_add coords.symm _ _))
theorem auth_smul (c : Fp) (k : Box.Auth Fp) : auth (c • k) = c • auth k :=
  Prod.ext (funext fun _ => map_smul coords.symm c _) (Prod.ext (map_smul coords.symm c _) (funext fun _ => map_smul coords.symm c _))
/-- The grouping of values into elements, as a linear equivalence. -/
def authEquiv : Box.Auth Fp ≃ₗ[Fp] Auth where
  toFun := auth
  map_add' := auth_add
  map_smul' := auth_smul
  invFun M := .of (fun b => coords (M.1 b)) (coords M.2.1) fun b => coords (M.2.2 b)
  left_inv k := funext fun
    | .inl (b, a) => congrFun (coords.apply_symm_apply (k.v b)) a
    | .inr (.inl a) => congrFun (coords.apply_symm_apply k.tk) a
    | .inr (.inr (b, a)) => congrFun (coords.apply_symm_apply (k.tg b)) a
  right_inv M := Prod.ext (funext fun b => coords.symm_apply_apply (M.1 b))
    (Prod.ext (coords.symm_apply_apply M.2.1) (funext fun b => coords.symm_apply_apply (M.2.2 b)))
section
variable {S : Type} [AddCommGroup S] [Module Fp S]
theorem intt_add (v w : Fin 256 → S) (i : Fin 256) : Proof.intt (fun k => v k + w k) i = Proof.intt v i + Proof.intt w i := by
  simp only [Proof.intt, smul_add, sum_add_distrib]
theorem coefficients_add (v w : TestMask → S) : coefficients (v + w) = coefficients v + coefficients w :=
  funext fun | .inl (.inl _) | .inl (.inr _) | .inr (.inl _) => intt_add .. | .inr (.inr _) => rfl
theorem intt_smul (v : Fin 256 → Fp) (α : S) (i : Fin 256) : Proof.intt (fun k => v k • α) i = Proof.intt v i • α := by
  simp only [Proof.intt, smul_eq_mul, mul_smul, sum_smul]
theorem coefficients_smul (v : TestMask → Fp) (α : S) : coefficients (fun k => v k • α) = fun k => coefficients v k • α :=
  funext fun | .inl (.inl _) | .inl (.inr _) | .inr (.inl _) => intt_smul .. | .inr (.inr _) => rfl
end

/-! ## The shares of a session are additive in the outputs -/
section
open MoulinUnaided.Layout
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
theorem attempt_add (i : Slot) : attempt b (liveFrom sh (f + g) i) = attempt b (liveFrom sh f i) + attempt false (liveFrom sh g i) := by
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
  | batch _ _ _ K =>
    refine Prod.ext (entry_add sh f g) (Prod.ext (funext (keyRow_row b sh f g)) (funext fun a => ?_))
    simp only [batchFrom, Prod.snd_add, Pi.add_apply]
    split_ifs
    · cases takenBy sh a
      · exact (add_zero 0).symm
      · exact attempt_add b sh f g a
    · exact (add_zero 0).symm
end

/-! ## Whole outputs -/
def batchConv (b : Bool) (z : Box.Batch Fp) : BatchShare :=
  (auth z.entry.k, fun j => keyRow b (z.entry.key j), fun a => (z.attempts a).elim 0 (attempt b))
def trimB (live : Slot → Prop) (y : BatchShare) : BatchShare := (y.1, y.2.1, fun a => if live a then y.2.2 a else 0)
/-- The values of a batch's rows under the engine's free draw. -/
def freeBatch (d : Box.Free) : Batch :=
  ⟨auth d.1, d.2.1, fun a => let b := d.2.2.1 a.1
    ⟨Moulin.Block.nonce b.1 a.2, Moulin.Coin.E (b.2 a.2).1, (b.2 a.2).2, 0, fun i => (d.2.2.2 a).1 ⟨i / 3, by omega⟩ ⟨i % 3, by omega⟩,
      (fun | .digit g => (d.2.2.2 a).2.2.2.1 g | .test => (d.2.2.2 a).2.1 | .cell => (d.2.2.2 a).2.2.1,
        (d.2.2.2 a).2.2.2.2.2, (d.2.2.2 a).2.2.2.2.1)⟩⟩
end MoulinUnaided.Joined
