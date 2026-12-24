import Block.Joined.Proof.Given.Linear
import MoulinUnaided.Proof.Joined.Values
/-! # The values of the engine's rows have the distributions of `Prep` -/
noncomputable section
namespace Block.Joined
open Common Moulin MoulinUnaided Finset Classical Function
open MoulinUnaided.Joined (values tags held keyRow auth coefficients attempt rowOf held_plus tags_plus values_plus keyRow_plus joinVals_rowed
  extend_eq gamma_auth modP_pair paired_eq coefficients_tested coefficients_smul flat flat_at bits_eq)
open MoulinTracked.Signer (row)
variable [p : Params]
attribute [local irreducible] basis coords

/-! ## An attempt -/
theorem test_eq (m : Box.Auth Fp) (y : Try) :
    coefficients (Box.gateOn (rowOf p.size) m.v y.x y.E y.r) = y.test row (auth m).1 := by
  have h := Box.pairs row.g₁ row.g₂ y.x (KeyVec.pair (auth m).1)
  rw [modP_pair, Int.cast_natCast, Int.cast_natCast, paired_eq] at h
  have e : (rowOf p.size).sc1 = row.g₁ := by show _ = p.size.row.g₁; cases p.size <;> rfl
  have e₂ : (rowOf p.size).sc2 = row.g₂ := by show _ = p.size.row.g₂; cases p.size <;> rfl
  rw [Box.gateOn, e, e₂, h, coefficients_tested, Try.test, gamma_auth, cross]
  rfl
theorem attempt_plus (t₁ t₂) (t₃ : Fin 256 → Fin 3 → Fp) (t₄ : Fin 429 → Unit → Fp) (m : Box.Auth Fp) (x E r e) (mw : Fin 256 → Fin 3 → Fp) (n : Box.Keys) :
    let y : Try := ⟨x, E, r, e, fun i => mw ⟨i / 3, by omega⟩ ⟨i % 3, by omega⟩,
      (fun | .digit g => n.2.2.1 g | .test => n.1 | .cell => n.2.1, n.2.2.2.2, n.2.2.2.1)⟩
    attempt true (Box.Attempt.plus ⟨.blank t₁, .blank t₂, fun g => .blank (t₃ g), fun j => .blank (t₄ j)⟩ (rowOf p.size) m.v x E r mw n) =
      (Moulin.total (y.carried row (auth m).1) y.Δ, y.test row (auth m).1, y.mw) := by
  intro y
  have te := test_eq m y
  refine Prod.ext (Prod.ext (funext fun ρ => ?_) (Prod.ext ?_ (funext fun j => ?_))) (Prod.ext ?_ (funext fun j => ?_))
  · cases ρ with
    | digit g =>
      refine (tags_plus ..).trans (Prod.ext rfl (funext fun (b : Fin 3) => congrArg (· • _) ?_))
      exact congrArg₂ mw (Fin.ext (show g.val = (3 * g.val + b.val) / 3 by omega)) (Fin.ext (show b.val = (3 * g.val + b.val) % 3 by omega))
    | cell => exact tags_plus ..
    | test =>
      show ((tags _).1, coefficients (tags _).2) = (n.1, fun i => y.test row (auth m).1 i • n.1)
      rw [Box.Attempt.plus, tags_plus, coefficients_smul, ← te]
  · show coords.symm (fun l => values true _ ()) = n.2.2.2.2
    simp only [Box.Attempt.plus, Box.covers, values_plus, Fin.val_castLE, Box.ext_at_spot, LinearEquiv.symm_apply_apply]
  · show ((tags _).1, (tags _).2 ()) = (n.2.2.2.1 j, Moulin.extend n.2.2.2.2 (point j) • n.2.2.2.1 j)
    simp only [Box.Attempt.plus, Box.covers, tags_plus, extend_eq]; rfl
  · exact (congrArg coefficients (values_plus ..)).trans te
  · exact congrFun (values_plus ..) _

/-! ## A block -/
open Block.Joined.Layout in
theorem block_row (k : kit.Pub) (sh : Lab → Fp) (d : Box.Free) :
    batchConv true ((blockFrom sh (0 : Layout.Out → Fp)).plus (rowOf p.size) k d) =
      trimB (fun a => ((blockFrom sh (0 : Layout.Out → Fp)).attempts a).isSome) ((freeBatch k d).total row) := by
  refine Prod.ext (congrArg auth (funext fun | .inl _ | .inr (.inl _) | .inr (.inr _) => zero_add _))
    (Prod.ext (funext fun b => (keyRow_plus ..).trans (congrArg _ (joinVals_rowed ..))) (funext fun a => ?_))
  have e : (blockFrom sh (0 : Layout.Out → Fp)).attempts a = (takenBy sh a).map fun _ => liveFrom sh 0 a := rfl
  simp only [batchConv, trimB, Box.Block.plus]
  obtain h | ⟨c, h⟩ := Option.eq_none_or_eq_some (takenBy sh a) <;> rw [h] at e
  · exact (congrArg (fun o => (Option.map _ o).elim 0 (attempt true)) e).trans (if_neg (by rw [e]; exact nofun)).symm
  · refine (congrArg (fun o => (Option.map _ o).elim 0 (attempt true)) e).trans (Eq.trans ?_ (if_pos (by rw [e]; rfl)).symm)
    exact attempt_plus _ _ _ _ d.1 _ _ _ 0 _ _

/-! ## Key generation and resharing -/
open Block.Joined.Layout
variable (sh : Lab → Fp) (mb : Fin 7 → Fin 3 → Fp) (ω : Fin 4 → Fin 3 → Fp) (α : Fin 7 → F) (α' : Fin 4 → F)
theorem move_row (M : Auth) (κ δ β β' w s) : let m := (moveFrom sh (0 : Layout.Out → Fp)).plus (KeyVec.s1 M.1) mb ω α α'
    let x := Keying.total ⟨M, flat rfl mb, flat rfl ω, κ, (δ, α, α', β, β'), w⟩ s
    (fun g => held true (m.tie g)) = x.2.2.1 ∧ (fun g => held true (m.ω g)) = x.2.2.2.1 :=
  ⟨funext fun g => (held_plus ..).trans (congrArg _ (funext fun
      | .inl _ => rfl
      | .inr a => congrArg el (flat_at rfl mb g a _).symm)),
    funext fun g => (held_plus ..).trans (congrArg _ (funext fun a => congrArg el (flat_at rfl ω g a _).symm))⟩
theorem entry_row (k : Box.Auth Fp) (β : Fin 982 → F) : let e := (entryFrom sh (0 : Layout.Out → Fp)).plus k β
    auth e.k = auth k ∧ (fun b => keyRow true (e.key b)) = fun b => Held.whole (β b) (keyRowValues (auth k) b) :=
  ⟨congrArg auth (funext fun | .inl _ | .inr (.inl _) | .inr (.inr _) => zero_add _),
    funext fun _ => (keyRow_plus ..).trans (congrArg _ (joinVals_rowed ..))⟩
theorem tee_row (M mb ω δ α α' w) (s : Pair) (κ : QuotientMask) (β : F) (β' : Fin 256 × Fin 2 → F) :
    let y := (teeFrom sh (0 : Layout.Out → Fp)).plus Proof.Class.c128.row s κ β β'
    let x := Keying.total ⟨M, mb, ω, κ, (δ, α, α', β, β'), w⟩ s
    (held true y.bits, fun g => held true (y.tz g)) = x.2.2.2.2 := by
  refine Prod.ext ((held_plus ..).trans (congrArg _ (funext fun i => ?_)))
    (funext fun g => (held_plus ..).trans (congrArg _ (funext fun | .inl _ | .inr _ => rfl)))
  rw [bits_eq]
  fin_cases i <;> rfl
end Block.Joined
