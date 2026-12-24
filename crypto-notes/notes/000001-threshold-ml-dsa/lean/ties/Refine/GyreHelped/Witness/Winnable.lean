import Refine.GyreHelped.Witness.Paths
/-! # The game on the code can be won -/
noncomputable section
namespace Refine.GyreHelped.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

/-- The game in which only a signature wins: a missing signer or a failed call is a loss. -/
def strict (O : Oracles) (P₀ : Setting) (B : Forger P₀.N) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let P : Setting := { P₀ with a := a, t := image a.2 s }
  let ((C, named), pair, x) ← B.first (a, P.t)
  if P.T ≤ C.card then pure False else do
    let K₀ ← sample (unif (Fin P.N → Fin 284 → F11))
    let K : Fin P.N → Fin 284 → F11 := fun i => if i ∈ C then named i else K₀ i
    let c1 ← sample (unif (Fin (P.T - 1) → Vec 5 Fq))
    let cσ ← sample (unif (Fin P.N → Fin (P.T - 1) → Fin 256 → F11))
    let share : Fin P.N → Layer.KeyShare lock P.N := fun j =>
      (Layer.shamir (modq s.1) c1 j, fun i => Layer.shamir (Layer.sigma lock a.2 s (K i)) (cσ i) j)
    let key : Fin P.N → Fin P.N → Bytes := fun j i => ofFn (pair j i)
    match some? (IsPublic · P), some? fun f : Fin P.N → sign.Signer => ∀ j, ∃ k, ∃ y : HolderKey P, IsHolderKey k y ∧
        y.me = j ∧ y.share = share j ∧ y.K = K j ∧ y.holder = key j ∧ sign.Signer.new k = ok (f j) with
    | none, _ => pure False
    | some _, none => pure False
    | some p, some f => do
      let ((m, sig), st) ← (B.rest x fun j => if j ∈ C then some (share j) else none).serve
        (holders (fun y => call y) O P p C K key) ⟨f, [], fun _ => none, fun _ => none, fun _ => none, fun _ => none, false⟩
      pure (st.failed = false ∧ ((∃ u v : Slice U8, bytes u.val = m ∧ bytes v.val = sig ∧ mldsa.verify.verify_internal .MlDsa65 p.pk.deref u v = ok true) ∧
        ¬ ∃ r ∈ st.logs, ∀ j ∈ r.S, j ∉ C → r.msg j = some m))
/-- A win of `strict` is a win of `game`. -/
theorem strict_le (O : Oracles) (P₀ : Setting) (B : Forger P₀.N) : W.Pr (strict O P₀ B) ≤ W.Pr (game O P₀ B) := by
  refine Prog.Below.pr ?_ _
  refine .right _ fun a => .right _ fun s => .right _ fun ⟨⟨C, named⟩, pair, x⟩ => ?_
  dsimp only
  split_ifs
  · exact .of_same (.refl _)
  refine .right _ fun K₀ => .right _ fun c1 => .right _ fun cσ => ?_
  split <;> simp only [*]
  · exact .of_same (.refl _)
  · exact .pure False.elim
  · exact .right _ fun r => .pure fun h => .inr h.2

def hands (N : ℕ) (m sig : Bytes) : Forger N := ⟨Unit, fun _ => pure ((∅, 0), 0, ()), fun _ _ => pure (m, sig)⟩

/-- The game can be won by a signature that the translated verifier accepts, with no failed call: a forger that hands in a
published signature does so with positive chance. -/
theorem winnable [Wide] (O : Oracles) (P₀ : Setting) :
    ∃ B : Forger P₀.N, B.Bounds 0 0 ∧ 0 < W.Pr (strict O P₀ B) ∧ W.Pr (strict O P₀ B) ≤ W.Pr (game O P₀ B) := by
  obtain ⟨k, m, sig, hA, n1, n2, v, sm, ss⟩ := published
  refine ⟨hands _ m sig, fun _ _ => ⟨trivial, trivial⟩, ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _), strict_le _ _ _⟩
  have ea : expand k.rho = Fips204.toMat k.A := by rw [expand, hA]; rfl
  have c : Can True (strict O P₀ (hands _ m sig)) := by
    refine Can.bind (a := k.a) ?_ (Can.bind (a := k.s) (.sample ?_) (Can.bind (.pure rfl) ?_))
    · exact Can.bind (f := fun rho => pure (rho, expand rho)) (.sample (PMF.mem_support_uniformOfFintype k.rho)) (.pure (by rw [ea]; rfl))
    · simp only [Stock.key, Bind.bind, Pure.pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      rw [Fips204.norm_eq_size, ← Fips204.toVec_eq] at n1 n2
      exact ⟨_, in_box n1, _, in_box n2, rfl⟩
    dsimp only
    rw [if_neg (by have := P₀.signers; rw [card_empty]; omega)]
    refine .some fun K₀ => .some fun c1 => .some fun cσ => ?_
    split
    · rename_i e
      obtain ⟨p, e', -⟩ := some?_exists (Witness.exists_public { P₀ with a := k.a, t := image k.a.2 k.s } P₀.kid_length ⟨k.A, hA, Eq.refl (Fips204.toMat k.A)⟩)
      cases e'.symm.trans e
    · rename_i e
      obtain ⟨f, e', -⟩ := some?_exists (exists_signers { P₀ with a := k.a, t := image k.a.2 k.s } _ _ 0)
      cases e'.symm.trans e
    · rename_i p f hp _
      have hp := some?_spec hp
      obtain ⟨u, u1, u2, -⟩ := slice?_small sm
      obtain ⟨w, w1, w2, -⟩ := slice?_small ss
      obtain ⟨r, r1, r2⟩ := WP.spec_imp_exists (Mldsa.verify_internal_spec .MlDsa65 p.pk.deref u w)
      have pk : bytes p.pk.deref.val = k.pk := by
        rw [deref_val, hp.pk, Setting.pk]; show (PK.of k.a (image k.a.2 k.s)).encode = _
        rw [k.image_eq, k.encode_eq]
      rw [pk, u2, w2] at r2
      exact .pure (eq_true ⟨rfl, ⟨u, w, u2, w2, by rw [r1, r2.2 v]⟩, by simp⟩).symm
  exact (PMF.mem_support_iff _ _).1 c
end Refine.GyreHelped.Witness
