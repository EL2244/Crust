import GyreHelped.Engine.Proof.Bare.KernelJoint
/-! # The bare layer, one ask at a time

Each step of the bare layer's honest holders, with the draws inline, written as its draws and its result. -/
noncomputable section
namespace GyreHelped.Engine.Bare
open Classical Finset Function Common
open GyreHelped.Layer (LockField dot sigma pubPart Share KeyShare Third packE packMask highOfPacked point weight padAt
  oracleAt lockOf NonceRec W realHost viewOf putAt padLaw fill putAt_self putAt_ne putAt_of_some lawW_pure lawW_bind
  lawW_sample lawW_map law_padAt law_oracleAt_put)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {ν : Type}

section Bare
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C P : Finset (Fin N)) {K : Fin N → Fin L.ℓ → L.F} {st : State ν L N} {name : ν} {r : NonceRec L N}

theorem bare_keys (hK : st.K = some K) (named : Fin N → Fin L.ℓ → L.F) :
    bareHost H expandA L T a s C P (.inr (.keys named)) st = PMF.pure ((), st) := by
  simp only [bareHost, inlineParties, hK, lawW_pure]

section Handoff
variable (d : Vec 6 Fq) (S : Finset (Fin N)) (named : Fin N → Share L N) (coord : Share L N)
theorem bare_handoff_refused (hK : st.K = some K) (g : S.card ≠ T ∨ st.nonces name ≠ none) :
    bareHost H expandA L T a s C P (.inr (.handoff name d S named coord)) st = PMF.pure (false, st) := by
  simp only [bareHost, inlineParties, hK, if_pos g, lawW_pure]
theorem bare_handoff (hK : st.K = some K) (g : ¬ (S.card ≠ T ∨ st.nonces name ≠ none)) :
    bareHost H expandA L T a s C P (.inr (.handoff name d S named coord)) st =
      (unif (Vec 5 Fq)).bind fun xi => (unif (Vec 6 (ZMod 16))).bind fun w => maskKey.bind fun e => PMF.pure
        (true, ⟨st.K, st.count + 1, update st.nonces name (some ⟨d, S,
          handShares S C (totalAt L a K d xi w e) named coord, fun _ => none, fun _ => none, fun _ => none⟩),
          st.pads1, st.pads2, st.pads3, st.table⟩) := by
  simp only [bareHost, inlineParties, hK, if_neg g, lawW_pure, lawW_bind, lawW_sample]
  rfl
end Handoff

section Round1
variable (j : Fin N) (msg : Bytes)
theorem bare_round1_none (h : st.nonces name = none) :
    bareHost H expandA L T a s C P (.inr (.round1 name j msg)) st = PMF.pure (none, st) := by
  simp only [bareHost, inlineParties, parties, h, lawW_pure]
theorem bare_round1_refused (h : st.nonces name = some r) (g : ¬ (j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none)) :
    bareHost H expandA L T a s C P (.inr (.round1 name j msg)) st = PMF.pure (none, st) := by
  simp only [bareHost, inlineParties, parties, h, if_neg g, lawW_pure]
theorem bare_round1 (h : st.nonces name = some r) (g : j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none) :
    bareHost H expandA L T a s C P (.inr (.round1 name j msg)) st =
      (padLaw (r.S \ C) (st.pads1 (name, msg))).map fun p => (some ((r.share j).2.2.1 + p j),
        ⟨st.K, st.count, update st.nonces name (some { r with msg1 := update r.msg1 j (some msg) }),
          putAt st.pads1 (name, msg) p, st.pads2, st.pads3, st.table⟩) := by
  simp only [bareHost, inlineParties, parties, h, if_pos g, lawW_bind, law_padAt, lawW_pure, PMF.bind_map]
  rfl
end Round1

section Round2
variable (j : Fin N) (e : Fin 308 → Fq)
theorem bare_round2_none (h : st.nonces name = none) :
    bareHost H expandA L T a s C P (.inr (.round2 name j e)) st = PMF.pure (none, st) := by
  simp only [bareHost, inlineParties, parties, h, lawW_pure]
theorem bare_round2_refused (h : st.nonces name = some r) (g : r.msg1 j = none ∨ r.e2 j ≠ none) :
    bareHost H expandA L T a s C P (.inr (.round2 name j e)) st = PMF.pure (none, st) := by
  cases hm : r.msg1 j with
  | none => simp only [bareHost, inlineParties, parties, h, hm, lawW_pure]
  | some msg =>
    have g' : r.e2 j ≠ none := g.resolve_left (by simp [hm])
    simp only [bareHost, inlineParties, parties, h, hm, if_neg g', lawW_pure]
theorem bare_round2 {msg : Bytes} (hK : st.K = some K) (h : st.nonces name = some r) (hm : r.msg1 j = some msg)
    (g : r.e2 j = none) :
    bareHost H expandA L T a s C P (.inr (.round2 name j e)) st =
      (padLaw (r.S \ C) (st.pads2 (name, msg, e))).map fun p =>
        (some (((r.share j).1 + 8 • scale (chalAt H L a s r msg e) (weight r.S j • (keyOf L a.2 s P K j).1),
          (r.share j).2.1 + 16 • a.2.app (scale (chalAt H L a s r msg e) (weight r.S j • (keyOf L a.2 s P K j).1))) + p j),
        ⟨st.K, st.count, update st.nonces name (some { r with e2 := update r.e2 j (some e) }), st.pads1,
          putAt st.pads2 (name, msg, e) p, st.pads3, st.table⟩) := by
  simp only [bareHost, inlineParties, parties, h, hm, hK, if_pos g, Layer.digest_fixed, pure_bind, lawW_bind, law_padAt,
    lawW_pure, PMF.bind_map, Option.getD_some]
  rfl
end Round2

section Round3
variable (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq)
theorem bare_round3_none (h : st.nonces name = none) :
    bareHost H expandA L T a s C P (.inr (.round3 name j psi psi')) st = PMF.pure (none, st) := by
  simp only [bareHost, inlineParties, parties, h, lawW_pure]
theorem bare_round3_refused (h : st.nonces name = some r) (g : r.msg1 j = none ∨ r.e2 j = none ∨ r.v3 j ≠ none) :
    bareHost H expandA L T a s C P (.inr (.round3 name j psi psi')) st = PMF.pure (none, st) := by
  simp only [bareHost, inlineParties]
  rw [parties]
  simp only [h]
  split
  · rename_i hm he
    rw [if_neg fun hv => by simp [hm, he, hv] at g]
    exact lawW_pure _
  · exact lawW_pure _
variable {msg : Bytes} {e : Fin 308 → Fq}
theorem bare_round3_fail (h : st.nonces name = some r) (hm : r.msg1 j = some msg) (he : r.e2 j = some e)
    (hv : r.v3 j = none) (hp : ¬ Passes r.d (image a.2 s) (chalAt H L a s r msg e) (highOfPacked r.d e, psi, psi')) :
    bareHost H expandA L T a s C P (.inr (.round3 name j psi psi')) st = PMF.pure (none,
      ⟨st.K, st.count, update st.nonces name (some { r with v3 := update r.v3 j (some (psi, psi')) }), st.pads1,
        st.pads2, st.pads3, st.table⟩) := by
  simp only [bareHost, inlineParties]
  rw [parties]
  unfold chalAt at hp
  simp only [h, hm, he, if_pos hv, Layer.digest_fixed, pure_bind, if_neg hp]
  exact lawW_pure _
theorem bare_round3 (hK : st.K = some K) (h : st.nonces name = some r) (hm : r.msg1 j = some msg) (he : r.e2 j = some e)
    (hv : r.v3 j = none) (hp : Passes r.d (image a.2 s) (chalAt H L a s r msg e) (highOfPacked r.d e, psi, psi')) :
    bareHost H expandA L T a s C P (.inr (.round3 name j psi psi')) st =
      (unif L.F).bind fun g => (unif (Fin 640 → Fq)).bind fun v =>
        (padLaw (r.S \ C) (st.pads3 (name, msg, e, psi, psi'))).map fun p =>
          (some (((r.share j).2.2.2.1 + (st.table ((name, msg, e, psi, psi'), j, g)).getD v,
            lockOf L r.S j (r.share j) (keyOf L a.2 s P K j) (K j) g (chalAt H L a s r msg e) (image a.2 s)
              (L.pack (e, psi, psi'))) + p j),
          ⟨st.K, st.count, update st.nonces name (some { r with v3 := update r.v3 j (some (psi, psi')) }), st.pads1,
            st.pads2, putAt st.pads3 (name, msg, e, psi, psi') p, putAt st.table ((name, msg, e, psi, psi'), j, g)
              ((st.table ((name, msg, e, psi, psi'), j, g)).getD v)⟩) := by
  simp only [bareHost, inlineParties]
  rw [parties]
  unfold chalAt at hp
  simp only [h, hm, he, hK, if_pos hv, Layer.digest_fixed, pure_bind, if_pos hp, Option.getD_some]
  simp only [lawW_bind, lawW_sample, lawW_pure, law_oracleAt_put, law_padAt, PMF.bind_map, Function.comp_def]
  rfl
end Round3

theorem bare_oracle (d : D3 ν) (j : Fin N) (g : L.F) :
    bareHost H expandA L T a s C P (.inr (.oracle d j g)) st = (unif (Fin 640 → Fq)).map fun v =>
      ((st.table (d, j, g)).getD v, ⟨st.K, st.count, st.nonces, st.pads1, st.pads2, st.pads3,
        putAt st.table (d, j, g) ((st.table (d, j, g)).getD v)⟩) := by
  simp only [bareHost, inlineParties, parties, lawW_bind, lawW_pure, law_oracleAt_put, PMF.bind_map, Function.comp_def]
  rfl
end Bare
end GyreHelped.Engine.Bare
