import Refine.AllLive.Proof.All
import Refine.AllLive.Proof.Game
import Refine.AllLive.Proof.Bodies
import Fips204.Main
import Refine.Mldsa.Proof.Exact
/-! # The number at 3 of 5, and the verifier of FIPS 204 -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust all_live
open Common hiding fixed
open AllLive (Row Record rows stock3of5 format)
open Fips204 (ml65)

theorem withNumbers_of (h : Carried) : WithNumbers := by
  intro φ C qc qs Y K A S q M few apart hid h1 h2 hqc cnt hM hQ cpa fails key tgt
  obtain ⟨-, e, c⟩ := h Y K A (by simp [Y, rows])
  have w : stock3of5.work = 1740 := rfl
  have hQ' : q + 5 * M + stock3of5.work * (M + 2) ≤ 2 ^ 96 := by rw [w]; exact hQ
  rw [e]
  exact AllLive.withNumbers φ.kem C qc qs S (toModel A) (2 ^ 96)
    ⟨few, apart, hid, ⟨h1, h2⟩, q + 5 * M, M, c q M cnt, hM, hQ'⟩ hqc le_rfl cpa fails key tgt

/-! ## Sessions of the code -/
theorem at_ok {α : Type} {x : Result α} {p : α → Prop} {a : α} (h : x ⦃ v => p v ⦄) (e : x = ok a) : p a := by
  obtain ⟨b, hb, hp⟩ := spec_imp_exists h
  rw [e, Result.ok.injEq] at hb; exact hb ▸ hp
theorem not_refused {α : Type} {a : α} {w} (h : Refuses (.Ok a : Res α) w) : False := by obtain ⟨_, e, -⟩ := h; cases e
section
variable {φ : Fns} {O : Oracles} [all_live.Ext] {R : (r : Row) → Links r} {desk} (D : CoordinatorClaims φ O R desk)
  {r : Row} (hr : r ∈ rows) {rec : Record r} {g} (hg : (R r).group g rec)
include D hr hg
theorem reached {s m} (h : Reached g s m) :
    ∃ d, desk r s rec d ∧ (2 ≤ d.stage → m.1.length < 256 ∧ d.mu = muOf φ O rec m.1 m.2) := by
  induction h with
  | committed e =>
    have k := at_ok (D.committed r hr g rec hg _) e
    split at k; · exact (not_refused k).elim
    split at k; · exact (not_refused k).elim
    obtain ⟨_, e, d⟩ := k; cases e
    exact ⟨_, d, fun c => absurd (show 2 ≤ 1 from c) (by decide)⟩
  | reveal _ e ih =>
    obtain ⟨d, hd, -⟩ := ih
    have k := at_ok (D.reveal r hr _ rec d g hd hg _ _) e
    split at k; · exact (not_refused k.1).elim
    next c => exact ⟨_, k.2, fun _ => ⟨by dsimp only; rw [bytes_length]; exact not_le.1 (not_or.1 c).2, by dsimp only⟩⟩
  | refused _ e ih =>
    obtain ⟨d, hd, hm⟩ := ih
    have k := at_ok (D.reveal r hr _ rec d g hd hg _ _) e
    split at k; · exact ⟨d, k.2, hm⟩
    obtain ⟨⟨_, e, -⟩, -⟩ := k; cases e
  | revealed _ e ih =>
    obtain ⟨d, hd, hm⟩ := ih
    have k := at_ok (D.revealed r hr _ rec d g hd hg _) e
    split at k; · exact ⟨d, k.2, hm⟩
    next c =>
    split at k; · exact ⟨d, k.2, hm⟩
    dsimp only at k
    split at k; · exact ⟨d, k.2, hm⟩
    exact ⟨_, k.2, fun _ => hm (not_not.1 (not_or.1 c).1).ge⟩
  | flagged _ e ih =>
    obtain ⟨d, hd, hm⟩ := ih
    have k := at_ok (D.flagged r hr _ rec d g hd hg _) e
    split at k; · exact ⟨d, k.2, hm⟩
    next c =>
    split at k; · exact ⟨d, k.2, hm⟩
    exact ⟨_, k.2, fun _ => hm (by have := not_not.1 (not_or.1 c).1; omega)⟩
  | responded _ e ih =>
    obtain ⟨d, hd, hm⟩ := ih
    have k := at_ok (D.responded r hr _ rec d g hd hg _) e
    split at k; · exact ⟨d, k.2, hm⟩
    next c =>
    split at k; · exact ⟨d, k.2, hm⟩
    split at k; · exact ⟨d, k.2, hm⟩
    exact ⟨_, k.2, fun _ => hm (by have := not_not.1 (not_or.1 c).1; omega)⟩
end

theorem accepted_of (h : Claim) : Accepted := by
  rintro φ O _ hc r hr rec hf b m _ hb ⟨g, s, vs, σ, s', h0, h1, h2, rfl⟩
  obtain ⟨R, desk, C, D, -⟩ := h.1 φ O hc
  obtain ⟨g', e, hg, -⟩ := (at_ok (C.read b) h0).2 r hr rec hf hb
  cases e
  obtain ⟨d, hd, hm⟩ := reached D hr hg h1
  have k := at_ok (D.responded r hr _ rec d g hd hg vs) h2
  split at k; · exact (not_refused k.1).elim
  next c =>
  split at k; · exact (not_refused k.1).elim
  split at k; · exact (not_refused k.1).elim
  obtain ⟨⟨_, e, hs⟩, -⟩ := k
  cases e
  obtain ⟨l, em⟩ := hm (by have := not_not.1 (not_or.1 c).1; omega)
  obtain ⟨n, -, hn⟩ := List.exists_of_findSome?_eq_some hs.symm
  obtain ⟨k, -, hn⟩ := Option.bind_eq_some_iff.1 hn
  obtain ⟨p, hp, hn⟩ := Option.bind_eq_some_iff.1 hn
  rw [pickOf, em] at hp
  exact ⟨l, h.2.2 φ O r rec _ _ _ p _ _ hp hn⟩

/-! ## The verifier of the standard -/
theorem rho_pkBytes {r : Row} (rec : Record r) : (Fips204.pkDecode ml65 (pkBytes rec)).1 = List.ofFn rec.rho := by
  rewrite [Fips204.pkDecode_form]
  show List.take 32 (pkBytes rec) = _
  rewrite [pkBytes_eq]
  exact List.take_left' List.length_ofFn
theorem rejects (φ : Fns) (O : Oracles) (r : Row) (k : PK) (M : Bytes) :
    ¬ run (κ := φ) (r := r) O (accepts AllLive.fips 55 k M ⟨[], 0, fun _ => false⟩) := by
  rw [run_accepts]; intro h
  have := congrArg List.length h.1.2
  rw [take, List.length_take, List.length_ofFn] at this
  exact absurd this (by decide)
theorem stock (φ : Fns) (r : Row) (rec : Record r) (M σ : Bytes) (A)
    (hA : A ∈ Fips204.expandA ml65 Fips204.real Refine.Mldsa.used (Fips204.pkDecode ml65 (pkBytes rec)).1)
    (hb : (Fips204.sampleInBall ml65 Fips204.real Refine.Mldsa.used (Fips204.sigDecode ml65 σ).1).isSome) :
    Fips204.verifyInternal ml65 Fips204.real Refine.Mldsa.used (pkBytes rec) M σ = some true ↔
      run (κ := φ) (r := r) standard (accepts AllLive.fips 55 (pkOf standard rec) M (Fips204.decodeSig σ)) := by
  rw [Fips204.Main.agrees _ _ _ M σ A (by decide) (pkBytes_length rec) hA hb]
  have e1 : Fips204.toMat A = standard.mat rec.rho := by rw [Refine.Mldsa.expandA_total hA, rho_pkBytes]; rfl
  have e2 : Fips204.toPK (pkBytes rec) A = pkOf standard rec := by
    rw [← toPK_pkBytes]; unfold Fips204.toPK; rw [e1, toMat_hat]
  have e3 (s : Sig) : Common.fixed Fips204.real.out (accepts (call : Bytes → P Out) 55 (pkOf standard rec) M s) =
      PMF.pure (run (κ := φ) (r := r) standard (accepts AllLive.fips 55 (pkOf standard rec) M s)) := rfl
  have e4 (p : Prop) : PMF.pure p = PMF.pure True ↔ p := by
    refine ⟨fun h => ?_, fun h => by rw [eq_true h]⟩
    have : p ∈ (PMF.pure True).support := h ▸ (by simp)
    simpa using this
  have no := rejects φ standard r (pkOf standard rec) M
  rw [e2]; simp only [e3, e4]
  unfold Fips204.decodeSig
  rcases hd : Fips204.sigDecode ml65 σ with ⟨ct, z, _ | h⟩
  · exact ⟨fun ⟨_, _, _, _, e, _⟩ => (by cases e), fun h => (no h).elim⟩
  · dsimp only
    split
    · rename_i hl
      exact ⟨fun ⟨_, _, _, _, e, h⟩ => by cases e; exact h, fun h => ⟨hl, _, _, _, rfl, h⟩⟩
    · rename_i hl
      exact ⟨fun h => (hl h.1).elim, fun h => (no h).elim⟩
/-- Verify_internal ends at a malformed signature, or where both samplers end. -/
theorem ends {X b pk M σ v} (hp : pk.length = ml65.pkLen) (h : Fips204.verifyInternal ml65 X b pk M σ = some v) :
    (v = false ∧ Fips204.decodeSig σ = ⟨[], 0, fun _ => false⟩) ∨ ((Fips204.expandA ml65 X b (Fips204.pkDecode ml65 pk).1).isSome ∧
      (Fips204.sampleInBall ml65 X b (Fips204.sigDecode ml65 σ).1).isSome) := by
  unfold Fips204.verifyInternal Fips204.verifyMu at h
  unfold Fips204.decodeSig
  generalize Fips204.pkDecode ml65 pk = k at *
  obtain ⟨rho, t1⟩ := k
  rcases hd : Fips204.sigDecode ml65 σ with ⟨ct, z, _ | hint⟩ <;> rw [hd] at h <;> dsimp only at h ⊢
  · left; refine ⟨?_, rfl⟩
    split at h <;> cases h <;> rfl
  · split at h
    · next c => left; cases h; exact ⟨rfl, if_neg (c.resolve_left (not_not.2 hp))⟩
    · right
      cases e : Fips204.expandA ml65 X b rho with
      | none => rw [e] at h; cases h
      | some A =>
        cases e' : Fips204.sampleInBall ml65 X b ct with
        | none => rw [e, e'] at h; cases h
        | some c => exact ⟨rfl, rfl⟩
theorem standard_agrees : Standard := by
  intro φ r rec ctx msg σ hc v hv
  have f : Fips204.integerToBytes 0 1 ++ Fips204.integerToBytes ctx.length 1 ++ ctx ++ msg = format ctx msg := by
    simp [Fips204.integerToBytes, format]
  unfold verify Fips204.verify at hv
  rw [if_neg (by omega), f] at hv
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hv
  rcases ends (pkBytes_length rec) hu with ⟨rfl, e⟩ | ⟨hA, hb⟩
  · rw [e]; exact ⟨nofun, fun h => (rejects _ _ _ _ _ h).elim⟩
  · obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 hA
    rw [← stock φ r rec _ σ A hA hb, hu]
theorem verifies_of (h : Claim) (hb : Bodies) : Verifies := by
  intro X φ O hc b m σ out v hv
  have hc := hb X φ O hc
  obtain ⟨R, _, C, -⟩ := @h.1 φ standard (bodies X) hc
  obtain ⟨g, -, -, -, -, h0, -⟩ := id out
  have k := at_ok (@Claims.read (bodies X) _ _ _ C b) h0
  by_contra no
  refine not_refused (k.1 fun r hr rec hf e => no ?_)
  obtain ⟨l, ok⟩ := @accepted_of h φ standard (bodies X) hc r hr rec hf b m σ e out
  have pk : ((bytes b.val).drop 3).take 1952 = pkBytes rec := by
    rw [e, pk_recordBytes]
  exact (standard_agrees φ r rec _ _ σ l v (pk ▸ hv)).2 ok
end AllLive.Tie
