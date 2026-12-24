import Refine.RimeSeeded.Proof.Eval
import Refine.RimeSeeded.Statement.Game
import Refine.Rime.Proof.Judged
/-! # Combine and the judge, against FIPS 204 -/
noncomputable section
namespace Rime.Tie.Seeded.Combine
attribute [local instance] flagsForm
open Classical Finset Common Refine.Mldsa Rime.Tie.Combine
open Fips204 (toVec toMat toPK ml65 Rq R Xof)
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} (O : Oracles (ρ := ρ.toRow) φ κ)
theorem value_hash (v : Unit) (y : Bytes) : value (oracle O) v (hf y) = (xof O).out y := by
  funext i; show O.shake256 y (0 + i) = _; rw [Nat.zero_add]; rfl
variable (g : Group (G φ κ)) (d : Desk φ κ) (k : Fin ρ.K) {x : Pick}
/-- A pick is the point of one candidate, with its hash and an admissible challenge. -/
theorem pick_facts (h : d.pick O g k = some x) : ∃ j, admissible x.c ∧
    x = pickOf (xof O).out (d.mu O g) ((cells g.A ρ.hidden (d.opened k)).w1 j) := by
  rw [Desk.pick, value_steer, funext (value_hash O ()), steerAt_eq] at h
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨j, by simpa using (List.mem_filter.1 (least_mem hj)).2, rfl⟩
theorem mu_eq : d.mu O g = (xof O).h ((xof O).h g.pk.encode 64 ++ format d.ctx d.msg) 64 := by
  simp only [Desk.mu, digest, value_bind, value_pure, value_hash, Fips204.take_out _ (show 64 ≤ 256 by decide)]
theorem combined_eq {j : Fin 8} (h : x.point = d.mu O g ++ w1Encode ((cells g.A ρ.hidden (d.opened k)).w1 j)) (z : Vec 5 Fq) :
    d.combined O g k x z = combine g.A g.key ((cells g.A ρ.hidden (d.opened k)).w1 j) x.ctilde x.c
      (z + shiftOf (cells g.A ρ.hidden (d.opened k)).shift) := by
  unfold Desk.combined
  dsimp only
  obtain ⟨j', e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨j, List.mem_finRange j, decide_eq_true h⟩ :
    ((List.finRange 8).find? fun j => decide (x.point = d.mu O g ++ w1Encode ((cells g.A ρ.hidden (d.opened k)).w1 j))).isSome)
  have := List.find?_some e
  rw [decide_eq_true_eq] at this
  rw [e, Option.bind_some, w1Encode_injective (List.append_cancel_left (this.symm.trans h))]
theorem assembles : Assembles := by
  intro φ ρ κ O g d k x z hA hc hx
  obtain ⟨j, ad, ex⟩ := pick_facts O g d k hx
  rw [Desk.signature, combined_eq O g d k (congrArg Pick.point ex)]
  generalize cells g.A ρ.hidden (d.opened k) = C at ex ⊢
  have e1 : x.ctilde = take 48 ((xof O).out (d.mu O g ++ w1Encode (C.w1 j))) := by rw [ex, pickOf]
  have e2 : x.c = sampleInBall ((xof O).out x.ctilde) := by rw [e1, ex, pickOf]
  have e3 : x.point = d.mu O g ++ w1Encode (C.w1 j) := by rw [ex, pickOf]
  clear ex
  refine ⟨fun s hs => ?_, fun full => ?_⟩
  · simp only [combine, Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at hs
    obtain ⟨⟨h1, h2, h3⟩, rfl⟩ := hs
    simp only [Fin.getElem_fin, Vector.getElem_ofFn] at h2 h3
    simp only [accepts, verify, recompute, value_bind, value_pure, value_hash, Fin.getElem_fin, Vector.getElem_ofFn, ← e2]
    exact ⟨⟨⟨h1, e1.trans (congrArg (fun w => take 48 ((xof O).out (d.mu O g ++ w1Encode w))) (funext h2).symm)⟩, h3⟩,
      (congrArg (fun w => d.mu O g ++ w1Encode w) (funext h2)).trans e3.symm⟩
  · obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 full
    obtain ⟨c, e, ec⟩ := ball_in (xof O) x.ctilde (e2 ▸ ad)
    have rho : (Fips204.pkDecode ml65 g.pk.encode).1 = g.rho.bytes := by
      rw [← Fips204.rho_toPK g.pk.length_encode B, toPK_encode g.pk ((matrix_out O _ hB).trans hA.symm)]; rfl
    have on := on_combine g.pk g.key rfl ((matrix_out O _ hB).trans hA.symm) c x.ctilde (z + shiftOf C.shift) (C.w1 j)
    rw [ec, ← e2] at on
    cases hs : (combine g.A g.key (C.w1 j) x.ctilde x.c (z + shiftOf C.shift)).map sigBytes with
    | none => rfl
    | some s =>
    refine Option.filter_some_pos (decide_eq_true ?_)
    have := Fips204.assembleSound ml65 (.inr (.inl rfl)) (xof O) used g.pk.encode (d.mu O g) _ (polys (z + shiftOf C.shift))
      (polys fun i => ((C.w1 j i).val : ℤ)) s g.pk.length_encode (by rw [w1Encode_polys, e1]; exact Fips204.take_out (m := 48) _ (by omega))
      ((assemble_on (rho ▸ hB) e).trans (on.trans hs))
    rw [Fips204.verify, if_neg (by omega), Fips204.verifyInternal, show Fips204.integerToBytes 0 1 ++ Fips204.integerToBytes d.ctx.length 1 ++
      d.ctx ++ d.msg = format d.ctx d.msg by simp [Fips204.integerToBytes, format], ← mu_eq, this]; rfl
open Fips204 Shared.Games in
theorem judged : Judged := by
  intro φ ρ κ O g ctx msg sig hA acc
  rw [Fips204.verify] at acc
  split at acc
  · cases acc
  rename_i hc
  rw [show integerToBytes 0 1 ++ integerToBytes ctx.length 1 ++ ctx ++ msg = format ctx msg by simp [integerToBytes, format]] at acc
  have acc : verifyInternal ml65 (xof O) used g.pk.encode (format ctx msg) sig = some true := by simpa using acc
  obtain ⟨B, hB⟩ : ∃ B, Fips204.expandA ml65 (xof O) used (pkDecode ml65 g.pk.encode).1 = some B := by
    by_contra n
    have := Option.eq_none_iff_forall_ne_some.2 (not_exists.1 n)
    unfold verifyInternal Fips204.verifyMu at acc; simp only [this] at acc; revert acc; split_ifs <;> (try split) <;> simp
  have hs : (Fips204.sampleInBall ml65 (xof O) used (sigDecode ml65 sig).1).isSome := by
    by_contra n
    have := Option.not_isSome_iff_eq_none.1 n
    unfold verifyInternal Fips204.verifyMu at acc; simp only [this, hB] at acc; revert acc; split_ifs <;> (try split) <;> simp
  obtain ⟨l, ct, z, h, e, a⟩ := (Fips204.agrees (xof O) used _ _ sig B le_rfl g.pk.length_encode hB hs).1 acc
  have rho : (pkDecode ml65 g.pk.encode).1 = g.rho.bytes := by
    have := (PK.encode_inj (encode_toPK g.pk.length_encode B)).1
    rw [← rho_toPK g.pk.length_encode B]; exact congrArg (fun x : Key => x.bytes) this
  rw [toPK_encode g.pk ((matrix_out O _ (rho ▸ hB)).trans hA.symm), still_law (xof O).out () _ (by
    simp only [Common.accepts, Common.verify, recompute, digest]; exact fun _ _ _ _ => trivial)] at a
  have a := (PMF.mem_support_pure_iff ..).1 (a ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  refine ⟨by omega, ?_⟩
  simp only [Common.accepts, Common.verify, recompute, digest, value_bind, value_pure, value_call] at a
  simp only [pointOf, strong_decode l e, Option.elim_some, Common.verify, recompute, digest, value_bind, value_pure, value_hash]
  rw [if_pos (of_eq_true a).1]; rfl
end Rime.Tie.Seeded.Combine
