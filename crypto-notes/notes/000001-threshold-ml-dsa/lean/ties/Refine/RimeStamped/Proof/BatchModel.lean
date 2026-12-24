import Refine.RimeStamped.Abs
import Refine.RimeStamped.Statement.Game
import Refine.Rime87.Proof.Eval
/-! # The model's Combine and judge beside FIPS 204's Assemble and Verify -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Batch
attribute [local instance] plainForm
open Classical Finset Common Refine.Mldsa Shared.Games Combine
open Fips204 (toVec ml87 Rq R Xof integerToBytes)
open MaskedForm.Tie (value_bind value_pure value_map)
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} (O : Oracles φ κ)

theorem value_hash (v : Unit) (y : Bytes) : value (oracle O) v (hf y) = (xof O).out y := by
  funext i; show O.shake256 y (0 + i) = _; rw [Nat.zero_add]; rfl
theorem take_bytes (o : Out) : (B.take 64 o).bytes = take 64 o :=
  List.ext_getElem (by rw [length_B, length_take64]) fun i h1 h2 => by
    have : i < 64 := by rwa [length_B] at h1
    simp only [B.bytes, take, B.take, B.slice, List.getElem_take, List.getElem_ofFn, Nat.zero_add]
    exact dif_pos (by omega)
variable (g : Group (G φ κ)) (S : SignerSet (G φ κ)) (c : Stamped.Batch ρ) (y : Asked ρ) (k : Fin ρ.K) {x : Pick}
theorem mu_take : (muAt O g S c y).bytes = take 64 ((xof O).out (take 64 ((xof O).out g.pk.encode) ++ format (stamped O g S c y) y.msg)) := by
  simp only [muAt, Stamped.muOf, value_bind, value_pure, value_hash, take_bytes]
theorem pick_facts (h : pickAt O g S c y k = some x) : admissible ρ.filt x.c ∧
    x.ctilde = take 64 ((xof O).out ((muAt O g S c y).bytes ++ w1Encode (cells g.A ρ.hidden (aimAt O g S c y k)).w1)) ∧
    x.c = sampleInBall ((xof O).out x.ctilde) := by
  simp only [pickAt, Stamped.pick, value_bind, value_map, value_pure, value_hash, challenge, Stamped.pointAt] at h
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨a, e⟩ := Option.ite_none_right_eq_some.1 hz
  have e := Option.some.inj e
  rw [e] at a
  exact ⟨a, by dsimp only, e.symm⟩
theorem stamped_length : (stamped O g S c y).length = 66 + y.ctx.length := by simp [stamped, B.bytes]; omega
theorem assembles : Assembles := by
  intro φ ρ κ O g S c y k x z hA hc hf' hx
  obtain ⟨ad, e1, e2⟩ := pick_facts O g S c y k hx
  have len := stamped_length O g S c y
  have mu := mu_take O g S c y
  rw [signature, combined]
  dsimp only
  generalize cells g.A ρ.hidden (aimAt O g S c y k) = C at e1 ⊢
  generalize modq (offsetAt O g S c y k).vec + z + shiftOf C.shift = z
  generalize (muAt O g S c y).bytes = m at e1 mu
  generalize stamped O g S c y = ctx at len mu ⊢
  refine ⟨fun s hs => ?_, fun full => ?_⟩
  · simp only [combine, Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at hs
    obtain ⟨⟨h1, h2, h3⟩, rfl⟩ := hs
    simp only [Fin.getElem_fin, Vector.getElem_ofFn] at h2 h3
    simp only [verify, recompute, digest, value_bind, value_pure, value_hash, Fin.getElem_fin, Vector.getElem_ofFn, ← e2, ← mu]
    exact ⟨⟨h1, e1.trans (congrArg (fun w => take 64 ((xof O).out (m ++ w1Encode w))) (funext h2).symm)⟩, h3⟩
  · obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 full
    obtain ⟨c, e, ec⟩ := ball_in (xof O) x.ctilde (by
      rw [← e2]
      simp only [admissible, MaskedForm.admissible, Bool.and_eq_true, decide_eq_true_eq] at ad ⊢
      exact ⟨ad.1, ad.2.trans (by exact_mod_cast hf')⟩)
    have rho : (Fips204.pkDecode ml87 g.pk.encode).1 = g.rho.bytes := Fips204.Mldsa87.rho_encode g.pk
    have on := on_combine g.pk g.key rfl ((matrix_out O _ hB).trans hA.symm) c x.ctilde z C.w1
    rw [ec, ← e2] at on
    cases hs : (combine g.A g.key C.w1 x.ctilde x.c z).map sigBytes with
    | none => rfl
    | some s =>
    refine Option.filter_some_pos (decide_eq_true ?_)
    have := Fips204.assembleSound ml87 (.inr (.inr rfl)) (xof O) used g.pk.encode m _ (polys z)
      (polys fun i => ((C.w1 i).val : ℤ)) s g.pk.length_encode (by rw [w1Encode_polys, e1]; exact Fips204.take_out (m := 64) _ (by omega))
      ((assemble_on (rho ▸ hB) e).trans (on.trans hs))
    simp only [Fips204.take_out _ (show 64 ≤ 256 by decide)] at mu
    rw [Fips204.verify, if_neg (by omega), Fips204.verifyInternal, show integerToBytes 0 1 ++ integerToBytes ctx.length 1 ++
      ctx ++ y.msg = format ctx y.msg by simp [integerToBytes, format], ← mu, this]; rfl
theorem judged : Judged := by
  intro φ ρ κ O g ctx msg sig hA acc
  have ex : Standard.Expanded (xof O) g.pk := Fips204.Mldsa87.expanded_iff.2 (hA.trans (funext fun r => funext fun s => by
    refine congrArg (fun x => Wide.intt (Wide.rej x)) (funext fun i => ?_)
    show O.shake128 _ (0 + i) = O.shake128 _ i
    rw [Nat.zero_add, show spotBytes (g.rho, r, s) = g.rho.bytes ++ integerToBytes s 1 ++ integerToBytes r 1 by simp [spotBytes, integerToBytes]]
    rfl))
  obtain ⟨hc, x, hx⟩ := Fips204.Mldsa87.sound (xof O) used g.pk ctx msg sig ex (by decide) (by decide) acc
  refine ⟨hc, ?_⟩
  unfold Standard.Returns at hx
  rcases e : Strong.sigDecode sig with _ | s
  · exact absurd ⟨x, hx⟩ (Fips204.Mldsa87.point_none _ _ _ e)
  have p := (Fips204.Mldsa87.point_some _ _ _ _ e).1 ⟨x, hx⟩
  simp only [pointOf, e, Option.elim_some, verify, recompute, digest, value_bind, value_pure, value_hash]
  rw [if_pos (by exact p)]; rfl
end Rime.Mldsa87.StampedTie.Batch
