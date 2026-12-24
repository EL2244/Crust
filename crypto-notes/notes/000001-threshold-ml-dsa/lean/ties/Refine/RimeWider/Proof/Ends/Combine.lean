import Refine.RimeWider.Statement.Bodies
import Refine.AllLive.Proof.Combine
import Refine.AllLive.Proof.Group
import Refine.Mldsa.Proof.Exact
import Refine.Mldsa.Proof.Verify
import Fips204.Main
/-! # At the standards' functions, what Combine gives passes Verify -/
noncomputable section
namespace Refine.RimeWider.Ends
open Classical Finset Common
open Fips204 (ml65 real toVec)
open Refine.Mldsa (used)
open AllLive.Tie (Picked hat polys)

/-- A challenge with 49 terms is that of the standard's SampleInBall, which then ends within its bound. -/
theorem ball_whole {ct : Bytes} (h : #{k | sampleInBall (real.out ct) k ≠ 0} = 49) :
    Fips204.sampleInBall ml65 real used ct = some (.ofFn (sampleInBall (real.out ct))) := by
  have e (k : Fin 256) := Refine.Mldsa.Sample.common_ball real ct k
  rw [Fips204.sampleInBall_eq_some (by decide), show ml65.tau = 49 from rfl, show used.ball = 256 from rfl]
  refine ⟨?_, fun k => by rw [← e k]; exact Vector.getElem_ofFn k.isLt⟩
  obtain ⟨w1, ws⟩ := Fips204.ballStep_weight 49 (real.H ct) ((List.range' 8 (256 - 8)).map (real.H ct)) (fun _ => 0, 256 - 49)
    (by simp) (by simp) (by simp)
  unfold Fips204.ballAfter at e ⊢
  generalize List.foldl _ _ _ = r at e w1 ws ⊢
  rw [← Fin.sum_univ_eq_sum_range fun k => (r.1 k).natAbs] at ws
  have s : ∑ k : Fin 256, (r.1 k).natAbs = #{k | sampleInBall (real.out ct) k ≠ 0} := by
    rw [card_filter]
    refine sum_congr rfl fun k _ => ?_
    have := w1 k
    rw [e k]
    split_ifs <;> omega
  omega
/-- The high bits that Combine checked, in the encoding of the standard. -/
theorem encode_checked {h : Vector Fips204.R2 6} {v : Vector Fips204.Rq 6} {w : Vec 6 (ZMod 16)}
    (c : Vector.zipWith (Vector.zipWith (Fips204.useHint ml65)) h v = polys fun i => ((w i).val : ℤ)) :
    Fips204.w1Encode ml65 (polys fun i => ((w i).val : ℤ)) = w1Encode w := by
  rw [← c, Fips204.w1Encode_toVec]
  refine congrArg w1Encode (funext fun i => ?_)
  have e := congrFun (congrArg toVec c) i
  rw [AllLive.Tie.toVec_polys] at e
  simp only [toVec, Fin.getElem_fin, Vector.getElem_zipWith, Fips204.useHint_eq (p := ml65) rfl, Nat.cast_inj] at e
  exact ZMod.val_injective _ e

theorem need_ok {p : Prop} {w : Why} {u : Unit} (h : need p w = .ok u) : p := by
  unfold need at h; split at h; · assumption
  · cases h
theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩
/-- A record that was read holds a key of its length, whose matrix is whole. -/
theorem read_key {φ : Fns} {ρ : Row} {b : Bytes} {g : Group} (h : Group.on φ ρ b = .ok g) :
    g.bytes = b ∧ g.pk.length = 1952 ∧ φ.whole (g.pk.take 32) := by
  unfold Group.on at h
  obtain ⟨u, hn, h⟩ := bind_ok h
  cases h
  obtain ⟨-, -, l, w⟩ := need_ok hn
  refine ⟨rfl, ?_, w⟩
  simp only [Group.pk, Group.tail, Fips204.part, List.length_take, List.length_drop] at l ⊢
  omega

/-- A signature that Combine makes from a pick for mu passes Verify under the key of the record. -/
theorem combine_verifies {φ : Fns} {ρ : Row} {b : Bytes} {g : Group} (hg : Group.on φ.standard ρ b = .ok g) {ctx msg mu : Bytes}
    (hm : g.mu φ.standard ctx msg = .ok mu) {w : Vec 6 Fq} {p : Picked} (hp : g.steer φ.standard mu w = some p) {z : Vec 5 Fq}
    {σ : Bytes} (hs : g.combine φ.standard p z = some σ) : Fips204.verify ml65 real used g.pk msg σ ctx = some (some true) := by
  obtain ⟨-, lk, wh⟩ := read_key hg
  obtain ⟨hct, -, hc, -⟩ := AllLive.Tie.steerAt_some hp
  obtain ⟨u, hn, hm⟩ := bind_ok hm
  have lc : ctx.length < 256 := need_ok hn
  have fips : φ.standard.fips = real.out := rfl
  rw [fips] at hct hc hm
  unfold Group.combine at hs
  split at hs
  swap; · cases hs
  rename_i full
  rw [hc] at full
  have hb := ball_whole full
  rw [← hc] at hb
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 (show (Fips204.expandA ml65 real used (g.pk.take 32)).isSome from wh)
  have eA : hat (g.A φ.standard) = A := by
    rw [Refine.Mldsa.expandA_total hA]; exact AllLive.Tie.hat_toMat _
  rw [eA] at hs
  obtain ⟨h, c1, -⟩ := AllLive.Tie.assembleOn_some hs
  have hA' : Fips204.expandA ml65 real used (Fips204.pkDecode ml65 g.pk).1 = some A := by
    have rho (p) (b : Bytes) : (Fips204.pkDecode p b).1 = b.take 32 := by rw [Fips204.pkDecode_form]; rfl
    rw [rho]; exact hA
  rw [← Refine.Mldsa.assemble_on _ _ hA' hb] at hs
  rw [Fips204.take_out _ (by norm_num), ← encode_checked c1] at hct
  have v := Fips204.Main.assembleSound ml65 (.inr (.inl rfl)) real used g.pk mu p.ct _ _ σ lk hct hs
  have f : Fips204.integerToBytes 0 1 ++ Fips204.integerToBytes ctx.length 1 ++ ctx ++ msg = AllLive.format ctx msg := by
    simp [Fips204.integerToBytes, AllLive.format]
  rw [Fips204.take_out _ (by norm_num), Fips204.take_out _ (by norm_num)] at hm
  cases hm
  rw [Fips204.verify, if_neg (by omega), f, Fips204.verifyInternal, v]; rfl
end Refine.RimeWider.Ends
