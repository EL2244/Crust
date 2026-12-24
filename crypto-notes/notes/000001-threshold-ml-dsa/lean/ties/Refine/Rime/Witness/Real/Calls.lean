import Refine.Rime.Witness.Real.Sign
import Refine.Rime.Proof.Top
import Refine.Rime.Proof.Bodies
/-! # From the run of the model to the calls of the code -/
noncomputable section
namespace RimeReal
open Classical Rime Rime.Tie Rime.Tie.Witness Rime.Tie.Witness.Whole Rime.Encoding Rime.Masked Finset RimeReal.Values
open Common hiding Dig Seed
open Fips204 (ml65 real toMat integerToBytes)
open Fips204.Twin (dig hashNum now_eq)
open Fips204.Keccak (shake256 shake128)
open Refine.Mldsa (used)
open RimeTwin (Try pieceOf nonceOf ballOf rests phasesOf blockOf nonceIs nonceIs_spec picks_spec coinsN coinsN_spec matrixT_spec)
attribute [local instance] form
attribute [local irreducible] gaussianSample keyCheck stockPiece cells Rime.choose Wide.intt Common.image Oracles.matrix wide accept
  combine phases admissible sampleInBall w1Encode maskOf hashNum padded
attribute [local irreducible] Values.xi1 Values.key1 Values.own1 Values.pieceKey1 Values.pieceLabel1 Values.piece1 Values.boxed1 Values.mac1
  Values.certified1 Values.token1 Values.sd1 Values.coin1 Values.xi2 Values.key2 Values.own2 Values.pieceKey2
  Values.pieceLabel2 Values.piece2 Values.boxed2 Values.mac2 Values.certified2 Values.token2 Values.sd2 Values.coin2 Values.pid
  Values.idLabel Values.shared Values.pub Values.gid Values.mu Values.handle Values.ssid Values.lb Values.keySum Values.sigSum
  Values.sum Values.column0 Values.column1 Values.label01 Values.nonce01 Values.label02 Values.nonce02 Values.score0
  Values.cells0 Values.opened0 Values.high0 Values.label11 Values.nonce11 Values.label12 Values.nonce12 Values.score1
  Values.cells1 Values.opened1 Values.high1 Values.label21 Values.nonce21 Values.label22 Values.nonce22 Values.score2
  Values.cells2 Values.opened2 Values.high2
variable {φ : Fns} {κ : Caps 2}

theorem sums : keySum = Fips204.Witness.hex 32 0x8d1d9529edec2c864e5310f56376484c1fdfe37e4426cf0050643b31fc113241 ∧
    sigSum = Fips204.Witness.hex 32 0xe0f4a05e2c38f866f6694c32efdb2bef94d84b1423997945b317ac97bfe5909f :=
  ⟨by unfold keySum; rfl, by unfold sigSum; rfl⟩
theorem matrix_ne : (grp φ κ).A ≠ 0 := fun e => by
  have h := ((matrix_facts (φ := φ) (κ := κ)).1 0).2
  rw [e] at h
  generalize openSum 2 _ = W at h
  unfold phases phasesOf at h
  have := congrArg (·[(0 : Fin (6 * 256)).val]) (Phases.mk.inj h).2.1
  simp only [Vector.getElem_ofFn, Fin.eta] at this
  exact nonzero.1 (this.symm.trans (show phase (fun _ => 0) 0 = 0 by decide +kernel))
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime in
/-- The translated code signs on the true hashes. -/
theorem signs : Signs := fun X φ κ O hX => by
  let _ := Tie.keyed (hashed X)
  have : Free := ⟨rfl⟩
  have hY : Computes φ.stock (std φ κ) := (bodies_meet (hashed X) φ (ρ := rowAt 3) κ ⟨shake256, shake128⟩ (bodies_meet X φ (ρ := rowAt 3) κ O hX).2).1
  have hρ : rowAt 3 ∈ served := lower_served (ρ := rowAt 12) (List.mem_append_left _ (.head _)) (by decide) (by decide) nofun
  obtain ⟨names, lists, -, pre, len⟩ := listed (φ := φ) (κ := κ)
  obtain ⟨d, hd⟩ := some_slice (paramsBytes (ww φ κ) (descr φ κ)) (by rw [len]; decide)
  obtain ⟨-, -, R, K, -, Sg, Co⟩ := (refines_calls φ.stock _ hρ κ _ hY).2.2.2 _ d names hd
  obtain ⟨data, hdata⟩ : ∃ v : Text, bytes v.val = recordBytes (descr φ κ) (record φ κ) := by
    obtain ⟨v, hv⟩ := some_slice _ (record_short (φ := φ) (κ := κ))
    exact ⟨.from v.val v.property, by rw [alloc.vec.Vec.from_val]; exact hv⟩
  have rec' : IsRecord (descr φ κ) (bytes data.deref.val) (record φ κ) := by rw [deref_val, hdata]; exact isRecord
  obtain ⟨r, ey, -, -, hy⟩ := spec_imp_exists (K.check data.deref)
  obtain ⟨y, rfl, hy'⟩ := Witness.gives (hy _ rec') checks
  have k (j : Fin 2) : key (arr 32#usize (seed j)) = seed j := fixed_arr 32#usize _
  have (j : Fin 2) : ∃ x, session.Signer.recover (arr 32#usize (seed j)) d data.deref = ok (.Ok x) ∧ R.signer x (grp φ κ) (share φ κ j) := by
    obtain ⟨r, e, -, -, h⟩ := spec_imp_exists (K.recover (arr 32#usize (seed j)) data.deref)
    have h := (h _ rec').2 j (by rw [k]; exact lists j)
    rw [k] at h
    obtain ⟨x, rfl, hx, -⟩ := Witness.gives h (recovers j)
    exact ⟨x, e, hx⟩
  choose x ex hx using this
  obtain ⟨σ, fin, ds, ver⟩ := finishes (φ := φ) (κ := κ)
  obtain ⟨sig, rfl, run⟩ := closes (S := everyone φ κ) (by decide) rfl (Co y _ hy') ((spec_ok y.gid).1 (K.shows y _ hy').2.1) (fun j st => Sg _ _ _ st (hx j)) (fun _ => rfl)
    (both (fun k => by rw [(nonce_is k).1]; rfl) fun k => by rw [(nonce_is k).2]; rfl) ⟨(0 : Fin 3), by rw [(picked 0).1]; rfl⟩ fin
  rw [show x ∘ mem (everyone φ κ) = x from funext fun j => congrArg x (mem_all φ κ j)] at run
  obtain ⟨pk, epk, hpk⟩ := spec_imp_exists (K.shows y _ hy').1
  obtain ⟨B, eB, m, key, -, dk, -⟩ := keyed (φ := φ) (κ := κ)
  refine ⟨d, data, y, _, x, pk, sig, hd ▸ pre, k, ey, ex, run, epk, by rw [hpk]; exact ver, by rw [hpk]; exact dk.trans sums.1,
    ds.trans sums.2, B, high (grp φ κ).key, eB, fun e => matrix_ne (φ := φ) (κ := κ) (m.trans e), by rw [hpk, ← m]; rfl, ?_⟩
  rw [key]; exact fun e => nonzero.2 (congrFun e 0)
end RimeReal
