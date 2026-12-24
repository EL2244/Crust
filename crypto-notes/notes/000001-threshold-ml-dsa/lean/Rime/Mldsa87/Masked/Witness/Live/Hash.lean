import Rime.Mldsa87.Masked.Witness.Live.Text
import Rime.Mldsa87.Witness.Live.KeyEval
import Rime.Mldsa87.Witness.Live.KeyWorld
import Rime.Mldsa87.Witness.Live.SignFlip
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Live.Sign
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_bind fixed_pure fixed_map fixed_sample)
open Rime.Live (Play Plays Goes onGame plays_of wins_of fixed_lower toyScheme toyKem toyScheme_binds sizes)
open Rime.Live.Sign (any any_mem ev ev_mem ev_pure ev_bind ev_map ev_call ev_sample ev_each ev_ite fixed_via nd_call nd_bind nd_map nd_each nd_ite all_bind all_pure mem_bind mem_ev mem_unif mem_each take_const msgOf byte)
open Rime.Mldsa87.Live (Width fine zeroStr toyF use_id use_piece use_nonce use_coins use_abort toyWorld toyTable)
open Rime.Mldsa87.Live.Sign (ballOf chal w1_length key_length)
attribute [local irreducible] cells choose admissible
theorem samp_zeroStr (v : Width) (hv : v ∈ widths) : gaussianSample v.1 v.2 (zeroStr v) = some 0 := by
  have h := samp_zero v hv; rw [zeroStr, dif_pos h]; exact h.choose_spec
theorem chal_admissible (b) : admissible (chal fine b) = true :=
  (admissible_eq _).trans (Mldsa87.Live.Sign.chal_admissible fine (filt := 3042) (Mldsa87.Live.fine_admissible (by decide)) b)
theorem chal_ne : chal fine 1 ≠ chal fine 2 := Mldsa87.Live.Sign.chal_ne fine (filt := 3042) (Mldsa87.Live.fine_admissible (by decide))
def hash (y : Bytes) : Out := if y.length = 64 then ballOf fine (y.headD 0) else if y.length = 67 then fun _ => 2
  else if y.length = 1088 then fun _ => y.headD 0 else fun _ => 1
theorem hash_point (b : Fin 256) (w) : hash (List.replicate 64 b ++ w1Encode w) = fun _ => b := by
  simp only [hash, List.length_append, List.length_replicate, w1_length]; rfl
section
variable {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (H : Bytes → Prog Z V Out)
theorem nd_digest (h : ∀ y, NoDraw (H y)) (k m) : NoDraw (digest H k m) := nd_bind (h _) fun _ => nd_bind (h _) fun _ => trivial
theorem ev_steer (hf : ∀ y, ev g (H y) = fine) (A t hidden mu W) :
    ∃ x, ev g (steer H A t hidden mu W) = some ⟨x, take 64 fine, sampleInBall fine⟩ := by
  obtain ⟨j, hj⟩ := choose_some hidden t (cells A hidden W) fine_admissible
  exact ⟨_, by simp only [steer, ev_bind, ev_each, ev_map, ev_pure, hf, hj, Option.map_some]; rfl⟩
variable (hf : ∀ y, ev g (H y) = hash y)
include hf
theorem ev_mu (k : PK) (b) : ev g (digest H k (format [] (msgOf b))) = List.replicate 64 (byte b) := by
  have e : hash k.encode = fun _ => 1 := by simp [hash, key_length]
  simp only [digest, ev_bind, ev_pure, hf, e, take_const 64 (by decide)]
  cases b <;> simp [hash, format, msgOf, byte, take_const, -List.reduceReplicate]
theorem ev_pick (A t hidden W) (b : Fin 256) : ∃ w, ev g (steer H A t hidden (List.replicate 64 b) W) =
    some ⟨List.replicate 64 b ++ w1Encode w, List.replicate 64 b, chal fine b⟩ := by
  obtain ⟨j, hj⟩ := choose_some hidden t (cells A hidden W) (chal_admissible b)
  have e : sampleInBall (hash (List.replicate 64 b)) = chal fine b := rfl
  exact ⟨_, by simp only [steer, ev_bind, ev_each, ev_map, ev_pure, hf, hash_point, take_const 64 (by decide), e, hj,
    Option.map_some]; rfl⟩
end
end Rime.Mldsa87.MaskedForm.Live.Sign
