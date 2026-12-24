import OnProgram.KeyA
/-! Key generation. -/
namespace MlDsa.PCode
open MlDsa.Lang MlDsa.Pf MlDsa.Code MlDsa.PPf
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk)
open Problems (Mat tab polysQ)
open Sig.Polys (Rq coef toq ofInts matVec)
open Sig.Encode (sigEncode weight hintBitPack hintBitUnpack)
open Rounding (power2Round highBits lowBits useHint)
open Classical
variable (O : Oracle)

attribute [local irreducible] stream Fips.halves pattern matA rowsA flat secret Spec.pack
theorem keygenO_eq {ξ : Bytes} {x : Vec} (hx : x.toList = stream O .shake256 (ξ ++ [8, 7]) 128) {S : Nat → Bytes}
    (hS : (fun i => stream O .shake256 ((slice x 32 64).toList ++ [i, 0]) 512) = S) : keygenO O ξ =
    if ¬ Short (rowsA O (slice x 0 32).toList) ∧ ∀ i, i < 15 → 256 ≤ (Fips.halves (S i)).length then
      let t := flat (Problems.abar (matA O (slice x 0 32).toList) (polysQ (secret (tab 15 S))))
      let pk := Signer.Spec.pkOf (slice x 0 32).toList t
      ([.reveal (slice x 0 32).toList] ++ tab 15 fun i => Ev.reveal (pattern (S i))) ++ [.reveal (pk.drop 32), .reply pk
        (Signer.Spec.skOf (slice x 0 32).toList (slice x 96 32).toList (stream O .shake256 pk 64) (secret (tab 15 S)) t)]
    else ([.reveal (slice x 0 32).toList] ++ tab 15 fun i => Ev.reveal (pattern (S i))) ++ [.reply [] []] := by
  have l : x.toList.length = 128 := by rw [hx, length_stream]
  have e : (slice x 96 32).toList = x.toList.drop 96 := by rw [toList_slice, List.take_of_length_le (by rw [List.length_drop]; omega)]
  have m : (tab 15 S).map Fips.halves = tab 15 fun i => Fips.halves (S i) := List.map_map ..
  have r : (tab 15 S).map (fun s => (Ev.reveal (pattern s) : Ev)) = tab 15 fun i => Ev.reveal (pattern (S i)) := List.map_map ..
  unfold keygenO streamsS
  dsimp only
  rw [← hx, ← toList_slice, ← toList_slice_zero, hS, ← e, m, r]
  by_cases c : Short (rowsA O (slice x 0 32).toList) ∨ Short (tab 15 fun i => Fips.halves (S i))
  · rw [if_pos c, if_neg fun h => c.elim h.1 ((short_tab ..).2 h.2)]; rfl
  · rw [if_neg c, if_pos ⟨fun h => c (.inl h), (short_tab ..).1 fun h => c (.inr h)⟩]; rfl

theorem keygen.gives (inp msg priv coins : Vec) (hc : coins.size = 32) :
    keygen.Gives O [inp, msg, priv, coins] fun tr => tr = keygenO O coins.toList := by
  vc_start
  vc
  rw [two_toList size_zeros] at xof_x
  generalize hS : (fun i => stream O .shake256 ((slice x 32 64).toList ++ [i, 0]) 512) = S
  have K := keygenO_eq O xof_x hS
  vc_forE tr = tr₀ ++ tab r (fun i => Ev.reveal (pattern (S i))) ∧ rd ix 1 = 0 ∧ ok ≤ 1 ∧
    (ok = 1 ↔ ok₀ = 1 ∧ ∀ i, i < r → 256 ≤ (Fips.halves (S i)).length) ∧
    (ok = 1 → ∀ n, n < 256 * r → rd s n = (2 - (Fips.halves (S (n / 256))).getD (n % 256) 0).toNat)
  · exact ⟨(List.append_nil _).symm, rd_wr_same (by simp), h_expand.1 ▸ bit_le, ⟨fun h => ⟨h, fun _ h => by omega⟩, fun h => h.1⟩,
      fun _ n hn => by omega⟩
  · obtain ⟨i0, i1, i2, i3, i4⟩ := inv
    clear K
    vc
    have e : (wr ix 0 r).toList = [r, 0] := toList_of_rd (by simp [sz_ix]) fun i hi => by
      rw [size_wr, sz_ix] at hi
      match i, hi with
      | 0, _ => exact rd_wr_same (by omega)
      | 1, _ => exact (rd_wr_ne (by decide)).trans i1
    have e' : b'.toList = S r := by rw [xof_b', e, ← hS]
    rw [e'] at h_bounded
    obtain ⟨b1, b2, b3⟩ := h_bounded
    obtain ⟨k1, k2⟩ := and_one hok i2 (b2 ▸ bit_le)
    refine ⟨by rw [i0, b1, List.append_assoc, tab, tab, List.range_succ, List.map_append]; rfl, (rd_wr_ne (by decide)).trans i1, k1,
      by rw [k2, forall_lt_succ', i3, b2, bit_eq_one, and_assoc], fun h n hn => ?_⟩
    by_cases c : n < 256 * r
    · rw [rd_splice_out (by omega)]; exact i4 (k2.1 h).1 n c
    · rw [rd_splice_in (by omega) (by omega) (by omega), (b3 (k2.1 h).2).2 _ (by omega), show n / 256 = r by omega,
        show n - 256 * r = n % 256 by omega]
  · obtain ⟨i0, i1, i2, i3, i4⟩ := inv
    rw [h_expand.1, bit_eq_one] at i3
    vc_split
    · vc
      rw [K, if_neg fun h => by have := i3.2 h; omega, i0]
    have o1 : ok = 1 := by omega
    rw [if_pos (i3.1 o1)] at K
    dsimp only at K
    have hA := h_expand.2 (h_expand.1.trans (bit_pos (i3.1 o1).1))
    have sA : A.size = 14336 := sz_A
    have hs : Is s 3840 fun n => (2 - secret (tab 15 S) n).toNat := ⟨sz_s, fun n hn => by dsimp only; rw [i4 o1 n hn, secret_tab S hn]⟩
    have rg : ∀ n, n < 3840 → -2 ≤ secret (tab 15 S) n ∧ secret (tab 15 S) n ≤ 2 := fun n hn => by
      rw [secret_tab S hn]; exact halves_range ..
    generalize secret (tab 15 S) = v at *
    generalize matA O (slice x 0 32).toList = M at *
    have b4 : Bnd s (2 ^ 3) := hs.bnd (by decide) fun n hn => by have := rg n hn; omega
    have bq : Bnd s 8380417 := b4.mono (by decide)
    clear i3 i4 h_expand hS
    vc_step 2
    have p1 := h_pack.trans ((congrArg (Spec.pack 3 · (rd s)) sz_s).trans ((Pm.pack_congr hs.2).trans (packed_eq 3 2 15 v).symm))
    clear h_pack b4
    vc_step 1
    have hv : Res s 3840 v := ⟨sz_s, fun n hn => by
      have := rg n hn
      show _ = (v n % 8380417).toNat
      rw [h_ffrom.2 n (by rw [hs.1]; exact hn)]
      dsimp only
      rw [hs.2 n hn]
      dsimp only
      omega⟩
    clear h_ffrom bq hs
    vc_call fabar.spec O _ _ _ M (polysQ v) size_zeros hA ((res_iff (k := 15)).1 hv)
    vc_step 1
    generalize flat (Problems.abar M (polysQ v)) = w at *
    obtain ⟨hu, ht⟩ := h_split
    have bu : Bnd u (2 ^ 10) := hu.bnd (by decide) fun n _ => by have := Rounding.power2Round_spec (w n); omega
    have bt : Bnd t (2 ^ 13) := ht.bnd (by decide) fun n _ => by have := Rounding.power2Round_spec (w n); omega
    vc_step 1
    have p2 := h_pack.trans ((congrArg (Spec.pack 10 · (rd u)) hu.1).trans (Pm.pack_congr hu.2))
    clear h_pack bu
    vc_step 2
    have p3 := h_pack.trans ((congrArg (Spec.pack 13 · (rd t)) ht.1).trans ((Pm.pack_congr ht.2).trans
      (packed_eq 13 4096 8 fun n => (power2Round (w n)).2).symm))
    clear h_pack
    vc
    have z0 : (slice x 0 32).size = 32 := size_slice (by omega)
    have z1 : (slice x 96 32).size = 32 := size_slice (by omega)
    have lx := (length_toList' ..).trans z0
    have bx : ∀ b ∈ (slice x 0 32).toList, b < 256 := fun _ => (Bnd.stream xof_x).slice.mem
    have ep := (pk_parts z0 sz_b).trans ((congrArg _ p2).trans (pkOf_eq lx bx w).symm)
    have hx := ‹_ = stream O .shake256 (splice (splice (zeros 2592) 0 (slice x 0 32)) 32 b).toList 64›
    rw [K, i0, sk_parts z0 z1 (by assumption) (by assumption) (by assumption), hx, ep, p1, p3, p2, pkOf_eq lx bx,
      List.drop_left' (by rw [length_toList', z0]), List.append_assoc]
    rfl
end MlDsa.PCode
