import Refine.GlazeJoined.Proof.Whole.Score
import Refine.GlazeJoined.Proof.Prove.Key
/-! # The verifier accepts the proof on a key block -/
noncomputable section
namespace Refine.GlazeJoined.Whole
open Classical Finset Rust
open Common (Bytes)
open Fips204 (integerToBits bytesToBits bitsToBytes bitsToInteger)
open Glaze (F Hash Flow)
open Glaze.Argument (eval lagrange part bits element octet many sample)
open Prover

theorem key_met (b : Block) (U) (x : List F) (z : ∀ p ∈ keyBits b.kappa, p.2 = 0) : ∀ g ∈ keyLaws U (tie b.kappa b.nu U),
    value 76 keyPairs ((List.ofFn b.nu ++ ((keyBits b.kappa).flatMap (fun p : List ℕ × ℤ => p.1)).map Nat.cast ++ x).getD · 0) g = 0 := by
  have kl : (keyBits b.kappa).length = 128 := by simp [keyBits]
  have all : List.ofFn b.nu ++ ((keyBits b.kappa).flatMap (fun p : List ℕ × ℤ => p.1)).map Nat.cast = keyFront b 128 := by rw [keyFront, ← kl, List.take_length]
  have len : (((keyBits b.kappa).flatMap (fun p : List ℕ × ℤ => p.1)).map (Nat.cast : ℕ → F)).length = 1286 := by
    have := keyFront_len b 128 le_rfl
    rw [← all, List.length_append, List.length_ofFn, show (reach 128).1 = 1290 from rfl] at this; omega
  generalize hW : (fun p => (List.ofFn b.nu ++ ((keyBits b.kappa).flatMap (fun p : List ℕ × ℤ => p.1)).map Nat.cast ++ x).getD p 0) = W
  set φ := value 76 keyPairs W
  have ent {p : ℕ} (hp : p < 1292) : φ (entry p) = W p := value_entry hp
  have kap (t : ℕ) (ht : t < 128) : φ (ranged entry (reach t).1 (reach t).2.1 (2 * (reach t).2.2) - const (reach t).2.2) = (b.kappa[t]! : ℤ) := by
    have mem : split (2 * (reach t).2.2) (reach t).2.1 (b.kappa[t]! + (reach t).2.2) ∈ keyBits b.kappa := List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩
    rw [map_sub, value_ranged (x := b.kappa[t]! + (reach t).2.2) (fun i hi => ?_) (z _ mem), show φ _ = _ from value_const _]
    · push_cast; ring
    · have sl := (split_length (2 * (reach t).2.2) (reach t).2.1 (b.kappa[t]! + (reach t).2.2)).1
      have kf := keyFront_len b t ht.le
      have cutAt : keyBits b.kappa = (keyBits b.kappa).take t ++ split (2 * (reach t).2.2) (reach t).2.1 (b.kappa[t]! + (reach t).2.2) ::
          (keyBits b.kappa).drop (t + 1) := by rw [← List.singleton_append, ← List.append_assoc, ← keyBits_get _ t ht, List.take_append_drop]
      rw [show value 76 keyPairs W _ = _ from ent (by unfold reach at hi ⊢; split_ifs at hi ⊢ <;> simp only at hi ⊢ <;> omega), ← hW]
      simp only
      rw [cutAt, List.flatMap_append, List.flatMap_cons, List.map_append, List.map_append, ← List.append_assoc, show List.ofFn b.nu ++ _ = keyFront b t from rfl, List.append_assoc,
        List.getD_append_right _ _ _ _ (by omega), kf, Nat.add_sub_cancel_left, List.append_assoc, List.getD_append _ _ _ _ (by rw [List.length_map, sl]; exact hi),
        List.getD_eq_getElem _ _ (by rw [List.length_map, sl]; exact hi), List.getElem_map, getElem!_pos _ i (by omega)]
  unfold keyLaws
  simp only [List.forall_mem_append, List.forall_mem_map, List.forall_mem_ofFn_iff, List.mem_range'_1]
  refine ⟨fun p hp => ?_, fun j => ?_⟩
  · have bit : W p = 0 ∨ W p = 1 := by
      rw [← hW]
      simp only
      rw [List.getD_append _ _ _ _ (by rw [List.length_append, List.length_ofFn, len]; omega), List.getD_append_right _ _ _ _ (by simp; omega),
        List.getD_eq_getElem _ _ (by rw [len, List.length_ofFn]; omega), List.getElem_map]
      generalize_proofs q
      obtain ⟨y, m, e⟩ := List.mem_flatMap.1 (List.getElem_mem q)
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 m
      have := (split_length ..).2.2 _ e
      obtain h | h := Nat.le_one_iff_eq_zero_or_eq_one.1 this <;> rw [h] <;> simp
    rw [map_sub, ent (by omega), show φ _ = _ from value_times Rel.key_nodup rfl (List.mem_map.2 ⟨p / 17, List.mem_range.2 (by omega), rfl⟩)]
    rcases bit with e | e <;> rw [e] <;> simp
  · have nu : W j = b.nu j := by
      rw [← hW]
      simp only
      rw [List.append_assoc, List.getD_append _ _ _ _ (by simp)]; fin_cases j <;> rfl
    rw [map_sub, map_add, ent (by omega), show φ (const _) = _ from value_const _, nu, map_sum, tie, sub_eq_zero]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl fun i m => ?_)
    rw [map_smul, map_add, kap 0 (by omega), map_sum, hat_get _ (mem_range.1 m), ev_adjoined _ (zeta_pow i), smul_eq_mul,
      sum_congr rfl fun t m => by rw [map_smul, kap t (mem_Ico.1 m).2, smul_eq_mul]]

theorem keyCompletes' : KeyCompletes := by
  intro H L b binding U d π hL hd hp
  have fine : Fine L.key := by rcases hL with rfl | rfl <;> simp [Fine]
  have rows : L.key.rows = 76 := by rcases hL with rfl | rfl <;> rfl
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hd
  unfold proveKey at hp
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  obtain ⟨_, -, hp⟩ := hp
  split_ifs at hp with z
  · cases hp
  simp only [hc, Option.bind_some, Option.bind_eq_some_iff] at hp
  obtain ⟨γ, hγ, u, hu, hp⟩ := hp
  rcases u with _ | u
  · cases hp
  cases hp
  simp only [keyHeld, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨⟨x, i⟩, hx, hc⟩ := hc
  obtain ⟨own, -, j, sealed⟩ := own_cap hc
  have xl : x.length = 2 := many_length hx
  have kl := keyFront_len b 128 le_rfl
  rw [keyFront, List.take_of_length_le (by simp [keyBits]), show (reach 128).1 = 1290 from rfl] at kl
  have size := finish_size fine hu
  obtain ⟨y, hy⟩ : ∃ y, y = bytesToBits c.root ++ bitsF c.test ++ u := ⟨_, rfl⟩
  have yl : y.length = 8 * L.key.hash + 44 * (L.key.tests * L.key.span) + u.length := by
    rw [hy, List.length_append, List.length_append, bytes_bits, bitsF_length, own.sizes.1, own.sizes.2]
  rw [← hy, bytes_len]
  obtain ⟨k, hk⟩ : ∃ k, k = L.keyProof - (y.length + 7) / 8 := ⟨_, rfl⟩
  have kp : L.keyProof = (y.length + 7) / 8 + k := by rw [hk, Layout.keyProof]; omega
  rw [← hk]
  have s0 := (says_all y k 0 (by omega)).split.1
  rw [hy] at s0
  obtain ⟨s12, s3⟩ := s0.split
  obtain ⟨s1, s2⟩ := s12.split
  rw [← hy] at s1 s2 s3
  obtain ⟨n, hn, ck, len⟩ := check_finish (off := 0) fine (sealing_good fine sealed (by rw [List.length_append, kl, xl, rows])) own
    (fun r m => by obtain ⟨_, q, rfl⟩ := List.mem_map.1 m; rw [rows]; exact ⟨List.mem_range.1 q, List.mem_range.1 q⟩)
    (fun k _ => by
      simp only [Pi.zero_apply, add_zero, rows]
      have met := key_met b U x fun p m => by_contra fun q => z ⟨p, m, q⟩
      exact mixes_met hγ met k) hu s3
  obtain ⟨pad, hpad⟩ : ∃ pad, pad = (L.key.mostNodes - n) * L.key.hash := ⟨_, rfl⟩
  have sum : pad + n * L.key.hash = L.key.mostNodes * L.key.hash := by rw [hpad, ← add_mul, Nat.sub_add_cancel hn]
  have kq : L.keyProof = (L.key.fixedBits + 7) / 8 + L.key.mostNodes * L.key.hash := rfl
  have s4 := (says_all y k (8 * pad) (by omega)).split.2
  rw [← zero_bits] at s4
  have r1 := s1.readB own.sizes.1.symm; have r2 := s2.readF own.sizes.2.symm; have r4 := s4.readB (n := pad) (by simp [zeros])
  have en := ended y k (y.length + 8 * pad) (by omega) (by omega)
  have e : (bytesToBits c.root).length + (bitsF c.test).length + u.length = y.length := by rw [hy]; simp only [List.length_append]
  simp only [List.length_append, zero_add] at r1 r2 r4 ck
  rw [e] at ck
  rw [bytes_bits, show (zeros pad).length = pad by simp [zeros]] at r4
  rw [verifyKey, if_neg (by rw [List.length_append, bytes_len, kp]; simp [zeros])]
  simp only [bind, StateT.bind, pure, StateT.pure, r1, r2]
  rw [if_neg (fun q => q rfl)]
  simp only [hγ, ck, Option.bind_some, Option.some.injEq, decide_eq_true_eq]
  exact ⟨_, rfl, by simp only [← hpad, r4]; exact ⟨fun _ m => List.eq_of_mem_replicate m, en⟩⟩

end Refine.GlazeJoined.Whole
