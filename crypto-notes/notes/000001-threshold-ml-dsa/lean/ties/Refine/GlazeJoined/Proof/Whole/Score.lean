import Refine.GlazeJoined.Proof.Whole.Laws
import Refine.GlazeJoined.Proof.Whole.Check
import Refine.GlazeJoined.Proof.Prove.Write
import Refine.GlazeJoined.Statement.Complete
/-! # The verifier accepts the proof of a score -/
noncomputable section
namespace Refine.GlazeJoined.Whole
open Classical Finset Rust
open Common (Bytes)
open Fips204 (integerToBits bytesToBits bitsToBytes bitsToInteger)
open Glaze (F Hash Flow)
open Glaze.Argument (eval lagrange part bits element octet many sample)
open Prover

theorem fold_push {n a : ℕ} (step : ℕ → ℕ → Option (F × ℕ)) (Q : ℕ → F → Prop) (hq : ∀ p i y, step p i = some y → Q p y.1) (v : List F) (i : ℕ)
    (hv : v.length = a) {y} (h : (List.range' a n).foldlM (fun (s : List F × ℕ) p => (step p s.2).map fun y => (s.1 ++ [y.1], y.2)) (v, i) = some y) :
    y.1.length = a + n ∧ (∀ p < a, y.1.getD p 0 = v.getD p 0) ∧ ∀ p, a ≤ p → p < a + n → Q p (y.1.getD p 0) := by
  induction n generalizing y with
  | zero => cases h; exact ⟨hv, fun _ _ => rfl, fun _ _ _ => by omega⟩
  | succ n ih =>
    rw [List.range'_concat, List.foldlM_append] at h
    obtain ⟨z, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a1, a2, a3⟩ := ih e
    simp only [List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Option.some.injEq, one_mul] at h
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := h
    refine ⟨by simp [a1, add_assoc], fun p hp => by rw [List.getD_append _ _ _ _ (by omega), a2 p hp], fun p h1 h2 => ?_⟩
    by_cases q : p < a + n
    · rw [List.getD_append _ _ _ _ (by omega)]; exact a3 p h1 q
    · rw [List.getD_append_right _ _ _ _ (by omega), show p = a + n by omega, a1, Nat.sub_self]; exact hq _ _ _ hu
theorem masks_facts {H L b v i} (h : masks H L b = some (v, i)) : v.length = 833 ∧ (∀ j < 128, v.getD j 0 = (hat b.kappa).getD j 0) ∧
    (∀ j : Fin 4, v.getD (128 + j) 0 = b.nu j) ∧ ∀ p, L.bits ≤ p → p < L.bits + 215 → 132 ≤ p → p < 833 → v.getD p 0 = 0 ∨ v.getD p 0 = 1 := by
  let f := coins H b.context b.seed
  obtain ⟨a1, a2, a3⟩ := fold_push (n := 701) (a := 132) (fun p i => if L.bits ≤ p ∧ p < L.bits + 215 then
      some (((number (Mldsa.read f 0 27)).testBit (p - L.bits)).toNat.cast, i) else sample f i)
    (fun p x => L.bits ≤ p → p < L.bits + 215 → x = 0 ∨ x = 1) (fun p i y e h1 h2 => by
      rw [if_pos ⟨h1, h2⟩] at e; cases e; cases Nat.testBit _ _ <;> simp) (hat b.kappa ++ List.ofFn b.nu) 27 (by simp [hat_len]) (y := (v, i)) (by
      rw [← h, masks]; congr 1; funext s p; split_ifs <;> rfl)
  refine ⟨a1, fun j hj => ?_, fun j => ?_, fun p h1 h2 h3 h4 => a3 p h3 h4 h1 h2⟩
  · rw [a2 j (by omega), List.getD_append _ _ _ _ (by rw [hat_len]; exact hj)]
  · rw [a2 _ (by omega), List.getD_append_right _ _ _ _ (by rw [hat_len]; omega), hat_len, Nat.add_sub_cancel_left]; fin_cases j <;> rfl
theorem trials_facts {H L T mask a f n i G masked z} (h : trials H L T mask a f n i = some (some (G, masked, z))) :
    testMatrix H L (withMask T masked) = some G ∧ Glaze.sq z ≤ L.bound ∧ (∀ x ∈ z, |x| ≤ 4 * sigma) ∧ ∃ y : List ℤ,
      masked = (List.range L.rows).map (fun j => ((y[j]! : ℤ) : F) - mask.getD (533 + j) 0) ∧
      z = (List.range L.rows).map fun j => y[j]! + ∑ t ∈ range 257, G[257 * j + t]! * a[t]! := by
  induction n generalizing i with
  | zero => cases h
  | succ n ih =>
    rw [trials] at h
    obtain ⟨⟨y, j⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨G', e, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at e h
    split_ifs at h with k
    · cases h; exact ⟨e, k.2.2.1, k.2.2.2, y, rfl, rfl⟩
    · exact ih h
theorem offsets_facts (m : Sent) (h1 : m.leaf.length = 267) (h2 : m.masked.length ≤ 82) (h3 : m.later.length = 133) :
    (∀ i < 267, m.offsets leafPlaces[i]! = m.leaf.getD i 0) ∧ (∀ j < m.masked.length, m.offsets (533 + j) = m.masked.getD j 0) ∧
    (∀ i < 133, m.offsets laterPlaces[i]! = m.later.getD i 0) ∧ ∀ p, p < 132 ∨ 533 + m.masked.length ≤ p → m.offsets p = 0 := by
  have mid (p : ℕ) (h : p < 533 ∨ 533 + m.masked.length ≤ p) : p ∉ ((List.range' 533 m.masked.length).zip m.masked).map (·.1) := fun q => by
    have := List.mem_range'_1.1 (zip_fst _ _ _ q); omega
  unfold Sent.offsets
  refine ⟨fun i hi => ?_, fun j hj => ?_, fun i hi => ?_, fun p hp => ?_⟩
  · have := (leaf_mem _).1 (List.getElem_mem (show i < leafPlaces.length by rwa [leaf_len]))
    rw [← getElem!_pos] at this
    rw [placed_append, fold_other _ _ _ fun q => by have := (later_mem _).1 (zip_fst _ _ _ q); omega, placed_append, fold_other _ _ _ (mid _ (by omega))]
    exact fold_zip _ _ _ leaf_nodup (by rw [leaf_len, h1]) i (by rwa [leaf_len])
  · have := fold_zip (List.range' 533 m.masked.length) m.masked (placed (leafPlaces.zip m.leaf)) List.nodup_range' (by simp) j (by simpa using hj)
    rw [getElem!_pos _ _ (by simpa using hj), List.getElem_range', one_mul] at this
    rw [placed_append, fold_other _ _ _ fun q => by have := (later_mem _).1 (zip_fst _ _ _ q); omega, placed_append, this]
  · rw [placed_append]; exact fold_zip _ _ _ later_nodup (by rw [later_len, h3]) i (by rwa [later_len])
  · rw [placed_append, fold_other _ _ _ fun q => by have := (later_mem _).1 (zip_fst _ _ _ q); omega, placed_append, fold_other _ _ _ (mid _ (by omega))]
    exact fold_other _ _ _ fun q => by have := (leaf_mem _).1 (zip_fst _ _ _ q); omega
theorem read_sent {L : Layout} {B} (m : Sent) (hs : Says B 0 m.bits) (h1 : m.root.length = L.block.hash) (h2 : m.test.length = L.block.tests * L.block.span)
    (h3 : m.leaf.length = 267) (h4 : m.salt.length = 32) (h5 : m.masked.length = L.rows) (h6 : m.z.length = L.rows ∧ ∀ x ∈ m.z, |x| < 2 ^ 25)
    (h7 : m.later.length = 133) (h8 : m.flips.length = 215 ∧ ∀ x ∈ m.flips, x < 2) : readSent L B (some 0) = (m, some m.bits.length) := by
  have fl : m.flips.map (decide <| · = 1) = m.flips.flatMap (integerToBits · 1) := by
    rw [List.map_eq_flatMap]
    refine List.flatMap_congr fun x q => ?_
    have := h8.2 x q
    obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
    all_goals decide +kernel
  rw [Sent.bits, fl] at hs ⊢
  obtain ⟨hs, s8⟩ := hs.split; obtain ⟨hs, s7⟩ := hs.split; obtain ⟨hs, s6⟩ := hs.split; obtain ⟨hs, s5⟩ := hs.split
  obtain ⟨hs, s4⟩ := hs.split; obtain ⟨hs, s3⟩ := hs.split; obtain ⟨s1, s2⟩ := hs.split
  have r1 := s1.readB h1.symm; have r2 := s2.readF h2.symm; have r3 := s3.readF h3.symm; have r4 := s4.readB h4.symm
  have r5 := s5.readF h5.symm; have r7 := s7.readF h7.symm
  have r6 := s6.softs ((fun x : ℕ => (x : ℤ) - 2 ^ 25) <$> readN B 26) _ _ (fun x q a h => by
    have := abs_lt.1 (h6.2 x q)
    show (fun p : ℕ × Option ℕ => ((p.1 : ℤ) - 2 ^ 25, p.2)) (readN B 26 (some a)) = _
    rw [h.readN (by omega), bits_len]
    exact Prod.ext (by simp only; omega) rfl) h6.1.symm
  have r8 := s8.softs (readN B 1) _ _ (fun x q a h => by rw [h.readN (h8.2 x q), bits_len]) h8.1.symm
  simp only [List.length_append, zero_add, ← add_assoc] at r1 r2 r3 r4 r5 r6 r7 r8 ⊢
  simp only [readSent, bind, StateT.bind, pure, StateT.pure, r1, r2, r3, r4, r5, r6, r7, r8]
theorem mixes_met {H S laws l T γ rows pairs W} (h : combinations H S laws l T = some γ) (hl : ∀ g ∈ laws, value rows pairs W g = 0) (k : ℕ) :
    value rows pairs W (γ.getD k 0) = 0 := by
  obtain ⟨M, -, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases M[k]? with
  | none => exact map_zero _
  | some c => exact value_mixed laws hl c
theorem own_cap {H S ctx w f i c} (h : commit H S ctx w f i = some c) :
    OwnCap H S ctx c ∧ reopen H S ctx w f i c.cap = some c ∧ ∃ j, sealing S w f i = some (c.sealed, j) := by
  obtain ⟨⟨x, j⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨γ, -, q⟩ := Option.map_eq_some_iff.1 h
  have s : c.sealed = x := by rw [← q]
  have p : c.cap = (List.range 512).flatMap (grown H S (x.leaf H S ctx) 5) := by rw [← q]
  exact ⟨by rw [OwnCap, s]; exact h, by rw [reopen, e, p]; exact h, j, s ▸ e⟩
theorem less_get (w g : ℕ → F) (P : List ℕ) {i : ℕ} (h : i < P.length) : (less w g P).getD i 0 = w P[i]! - g P[i]! := by
  rw [less, List.getD_eq_getElem _ _ (by simpa), List.getElem_map, getElem!_pos P i h]

theorem completes' : Completes := by
  intro H L b s d cap first x l k r fresh π hL hc hl hk ha hat hp
  have fine : Fine L.block := by rcases hL with rfl | rfl <;> simp [Fine]
  obtain ⟨rows, r82, bits, pairs⟩ : L.block.rows = 49 ∧ L.rows ≤ 82 ∧ L.bits = 533 + L.rows ∧ ∀ r ∈ L.pairs, r.1 < 49 ∧ r.2 < 49 := by
    rcases hL with rfl | rfl <;> decide +kernel
  unfold prove at hp
  split_ifs at hp with c0
  · cases hp
  obtain ⟨formed, ctx, -⟩ : s.Formed ∧ s.context = b.context ∧ _ := by simpa only [not_or, not_not] using c0
  rw [witness_eq] at hp
  by_cases fits : Fits b s x[k] r
  swap
  · rw [if_neg fits] at hp; cases hp
  rw [if_pos fits] at hp
  simp only [commitBlock, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hc
  obtain ⟨⟨mask, i⟩, hm, c, hc, rfl, rfl⟩ := hc
  obtain ⟨own, again, j, sealed⟩ := own_cap hc
  simp only [hm, again, Option.bind_eq_bind, Option.bind_some] at hp
  rw [Option.bind_eq_some_iff] at hp
  obtain ⟨t, ht, hp⟩ := hp
  rcases t with _ | ⟨G, masked, z⟩
  · cases hp
  simp only [Option.bind_eq_some_iff] at hp
  obtain ⟨γ, hγ, u, hu, hp⟩ := hp
  rcases u with _ | u
  · cases hp
  cases hp
  obtain ⟨hG, bound, small, y, ym, yz⟩ := trials_facts ht
  obtain ⟨m1, m2, m3, m4⟩ := masks_facts hm
  generalize hw : valuesT L b s x[k] r = w at *
  generalize hM : Sent.mk c.root c.test (less w (mask.getD · 0) leafPlaces) (salt H b s.attempt) masked z (less w (mask.getD · 0) laterPlaces)
    ((List.range' L.bits 215).map fun p => ((w p).val + (mask.getD p 0).val) % 2) = m at *
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ : m.root = c.root ∧ m.test = c.test ∧ m.leaf = less w (mask.getD · 0) leafPlaces ∧ m.salt = salt H b s.attempt ∧
    m.masked = masked ∧ m.z = z ∧ m.later = less w (mask.getD · 0) laterPlaces ∧
    m.flips = (List.range' L.bits 215).map fun p => ((w p).val + (mask.getD p 0).val) % 2 := by rw [← hM]; simp only [and_self]
  have l3 : m.leaf.length = 267 := by rw [e3, less, List.length_map, leaf_len]
  have l5 : m.masked.length = L.rows := by rw [e5, ym]; simp
  have l7 : m.later.length = 133 := by rw [e7, less, List.length_map, later_len]
  obtain ⟨o1, o2, o3, o4⟩ := offsets_facts m l3 (by omega) l7
  have el : leafPlaces.length = x[k].entries.length := by simp [leaf_len, Leaf.entries, residues, ha]
  have wl (i : ℕ) (hi : i < 267) : w leafPlaces[i]! = x[k].entries.getD i 0 := by
    rw [← hw, values_leaf (by omega) _ _ _ _ _ (by rw [getElem!_pos _ _ (by rwa [leaf_len])]; exact List.getElem_mem _)]
    exact fold_zip _ _ _ leaf_nodup el i (by rwa [leaf_len])
  have met := laws_met (G := G) (m := m) (W := fun p => mask.getD p 0 + m.offsets p) hL formed ha fits
    ⟨fun j hj => by rw [o4 j (by omega), add_zero, m2 j hj], fun j => by rw [o4 _ (by omega), add_zero, m3],
     fun i hi => by rw [o1 i hi, e3, less_get _ _ _ (by rwa [leaf_len]), add_sub_cancel, wl i hi],
     fun i hi => by rw [o3 i hi, e7, less_get _ _ _ (by rwa [later_len]), add_sub_cancel, ← hw, values_later (by omega) _ _ _ _ i hi],
     fun j hj => by
      rw [o2 j (by omega), e5, e6, ym, yz, getD_rng _ _ hj, add_sub_cancel, getElem!_pos ((List.range L.rows).map _) j (by simpa using hj), List.getElem_map, List.getElem_range]
      push_cast; rfl,
     fun i hi => by rw [o4 _ (by omega), add_zero]; exact m4 _ (by omega) (by omega) (by omega) (by omega),
     fun n hn i hi => by
      have := first_succ n hn
      have one : (partT b s x[k] r n).1[i]! ≤ 1 := by
        rw [getElem!_pos _ _ (by rwa [part_length])]
        have mem := List.getElem_mem (show i < (partT b s x[k] r n).1.length by rwa [part_length])
        revert mem; generalize (partT b s x[k] r n).1[i]'_ = v; intro mem
        unfold partT at mem
        split at mem
        · obtain ⟨_, -, rfl⟩ := List.mem_map.1 mem; split <;> omega
        · exact (split_length ..).2.2 _ mem
      have v1 : (1 : F).val = 1 := by decide +kernel
      simp only
      rw [o4 _ (by omega), add_zero, e8, getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range', one_mul, ← hw, ← add_assoc,
        values_bit b s _ r n hn i hi]
      have two : (partT b s x[k] r n).1[i]! = 0 ∨ (partT b s x[k] r n).1[i]! = 1 := by omega
      rcases m4 (L.bits + Prover.firstOf n + i) (by omega) (by omega) (by omega) (by omega) with q | q <;> rw [q] <;> rcases two with q | q <;> rw [q] <;>
        norm_num [v1]⟩
  have told := says_all (m.bits ++ u) 0 0 (by omega)
  simp only [zeros, List.replicate_zero, List.append_nil] at told
  have rd := read_sent (L := L) m told.split.1 (e1 ▸ own.sizes.1) (e2 ▸ own.sizes.2) l3 (by rw [e4]; exact Glaze.Argument.read_length ..) l5
    ⟨by rw [e6, yz]; simp, fun v q => (small v (e6 ▸ q)).trans_lt (by decide)⟩ l7
    ⟨by rw [e8]; simp, fun v q => by rw [e8] at q; obtain ⟨_, -, rfl⟩ := List.mem_map.1 q; omega⟩
  obtain ⟨n, hn, ck, len⟩ := check_finish fine (sealing_good fine sealed (by rw [m1, rows])) own (rows ▸ pairs)
    (fun k _ => rows ▸ mixes_met hγ met k) hu told.split.2
  have bl := sent_len m
  rw [e1, e2, own.sizes.1, own.sizes.2, l3, l5, l7, show m.salt.length = 32 by rw [e4]; exact Glaze.Argument.read_length ..,
    show m.z.length = L.rows by rw [e6, yz]; simp, show m.flips.length = 215 by rw [e8]; simp] at bl
  have en := ended (m.bits ++ u) 0 (m.bits.length + u.length) (by simp) (by simp)
  simp only [zeros, List.replicate_zero, List.append_nil] at en
  have op : withMask (opening H L s m) m.masked = withMask (opening H L s ⟨c.root, c.test, less w (mask.getD · 0) leafPlaces, salt H b s.attempt, [], [], [], []⟩) masked := by
    rw [← hM]; rfl
  have lk : l[k]! = leafDigest H L s.context s.attempt m.salt m.leaf := by
    rw [leaves, hm] at hl; cases hl
    rw [getElem!_pos _ _ (by simpa), List.getElem_map, List.getElem_zipIdx, zero_add, ctx, e4, e3, hat]
    dsimp only
    refine congrArg _ (List.map_congr_left fun p q => ?_)
    rw [← hw, values_leaf (by omega) _ _ _ _ p q]
  have := Nat.mul_le_mul_right L.block.hash hn
  rw [zero_add] at ck
  rw [verify, if_neg (by rw [bytes_len, List.length_append, Layout.mostProof, not_or, not_not]; exact ⟨formed, by omega⟩), rd]
  simp only [e6, not_lt.2 bound, if_false, op, hG, hγ, e1, e2, ctx, ck, Option.bind_eq_bind, Option.bind_some, Option.pure_def, lk]
  rw [if_pos ⟨_, rfl, en⟩]; rfl

end Refine.GlazeJoined.Whole
