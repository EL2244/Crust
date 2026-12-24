import Aggregate.High.Statement.Systems
import Aggregate.Main
import Aggregate.Outer.Proof.MessageClaim.Top
open Aggregate.Iop.KeyLists

/-! # The form near category 3: the digest's tail, locality and the words of the commitment -/

noncomputable section
namespace Aggregate.High
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Aggregate.Form Digest.Family Aggregate.Tail Aggregate.Lazy
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.KeyLists (Lst Addr Salt addr wd Refuses)
open Common (Bytes)

theorem shown_pinned : Pinned (shown 1024) 0.816 := by
  refine ⟨⟨2793800, 2670, 4554 / 4553, 15 / 8, 1 / 2 ^ 85⟩,
    ⟨by norm_num, by norm_num, by decide +kernel, fun g => ?_⟩, by decide +kernel, ?_⟩
  · refine (ring_prod (4554 / 4553) (1504253723444384444 / 2 ^ 60) (1352237987658482266 / 2 ^ 60)
      (1198189441078808326 / 2 ^ 60) (by norm_num)
      (step (1382533513882065351 / 2 ^ 60) (by norm_num) (by decide +kernel) (by decide +kernel))
      (step (1289843029399044818 / 2 ^ 60) (by norm_num) (by decide +kernel) (by decide +kernel))
      (step (1185790220027155442 / 2 ^ 60) (by norm_num) (by decide +kernel) (by decide +kernel))).trans' (le_of_eq ?_) |>.trans
      (blocks 2793 800 (1470536022121155914364 / 2 ^ 70) (1407344671821022610235 / 2 ^ 70) (by norm_num) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    exact Fin.prod_univ_one _
  · exact halves (a := (1657324662872342528 / 2 ^ 60) ^ 4096 / (15 / 8) ^ 2671) (secret (by norm_num) (by decide +kernel))
      (by decide +kernel) (by decide +kernel)

theorem tail : digest.Binds (Streams.narrow source) ∧ digest.wide (Streams.narrow source) ≤ 1 / 2 ^ 276 := by
  obtain ⟨c, h1, -, h3⟩ := shown_pinned
  have hN : Fintype.card Addr = 2 ^ 64 := by simp
  have h := Streams.carries source Addr
  refine ⟨h.1 (Digest.Main.members.2 1024).2.2.1, h.2.1.trans ((tailBound _ Addr c h1 (by rw [hN]; norm_num)).trans ?_)⟩
  rw [hN]
  refine (Rat.cast_le.2 h3).trans_eq ?_
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat]

variable {l : Lst} {F : Fixed} {T : Table} {σ : KeyLists.Salt}
theorem keys_length : (keys l).length = l.length := List.length_map _
theorem keys_nodup (h : ¬ Refuses l) : (keys l).Nodup := by_contra fun a => h (.inr (.inr (.inl a)))
theorem addr_nodup (h : ¬ Refuses l) : ((keys l).map addr).Nodup :=
  by_contra fun a => h (.inr (.inr (.inr (.inr (.inl a)))))
theorem key_eq {j : ℕ} (hj : j < l.length) : key l j = (keys l)[j]'(keys_length ▸ hj) := List.getD_eq_getElem _ _ _
theorem idx_key (h : ¬ Refuses l) {j : ℕ} (hj : j < l.length) : (keys l).idxOf (key l j) = j := by
  rw [key_eq hj]; exact (keys_nodup h).idxOf_getElem _ _
theorem idx_addr (h : ¬ Refuses l) {j : ℕ} (hj : j < l.length) : ((keys l).map addr).idxOf (addr (key l j)) = j := by
  have := (addr_nodup h).idxOf_getElem j (by rw [List.length_map, keys_length]; exact hj)
  rwa [List.getElem_map, ← key_eq hj] at this

theorem salt_words (σ : KeyLists.Salt) : (wordsOf (List.ofFn σ)).length = 7 := by
  rw [wordsOf, List.length_map, MessageClaim.chunks8_length 56 _ List.length_ofFn]
/-- The words of a commitment. -/
theorem build_at (hl : l.length ≤ 1024) (i : ℕ) : (build F T l σ).at i =
    (wd (0x6b + 2 ^ 8 * (if ∀ x ∈ l, x.2 = 1 then 1 else 0) + 2 ^ 32 * l.length) ::
      List.ofFn (F.root (keys l) (pairs T l) σ) ++ wordsOf (List.ofFn σ) ++
      if (if ∀ x ∈ l, x.2 = 1 then 1 else 0) = 1 then [] else l.map fun x => wd x.2).getD i 0 := by
  have h7 := salt_words σ
  simp only [build, cut, Words.at]
  generalize wordsOf (List.ofFn σ) = sg at h7
  rw [List.take_of_length_le (by split_ifs <;> simp_all [Nw] <;> omega)]
theorem seats_build (hl : l.length ≤ 1024) : listSize (build F T l σ) = l.length := by
  rw [listSize, build_at hl, List.append_assoc, List.cons_append, List.getD_cons_zero, wd, Fin.val_ofNat, Nat.mod_eq_of_lt] <;>
    split_ifs <;> omega

theorem weight_build (h : ¬ Refuses l) (hl : l.length ≤ 1024) {j} (hj : j < l.length) :
    weightOf (build F T l σ) j = (l.getD j ([], 0)).2 := by
  have h7 := salt_words σ
  have unit : unitOf (build F T l σ) ↔ ∀ x ∈ l, x.2 = 1 := by
    rw [unitOf, build_at hl, List.append_assoc, List.cons_append, List.getD_cons_zero, wd, Fin.val_ofNat]
    split_ifs with a
    · exact ⟨fun _ => a, fun _ => by omega⟩
    · exact ⟨fun b => by omega, fun b => (a b).elim⟩
  rw [weightOf, List.getD_eq_getElem _ _ hj]
  split_ifs with u
  · exact (unit.1 u _ (List.getElem_mem _)).symm
  · have u' := mt unit.2 u
    have lt : l[j].2 < 2 ^ 64 := lt_of_le_of_lt (List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (List.getElem_mem _))) (not_le.1 fun a => h (.inr (.inr (.inr (.inl (.inr a))))))
    simp only [build_at hl, if_neg u', zero_ne_one, if_false]
    generalize wordsOf (List.ofFn σ) = sg at h7
    rw [List.getD_append_right _ _ _ _ (by simp [h7]), List.getD_eq_getElem _ _ (by simp [h7]; omega)]
    simpa [h7, wd] using lt

/-- The addresses of the listed keys, and that of the empty key, which stands for an index outside the list. -/
theorem form_local (F E b) : Local (F := form F E b) fun o => addr [] :: (keys o.list).map addr := by
  intro T T' o h
  have hk : ∀ pk ∈ keys o.list, T (addr pk) = T' (addr pk) := fun pk hp =>
    h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hp))
  have hc : o.claim F T = o.claim F T' := by
    have : pairs T o.list = pairs T' o.list := List.map_congr_left fun pk hp => by
      simp only [Streams.matrices, hk pk hp]
    simp only [Sub.claim, build, this]
  refine ⟨fun s => hc, fun _ => and_congr_right' (and_congr_right' (and_congr_right'
    (forall₂_congr fun pk hp => by rw [hk pk hp]))), fun K w e _ => ?_⟩
  change Table at T T'
  suffices a : ∑ β ∈ o.seen.signers.image fun j => addr (key o.list j), Streams.matrices source T β =
      ∑ β ∈ o.seen.signers.image fun j => addr (key o.list j), Streams.matrices source T' β from
    congrArg (fun G => signatureOf Fips204.real e.1 e.2 (spread (limit := 1024) (decode (shown 1024) K G o.seen.value))) a
  refine sum_congr rfl fun β hβ => ?_
  obtain ⟨j, -, rfl⟩ := mem_image.1 hβ
  simp only [Streams.matrices]
  by_cases hj : j < (keys o.list).length
  · rw [hk _ (by rw [key, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _)]
  · rw [key, List.getD_eq_default _ _ (not_lt.1 hj), h _ List.mem_cons_self]

end Aggregate.High
