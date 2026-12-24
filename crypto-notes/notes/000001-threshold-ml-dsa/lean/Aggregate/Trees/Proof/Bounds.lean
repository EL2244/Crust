import Aggregate.Main
import Aggregate.Trees.Proof.Outer
import Aggregate.Trees.Proof.Wrap
import Aggregate.Trees.Statement.Bounds
open Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim

/-! # Tree Moraine: the bounds down to the inner game -/

noncomputable section
namespace Aggregate.Tree
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader Aggregate.Form Digest.Family Aggregate.Lazy Aggregate.Tree.Rec
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.KeyLists (Lst Addr Salt addr wd saltOf bitWords)

theorem Proof.headline : Headline := fun F J f b U n A hA =>
  (twoLayer _ _ _ (scheme F J f b) U A.machine addr fun _ _ => rfl).trans (add_le_add
    (extraction _ _ _ (scheme F J f b) U A n error (extracts _ J).1 hA) (sum_le_sum fun _ _ =>
      add_le_add_left (add_le_add_left ((Streams.carries source Addr).2.2.1 _) _) _))

theorem Proof.headlineQuantum : HeadlineQuantum := by
  intro F J f b U W _ N i g A q d n a e ha he hA
  refine (Quantum.twoLayer (scheme F J f b) U W N A _ _ q d n addr (fun _ _ => rfl) (@(extracts _ J).2 i g a e ha he)
    hA).trans (add_le_add_right (sum_le_sum fun u _ => add_le_add_left (add_le_add_left ?_ _) _) _)
  exact (Streams.carries source Addr).2.2.1 _

theorem form_local (F J cov b) : Local (F := form F J cov b) named := by
  intro T T' o h
  have hk : ∀ pk ∈ keys o.list, T (addr pk) = T' (addr pk) := fun pk hp =>
    h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hp))
  have hj : ∀ j, Streams.matrices source T (addr (key o.list j)) = Streams.matrices source T' (addr (key o.list j)) := by
    intro j
    simp only [Streams.matrices]
    by_cases hj : j < (keys o.list).length
    · rw [hk _ (by rw [key, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _)]
    · rw [key, List.getD_eq_default _ _ (not_lt.1 hj), h _ List.mem_cons_self]
  have hc : o.claim F T = o.claim F T' := by simp only [Sub.claim, build, pairs, pairOf, hj]
  refine ⟨fun s => by simp only [form, hc], fun _ => and_congr_right' (and_congr_right' (and_congr_right'
    (forall₂_congr fun pk hp => by rw [hk pk hp]))), fun K w e _ => ?_⟩
  change Table at T T'
  let t := cov o w ((keys o.list).idxOf e.1)
  suffices a : ∑ β ∈ t.set.image fun j => addr (key o.list j), Streams.matrices source T β =
      ∑ β ∈ t.set.image fun j => addr (key o.list j), Streams.matrices source T' β from
    congrArg (fun G => signatureOf Fips204.real e.1 e.2 (_root_.Digest.Family.spread (limit := 6048) (decode treeRing K G (valueOf t.digest)))) a
  refine sum_congr rfl fun β hβ => ?_
  obtain ⟨j, -, rfl⟩ := mem_image.1 hβ
  exact hj j

theorem lawful_of {Place : Type} [Fintype Place] {D : DigestScheme Place} (P : Pointwise D) (h : P.Lawful) (V O dec) :
    Pointwise.Lawful (D := { D with Value := V, Opens := O, decode := dec })
      { Secret := P.Secret, Coins := P.Coins, trapdoor := P.trapdoor, make := P.make, bump := P.bump } := h

theorem gap_of {Place : Type} [Fintype Place] {D : DigestScheme Place} (P : Pointwise D) (V O dec)
    (test : Common.Prog Place (fun _ => D.Entry) Prop) {r : ℝ}
    (h : gap P.make test ≤ r) : gap (Pointwise.make (D := { D with Value := V, Opens := O, decode := dec })
      { Secret := P.Secret, Coins := P.Coins, trapdoor := P.trapdoor, make := P.make, bump := P.bump }) test ≤ r := h

theorem Proof.onDemand : OnDemand := by
  intro F J f b U n B hn aim solver
  have c := Streams.carries source Addr
  have hl : Local (F := scheme F J f b) named := form_local _ _ _ _
  have law : pointwise.Lawful := lawful_of (Streams.pointwise source Addr) c.2.2.2.1 _ _ _
  have hides (test) : gap pointwise.make test ≤ ∑ r, Lazy.lwe treeRing (Lazy.mix treeRing r (Streams.written source test)) :=
    gap_of (Streams.pointwise source Addr) _ _ _ test (c.2.2.2.2 test).1
  refine ⟨(((Lazy.Proof.bounds (names := named) B law hides n error hl hn).1 addr
    fun _ _ => rfl).1 (extracts _ J).1).trans_eq ?_, fun t L u h => ?_⟩
  · exact congrArg _ (sum_congr rfl fun u _ => by rw [Fin.sum_univ_one]; rfl)
  · have := (c.2.2.2.2 _).2 0 _
      ((Lazy.same Addr U pointwise named B law hl (aim u) (· = u) (Relation (fixed F f) J) u).2 t L h).1
    rwa [one_mul] at this

section
variable {l : Lst} {F : Fixed} {T : Table} {σ : KeyLists.Salt}
theorem salt_words (σ : KeyLists.Salt) : (wordsOf (List.ofFn σ)).length = 7 := by
  rw [wordsOf, List.length_map, chunks8_length 56 _ List.length_ofFn]
theorem build_at (hl : l.length ≤ 16384) (i : ℕ) : (build F T l σ).at i =
    (wd (0x6f + 2 ^ 8 * (if ∀ x ∈ l, x.2 = 1 then 1 else 0) + 2 ^ 32 * l.length) ::
      List.ofFn (F.root (keys l) (pairs T l) σ) ++ wordsOf (List.ofFn σ) ++
      if (if ∀ x ∈ l, x.2 = 1 then 1 else 0) = 1 then [] else l.map fun x => wd x.2).getD i 0 := by
  have h7 := salt_words σ
  simp only [build, cut, Words.at]
  generalize wordsOf (List.ofFn σ) = sg at h7
  rw [List.take_of_length_le (by split_ifs <;> simp_all [Nw] <;> omega)]
theorem weight_build (h : (l.map Prod.snd).sum < 2 ^ 64) (hl : l.length ≤ 16384) {j} (hj : j < l.length) :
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
      (List.mem_map_of_mem (List.getElem_mem _))) h
    simp only [build_at hl, if_neg u', zero_ne_one, if_false]
    generalize wordsOf (List.ofFn σ) = sg at h7
    rw [List.getD_append_right _ _ _ _ (by simp [h7]), List.getD_eq_getElem _ _ (by simp [h7]; omega)]
    simpa [h7, wd] using lt
end

theorem Proof.weighted : Weighted := fun F J f b t U M => Silent.tallied _ U _ M fun T s l o w ⟨_, hl, hn, _⟩ hr => by
  change Sub at o
  replace hr : Relation (fixed F f) J (o.claim (fixed F f) T) w := (fits_of hr).2
  have n : listSize o.shown = o.list.length := by
    rw [show o.shown = _ from hr.1]
    simp only [Sub.claim, listSize, build, cut, Words.«at», List.cons_append, Nw]
    rw [List.take_succ_cons, List.getD_cons_zero, wd, Fin.val_ofNat, Nat.mod_eq_of_lt] <;> split_ifs <;> omega
  have lt : ∀ j ∈ o.seen.signers, j < o.list.length ∧ True := fun j hj => ⟨mem_range.1 (n ▸ hr.2.1.2.2.2.2.1 hj), trivial⟩
  have key_eq {j} (hj : j < o.list.length) : key o.list j = (keys o.list)[j]'(by simpa [keys] using hj) :=
    List.getD_eq_getElem _ _ _
  have idx {j} (hj : j < o.list.length) : (keys o.list).idxOf (key o.list j) = j := by
    rw [key_eq hj]; exact (List.Nodup.of_map _ hn).idxOf_getElem _ _
  show (if _ then _ else 0) ≤ _
  split_ifs with hw
  swap
  · exact Nat.zero_le _
  refine Silent.Proof.sum_signed (F := scheme F J f b) o (key o.list)
    (fun i hi j hj e => by rw [← idx (lt i hi).1, e, idx (lt j hj).1]) fun j hj => ⟨?_, ?_,
      _, List.mem_map.2 ⟨j, (mem_sort _).2 hj, rfl⟩, rfl⟩
  · exact ((congrArg (weightOf · j) hr.1).trans (weight_build hw hl (lt j hj).1)).trans (by simp only [tally, idx (lt j hj).1])
  · show key o.list j ∈ (keys o.list).toFinset
    exact List.mem_toFinset.2 (key_eq (lt j hj).1 ▸ List.getElem_mem _)

theorem bit_word (s : Finset ℕ) (i z : ℕ) (hz : z < 64) :
    (wd (∑ z ∈ range 64, if 64 * i + z ∈ s then 2 ^ z else 0)).val.testBit z = decide (64 * i + z ∈ s) := by
  have e : (∑ z ∈ range 64, if 64 * i + z ∈ s then 2 ^ z else 0) = number 64 fun z => decide (64 * i + z ∈ s) :=
    sum_congr rfl fun z _ => by split_ifs with h <;> simp [h]
  rw [e, wd, Fin.val_ofNat, Nat.mod_eq_of_lt (number_lt _ _), number_bit]
  simp [hz]

theorem Proof.places : Places := by
  intro F J x ⟨h1, h2, ⟨o, ho, hc⟩, _, hsub, _, _, h184, _⟩ c st
  obtain ⟨A, hA, lA⟩ : ∃ A : List Word, A = [1, 65535] ++ List.ofFn (F.key x.cls) ++
      (List.range 7).map (fun i => x.shown.at (1 + i)) ++ saltOf x.shown ++ List.replicate 9 0 ∧ A.length = 32 :=
    ⟨_, rfl, by simp [saltOf]⟩
  obtain ⟨B, hB, lB⟩ : ∃ B, B = x.words.take 184 ∧ B.length = 184 := ⟨_, rfl, by simp [h184]⟩
  obtain ⟨C, hC, lC⟩ : ∃ C, C = bitWords x.signers c.words ∧ C.length = c.words := ⟨_, rfl, by simp [bitWords]⟩
  obtain ⟨M, hM, lM⟩ : ∃ M, M = (selWords x.msg).map BitVec.toFin ∧ M.length = 27 := ⟨_, rfl, by
    simp only [selWords, List.length_map, List.length_append, List.length_take, List.length_replicate,
      List.length_singleton]; omega⟩
  obtain ⟨Y, hY, lY⟩ : ∃ Y, Y = List.ofFn (F.middleKey c) ∧ Y.length = 7 := ⟨_, rfl, by simp⟩
  have e : st = A ++ B ++ C ++ M ++ Y ++ [wd (64 + 2 * x.depth)] := by rw [hA, hB, hC, hM, hY]; rfl
  have last : st.getD c.bound 0 = wd (64 + 2 * x.depth) := by
    rw [e, List.getD_append_right _ _ _ _ (by simp [lA, lB, lC, lM, lY, Size.bound, Size.message]; omega),
      show c.bound - (A ++ B ++ C ++ M ++ Y).length = 0 by simp [lA, lB, lC, lM, lY, Size.bound, Size.message]; omega]
    rfl
  have d : x.depth < 256 := (x.bytes.getD 1 0).2
  have cover : listSize x.shown ≤ 64 * c.words := by
    simp only [c, sizeOf]
    split_ifs <;> simp [Size.words] <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, by rw [last, wd, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)], fun hb hd => ?_⟩
  · rw [length, show circuitOf x.cls = some o from ho, Option.elim_some, hc, e]
    simp [lA, lB, lC, lM, lY, Size.bound, Size.message, c]; omega
  · rw [e, ← hB]
    simp only [List.append_assoc]
    rw [List.drop_left' lA, List.take_left' lB]
  · ext i
    simp only [setAt, mem_filter, mem_range]
    have word : i < 64 * c.words → (st.getD (216 + i / 64) 0).val.testBit (i % 64) = decide (i ∈ x.signers) := fun hi => by
      have lt : i / 64 < c.words := by omega
      rw [e, List.append_assoc, List.append_assoc, List.append_assoc, List.getD_append_right _ _ _ _ (by simp [lA, lB]),
        show 216 + i / 64 - (A ++ B).length = i / 64 by simp [lA, lB], List.getD_append _ _ _ _ (lC ▸ lt), hC, bitWords,
        List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_range,
        bit_word _ _ _ (Nat.mod_lt _ (by norm_num)), Nat.div_add_mod]
    exact ⟨fun h => of_decide_eq_true (word h.1 ▸ h.2), fun h => by
      have := mem_range.1 (hsub h)
      exact ⟨by omega, by rw [word (by omega)]; simpa using h⟩⟩
  · rw [e, ← hM, List.append_assoc, List.append_assoc, List.drop_left' (by simp [lA, lB, lC, Size.message]; omega),
      List.take_left' lM]
  · rw [e, ← hY, List.append_assoc,
      List.drop_left' (by simp [lA, lB, lC, lM, Size.lowerKey, Size.message]; omega), List.take_left' lY]
  · have : c = ⟨10, 10⟩ := by
      rw [hb] at ho
      obtain rfl := Option.some.inj (ho.symm.trans (rfl : circuitOf 173 = some (outers[3]'(by decide))))
      exact hc.symm
    rw [this, hd] at last
    rw [this]
    exact ⟨rfl, rfl, rfl, last⟩

end Aggregate.Tree
