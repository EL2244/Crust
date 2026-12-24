import Aggregate.Honest.Proof.Complete
import Aggregate.Honest.Proof.Registration
import Aggregate.Honest.Proof.Met
import Aggregate.Unregistered.Proof.Headline
import Aggregate.Unregistered.Proof.Parts
import Aggregate.Unregistered.Proof.SampleCounted
import Aggregate.Unregistered.Statement.Sample
open Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Circuit.Unregistered Aggregate.Honest.Value Aggregate.Iop.Fidelity Aggregate.Iop.Fields

/-! # The test for unregistered keys gives the check's tests and a witness -/

namespace Aggregate.Unregistered.Sample
open Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Tie Aggregate.Reader Aggregate.Honest Aggregate.Circuit.Unregistered
open Aggregate.Iop.Mod.Compiled (pinOf kindOf)
open Aggregate.Iop.Fields (K E4)
open Common (Bytes)
open Fips204 (real)

theorem squeeze_eq (m : Bytes) : (Reg.squeeze 136 m 64).toList = real.h m 64 := by
  refine List.ext_getElem (by simp [Reg.squeeze, Fips204.Xof.h]) fun i h1 h2 => ?_
  have hi : i < 64 := by simpa [Fips204.Xof.h] using h2
  have := Reg.squeeze_get 136 m hi
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using h1), Option.getD_some] at this
  simp only [Array.getElem_toList, this, Fips204.Xof.h, List.getElem_ofFn]
  exact (congrFun₂ Fips204.Keccak.shake256_form m i).symm
theorem row_eq (e : Bytes × Bytes) : row e = rowWords (record e).1 (record e).2 := by
  simp only [row, record, squeeze_eq]
  generalize real.h (real.h e.1 64 ++ e.2) 64 = mu
  refine List.map_congr_left fun x _ => ?_
  simp only [Circuit.Unregistered.rowOf, keyWord, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]
  by_cases a : x < 4
  · rw [if_pos a, if_pos a, if_pos (by omega)]
  · simp only [if_neg a]

theorem up_wd (l : List (BitVec 64)) : (l.map fun w => Fields.word w.toNat) = (l.map UInt64.ofBitVec).map wd := by
  rw [List.map_map]; rfl
theorem up_get (s : List Word) (i : ℕ) : Fields.word (s.getD i 0).val = wd ((s.map (UInt64.ofFin ·)).getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s[i]? <;> rfl

theorem take_row (pk mu) : (rowWords pk mu).take 244 = keyWords pk := by
  rw [rowWords, ← List.map_take, List.take_range]
  exact List.map_congr_left fun x hx => if_pos (List.mem_range.1 hx)
theorem drop_row (pk mu) : (rowWords pk mu).drop 244 = FoldGame.Any.muWords mu := by
  rw [FoldGame.Any.muWords, rowWords, rowWords, ← List.map_drop, ← List.map_drop,
    show (List.range 252).drop 244 = List.range' 244 8 by decide +kernel]
  exact List.map_congr_left fun x hx => by
    have := (List.mem_range'_1.1 hx).1
    rw [Circuit.Unregistered.rowOf, Circuit.Unregistered.rowOf, if_neg (by omega), if_neg (by omega)]

theorem digest_eq (s : List Word) (l : List (Bytes × Bytes)) : (List.ofFn fun i : Fin 7 =>
    KeyLists.wd (Ran.num (Built.Any.md limbs (saltIn s) (l.map record) i))) =
    (digest (s.map (.ofFin ·)) (l.map row)).map (·.toFin) := by
  have hs : ∀ i : Fin 7, saltIn s i = wd ((s.map (UInt64.ofFin ·)).getD i 0) := fun i => up_get s i
  have one : ∀ e : Bytes × Bytes, (List.range 7).map (Shown.Any.hashA limbs (saltIn s) 0x2b (Fields.word 1)
      (Built.Any.keyInput (record e).1)) ++ (FoldGame.Any.muWords (record e).2).map (fun w => Fields.word w.toNat) =
      (Reg.hash (s.map (.ofFin ·)) 1 0x2b (((row e).take 244).map UInt64.ofBitVec) ++ ((row e).drop 244).map UInt64.ofBitVec).map wd := fun e => by
    rw [row_eq]
    generalize record e = r
    rw [List.map_append, take_row, drop_row, ← Reg.hash_eq hs 1 (by decide), ← up_wd, ← up_wd]
    refine congrArg (· ++ _) (List.map_congr_left fun i _ => ?_)
    rw [Shown.Any.hashA, if_neg (by decide), Built.Any.keyInput]
  have all : ∀ i < 7, Shown.Any.hashA limbs (saltIn s) 0x2a (Fields.word 1) (((l.map row).flatMap fun r =>
      Reg.hash (s.map (.ofFin ·)) 1 0x2b ((r.take 244).map UInt64.ofBitVec) ++ (r.drop 244).map UInt64.ofBitVec).map wd) i =
      wd ((digest (s.map (.ofFin ·)) (l.map row)).getD i 0) := fun i hi => by
    rw [Shown.Any.hashA, if_pos rfl, List.length_map]
    exact Reg.counted_eq (fun j hj => by rw [Shown.wide, dif_pos hj]; exact hs _) _ _ hi
  refine List.ext_getElem (by simp [digest, Reg.counted]) fun i h1 h2 => ?_
  have hi : i < 7 := by simpa using h1
  rw [List.getElem_ofFn, Built.Any.md, List.flatMap_map]
  simp only [one]
  rw [← List.map_flatMap, ← List.flatMap_map row (fun r => Reg.hash (s.map (.ofFin ·)) 1 0x2b ((r.take 244).map UInt64.ofBitVec) ++
    (r.drop 244).map UInt64.ofBitVec), all i hi, Reg.toFin_num, List.getElem_map, List.getD_eq_getElem]

theorem value_eq (n : ℕ) (l : List (Bytes × Bytes)) (z : Fidelity.Q) :
    emb (value n (l.map row) z) = recordsAt n (l.map record) (emb z) := by
  have get := get_eqTable emb_add emb_mul emb_zero emb_one
  have sum := fun {α : Type} => map_listSum (α := α) emb_add emb_zero
  have pub : ∀ a ∈ pubAt, a < 2 ^ 13 := by decide +kernel
  have eq : ∀ (n : ℕ) (p : ℕ → E4) (j : ℕ), Each.eqN n p j = eqv n p j := fun n p j =>
    prod_congr rfl fun i _ => by rw [CharTwo.sub_eq_add]
  have el : ∀ w : BitVec 64, wordEl (algebraMap K E4 Circuit.xK) w = algebraMap K E4 (Fields.word w.toNat) := fun w => by
    rw [wordEl, Fields.word, map_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [Each.el, BitVec.getLsbD]
    split_ifs <;> simp
  have slot : ∀ j a, slotWord ((l.map row).map fun r x => r.getD x 0) j a =
      slotWord ((l.map record).map fun r => Circuit.Unregistered.rowOf r.1 r.2) j a := fun j a => by
    simp only [slotWord, List.getElem?_map, Option.map_map]
    congr 3
    funext e
    simp only [Function.comp, pubWord, spreadRow]
    rw [List.flatMap_congr fun x hx => by
      rw [row_eq, rowWords, List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_map, List.getElem_range]]
  rw [value, sum, sum_range_list, recordsAt, Circuit.Unregistered.pt]
  refine sum_congr rfl fun j hj => ?_
  rw [emb_mul, get, if_pos (mem_range.1 hj), sum, eq]
  simp only [emb_frob]
  refine congrArg _ (congrArg _ (List.map_congr_left fun a ha => ?_))
  rw [emb_mul, get, if_pos (pub a ha), eq, el, emb_word, slot]
  simp only [emb_frob]

theorem limbs_eq (q : Fidelity.Q) : List.ofFn (e4.symm (emb q)) = [q.a, q.b, q.c, q.d].map (·.toFin) := by
  rw [show emb q = e4 ![q.a.toFin, q.b.toFin, q.c.toFin, q.d.toFin] from rfl, Equiv.symm_apply_apply]
  rfl

variable {ts key file P T} {o : Sub}
theorem words_eq : let F := fixed ts key file P
    (o.claim F T).stmt = (words (key o.cls) (F.top (slots o.cls) T) o).map (·.toFin) := by
  intro F
  have back : ∀ l : List Word, (l.map (UInt64.ofFin ·)).map (·.toFin) = l := fun l => by
    rw [List.map_map]; exact List.map_id _
  have sorted : ((o.entries.map row).mergeSort fun r r' => sortKey r ≤ sortKey r') = o.sorted.map row :=
    (List.map_mergeSort fun a _ b _ => by simp only [row_eq]).symm
  simp only [words, List.map_append, back, List.map_flatMap, sorted]
  refine congrArg₂ (· ++ ·) rfl (List.flatMap_congr fun c _ => ?_)
  have rows : ((Circuit.Unregistered.placesOf o.entries.length (o.bit c)).map fun i => (o.sorted.map row).getD i (row ([], []))) =
      (o.list c).map row := by
    rw [Sub.list, List.map_map]
    exact List.map_congr_left fun i _ => List.getD_map _ _ _
  rw [rows, Sub.shows, List.map_cons, ← digest_eq, ← limbs_eq, value_eq]
  simp only [List.length_map]
  rfl

theorem shapes : ∀ b : Cls, (systems.lookup b.val).isSome → (kindOf More.pinned b).isSome ∧ 2 ≤ (pinOf More.pinned b).MU ∧
    11 ≤ (pinOf More.pinned b).M := by decide +kernel

theorem of_met {L w} (h1 : 1 ≤ o.entries.length) (h2 : o.entries.length ≤ 4032) (h3 : ∀ e ∈ o.entries, e.1.length = 1952)
    (h4 : (systems.lookup o.cls.val).isSome) (h5 : Covers (slots o.cls) (proofs o.cls) o.entries.length o.bit)
    (hL : Tie.read (file o.cls.val) = some L) : let F := fixed ts key file P; let p := pinOf More.pinned o.cls
    Run.Met ⟨p.ly.mu, p.ly.lu, p.ly.nn, p.ly.nb, p.ly.na, p.ly.mi, p.ly.sl, p.ly.cut, p.MU, p.M, p.lty⟩ L
      (words (key o.cls) (F.top (slots o.cls) T) o) 0 0 (fun _ _ _ => 0) w → o.Passes F ∧
    (More.system F.Ms len).rel (o.claim F T) w ∧ Hashed.Completes (More.capped F.Ms len) (o.claim F T) (2 ^ 34) (1 / 2 ^ 35) := by
  intro F p h
  obtain ⟨hk, -, -⟩ := shapes _ h4
  obtain ⟨kd, hk⟩ := Option.isSome_iff_exists.1 hk
  have known : systems.lookup o.cls.val ≠ none := Option.isSome_iff_ne_none.1 h4
  have hMs : F.Ms o.cls = mats L := by
    show (Tie.read (file o.cls.val)).elim 0 mats = _
    rw [hL]; rfl
  have rel : (More.system F.Ms len).rel (o.claim F T) w :=
    ⟨kd, hk, h.witness _ _ rfl hMs ((congrArg (List.map fun w : Word => Fields.word w.val) words_eq).trans
      List.map_map) rfl rfl⟩
  refine ⟨⟨h1, h2, h3, known, h5, fun kd' _ => ?_⟩, rel, More.Proof.complete _ _ fits _ _ ?_ rfl rel⟩
  · intro el
    have hc := h.claim (More.Claim.sys F.Ms ⟨o.id, o.cls, []⟩ kd') hMs rfl
    have g : ∀ i ≤ vars o.cls, ∀ l : Fin 4, ((words (key o.cls) (F.top (slots o.cls) T) o).getD (32 + 4 * i + l) 0).toNat =
        (o.acc.getD (4 * i + l) 0).val := fun i hi l => by
      rw [← (Unregistered.words (F := F) (o := o) T).2.2.1 _ (by omega), words_eq, ← add_assoc, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (words (key o.cls) (F.top (slots o.cls) T) o)[32 + 4 * i + l]? <;> rfl
    generalize words (key o.cls) (F.top (slots o.cls) T) o = st at hc g
    have e : ∀ i ≤ vars o.cls, of4 (st.getD (32 + 4 * i) 0).toNat (st.getD (32 + 4 * i + 1) 0).toNat
        (st.getD (32 + 4 * i + 2) 0).toNat (st.getD (32 + 4 * i + 3) 0).toNat = el i := fun i hi => by
      have a : (st.getD (32 + 4 * i) 0).toNat = (o.acc.getD (4 * i + (0 : Fin 4)) 0).val := g i hi 0
      have b : (st.getD (32 + 4 * i + 1) 0).toNat = (o.acc.getD (4 * i + (1 : Fin 4)) 0).val := g i hi 1
      have c : (st.getD (32 + 4 * i + 2) 0).toNat = (o.acc.getD (4 * i + (2 : Fin 4)) 0).val := g i hi 2
      have d : (st.getD (32 + 4 * i + 3) 0).toNat = (o.acc.getD (4 * i + (3 : Fin 4)) 0).val := g i hi 3
      rw [a, b, c, d]
      exact (e4_apply fun l => o.acc.getD (4 * i + l) 0).symm
    dsimp only at hc
    rw [show MessageClaim.mtEntries 0 0 (fun _ _ _ => 0) = [] from rfl, ClaimFold.entrySum, List.map_nil, List.sum_nil, add_zero] at hc
    exact (congrArg _ (funext fun k => (e _ (by omega)).symm)).trans (hc.trans (e _ le_rfl))
  · show (o.claim F T).stmt.length = len o.cls
    rw [len, if_neg known]
    simp only [Sub.claim, List.length_append, acc_length, List.length_flatMap, shows_length, salted, List.length_map,
      List.length_range, List.length_ofFn, List.length_replicate, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul]
    omega

theorem witnessed : Witnessed := by
  intro ts key file P T o W F h
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Option.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, L, hL, h7, h8⟩ := h
  obtain ⟨-, hMU, hM⟩ := shapes _ h4
  exact of_met h1 h2 h3 h4 ⟨h5, h6⟩ hL (.of_test hL (Nat.zero_le _) hMU hM h7 h8)

end Aggregate.Unregistered.Sample
