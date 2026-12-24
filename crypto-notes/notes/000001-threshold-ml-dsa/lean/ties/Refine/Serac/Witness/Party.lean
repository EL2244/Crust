import Refine.Serac.Witness.Keys
import Refine.Serac.Proof.Lengths
import Refine.Serac.Statement.Party
import Refine.Serac.Statement.Honest
import Refine.Serac.Statement.Once
/-! # A team of signers exists, and a party replies to Start -/
noncomputable section
namespace Refine.Serac.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Refine.Serac.Proof Classical
open serac.profile (Profile)
open Refine.NunatakCores (deg block keyBytes)
open Refine.NunatakCores.Witness (copies copies_val)
open Common (Bytes)

/-- A holder's number as a word. -/
def num (j : ℕ) : Usize := ⟨BitVec.ofNat _ j⟩
theorem num_val {j : ℕ} (h : j < 2 ^ 32) : (num j).val = j := by
  have := System.Platform.numBits_eq
  simp only [num, UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by rcases this with e | e <;> simp [UScalarTy.numBits, e])))

theorem below_of_mem {S n j : ℕ} (hS : S < 2 ^ n) (hj : j ∈ members S) : j < n := by
  simp only [members, Finset.mem_filter, Finset.mem_range] at hj
  by_contra c
  exact absurd hj.2 (by rw [Nat.testBit_eq_false_of_lt (hS.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp)

/-- **Under each row some team of signers exists:** the first T holders, each with a share of one group, and layer keys that agree. -/
theorem team (p : Profile) (h : Row p) : ∃ g sh layer, Team g (2 ^ T p - 1) sh layer ∧ g.profile = p := by
  have s := h.sizes
  obtain ⟨sh0, -, hs, -, -, hp, -, -⟩ := share p h (num 0) (by rw [num_val (by norm_num)]; omega)
  have c := chosen p h
  refine ⟨sh0.group, fun j => { sh0 with me := num j }, fun _ => List.replicate (N p) (List.replicate 32 0),
    ⟨hp ▸ h, hp ▸ c, fun j hj => ?_, fun j hj l hl => ?_⟩, hp⟩
  swap
  · have a := below_of_mem c.2 hj; have b := below_of_mem c.2 hl; simp [a, b]
  have hj := below_of_mem c.2 hj
  have hN : N p < 32 := by omega
  refine ⟨rfl, num_val (by omega), { hs with me := by simp only [hp]; rw [num_val (by omega)]; omega }⟩

/-- An attempt with zeros for all values. -/
def zeroAttempt (p : Profile) (h : deg p.cores ≤ 8) (t : tagging p ≤ 17) : attempts.Attempt :=
  ⟨false, copies 1536 0#u32 (by norm_num), copies 4 (copies (deg p.cores * 24) 0#u64 (by omega)) (by norm_num), copies 1280 0#u32 (by norm_num),
    copies (tagging p) (seed_engine.fq.F.ZERO, seed_engine.k.K.ZERO) (by omega), (seed_engine.fq.F.ZERO, seed_engine.k.K.ZERO)⟩
theorem zeroAttempt_fits (p : Profile) (h : deg p.cores ≤ 8) (t : tagging p ≤ 17) : FitAttempt p (zeroAttempt p h t) := by
  refine ⟨by rw [zeroAttempt, copies_val, List.length_replicate], fun x hx => ?_, ⟨by rw [zeroAttempt, copies_val, List.length_replicate], fun v hv => ?_⟩,
    ⟨by rw [zeroAttempt, copies_val, List.length_replicate], fun x hx => ?_⟩, ⟨by rw [zeroAttempt, copies_val, List.length_replicate], fun x hx => ?_⟩,
    SeedEngine.Proof.isF_zero.1⟩
  · rw [zeroAttempt, copies_val] at hx; rw [List.eq_of_mem_replicate hx]; positivity
  · rw [zeroAttempt, copies_val] at hv; rw [List.eq_of_mem_replicate hv, copies_val, List.length_replicate]
  · rw [zeroAttempt, copies_val] at hx; rw [List.eq_of_mem_replicate hx]; decide
  · rw [zeroAttempt, copies_val] at hx; rw [List.eq_of_mem_replicate hx]; exact SeedEngine.Proof.isF_zero.1

/-- A ready attempt of the signers S, with names of no item. -/
def readyAt (p : Profile) (S : U32) (h : deg p.cores ≤ 8) (t : tagging p ≤ 17) (s : stages p ≤ 3) : pool.Open :=
  ⟨Array.repeat 64#usize 0#u8, num 0, S, copies (1 + stages p) ⟨Array.repeat 64#usize 0#u8, num 0⟩ (by omega),
    zeroAttempt p h t, none⟩

variable [X : serac.Ext]

omit X in
/-- A new party on a share that has admitted its keys. -/
theorem made (st : Starts) (W : Words64) (p : Profile) (h : Row p) : ∃ P : party.Party, FitParty P ∧ P.share.group.profile = p ∧ P.share.me.val = 0 ∧
    memory id P.pool = {} ∧ P.work = none ∧ P.used.2.val = 0 := by
  obtain ⟨sh, k, hs, hk, ha, hp, hm, -⟩ := share p h (num 0) (by rw [num_val (by norm_num)]; have := h.sizes; omega)
  obtain ⟨r, -, hr⟩ := spec_imp_exists ((st W).2.1 sh k hs hk)
  cases r with
  | Err e => exact absurd ha hr.2
  | Ok P =>
    obtain ⟨fit, e1, -, -, e4, e5, -, e7, -⟩ := hr
    exact ⟨P, fit, by rw [e1, hp], by rw [e1, hm, num_val (by norm_num)], e5, e4, e7⟩

omit X in
/-- The party with one ready attempt of the signers S beside nothing else. -/
theorem readied {p : Profile} (_h : Row p) (P : party.Party) (fit : FitParty P) (hp : P.share.group.profile = p) (hm : memory id P.pool = {})
    (hw : P.work = none) (S : U32) (sig : Signs p P.share.me.val S.val) (d : deg p.cores ≤ 8) (t : tagging p ≤ 17) (s : stages p ≤ 3) :
    let P' := { P with pool := ⟨P.pool.items, P.pool.kits, P.pool.pools, copies 1 (readyAt p S d t s) (by norm_num)⟩ }
    FitParty P' ∧ Tidy P'.share.me.val (memory id P'.pool) none ∧
      memory id P'.pool = { attempts := [openedOf id (readyAt p S d t s)] } := by
  intro P'
  have hi : P.pool.items.val = [] := List.map_eq_nil_iff.1 (congrArg Memory.items hm)
  have hk : P.pool.kits.val = [] := List.map_eq_nil_iff.1 (congrArg Memory.kits hm)
  have hq : P.pool.pools.val = [] := List.map_eq_nil_iff.1 (congrArg Memory.pools hm)
  have e : memory id P'.pool = { attempts := [openedOf id (readyAt p S d t s)] } := by
    simp [P', memory, hi, hk, hq, copies_val]
  refine ⟨{ fit with pool := ?_, count := ?_ }, ?_, e⟩
  · rw [e]
    refine ⟨by simp, by simp, by simp, fun a ha => ?_⟩
    simp only [List.mem_singleton] at ha
    subst ha
    simp only [P', hp]
    refine ⟨sig, zeroAttempt_fits p d t, by simp [openedOf, readyAt, copies_val], by simp [openedOf, readyAt]⟩
  · rw [e]; simp [P', hw, Memory.count]
  · rw [e]
    refine ⟨⟨by simp [Memory.names], by simp, by simp, by simp [Memory.keys], fun x hx => ?_, by simp⟩, by simp, by simp, by simp, by simp, by simp⟩
    simp only [Memory.keys, List.map_cons, List.map_nil, List.mem_singleton] at hx
    subst hx
    simp [openedOf, readyAt, bytes]

omit X in
/-- The first T holders as a set. -/
def firstSet (p : Profile) : U32 := ⟨BitVec.ofNat 32 (2 ^ T p - 1)⟩
omit X in
theorem firstSet_val {p : Profile} (h : Row p) : (firstSet p).val = 2 ^ T p - 1 := by
  have hT : T p ≤ 17 := by have := h.sizes; omega
  show (BitVec.ofNat 32 (2 ^ T p - 1)).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt ((Nat.sub_lt (by positivity) one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
omit X in
theorem first_signs {p : Profile} (h : Row p) : Signs p 0 (firstSet p).val := by
  have := h.sizes
  rw [firstSet_val h]
  refine ⟨chosen p h, ?_⟩
  rw [Nat.testBit_two_pow_sub_one]; simp; omega

omit X in
/-- Holder 0 opens a block that is not empty. -/
theorem opens_first {p : Profile} (h : Row p) : ∃ x ∈ blocks p (firstSet p).val, x.2.2.testBit 0 ∧ 0 < x.2.1 := by
  have s := h.sizes
  have hb := h.cores.block_eq
  unfold blocks
  dsimp only
  split
  · exact ⟨_, List.mem_singleton_self _, (first_signs h).2, show 0 < block p.cores by omega⟩
  refine ⟨_, List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩, ?_, ?_⟩
  · rw [firstSet_val h]
    exact (by decide +kernel : ∀ t ≤ 17, 2 ≤ t → (openers (2 ^ t - 1) t 0).testBit 0) _ (by omega) (by omega)
  · simp only [zero_mul, Nat.zero_div, zero_add, one_mul, Nat.sub_zero]
    exact Nat.div_pos (by omega) (by omega)

/-- **Under a row, on words of 64 bits, some party with Tidy memory holds a ready attempt and replies to Start with a message that is not
empty,** if releases have their draws. -/
theorem replies (st : Starts) (sa : SignsAll) (W : Words64) (p : Profile) (h : Row p)
    (drawn : ∀ P : party.Party, FitParty P → P.share.group.profile = p → ∃ secrets, DrawsSecrets P secrets) :
    ∃ (P : party.Party) (A : party.Approval) (b : Slice U8), P.share.group.profile = p ∧ FitParty P ∧ Tidy P.share.me.val (memory id P.pool) none ∧
      (memory id P.pool).attempts ≠ [] ∧ party.Party.sign P A b ⦃ r _ => ∃ v, r = .Ok v ∧ v.val ≠ [] ⦄ := by
  obtain ⟨P, fit, hp, hj, hm, hw, hu⟩ := made st W p h
  have d : deg p.cores ≤ 8 := by have := h.cores.degree.1; unfold Degree at this; omega
  have tg : tagging p ≤ 17 := by have := h.sizes; unfold tagging; split <;> omega
  have st : stages p ≤ 3 := h.stages.2
  have sig := first_signs h
  rw [← hj] at sig
  obtain ⟨fit', tidy, mem⟩ := readied h P fit hp hm hw (firstSet p) sig d tg st
  set op := readyAt p (firstSet p) d tg st
  set P' : party.Party := { P with pool := ⟨P.pool.items, P.pool.kits, P.pool.pools, copies 1 op (by norm_num)⟩ } with eP'
  have hi : P.pool.items.val = [] := List.map_eq_nil_iff.1 (congrArg Memory.items hm)
  have hk : P.pool.kits.val = [] := List.map_eq_nil_iff.1 (congrArg Memory.kits hm)
  have hq : P.pool.pools.val = [] := List.map_eq_nil_iff.1 (congrArg Memory.pools hm)
  have memF : memory flying P'.pool = { attempts := [openedOf flying op] } := by simp [eP', memory, hi, hk, hq, copies_val]
  let A : party.Approval := ⟨(P.share.group.kid, P.share.group.tr), firstSet p, Array.repeat 64#usize 0#u8, Array.repeat 64#usize 0#u8⟩
  let b : Slice U8 := .from (List.replicate 10 0#u8) (by have := @usize_big; simp; omega)
  obtain ⟨secrets, hd⟩ := drawn P' fit' hp
  have hb : bytes b.val = List.replicate 10 0 := by simp [b, bytes]; rfl
  have hs : (Signing.signs P' A secrets (bytes b.val)).map Prod.fst = some (.ok (sealMessage P'.share (Signing.layer P') (firstSet p).val
      (first (bytes op.batch.val) op.k.val (bytes A.message.val)) 0 (topMessage P'.share (Signing.layer P') (firstSet p).val
      (first (bytes op.batch.val) op.k.val (bytes A.message.val)) op.data))) := by
    have hkey : (openedOf flying op).key = (List.replicate 64 0, 0) := by
      simp only [openedOf, op, readyAt, bytes, Array.repeat_val, List.map_replicate, num_val (show 0 < 2 ^ 32 by norm_num)]; rfl
    have hsig : (openedOf flying op).signers = (firstSet p).val := rfl
    have pre : List.replicate 8 (0 : Fin 256) <+: List.replicate 64 0 := ⟨List.replicate 56 0, by rw [← List.replicate_add]⟩
    have hat : Memory.attempt (φ := Flying) { attempts := [openedOf flying op] } (List.replicate 8 0) 0 = some 0 := by
      simp [Memory.attempt, hkey]
    have hentry : Signing.entry P' A secrets ⟨memory flying P'.pool, P'.used.2.val, false⟩ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] =
        some (Signing.start P' A ⟨{ attempts := [openedOf flying op] }, P'.used.2.val, false⟩ 0 (openedOf flying op)) := by
      rw [memF]
      have e1 : List.take 8 (List.drop 1 (List.replicate 10 (0 : Fin 256))) = List.replicate 8 0 := by simp
      have e2 : ((List.replicate 10 (0 : Fin 256)).getD 9 0).val = 0 := by simp
      have e0 : ((List.replicate 10 (0 : Fin 256)).getD 0 0).val = 0 := by simp
      show Signing.entry P' A secrets _ (List.replicate 10 0) = _
      simp only [Signing.entry, e1, e2, e0, hat, List.length_replicate]
      simp [hsig, A]
    rw [Signing.signs, if_pos rfl, hb]
    simp only [List.replicate_succ, List.replicate_zero]
    rw [Signing.entries, hentry, Option.bind_some, Signing.start, if_neg (by simp [openedOf, op, readyAt])]
    dsimp only [List.drop]
    rw [Signing.entries]
    · rfl
    all_goals simp
  obtain ⟨⟨x, σ⟩, e, hx⟩ := Option.map_eq_some_iff.1 hs
  simp only at hx
  subst hx
  have hu' : P'.used.2.val + 256 < 2 ^ 64 := by simp only [P', hu]; norm_num
  have ne : topMessage P'.share (Signing.layer P') (firstSet p).val (first (bytes op.batch.val) op.k.val (bytes A.message.val)) op.data ≠ [] := by
    obtain ⟨x, mx, o, pos⟩ := opens_first h
    obtain ⟨i, hi, ex⟩ := List.getElem_of_mem (l := own P.share (firstSet p).val) (List.mem_filter.2 ⟨by rw [hp]; exact mx, by rw [hj]; exact o⟩)
    intro e
    have := congrArg List.length (List.flatMap_eq_nil_iff.1 e (x, i) (List.mem_zipIdx_iff_getElem?.2 (by rw [← ex]; exact List.getElem?_eq_getElem hi)))
    have : 0 < 4 * stages p * x.2.1 := Nat.mul_pos (by have := h.stages.1; omega) pos
    simp only [P', hp, le, List.length_map, List.length_range, topBytes, List.length_nil] at *
    omega
  refine ⟨P', A, b, hp, fit', tidy, by rw [mem]; simp, spec_mono (((sa W).1 P' fit').2 A secrets b _ σ hd hu' e) fun ⟨r, _⟩ hr => ?_⟩
  match r, hr.1 with
  | .Ok v, hv => exact ⟨v, rfl, fun z => ne (List.eq_nil_of_length_eq_zero (by
      have := (lengths_holds _ (Signing.layer P') (firstSet p).val (first (bytes op.batch.val) op.k.val (bytes A.message.val)) fit'.share
        (by rw [show P'.share.group.profile = p from hp]; exact sig)).1 0
        (topMessage P'.share (Signing.layer P') (firstSet p).val (first (bytes op.batch.val) op.k.val (bytes A.message.val)) op.data)
      rw [← hv, z, show (bytes []).length = 0 from rfl] at this; omega))⟩

omit X in
/-- **Control: a false private sum fails Check.** If Check holds, it fails on the sum over F moved by any nonzero element, and on the sum in K
moved by any nonzero element. -/
theorem falseTag (sh : key.Share) (s : Shown) (own sums : F × K) (c : Check sh s own sums) :
    (∀ δ : F, δ ≠ 0 → ¬ Check sh s own (sums.1 + δ, sums.2)) ∧ ∀ δ : K, δ ≠ 0 → ¬ Check sh s own (sums.1, sums.2 + δ) := by
  refine ⟨fun δ hδ c' => hδ ?_, fun δ hδ c' => hδ ?_⟩
  · have := c'.1.trans c.1.symm; simp only [← add_assoc] at this; exact add_eq_left.1 this
  · have := c'.2.trans c.2.symm; simp only [← add_assoc] at this; exact add_eq_left.1 this

end Refine.Serac.Witness
