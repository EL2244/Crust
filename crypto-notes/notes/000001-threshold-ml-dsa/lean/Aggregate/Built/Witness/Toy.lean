import Aggregate.Built.Witness.Playable
import Aggregate.Circuit.Proof.Fidelity.TreeFollows
import Aggregate.Outer.Proof.Built
import Aggregate.Outer.Proof.Reader.ModWit
import Aggregate.Outer.Proof.Scheme.Wit
import Aggregate.Proof.Lazy
import Aggregate.Proof.Moduli
import Aggregate.Statement.QuantumKeys
import Common.Hops.Proof.Eval
import Common.Ladder.Proof.Law
import Common.Regularity.Proof.Ring
import Common.Threshold.Proof.Fixed
import Common.Tools.GaussMeasure
import Common.Tools.Same
import Quantum.Extract.Proof.CellsBase
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
open Aggregate.Iop.ClaimFold Aggregate.Iop.CompileOuter Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.Scheme Aggregate.Reader.Mod

/-! # A witness: at toy matrices a candidate is admitted, meets the relation and asserts a pair -/

noncomputable section
namespace Aggregate.Built.Toy
open Classical Finset Aggregate Aggregate.Built Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme Aggregate.Reader Aggregate.Form
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.KeyLists (getD_word)

def enc (w : Word) : List (Fin 256) := (List.range 8).map fun i => Fin.ofNat 256 (w.val / 256 ^ i)
theorem enc_len (w : Word) : (enc w).length = 8 := by rw [enc, List.length_map, List.length_range]
theorem enc_get (w : Word) (i : ℕ) (hi : i < 8) : ((enc w).getD i 0).val = w.val / 256 ^ i % 256 := by
  rw [enc, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some,
    Fin.val_ofNat]
attribute [irreducible] enc
theorem digits_sum (x n : ℕ) : ∑ i ∈ Finset.range n, x / 256 ^ i % 256 * 256 ^ i = x % 256 ^ n := by
  induction n with
  | zero => rw [Finset.sum_range_zero, pow_zero, Nat.mod_one]
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, Nat.mul_comm]
theorem gen (v : BitVec 64) (w : Word) (h : v.toNat = w.val) : v.toFin = w := Fin.ext h
theorem sum_nat (l : List (Fin 256)) : (leWord l).toNat = (∑ i ∈ Finset.range l.length, (l.getD i 0).val * 256 ^ i) % 2 ^ 64 := BitVec.toNat_ofNat _ _
theorem le_enc (w : Word) : (leWord (enc w)).toFin = w := by
  have hw : w.val < 2 ^ 64 := w.2
  have e : (256 : ℕ) ^ 8 = 2 ^ 64 := by norm_num
  have h : (leWord (enc w)).toNat = w.val := by
    rw [sum_nat, enc_len, Finset.sum_congr rfl fun i hi => by rw [enc_get w i (Finset.mem_range.1 hi)],
      digits_sum, e, Nat.mod_mod, Nat.mod_eq_of_lt hw]
  exact gen _ _ h
theorem words_enc (ws : List Word) : wordsOf (ws.flatMap enc) = ws := by
  induction ws with
  | nil => simp [wordsOf, chunks8]
  | cons w ws ih =>
    rw [List.flatMap_cons]
    obtain ⟨b, t, e⟩ : ∃ b t, enc w ++ ws.flatMap enc = b :: t := by
      cases h : enc w ++ ws.flatMap enc with
      | nil => have := congrArg List.length h; simp [enc_len] at this
      | cons b t => exact ⟨b, t, rfl⟩
    unfold wordsOf at ih ⊢
    rw [e, chunks8, ← e, List.take_left' (enc_len w), List.drop_left' (enc_len w), List.map_cons, le_enc, ih]

theorem acc_congr' (b : Cls) (hz : #{k | zOf (Mod.Compiled.pinOf own b).MU (Mod.Compiled.pinOf own b).M (Mod.Scheme.cz b) k = none} = Mod.Scheme.cz b + 23)
    (f g : ℕ → Word) (h : ∀ j < 4 * (Mod.Scheme.cz b + 24), f j = g j) : Mod.Scheme.accWords b f = Mod.Scheme.accWords b g := by
  unfold Mod.Scheme.accWords
  refine congrArg₂ (· ++ ·) (List.flatMap_congr fun k _ => ?_) (List.map_congr_left fun l hl => h _ ?_)
  · split
    · rfl
    · rename_i hk
      refine List.map_congr_left fun l hl => h _ ?_
      have : #{k' | k < k' ∧ zOf (Mod.Compiled.pinOf own b).MU (Mod.Compiled.pinOf own b).M (Mod.Scheme.cz b) k' = none} < Mod.Scheme.cz b + 23 := by
        rw [← hz]
        exact card_lt_card ⟨fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.2⟩,
          fun h => lt_irrefl k (mem_filter.1 (h (mem_filter.2 ⟨mem_univ _, hk⟩))).2.1⟩
      have := List.mem_range.1 hl
      omega
  · have := List.mem_range.1 hl
    omega
theorem acc_congr (f g : ℕ → Word) (h : ∀ j < 172, f j = g j) : Mod.Scheme.accWords 16 f = Mod.Scheme.accWords 16 g :=
  acc_congr' 16 (free_count 16 ready.2.1) f g h

theorem rel_len (F : Mod.Scheme.Fixed Nw) (hM : F.Ms 16 = CoreWit.stack (Mod.Compiled.pinOf own 16).ly) (hF : Mod.Scheme.Fidelity F) (com : Words Nw)
    (hn : listSize com = 1) : ∃ tail : Entries.Bytes, tail.length = 1376 ∧
      ∃ w, Outer.Relation F ⟨com, com, .one [], 16 :: 0 :: 1 :: tail⟩ w := by
  obtain ⟨⟨f, hf⟩, -⟩ := acc_either F 16 com (namesOf 16 (.one []) fun _ => entryOf [0, 1]) (free_count 16 ready.2.1)
  refine ⟨((List.range 172).map f).flatMap enc, by
    simp only [List.length_flatMap, enc_len, List.map_const', List.length_map, List.length_range, List.sum_replicate]; rfl, ?_⟩
  have hw0 := words_enc ((List.range 172).map f)
  generalize ((List.range 172).map f).flatMap enc = tail at hw0 ⊢
  have el : Mod.entryLen 1 = 2 := by decide
  have lv : innerCount 16 = 1 := rfl
  have cl : (⟨com, com, .one [], 16 :: 0 :: 1 :: tail⟩ : Outer.Claim).cls = 16 := rfl
  have e0 : (⟨com, com, .one [], 16 :: 0 :: 1 :: tail⟩ : Outer.Claim).entries 0 = entryOf [0, 1] := by
    simp only [Outer.Claim.entries, hn, el]; rfl
  have ea : ∀ j < 172, (⟨com, com, .one [], 16 :: 0 :: 1 :: tail⟩ : Outer.Claim).acc j = f j := fun j hj => by
    simp only [Outer.Claim.acc, hn, el, cl, lv]
    show pt (wordsOf tail) j = _
    rw [hw0, pt, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
  unfold Outer.Relation Outer.Claim.bundle
  rw [cl]
  generalize (⟨com, com, .one [], 16 :: 0 :: 1 :: tail⟩ : Outer.Claim).entries = es at e0 ⊢
  generalize (⟨com, com, .one [], 16 :: 0 :: 1 :: tail⟩ : Outer.Claim).acc = acc at ea ⊢
  have n0 : namesOf 16 (.one []) es 0 = namesOf 16 (.one []) (fun _ => entryOf [0, 1]) 0 := by simp only [namesOf, e0]
  have hs : Mod.Scheme.statement F com 16 (namesOf 16 (.one []) es) acc =
      Mod.Scheme.statement F com 16 (namesOf 16 (.one []) fun _ => entryOf [0, 1]) f := by
    unfold Mod.Scheme.statement payload
    rw [acc_congr _ _ ea, lv]
    simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, n0]
  have hacc : Mod.Scheme.AccTrue F 16 (Mod.Scheme.statement F com 16 (namesOf 16 (.one []) es) acc) (namesOf 16 (.one []) es) := by
    rw [hs]
    unfold Mod.Scheme.AccTrue at hf ⊢
    rw [lv] at hf ⊢
    simp only [mtEntries, List.range_one, List.flatMap_cons, List.flatMap_nil, n0] at hf ⊢
    exact hf
  obtain ⟨kd, hkd⟩ := Option.ne_none_iff_exists'.1 ready.1
  obtain ⟨-, -, -, w, -, -, -, hw⟩ := seen_exists F (by decide) hkd hM ⟨com, .one [], []⟩ es acc
    ready.2.2.1 (((layout.2.2 Nw F).1 16 ready.2.1).1 _ _ _)
  have st : Steps ⟨8, 8⟩ 1 1 (.one []) es := Mod.Wit.steps0 (Nat.zero_le _) _ e0
  refine ⟨w, rfl, ?_, ?_, fun i hi => ?_, fun i hi => (hw.2.1.2.2 i hi).trans (getD_word _ _),
    hF _ _ _ _ w ready.2.1 hw, hacc⟩
  · dsimp only; rw [hn]; exact st
  · dsimp only; rw [hn]; exact ready.2.2.2.1
  · refine ⟨?_, by simp [names, Mod.Indices.Class.msgList], fun M hM => ?_⟩
    · dsimp only; rw [hn]; exact st.2.2.1 i hi
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hM
      exact Nat.zero_le _
theorem rel_of (F : Mod.Scheme.Fixed Nw) (hM : F.Ms 16 = CoreWit.stack (Mod.Compiled.pinOf own 16).ly) (hF : Mod.Scheme.Fidelity F) (com : Words Nw)
    (hn : listSize com = 1) : ∃ tail w, Outer.Relation F ⟨com, com, .one [], 16 :: 0 :: 1 :: tail⟩ w :=
  let ⟨t, _, h⟩ := rel_len F hM hF com hn; ⟨t, h⟩

theorem passes_of (F : Mod.Scheme.Fixed Nw) (hM : F.Ms 16 = CoreWit.stack (Mod.Compiled.pinOf own 16).ly) (hF : Mod.Scheme.Fidelity F) (b) :
    ∃ T lists s₀ o w e, (form F b onRequest).admitted T lists o ∧
      (form F b onRequest).proof.rel ((form F b onRequest).stmt T s₀ o) w ∧ e ∈ (form F b onRequest).asserts o := by
  obtain ⟨T, lists, o, e, X, ⟨-, hR, hk⟩, -⟩ := playable F b
  obtain ⟨x, hx⟩ : ∃ x, x ∈ o.list := List.exists_mem_of_ne_nil _ fun a => hR (.inl (.inl a))
  have len : x.1.length = 1952 := by_contra fun a => hR (.inl (.inr (.inr (.inr (.inr (.inr ⟨x, hx, a⟩))))))
  have hpk := hk x.1 (List.mem_map_of_mem hx)
  generalize x.1 = pk at len hpk
  have hn : listSize (Mod.Scheme.build F [(pk, 1)] (mats T [(pk, 1)]) 0) = 1 := (listSize_build F (by decide) (by simp) _ _).1
  obtain ⟨tail, w, rel⟩ := rel_of F hM hF _ hn
  refine ⟨T, [(.inl [(pk, 1)], (0 : KeyLists.Salt))], (0 : KeyLists.Salt),
    ⟨[(pk, 1)], 0, Mod.Scheme.build F [(pk, 1)] (mats T [(pk, 1)]) 0, .one [], 16 :: 0 :: 1 :: tail⟩, w, (pk, []),
    ⟨.inl (List.mem_singleton.2 rfl), ?_, fun k hk => ?_⟩, ?_, ?_⟩
  · simp [Mod.Scheme.Refuses, KeyLists.Refuses, len]
  · obtain rfl := List.mem_singleton.1 hk
    exact hpk
  · simp only [form, onRequest, if_true]
    exact rel
  · refine List.mem_map.2 ⟨(0, []), ?_, rfl⟩
    refine List.mem_map.2 ⟨0, (mem_sort _).2 (mem_biUnion.2 ⟨0, mem_range.2 Nat.one_pos, ?_⟩), rfl⟩
    have el : Mod.entryLen 1 = 2 := by decide
    simp only [Sub.indices, Sub.entry, hn, el]
    exact mem_image.2 ⟨0, by show 0 ∈ (entryOf [0, 1]).bm; decide, rfl⟩

/-- Admission, the relation and the pairs do not clash. At these matrices the bound says nothing. -/
theorem passes_toy (sol) (hs : SolverOk sol) (b) :
    ∃ T lists s₀ o w e, (form (closedForm (Mod.Scheme.toy Nw) sol) b onRequest).admitted T lists o ∧
      (form (closedForm (Mod.Scheme.toy Nw) sol) b onRequest).proof.rel ((form (closedForm (Mod.Scheme.toy Nw) sol) b onRequest).stmt T s₀ o) w ∧
      e ∈ (form (closedForm (Mod.Scheme.toy Nw) sol) b onRequest).asserts o :=
  passes_of _ rfl (Outer.Proof.closed.2 _ sol hs).1 b
end Aggregate.Built.Toy
