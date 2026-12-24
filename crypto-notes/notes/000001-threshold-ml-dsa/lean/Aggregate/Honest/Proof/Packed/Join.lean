import Aggregate.Honest.Proof.Packed.Streams

/-! # The tests on packed numbers give the three claims -/

set_option maxRecDepth 100000

namespace Aggregate.Honest.Packed
open Aggregate.Honest.Reg Aggregate.Honest.Registered Aggregate.Honest.Sample Aggregate.Iop Fips204
open Common (Bytes)

/-- The tests on the data of a tree, on its nodes of height four and on those of height eight. -/
structure Tested (K : Kind) (dom : ℕ) (T0 T1 : List (List ℕ)) (F : Form) (H0 H1 : Half) (ns V W : List ℕ) : Prop where
  small : smallK K 0 F H0 = true ∧ smallK K 1 F H1 = true
  rows : Span (rowsK K T0 F H0) 0 64 ∧ Span (rowsK K T1 F H1) 0 64
  nodes : Span (fun b => nodeK F H0 H1 ns dom b (entryAt V b)) 0 16384
  blocks : Span (fun c => blockK ns (dom + 1) (fun i => entryAt V (256 * c + i)) (entryAt W c)) 0 64

variable {K dom T0 T1 F H0 H1 ns V W}

theorem Tested.root (h : Tested K dom T0 T1 F H0 H1 ns V W) {l0 l1 : List (Array (Array ℕ))} {n m0 m1} (e : F.n = n ∧ H0.words = m0 ∧ H1.words = m1)
    (pos : 0 < m0) (h0 : ∀ s ≤ n, Holds (l0.getD s #[]) (T0.getD s [])) (h1 : ∀ s ≤ n, Holds (l1.getD s #[]) (T1.getD s []))
    {salt : List UInt64} (hs : ns = salt.map (·.toNat)) (pre) : Reg.hash salt 0 0x1d (pre ++ (List.range 16).flatMap
      (tower salt (dom + 1) (hashed K #[l0.toArray, l1.toArray] n m0 m1 salt dom) 9)) = top salt dom pre W := by
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact top_eq (fits (Holds.at h0 h1).1 h.small.1 h.rows.1) (fits (Holds.at h0 h1).2 h.small.2 h.rows.2) pos hs h.nodes h.blocks

/-- The rows of key s and of its stream, and those of the absent key after n keys. -/
noncomputable def signerK (f : List ℕ → List ℕ → List ℕ → Bool) (m : ℕ) (keys : List (Bytes × List ℕ)) (T0 T1 : List (List ℕ)) (s : ℕ) : Bool :=
  keyK true (keys.getD s ([], [])).1 (T0.getD s []) && f (keys.getD s ([], [])).2 (T0.getD s []) (T1.getD s []) &&
    decide ((T0.getD s []).length ≤ 37 + m ∧ (T1.getD s []).length ≤ 37 + m ∧ (T1.getD s []).take 37 = List.replicate 37 0)
@[inherit_doc signerK]
noncomputable def absentK (n : ℕ) (T0 T1 : List (List ℕ)) : Bool :=
  Twin.hash ("aggregate/absent-key".toList.map fun c => .ofNat _ c.toNat) 1952 (fun pk => keyK false pk (T0.getD n [])) &&
    decide ((T0.getD n []).length ≤ 37 ∧ T1.length ≤ n)

theorem keyed {X : Type} {x : List ℕ → X} {rows : ℕ → X → Array (Array ℕ)} {P : X → Prop} {f m} {keys : List (Bytes × List ℕ)} (size : ∀ h y, (rows h y).size = m)
    (hf : ∀ a t0 t1, f a t0 t1 = true → P (x a) ∧ ∀ c < m, ∀ u < 256, ((rows 0 (x a)).getD c #[]).getD u 0 = dig 24 (t0.getD (37 + c) 0) u ∧
      ((rows 1 (x a)).getD c #[]).getD u 0 = dig 24 (t1.getD (37 + c) 0) u)
    (h : Span (signerK f m keys T0 T1) 0 keys.length) (a : absentK keys.length T0 T1 = true) :
    (∀ k ∈ keys, P (x k.2)) ∧ (∀ pk ∈ absent :: keys.map Prod.fst, (matrix (pkDecode ml65 pk).1).isSome) ∧
    (∀ s ≤ keys.length, Holds (((keys.map fun k => keyRows true k.1 ++ rows 0 (x k.2)) ++ [keyRows false absent]).getD s #[]) (T0.getD s [])) ∧
    ∀ s ≤ keys.length, Holds ((keys.map fun k => Array.replicate 37 #[] ++ rows 1 (x k.2)).getD s #[]) (T1.getD s []) := by
  simp only [absentK, Twin.hash_eq, ← squeeze_eq, Bool.and_eq_true, decide_eq_true_eq] at a
  have each := fun s (hs : s < keys.length) => h s (Nat.zero_le _) hs
  simp only [signerK, Bool.and_eq_true, decide_eq_true_eq] at each
  have one : ∀ k ∈ keys, ∃ s < keys.length, keys.getD s ([], []) = k := fun k hk => by
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hk
    exact ⟨s, hs, List.getD_eq_getElem _ _ hs⟩
  refine ⟨fun k hk => ?_, List.forall_mem_cons.2 ⟨(keyK_spec a.1).1, List.forall_mem_map.2 fun k hk => ?_⟩, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := one k hk
    exact (hf _ _ _ (each s hs).1.2).1
  · obtain ⟨s, hs, rfl⟩ := one k hk
    exact (keyK_spec (each s hs).1.1).1
  · obtain hs | rfl := hs.lt_or_eq
    · rw [List.getD_append _ _ _ _ (by simpa using hs), List.getD_eq_getElem _ _ (by simpa using hs), List.getElem_map, ← List.getD_eq_getElem _ ([], [])]
      exact .append (size_keyRows _ _) (size _ _) (each s hs).2.1 (keyK_spec (each s hs).1.1).2
        fun c hc u hu => ((hf _ _ _ (each s hs).1.2).2 c hc u hu).1
    · rw [List.getD_append_right _ _ _ _ (by simp), List.length_map, Nat.sub_self, List.getD_cons_zero]
      exact .short (size_keyRows _ _) a.2.1 (keyK_spec a.1).2
  · obtain hs | rfl := hs.lt_or_eq
    · rw [List.getD_eq_getElem _ _ (by simpa using hs), List.getElem_map, ← List.getD_eq_getElem _ ([], [])]
      exact .append Array.size_replicate (size _ _) (each s hs).2.2.1 (blank (each s hs).2.2.2)
        fun c hc u hu => ((hf _ _ _ (each s hs).1.2).2 c hc u hu).2
    · rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ a.2.2]
      exact .short rfl le_rfl fun _ h => absurd h (Nat.not_lt_zero _)

/-- The words of the salt, as the header holds them and as the hash reads them. -/
def saltWords : List (Fin (2 ^ 64)) := (header.drop 8).map (·.toFin)
@[inherit_doc saltWords] def saltUsed : List UInt64 := (List.range 7).map fun i => (KeyLists.cleared i (saltWords.getD i 0)).val.toUInt64
theorem salt_eq : (MessageClaim.chunks8 (List.ofFn salt)).map BitVec.toFin = saltWords := by decide +kernel
theorem apart : ([key0, key1, key2, Unregistered.Sample.key3].map fun k => squeeze 136 k 8).Nodup := by
  refine .of_map Array.toList ?_
  simp only [List.map_map, Function.comp_def, squeeze_eq, Twin.h_eq _ 1 8 (by decide)]
  decide +kernel
theorem sized : ∀ k ∈ [key0, key1, key2, Unregistered.Sample.key3], k.length = 1952 := by decide +kernel

theorem module_of {a b c} (t : Tested modular 886794 T0 T1 F H0 H1 ns V W)
    (keys : Span (signerK matrixK 36 [(key0, a), (key1, b), (key2, c)] T0 T1) 0 3) (e : absentK 3 T0 T1 = true)
    (x : Span (keyedK "aggregate/matrix" 38 [(key0, a), (key1, b), (key2, c)]) 0 114)
    (h : (F.n = 3 ∧ H0.words = 168 ∧ H1.words = 94) ∧ ns = saltUsed.map (·.toNat) ∧
      top saltUsed 886794 [8, 3, 8, 512, 25, 19, 4, 2, 1, 3] W = (header.drop 1).take 7) : Registered.Module := by
  obtain ⟨k1, k2, k3, k4⟩ := keyed (x := Packed.stream 9656) (rows := streamRows) (P := fun x => 9216 ≤ (Digest.kept x).length)
    (keys := [(key0, a), (key1, b), (key2, c)]) (fun _ _ => Array.size_ofFn) (fun _ _ _ => matrixK_spec) keys e
  have r := (root_module _ 3 saltUsed).trans ((t.root h.1 (by norm_num) k3 k4 h.2.1 _).trans h.2.2)
  refine (congrArg (fun l => Reg.test l _ _ _ = true) (keyed_eq (n := 9656) (by norm_num) x)).mp ?_
  simp only [Reg.test, salt_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.map_map, Function.comp_def, rows,
    List.forall_mem_map, List.length_map]
  refine ⟨⟨⟨⟨⟨by simp, by simp⟩, apart.sublist ((List.sublist_append_left [key0, key1, key2] [_]).map fun k => squeeze 136 k 8)⟩,
    fun k hk => ⟨sized k.1 (List.mem_append_left [_] (List.mem_map_of_mem (f := Prod.fst) hk)), k1 k hk⟩⟩, k2⟩, ?_⟩
  simp only [List.length_cons, List.length_nil]
  exact Eq.trans (by decide +kernel) (congrArg (fun x : List UInt64 => _ :: (x.map (·.toFin) ++ saltWords)) r.symm)

theorem ring_of {a b c d} (t : Tested (paired ⟨8, 44, 160, 86, 362506, [8, 3, 8, 512, 25, 19, 4, 2, 1, 4]⟩) 362506 T0 T1 F H0 H1 ns V W)
    (keys : Span (signerK pairK 32 [(key0, a), (key1, b), (key2, c), (Unregistered.Sample.key3, d)] T0 T1) 0 4)
    (e : absentK 4 T0 T1 = true)
    (x : Span (keyedK "aggregate/ring-pair" 34 [(key0, a), (key1, b), (key2, c), (Unregistered.Sample.key3, d)]) 0 136) (h : (F.n = 4 ∧ H0.words = 160 ∧ H1.words = 86) ∧ ns = saltUsed.map (·.toNat) ∧
      top saltUsed 362506 [8, 3, 8, 512, 25, 19, 4, 2, 1, 4] W = (RingForm.Sample.header.drop 1).take 7) : Registered.Ring := by
  obtain ⟨k1, k2, k3, k4⟩ := keyed (x := Packed.stream 8600) (rows := Pair.pairRows) (P := fun x => 8192 ≤ (Digest.Family.keptIn x).length)
    (keys := [(key0, a), (key1, b), (key2, c), (Unregistered.Sample.key3, d)]) Pair.size_pairRows (fun _ _ _ => pairK_spec) keys e
  have r := (root_pair ⟨8, 44, 160, 86, 362506, [8, 3, 8, 512, 25, 19, 4, 2, 1, 4]⟩ _ 4 saltUsed).trans
    ((t.root h.1 (by norm_num) k3 k4 h.2.1 _).trans h.2.2)
  refine (congrArg (fun l => Pair.test _ l _ _ _ = true) (keyed_eq (n := 8600) (by norm_num) x)).mp ?_
  simp only [Pair.test, salt_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.map_map, Function.comp_def,
    List.forall_mem_map, List.length_map]
  refine ⟨⟨⟨⟨⟨by simp, by simp⟩, apart⟩, fun k hk => ⟨sized k.1 (List.mem_map_of_mem (f := Prod.fst) hk), k1 k hk⟩⟩, k2⟩, ?_⟩
  simp only [List.length_cons, List.length_nil]
  exact Eq.trans (by decide +kernel) (congrArg (fun x : List UInt64 => _ :: (x.map (·.toFin) ++ saltWords)) r.symm)

/-- The rows of slot 16 + j. -/
noncomputable def slotK (S T0 T1 : List (List ℕ)) (j : ℕ) : Bool := now (16 + j) false fun s =>
  pairK (S.getD j []) (T0.getD s []) (T1.getD s []) && [T0.getD s [], T1.getD s []].all fun t =>
    decide (t.length ≤ 37 + 32 ∧ t.take 37 = List.replicate 37 0)

theorem table_of {S} (t : Tested (paired ⟨6, 28, 80, 78, 624138, [6, 3, 6, 512, 20, 19, 4, 2, 1, 64]⟩) 624138 T0 T1 F H0 H1 ns V W)
    (each : Span (slotK S T0 T1) 0 48) (x : Span (slotsK S) 0 1632) (h : (F.n = 64 ∧ H0.words = 80 ∧ H1.words = 78) ∧ ns = tableSalt.map (·.toNat) ∧
      top tableSalt 624138 [6, 3, 6, 512, 20, 19, 4, 2, 1, 64] W = Unregistered.Sample.top ∧
      ∀ T ∈ [T0, T1], T.take 16 = List.replicate 16 [] ∧ T.length ≤ 64) : Table := by
  have one := fun j (hj : j < 48) => each j (Nat.zero_le _) hj
  simp only [slotK, now_eq, Bool.and_eq_true, List.all_cons, List.all_nil, decide_eq_true_eq, and_true] at one
  let slots := (List.range 48).map fun j => Packed.stream 8600 (S.getD j [])
  have holds : ∀ (π : ℕ) (T : List (List ℕ)), T.take 16 = List.replicate 16 [] ∧ T.length ≤ 64 →
      (∀ j < 48, Holds (Array.replicate 37 #[] ++ Pair.pairRows π (Packed.stream 8600 (S.getD j []))) (T.getD (16 + j) [])) →
      ∀ s ≤ 64, Holds ((List.replicate 16 #[] ++ slots.map fun x => Array.replicate 37 #[] ++ Pair.pairRows π x).getD s #[]) (T.getD s []) := by
    intro π T e a s _
    have none : Holds #[] [] := .short rfl le_rfl fun _ h => absurd h (Nat.not_lt_zero _)
    by_cases b : s < 16
    · have := congrArg (·.getD s []) e.1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, b, if_true, List.getElem?_replicate, Option.getD_some] at this
      rw [List.getD_append _ _ _ _ (by simpa using b), List.getD_eq_getElem?_getD (l := T), this, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos b]
      exact none
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 b)
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.add_sub_cancel_left, List.map_map]
    by_cases c : j < 48
    · rw [List.getD_eq_getElem _ _ (by simpa using c), List.getElem_map, List.getElem_range]
      exact a j c
    · rw [List.getD_eq_default _ _ (by simpa using c), List.getD_eq_default _ _ (by omega)]
      exact none
  rw [Table, ← slots_eq x]
  refine ⟨List.forall_mem_map.2 fun j hj => (pairK_spec (one j (List.mem_range.1 hj)).1).1, (root_pair _ _ _ _).trans
    ((t.root h.1 (by norm_num) (holds 0 _ (h.2.2.2 _ (by simp)) fun j hj => ?_) (holds 1 _ (h.2.2.2 _ (by simp)) fun j hj => ?_) h.2.1 _).trans h.2.2.1)⟩
  · exact .append Array.size_replicate (Pair.size_pairRows _ _) (one j hj).2.1.1 (blank (one j hj).2.1.2)
      fun c hc u hu => ((pairK_spec (one j hj).1).2 c hc u hu).1
  · exact .append Array.size_replicate (Pair.size_pairRows _ _) (one j hj).2.2.1 (blank (one j hj).2.2.2)
      fun c hc u hu => ((pairK_spec (one j hj).1).2 c hc u hu).2

end Aggregate.Honest.Packed
