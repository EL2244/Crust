import Refine.SeedEngineFirm.Proof.Dispute.Open
/-! # A lane of a sum of bits as a sum -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

/-- A lane of a wire of bits. -/
def BitLane (P : Plan) (a : ℕ × ℕ) : Prop := a.1 < P.nodes.val.length ∧ a.2 < (node P a.1).count.val ∧ (node P a.1).ring = .Bit
variable {P : Plan} {x : Mem}
theorem down_lt (h : Framed P) {w i d} (hw : w < P.nodes.val.length) (hi : i < (node P w).count.val) (e : down P x w i = some d) :
    ∀ a ∈ d.1, a.1 < w ∧ BitLane P a := by
  obtain ⟨-, -, -, -, n5⟩ := h.nodes _ hw
  have same : ∀ a : Wire, Feeds P w a.val ∧ (node P a.val).count = (node P w).count → a.val < w ∧ BitLane P (a.val, i) :=
    fun a k => ⟨k.1.1, k.1.1.trans hw, k.2 ▸ hi, k.1.2.1⟩
  unfold down at e
  cases o : (node P w).op <;> simp only [o, reduceCtorEq, Option.some.injEq] at n5 e <;> subst e <;> intro a ha
  case Xor =>
    rcases List.mem_pair.1 ha with rfl | rfl
    exacts [same _ n5.2.1, same _ n5.2.2]
  case Not => exact List.mem_singleton.1 ha ▸ same _ n5.2
  case And => exact List.mem_singleton.1 (List.mem_ite_nil_right.1 ha).2 ▸ same _ n5.2.1
  case Flip => exact List.mem_singleton.1 ha ▸ same _ n5.2.1
  case Sum => obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha; exact same _ (n5.2.2 c hc)
  case Concat =>
    obtain ⟨c, hc, ha⟩ := List.mem_flatMap.1 (List.mem_of_getElem? (Option.mem_toList.1 ha))
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    have := List.mem_range'_1.1 hj
    obtain ⟨f, k⟩ := n5.2.2 c hc
    exact ⟨f.1, f.1.trans hw, by dsimp only; omega, f.2.1⟩
  case Pick =>
    obtain ⟨c, hc, ha⟩ := List.mem_flatMap.1 (List.mem_of_getElem? (Option.mem_toList.1 ha))
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    have := List.mem_range'_1.1 hj
    have f := n5.2.2.2.2.2.2.1 c hc
    exact ⟨f.1, f.1.trans hw, by dsimp only; omega, f.2.1⟩
  case Zero => cases ha
/-- The descent from a lane to its end. -/
def ends (P : Plan) (x : Mem) (a : ℕ × ℕ) : List (ℕ × ℕ) × ℕ := leaves P x (a.1 + 1) a
theorem leaves_eq (h : Framed P) : ∀ n a, BitLane P a → a.1 < n → leaves P x n a = ends P x a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a ha hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    unfold ends leaves
    cases e : down P x a.1 a.2 with
    | none => rfl
    | some d =>
      have k : ∀ c ∈ d.1, leaves P x n c = leaves P x a.1 c := fun c hc => by
        obtain ⟨c1, c2⟩ := down_lt h ha.1 ha.2.1 e c hc
        rw [ih n (by omega) c c2 (by omega), ih a.1 (by omega) c c2 c1]
      simp only [Option.elim]
      rw [List.flatMap_congr fun c hc => congrArg Prod.fst (k c hc), List.map_congr_left fun c hc => congrArg Prod.snd (k c hc)]
theorem ends_none {a} (e : down P x a.1 a.2 = none) : ends P x a = ([a], 0) := by simp [ends, leaves, e]
theorem ends_some (h : Framed P) {a d} (ha : BitLane P a) (e : down P x a.1 a.2 = some d) :
    ends P x a = (d.1.flatMap fun c => (ends P x c).1, d.2.toNat + (d.1.map fun c => (ends P x c).2).sum) := by
  have k : ∀ c ∈ d.1, leaves P x a.1 c = ends P x c := fun c hc => by
    obtain ⟨c1, c2⟩ := down_lt h ha.1 ha.2.1 e c hc
    exact leaves_eq h _ c c2 c1
  conv_lhs => simp only [ends, leaves, e, Option.elim]
  rw [List.flatMap_congr fun c hc => congrArg Prod.fst (k c hc), List.map_congr_left fun c hc => congrArg Prod.snd (k c hc)]
theorem lanes_bound {o : List (ℕ × ℕ)} (hn : o.Nodup) (h : ∀ a ∈ o, BitLane P a) : o.length ≤ (P.nodes.val.map (·.count.val)).sum := by
  have : o ⊆ (List.range P.nodes.val.length).flatMap fun w => (List.range (node P w).count.val).map (w, ·) := fun a ha =>
    List.mem_flatMap.2 ⟨a.1, List.mem_range.2 (h a ha).1, List.mem_map.2 ⟨a.2, List.mem_range.2 (h a ha).2.1, rfl⟩⟩
  refine (hn.subperm this).length_le.trans (le_of_eq ?_)
  rw [flat_len _ _ (size := fun w => (node P w).count.val) (by simp)]
  exact congrArg List.sum (Proof.map_of_get (f := fun n : Node => n.count.val) rfl fun _ _ => rfl).symm
/-- The lanes with an odd count, by falling numbers. -/
theorem odd_sorted {l o : List (ℕ × ℕ)} (hs : o.Pairwise fun a c => Below c a) (h : ∀ a, (l.count a : ZMod 2) = o.count a) :
    ((l.dedup.filter fun a => Odd (l.count a)).mergeSort fun a b => toLex b ≤ toLex a) = o := by
  have lt : ∀ a c : ℕ × ℕ, Below c a ↔ toLex c < toLex a := fun a c => by rw [Prod.Lex.toLex_lt_toLex]; rfl
  have nd : o.Nodup := hs.imp fun k e => by subst e; simp [Below] at k
  refine List.Perm.eq_of_pairwise (le := fun a b => toLex b ≤ toLex a) (fun a c _ _ h1 h2 => toLex.injective (le_antisymm h2 h1)) ?_
    (hs.imp fun k => ((lt _ _).1 k).le) ((List.mergeSort_perm _ _).trans ?_)
  · exact (List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact h2.trans h1)
      (fun a b => by simpa using le_total _ _) _).imp fun k => by simpa using k
  · refine (List.perm_ext_iff_of_nodup ((List.nodup_dedup _).filter _) nd).2 fun a => ?_
    have := h a
    rw [List.mem_filter, List.mem_dedup, decide_eq_true_eq, ← ZMod.natCast_eq_one_iff_odd, this]
    by_cases c : a ∈ o
    · rw [List.count_eq_one_of_mem nd c] at this ⊢
      simp only [c, Nat.cast_one, and_true, iff_true]
      by_contra k
      simp [List.count_eq_zero_of_not_mem k] at this
    · simp [List.count_eq_zero_of_not_mem c, c]
def rankOf (a : ℕ × ℕ) : ℕ := a.1 * cap + a.2 + 1
theorem rank_lt {a c} (h : Below a c) (ha : a.2 < cap) : rankOf a < rankOf c := by
  unfold rankOf
  rcases h with h | ⟨h, h'⟩
  · have := Nat.mul_le_mul_right cap (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this; omega
  · rw [h]; omega

theorem unfold_spec (h : On C I u v.toSeen) (w : Wire) (i : Usize) (hw : w.val < v.P.nodes.val.length)
    (hi : i.val < (node v.P w.val).count.val) (hr : (node v.P w.val).ring = .Bit) (hc : C.cls = 0) :
    sums.unfold I u w i ⦃ r => IsSum C r (unfolded v w.val i.val) ∧ (unfolded v w.val i.val : Sum R).Ok C v.toSeen ⦄ := by
  have fr := h.framed
  have big := h.facts.wires.2.1
  let E := ends v.P v.x
  let Inv (s : Open) (out : sums.Sum T) (c : U32) : Prop := Rising s ∧ (∀ a ∈ openLanes s, BitLane v.P a) ∧ c.val ≤ 1 ∧
    ((E (w.val, i.val)).2 : ZMod 2) = c.val + ((openLanes s).map fun a => ((E a).2 : ZMod 2)).sum ∧
    ∃ o : List (ℕ × ℕ), Growing C out ⟨o.map fun a => (.lane a.1 a.2, 1), 0⟩ [] ∧ (o.Pairwise fun a c => Below c a) ∧ (∀ a ∈ o, BitLane v.P a) ∧
      (∀ a ∈ o, ∀ c ∈ openLanes s, Below c a) ∧
      ∀ e, ((E (w.val, i.val)).1.count e : ZMod 2) = o.count e + ((openLanes s).map fun a => ((E a).1.count e : ZMod 2)).sum
  unfold sums.unfold alloc.collections.btree.set.BTreeSetTGlobal.new
  simp only [bind_tc_ok]
  refine spec_bind (sum_new h.words h.laws) fun out ho => ?_
  simp only [alloc.collections.btree.set.BTreeSet.insert, alloc.collections.btree.set.split, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (Pₘ := fun r => Inv ⟨[]⟩ r.1 r.2) ?_ ?_
  · unfold sums.unfold_loop
    refine loop.spec_decr_nat (fun x => (openLanes x.1).getLast?.elim 0 rankOf) (fun x => Inv x.1 x.2.1 x.2.2) _ _ _ ?_
      ⟨by simp [Rising, openLanes], by simpa [openLanes, pr2] using ⟨hw, hi, hr⟩, by simp, by simp [openLanes, pr2], [], ho.1, by simp, by simp, by simp,
        by simp [openLanes, pr2]⟩
    rintro ⟨⟨l⟩, out, c⟩ ⟨h1, h2, h3, h4, o, h5, h6, h7, h8, h9⟩
    simp only [sums.unfold_loop.body, alloc.collections.btree.set.BTreeSet.pop_last, bind_tc_ok, uncurry_apply_pair]
    rcases List.eq_nil_or_concat l with rfl | ⟨l, ⟨a, j⟩, rfl⟩
    · exact (spec_ok _).2 ⟨h1, h2, h3, h4, o, h5, h6, h7, h8, h9⟩
    simp only [List.concat_eq_append, List.getLast?_concat, List.dropLast_concat, uncurry_apply_pair]
    simp only [Rising, openLanes, List.concat_eq_append, List.map_append, List.map_singleton, List.pairwise_append, List.mem_append,
      List.mem_singleton, List.sum_append, List.sum_singleton, forall_eq, pr2] at h1 h2 h4 h8 h9
    have top := h2 _ (.inr rfl)
    have less : ∀ s' : Open, (∀ c ∈ openLanes s', BitLane v.P c ∧ Below c (a.val, j.val)) →
        (openLanes s').getLast?.elim 0 rankOf < (openLanes ⟨l ++ [(a, j)]⟩).getLast?.elim 0 rankOf := fun s' k => by
      simp only [openLanes, List.map_append, List.map_singleton, List.getLast?_concat, Option.elim, pr2]
      cases e : (List.map pr2 s'.items).getLast? with
      | none => exact Nat.succ_pos _
      | some c =>
        obtain ⟨k1, k2⟩ := k c (List.mem_of_getLast? e)
        exact rank_lt k2 (k1.2.1.trans (fr.nodes _ k1.1).2.2.1)
    refine spec_bind (down_spec (u := u) h (s := ⟨l⟩) h1.1 a j top.1 top.2.1) ?_
    rintro ⟨r, s'⟩ hd
    simp only [uncurry_apply_pair, uncurry'_pair] at hd ⊢
    cases e : down v.P v.x a.val j.val with
    | none =>
      obtain ⟨rfl, rfl⟩ : r = none ∧ s' = ⟨l⟩ := by simpa only [e] using hd
      have nd : (o ++ [(a.val, j.val)]).Pairwise fun a c => Below c a := by
        simp only [List.pairwise_append, List.pairwise_singleton, List.mem_singleton, forall_eq, true_and]
        exact ⟨h6, fun c hc => h8 c hc _ (.inr rfl)⟩
      have all : ∀ c ∈ o ++ [(a.val, j.val)], BitLane v.P c := fun c hc => (List.mem_append.1 hc).elim (h7 c) fun k => List.mem_singleton.1 k ▸ top
      have := lanes_bound (nd.imp fun k e => by subst e; simp [Below] at k) all
      refine spec_bind h.laws.one fun t ht => spec_bind (sum_lane h.words h.laws h5 a j ht (by simp at this ⊢; omega)) fun out' ⟨ho', _⟩ => ?_
      have en : E (a.val, j.val) = ([(a.val, j.val)], 0) := ends_none e
      refine (spec_ok _).2 ⟨⟨h1.1, fun c hc => h2 c (.inl hc), h3, by simpa [en, openLanes] using h4, _, by simpa using ho', nd, all, fun c hc f hf => ?_,
        fun f => ?_⟩, less _ fun c hc => ⟨h2 c (.inl hc), h1.2.2 c hc⟩⟩
      · exact (List.mem_append.1 hc).elim (fun k => h8 c k f (.inl hf)) fun k => List.mem_singleton.1 k ▸ h1.2.2 f hf
      · rw [h9, en, List.count_append, Nat.cast_add]; simp only [openLanes]; ring
    | some d =>
      obtain ⟨hb, m1, m2, m3⟩ : r.map (·.val) = some d.2.toNat ∧ Toggles ⟨l⟩ d.1 s' := by simpa only [e] using hd
      obtain ⟨t, rfl, et⟩ := Option.map_eq_some_iff.1 hb
      have en : E (a.val, j.val) = _ := ends_some fr top e
      have new : ∀ c ∈ openLanes s', BitLane v.P c ∧ Below c (a.val, j.val) := fun c hc => (m2 c hc).elim
        (fun k => ⟨h2 c (.inl k), h1.2.2 c k⟩) fun k => let y := down_lt fr top.1 top.2.1 e c k; ⟨y.2, .inl y.1⟩
      have bits : (c ^^^ t).val ≤ 1 ∧ ((c ^^^ t).val : ZMod 2) = c.val + d.2.toNat := by
        rw [UScalar.val_xor, et]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h3 with k | k <;> rw [k] <;> cases d.2 <;> exact ⟨by decide, by decide⟩
      simp only [lift, bind_tc_ok]
      refine (spec_ok _).2 ⟨⟨m1, fun c hc => (new c hc).1, bits.1, ?_, o, h5, h6, h7,
        fun c hc f hf => (new f hf).2.trans (h8 c hc _ (.inr rfl)), fun f => ?_⟩, less _ new⟩
      · rw [h4, m3, bits.2, en]; simp only [openLanes, pr2, Nat.cast_add, Nat.cast_list_sum, List.map_map, Function.comp_def, E]; ring
      · rw [h9, m3, en, List.count_flatMap]; simp only [openLanes, pr2, Nat.cast_list_sum, List.map_map, Function.comp_def, E]
  rintro ⟨out, c⟩ ⟨-, -, h3, h4, o, h5, h6, h7, -, h9⟩
  simp only [openLanes, List.map_nil, List.sum_nil, add_zero] at h3 h4 h9
  simp only [lift, bind_tc_ok, uncurry_apply_pair]
  have ec : (UScalar.cast .Usize c).val = (E (w.val, i.val)).2 % 2 := by
    rw [U32.cast_Usize_val_eq, (ZMod.natCast_eq_natCast_iff' _ _ _).1 h4]; omega
  have e : unfolded v w.val i.val = ⟨o.map fun a => (.lane a.1 a.2, 1), ((E (w.val, i.val)).2 % 2 : ℕ)⟩ := by
    rw [← odd_sorted h6 h9]; rfl
  refine spec_bind (h.laws.whole.node _ (by omega)) fun t ht => (spec_ok _).2 ⟨e ▸ (h5.constant ⟨ht.1, ht.2.trans ?_⟩).1, e ▸ ⟨?_, fun a ha => ?_⟩⟩
  · rw [ec]
    rcases Nat.mod_two_eq_zero_or_one (E (w.val, i.val)).2 with k | k <;> rw [k]
    exacts [by simpa using h.laws.zero.2.2.2, by simpa using h.laws.whole.nodes.2]
  · have := lanes_bound (h6.imp fun k e => by subst e; simp [Below] at k) h7
    simp only [List.length_map]; omega
  · obtain ⟨c, k, rfl⟩ := List.mem_map.1 ha
    exact ⟨(h7 c k).1, (h7 c k).2.1, by rw [(h7 c k).2.2, hc]; rfl⟩

end Refine.SeedEngineFirm.Dispute
