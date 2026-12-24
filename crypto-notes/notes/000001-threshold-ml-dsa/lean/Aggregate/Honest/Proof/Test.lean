import Aggregate.Honest.Proof.MessageValue
import Aggregate.Honest.Proof.Permutation
import Aggregate.Honest.Statement.TestMeaning
import Aggregate.Outer.Proof.Verifier.Of
open Aggregate.Honest.Permutation Aggregate.Iop.ClaimFold Aggregate.Iop.Keccak Aggregate.Iop.MessageClaim

/-! # The answer true of the test gives a witness -/

open Finset Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Tie Aggregate.Honest.Value Aggregate.Iop.Fields

namespace Aggregate.Honest.Run
section
variable {E : Type} [Field E] [Algebra E E4] {S : Sys K E E4} {L : Terms} {W : Array UInt64}

theorem mats_only (L : Terms) (ty : ℕ) : mats (only L ty) 0 = mats L ty := by
  funext j x y
  simp only [mats, Terms.entries, only, List.filter_map, List.flatMap_map, List.filter_filter, Function.comp_def,
    decide_true, Bool.true_and]
  rfl

theorem cell_eq (y : ℕ) : wd (cell (numbers S) W y) = tableOf W (S.ly.phys y) := rfl

theorem emb_sum (l : List Q) : emb l.sum = (l.map emb).sum := by
  induction l with
  | nil => exact emb_zero
  | cons a l ih => rw [List.sum_cons, emb_add, ih, List.map_cons, List.sum_cons]

theorem row_eq (hMs : S.Ms S.ty = mats L 0)
    (h : (Tie.table valQ L S.ly.m).all (·.all (·.1 < 2 ^ S.ly.mu)) = true) (j : Fin 4) {x : ℕ} (hx : x < 2 ^ S.ly.m) :
    emb (row (numbers S) W (Tie.table valQ L S.ly.m) j x) = S.MW (tableOf W) j x := by
  have hr : ∀ t ∈ (Tie.table valQ L S.ly.m).getD (4 * x + j) [], t.1 < 2 ^ S.ly.mu := fun t ht => by
    rw [Array.getD_eq_getD_getElem?] at ht
    cases e : (Tie.table valQ L S.ly.m)[4 * x + j]? with
    | none => simp [e] at ht
    | some r =>
      rw [e, Option.getD_some] at ht
      exact of_decide_eq_true (List.all_eq_true.1 (Array.all_eq_true'.1 h r (Array.mem_of_getElem? e)) t ht)
  simp only [Sys.MW, hMs, mats_eq emb emb_mul valQ emb_valQ L _ j hx, row]
  generalize (Tie.table valQ L S.ly.m).getD (4 * x + j) [] = r at hr ⊢
  induction r with
  | nil => simp [tot, emb_zero]
  | cons t r ih =>
    rw [List.foldr_cons, emb_add, emb_k, ih fun u hu => hr u (.tail _ hu), cell_eq]
    simp only [tot, List.map_cons, List.sum_cons, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq,
      mem_range.2 (hr t (.head _)), if_true]

theorem call_sound (hβ : S.β = β) (hn : S.ly.nn = 0) {b n : ℕ} (h : call (numbers S) W n = true) :
    UnitOk S.β S.ly (tableOf W) b n := by
  have hw : ∀ c z, Keccak.word S.β S.ly (tableOf W) n c z = bz ((cell (numbers S) W (c + 64 * n)).toBitVec.getLsbD z) :=
    fun c z => by rw [Keccak.word, hβ, ← cell_eq, bit_wd]
  have hl : ∀ x y : Fin 5, lane x y < 25 := fun x y => by unfold lane; omega
  simp only [call, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  generalize ha : Permutation.run 0 _ 6 = a at h
  have mid : Permutation.bits (Permutation.get a) = middle S.β S.ly (tableOf W) n := by
    funext x y z
    rw [middle, hw, ← (h _ (hl x y)).1.1]
    rfl
  have out : ∀ x y z, Keccak.run 1 (middle S.β S.ly (tableOf W) n) 6 x y z =
      bz (((Permutation.run 1 a 6).getD (lane x y) 0).getLsbD z) := fun x y z => by
    rw [← mid, ← bits_run (by omega) a 6 le_rfl]
    rfl
  unfold UnitOk
  simp only [Keccak.half_zero, Keccak.half_one]
  refine ⟨?_, fun x y => ⟨fun h7 => funext fun z => ?_, fun _ h17 => funext fun z => ?_⟩⟩
  · rw [← mid, ← ha, bits_run (by omega) _ 6 le_rfl, get_keep]
    congr 1
    funext x y z
    have := hl x y
    simp only [sIn, hw, hn, Permutation.bits, zero_le, true_and]
    change _ = bz ((if lane x y < 16 then _ else if 17 ≤ lane x y then _ else 0 : BitVec 64).getLsbD z)
    split_ifs <;> first | rfl | omega | simp [bz]
  · rw [out, hw, ((h _ (hl x y)).1.2.resolve_left (by omega))]
  · rw [out, hw, ((h _ (hl x y)).2.resolve_left (by omega))]

theorem ands_sound (hβ : S.β = β) {n : ℕ} (h : ands (numbers S) W n = true) : AndOk S.β S.ly (tableOf W) n := by
  intro y hy z
  have := beq_iff_eq.1 (List.all_eq_true.1 h y (List.mem_range.2 hy))
  simp only [Keccak.word, hβ, ← cell_eq, bit_wd, this, UInt64.toBitVec_and, BitVec.getLsbD_and, bz_and]

/-- **The test on rows, calls and the statement is sound.** -/
theorem sound : Sound := by
  intro E _ _ S L W st hβ hMs hst h
  simp only [witness, rows, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, hlu⟩, hcut⟩, h1⟩, h2⟩, ⟨h3, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have r := fun j x hx => row_eq (W := W) (j := j) (x := x) (hMs ▸ (mats_only L _).symm) h3 hx
  have hU : 0 < 2 ^ S.ly.lu := by positivity
  refine ⟨fun y hy => ?_, ⟨⟨fun x hx hb => ?_, fun g hg => ?_⟩, fun x hx => ?_, fun i hi => ?_⟩, fun u hu =>
    ⟨fun b hb => call_sound hβ h0 (h6 _ ?_), fun b hb hb' => ands_sound hβ ?_⟩⟩
  · rw [tableOf, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (h1.trans (Front.top_le_phys hlu (Nat.dvd_of_mod_eq_zero hcut) hy))]
    exact wd_zero
  · rw [← r 0 x hx, ← r 1 x hx, ← r 2 x hx, ← emb_mul]
    exact congrArg emb ((h4 x hx).1.resolve_left (by simp [hb]))
  · have lt : ∀ l < 16, l + 16 + 32 * g < 2 ^ S.ly.m := fun l hl => by rw [Layout.m, pow_add]; omega
    have := congrArg emb (h5 g hg)
    rw [emb_sum, emb_sum, List.map_map, List.map_map, sum_range_list, sum_range_list] at this
    refine (sum_congr rfl fun l hl => ?_).trans (this.trans (sum_congr rfl fun l hl => r 2 _ (lt l (mem_range.1 hl))))
    rw [← r 0 _ (lt l (mem_range.1 hl)), ← r 1 _ (lt l (mem_range.1 hl)), ← emb_mul]
    rfl
  · rw [← r 3 x hx]
    exact (congrArg emb (h4 x hx).2).trans emb_zero
  · rw [← cell_eq, hst, show cell (numbers S) W (S.ly.top - 2 ^ S.ly.sl + i) = st.getD i 0 from h2 i hi,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases st[i]?
    exacts [wd_zero, rfl]
  · calc u + 2 ^ S.ly.lu * b < 2 ^ S.ly.lu * (b + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hb
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
    have := h7 (u + 2 ^ S.ly.lu * c) (calc u + 2 ^ S.ly.lu * c < 2 ^ S.ly.lu * (c + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (show c + 1 ≤ S.ly.na by omega))
    rwa [show u + 2 ^ S.ly.lu * (S.ly.nb + c) = u + 2 ^ S.ly.lu * c + 2 ^ S.ly.lu * S.ly.nb by ring]

end
variable {S : Sys K E2 E4} {L : Terms}

theorem emb_messages {MU M ln k : ℕ} (tab : ℕ → ℕ → ℕ → BitVec 64) (p : ℕ → Q) (hk : k ≤ 4) (hc : ln + 2 ≤ MU)
    (hr : 11 ≤ M) : emb (messages MU M ln k tab p) = entrySum MU M (mtEntries ln k tab) fun n => emb (p n) := by
  have get := get_eqTable emb_add emb_mul emb_zero emb_one
  have sum := fun {α : Type} => map_listSum (α := α) emb_add emb_zero
  have pl : ∀ a, eqOn univ (fun k : Fin (MU + M + 6) => emb (p k))
      (fun k => ClaimFold.bit (place MU M a k)) = _ := eqOn_place MU M fun n => emb (p n)
  simp only [entrySum, mtEntries, sum_flat, List.map_map, pl]
  rw [messages, sum]
  refine congrArg _ (List.map_congr_left fun c hc' => ?_)
  rw [sum]
  refine congrArg _ (List.map_congr_left fun j hj => ?_)
  have y : c + 4 * j < 2 ^ (ln + 2) := by
    have := List.mem_range.1 hc'
    have := List.mem_range.1 hj
    rw [pow_add]; omega
  rw [emb_mul, emb_mul, emb_mul, sum, get, get, emb_high, if_pos (by norm_num), if_pos y,
    ← eqv_low _ MU _ y hc, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun i hi => ?_)
  rw [sum, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun b hb => ?_)
  rw [emb_bitWeights MU M hr p (List.mem_range.1 hi) (List.mem_range.1 (List.mem_filter.1 hb).1)]
  simp only [Function.comp, wt]
  unfold from' drop
  ring

/-- **The test on the accumulated claim is sound.** -/
theorem claim_sound {bytes} (hL : Tie.read bytes = some L) (hMs : S.Ms = mats L) {ln k : ℕ} {tab} {st : List UInt64}
    (hk : k ≤ 4) (hc : ln + 2 ≤ S.MU) (hr : 11 ≤ S.M) (h : claim (layOf S) L ln k tab st = true) :
    let nv := S.MU + S.M + 6
    let el (i : ℕ) := of4 (st.getD (32 + 4 * i) 0).toNat (st.getD (32 + 4 * i + 1) 0).toNat
      (st.getD (32 + 4 * i + 2) 0).toNat (st.getD (32 + 4 * i + 3) 0).toNat
    S.tab (fun k => el (nv - 1 - k)) + entrySum S.MU S.M (mtEntries ln k tab) (fun k => el (nv - 1 - k)) =
      el nv := by
  intro nv el
  simp only [claim, Bool.and_eq_true, beq_iff_eq] at h
  have e := congrArg emb h.2
  rw [emb_add, eval_table Q valQ emb S bytes L _ emb_add emb_mul emb_zero emb_one emb_valQ ⟨hL, hMs, h.1⟩,
    emb_messages (MU := (layOf S).MU) (M := (layOf S).M) _ _ hk hc hr] at e
  have p : ∀ (f : ℕ → Q) (n k : ℕ), ((List.range n).map fun k => f (n - 1 - k)).toArray.getD k (f 0) = f (n - 1 - k) :=
    fun f n k => by
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
      by_cases hk : k < n
      · rw [List.getElem?_range hk]; rfl
      · rw [List.getElem?_eq_none (by simpa using hk), show n - 1 - k = 0 by omega]; rfl
  simp only [p (fun i => (⟨st.getD (32 + 4 * i) 0, st.getD (32 + 4 * i + 1) 0, st.getD (32 + 4 * i + 2) 0,
    st.getD (32 + 4 * i + 3) 0⟩ : Q))] at e
  exact e

end Aggregate.Honest.Run
