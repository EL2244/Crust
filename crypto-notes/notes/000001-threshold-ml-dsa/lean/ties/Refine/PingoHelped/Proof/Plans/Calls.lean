import Refine.PingoHelped.Proof.Plans.Small
import Refine.Pingo.Proof.Ramp.Subsets
/-! # The short calls on plans -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo
open ControlFlow

theorem IsLine.kind {r l} (h : IsLine r l) : (r.kind = .Ramp ↔ l.kind = 0) ∧ (r.kind = .Teams ↔ l.kind = 1) ∧ (r.kind = .Triangle ↔ l.kind = 2) := by
  have := h.2.1
  cases e : r.kind <;> simp only [e] at this <;> simp [← this]
theorem ok_iff {x : Result Bool} {P : Prop} [Decidable P] (h : x ⦃ b => (b = true ↔ P) ⦄) : x = ok (decide P) := by
  obtain ⟨b, e, q⟩ := spec_imp_exists h
  rw [e, Bool.eq_iff_iff.2 (q.trans decide_eq_true_iff.symm)]
theorem nats_at {v : alloc.vec.Vec U64} {l : List ℕ} (h : nats v.val = l) (m : Usize) (hm : m.val < l.length) :
    v.index_usize m ⦃ y => y.val = l[m.val]! ⦄ := by
  have : m.val < v.val.length := by rw [← h] at hm; simpa [nats] using hm
  step as ⟨y, hy⟩
  rw [hy, ← h, getElem!_pos (nats v.val) _ (by simpa [nats] using this)]; simp [nats]
theorem max_val (a b : Usize) : (core.cmp.impls.OrdUsize.max a b).val = max a.val b.val := by
  unfold core.cmp.impls.OrdUsize.max; split <;> scalar_tac
theorem lists_spec {r l} (h : IsLine r l) : rows.Row.lists r ⦃ v => v.val = l.count ⦄ := by
  obtain ⟨k0, k1, k2⟩ := h.kind
  obtain ⟨-, -, a, b, -⟩ := h.1
  unfold rows.Row.lists Line.count
  cases e : r.kind <;> simp_all
theorem lcm_spec {r l} (h : IsLine r l) (f : l.Fine) : rows.Row.lcm r ⦃ v => v.val = l.lcm ⦄ := by
  obtain ⟨k0, k1, k2⟩ := h.kind
  obtain ⟨-, a, -, b, -⟩ := h.1
  have w := f.1
  unfold rows.Row.lcm Line.lcm
  cases e : r.kind
  · have m := f.2.2.2.2.2.2.1 (k0.1 e)
    simp only [lift, bind_tc_ok, if_pos (k0.1 e)]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨u, hu⟩
    step as ⟨t, ht⟩
    have et : t.val = min (l.base.N + 1 - l.base.active) l.base.active := by
      have s : (core.num.Usize.saturating_sub i r.base.active).val = i.val - r.base.active.val := by
        have : i.val < 2 ^ System.Platform.numBits := i.bv.isLt
        simp [core.num.Usize.saturating_sub, UScalar.saturating_sub]
        show (BitVec.ofNat _ (i.val - r.base.active.val)).toNat = _
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt this)
      have u7 : u.val = 7 := by simpa using hu
      rw [ht, core.cmp.impls.OrdUsize.min_val, hj, core.cmp.impls.OrdUsize.min_val, s, hi, a, b, u7]; omega
    step as ⟨y, hy⟩
    have tab : ∀ n < 8, (rows.LCM.val[n]!).val = ((range n).foldl (fun a k => a.lcm (k + 1)) 1 : ℕ) := by unfold rows.LCM; decide +kernel
    rw [← et, ← tab _ (by omega), hy, getElem!_pos]
  · simp [k1.1 e]
  · simp [k2.1 e]
theorem scale_spec {r l} (h : IsLine r l) (f : l.Fine) : rows.Row.scale r ⦃ v => v.val = l.scale ⦄ := by
  unfold rows.Row.scale Line.scale
  rw [h.2.2.1]
  split
  · exact lcm_spec h f
  · have := f.2.2.2.2.2.1
    step with lcm_spec h f as ⟨i, hi⟩
    unfold pingo.ramp.GRID
    step as ⟨j, hj⟩
    rw [hj, hi, Int.shiftLeft_eq, Int.bmod_eq_of_le] <;> simp [I64.size, I64.numBits] <;> omega

variable {p : rows.Plan} {x : Plan} (h : IsPlan p x)
include h
theorem IsPlan.nums : p.row.base.t.val = x.row.T ∧ p.row.base.n.val = x.row.N ∧ p.row.base.f.val = x.row.f ∧ p.row.base.active.val = x.row.active :=
  ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2.1⟩
theorem IsPlan.len : p.lists.val.length = x.lists.length := by rw [← h.2.2.2.1]; simp [nats]
theorem all_at (hn : x.row.N ≤ 25) : rows.Plan.all p ⦃ v => v.val = x.all ⦄ := by
  have := h.nums
  unfold rows.Plan.all
  step with shl_one p.row.base.n (by omega) as ⟨a, ha⟩
  have : 1 ≤ a.val := ha ▸ Nat.one_le_two_pow
  step as ⟨s, hs⟩
  rw [hs, ha, h.nums.2.1]; rfl
theorem named_eq : rows.Plan.named p = ok x.named := by
  have f := h.2.2.2.2.2
  unfold rows.Plan.named Plan.named
  split
  · rw [decide_eq_true (.inl (by scalar_tac))]
  · have : x.forms = 0 := by scalar_tac
    rw [row_named_eq]; simp [this, h.1.kind.1]
theorem turns_at : rows.Plan.turns p ⦃ v => v.val = x.turns ⦄ := by
  have := h.nums
  unfold rows.Plan.turns Plan.turns
  rw [named_eq h, bind_tc_ok]
  split
  · simp [*]
  · rename_i c
    have k : x.line.kind = 0 := by simp [Plan.named] at c; exact c.2
    unfold rows.Row.turns pingo.params.Row.turns
    rw [row_named_eq, bind_tc_ok, if_neg (by simp [h.1.kind.1, k])]
    split
    · rw [if_pos (.inr (by scalar_tac))]; simp
    · rw [if_neg (by rintro (q | q); exacts [c q, by scalar_tac])]; simpa using this.1
theorem open_eq : rows.Plan.is_open p = ok (decide x.IsOpen) := by
  have := h.nums
  unfold rows.Plan.is_open Plan.IsOpen
  rw [← h.2.2.1]
  split
  · have : x.row.T < x.row.N := by scalar_tac
    simp [this]
  · have : ¬ x.row.T < x.row.N := by scalar_tac
    simp [this]
theorem widest_at (hr : x.row.active ≤ x.row.N ∧ x.row.N ≤ 25) : rows.Plan.widest p ⦃ v => v.val = x.widest ⦄ := by
  have := h.nums
  obtain ⟨k0, k1, k2⟩ := h.1.kind
  have lp : rows.Plan.widest_loop ⟨0#usize, p.lists.len⟩ p.lists 0#usize ⦃ o => o.val = (x.lists.map size).foldl max 0 ⦄ := by
    unfold rows.Plan.widest_loop
    refine index_loop _ (fun n (o : Usize) => o.val = ((x.lists.take n).map size).foldl max 0) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro m it it' o hm e q
      have hm : m.val < x.lists.length := by simpa [h.len] using hm
      simp only [rows.Plan.widest_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
      step with nats_at h.2.2.2.1 m hm as ⟨G, hG⟩
      step with size_spec G as ⟨s, hs⟩
      step as ⟨y, hy⟩
      exact ⟨_, rfl, by rw [List.take_succ_eq_append_getElem hm, List.map_append, List.foldl_append, ← q, hy, max_val, hs, hG, getElem!_pos]; rfl⟩
    · rintro it it' o e q
      simp only [rows.Plan.widest_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [h.len])] at q⟩
  unfold rows.Plan.widest Plan.widest
  step with lp as ⟨o, ho⟩
  cases e : p.row.kind
  · simp only [if_pos (k0.1 e)]
    step*
  · simp [k1.1 e, ho]
  · simp [k2.1 e]
theorem active_eq (hn : x.row.N ≤ 25) (A : U64) : rows.Plan.can_be_active p A = ok (decide (x.CanBeActive A.val)) := by
  refine ok_iff ?_
  unfold rows.Plan.can_be_active
  step with all_at h hn as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  have lp : rows.Plan.can_be_active_loop ⟨0#usize, p.lists.len⟩ p.row p.lists A p.lists.len (decide (A &&& ~~~a = 0#u64)) ⦃ r b => r = p.row ∧
      (b = true ↔ A.val &&& x.all = A.val ∧ ∀ m < x.lists.length,
        size (A.val &&& x.lists[m]!) = if x.line.kind = 2 ∧ m + 1 = x.lists.length then 2 else 1) ⦄ := by
    unfold rows.Plan.can_be_active_loop
    refine index_loop _ (fun n (b : Bool) => b = true ↔ A.val &&& x.all = A.val ∧ ∀ m < n,
      size (A.val &&& x.lists[m]!) = if x.line.kind = 2 ∧ m + 1 = x.lists.length then 2 else 1) _ _ _ _ (by simp) (by simp [clear_iff, ha]) ?_ ?_
    · rintro m it it' b hm e q
      have hm : m.val < x.lists.length := by simpa [h.len] using hm
      have := h.len; have := p.lists.property
      simp only [rows.Plan.can_be_active_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, kind_eq, lift]
      refine spec_bind (Pₘ := fun c : Bool => c = true ↔ x.line.kind = 2 ∧ m.val + 1 = x.lists.length) ?_ fun c hc => ?_
      · split
        · rename_i k
          step as ⟨i, hi⟩
          simp [h.1.kind.2.2.1 (by simpa using k), UScalar.eq_equiv, hi, h.len]
        · rename_i k
          simp [← h.1.kind.2.2, show p.row.kind ≠ .Triangle by simpa using k]
      step with nats_at h.2.2.2.1 m hm as ⟨G, hG⟩
      step with size_spec (A &&& G) as ⟨s, hs⟩
      refine spec_bind (Pₘ := fun u : Usize => u.val = if x.line.kind = 2 ∧ m.val + 1 = x.lists.length then 2 else 1) ?_ fun u hu => ?_
      · split
        · rw [if_pos (hc.1 ‹_›)]; simp
        · rw [if_neg fun z => ‹¬ _› (hc.2 z)]; simp
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [Bool.and_eq_true, q, Nat.forall_lt_succ_right, and_assoc, decide_eq_true_iff, UScalar.eq_equiv, hs, hu, UScalar.val_and, hG]
    · rintro it it' b e q
      simp only [rows.Plan.can_be_active_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, rfl, by simpa [h.len] using q⟩
  step with lp as ⟨r, b, hr, hb⟩
  subst hr
  split
  · step with size_spec A as ⟨s, hs⟩
    have := hb.1 ‹_›
    simp only [Plan.CanBeActive, decide_eq_true_iff, UScalar.eq_equiv, hs, h.nums.2.2.2]
    exact ⟨fun q => ⟨this.1, q, this.2⟩, fun q => q.2.1⟩
  · rename_i c
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    exact fun q => c (hb.2 ⟨q.1, q.2.2⟩)
theorem approving_eq (hn : x.row.N ≤ 25) (V S : U64) : rows.Plan.approving p V S = ok (decide (x.Approving V.val S.val)) := by
  refine ok_iff ?_
  unfold rows.Plan.approving Plan.Approving
  rw [open_eq h, bind_tc_ok]
  refine spec_bind (Pₘ := fun s : U64 => s.val = if x.IsOpen then x.all else S.val) ?_ fun s hs => ?_
  · by_cases c : x.IsOpen <;> simp only [c, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
    exacts [all_at h hn, (spec_ok _).2 rfl]
  simp only [lift, bind_tc_ok, clear_iff]
  rw [← hs]
  clear hs
  split
  · step with size_spec V as ⟨n, e⟩
    simp [*, UScalar.eq_equiv, h.2.1]
  · simp [*]
/-- parted on a listed row, with any lists. -/
theorem parted_eq (f : x.line.Fine) : rows.Plan.parted p = ok (decide x.Parted) := by
  have hn : x.row.N ≤ 25 := f.1.2.2.1
  refine ok_iff ?_
  unfold rows.Plan.parted
  step with lists_spec h.1 as ⟨c, hc⟩
  have lp : rows.Plan.parted_loop ⟨0#usize, p.lists.len⟩ p.row p.lists p.lists.len 0#u64 (decide (p.lists.len = c)) ⦃ r s b => r = p.row ∧
      s.val = x.lists.foldl (· ||| ·) 0 ∧ (b = true ↔ x.lists.length = x.line.count ∧ (∀ G ∈ x.lists, G ≠ 0) ∧ x.lists.Pairwise (· &&& · = 0) ∧
        (x.line.kind = 2 → ∀ m < x.lists.length, size x.lists[m]! = if m + 1 = x.lists.length then 3 else 2)) ⦄ := by
    unfold rows.Plan.parted_loop
    refine index_loop _ (fun n (z : U64 × Bool) => z.1.val = (x.lists.take n).foldl (· ||| ·) 0 ∧ (z.2 = true ↔ x.lists.length = x.line.count ∧
      (∀ G ∈ x.lists.take n, G ≠ 0) ∧ (x.lists.take n).Pairwise (· &&& · = 0) ∧
        (x.line.kind = 2 → ∀ m < n, size x.lists[m]! = if m + 1 = x.lists.length then 3 else 2))) _ _ _ _ (by simp)
      ⟨rfl, by simp [UScalar.eq_equiv, hc, h.len]⟩ ?_ ?_
    · rintro m it it' ⟨s, b⟩ hm e ⟨q1, q2⟩
      have hm : m.val < x.lists.length := by simpa [h.len] using hm
      have := h.len; have := p.lists.property
      simp only [rows.Plan.parted_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, lift,
        ne_of_eq rows.Kind.Insts.CoreCmpPartialEqKind (kind_eq _ _)]
      step with nats_at h.2.2.2.1 m hm as ⟨G, hG⟩
      refine spec_bind (Pₘ := fun c : Bool => c = true ↔ G.val ≠ 0 ∧ G.val &&& s.val = 0) ?_ fun b1 h1 => ?_
      · split <;> simp_all [UScalar.eq_equiv]
      refine spec_bind (Pₘ := fun c : Bool => c = true ↔ (x.line.kind = 2 → size G.val = if m.val + 1 = x.lists.length then 3 else 2)) ?_ fun b2 h2 => ?_
      · split
        · rename_i k
          simp [← h.1.kind.2.2, show p.row.kind ≠ .Triangle by simpa using k]
        · rename_i k
          step with size_spec G as ⟨i, hi⟩
          step as ⟨j, hj⟩
          have k := h.1.kind.2.2.1 (by simpa using k)
          split
          · have : m.val + 1 = x.lists.length := by scalar_tac
            simp [k, this, UScalar.eq_equiv, hi]
          · have : m.val + 1 ≠ x.lists.length := by scalar_tac
            simp [k, this, UScalar.eq_equiv, hi]
      dsimp only at q1 q2
      rw [getElem!_pos x.lists _ hm] at hG
      have sep : G.val &&& s.val = 0 ↔ ∀ H ∈ x.lists.take m.val, H &&& G.val = 0 := by
        rw [q1]
        constructor
        · intro z H hH
          refine Nat.eq_of_testBit_eq fun i => ?_
          cases t : H.testBit i
          · simp [t]
          · simp [apart (Nat.and_comm .. ▸ z) ((or_bit ..).2 (.inr ⟨H, hH, t⟩))]
        · intro z
          refine Nat.eq_of_testBit_eq fun i => ?_
          cases t : ((x.lists.take m.val).foldl (· ||| ·) 0).testBit i
          · simp [t]
          · obtain ⟨H, hH, u⟩ := ((or_bit ..).1 t).resolve_left (by simp)
            simp [apart (z H hH) u]
      refine (spec_ok _).2 ⟨_, rfl, by rw [List.take_succ_eq_append_getElem hm, List.foldl_append, ← q1, UScalar.val_or, hG]; rfl, ?_⟩
      simp only [Bool.and_eq_true, q2, h1, h2, sep, List.take_succ_eq_append_getElem hm, List.forall_mem_append, List.pairwise_append,
        Nat.forall_lt_succ_right, getElem!_pos x.lists m.val hm, ← hG, List.forall_mem_singleton, List.pairwise_singleton, imp_and]
      tauto
    · rintro it it' ⟨s, b⟩ e q
      simp only [rows.Plan.parted_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      rw [List.take_of_length_le (by simp [h.len])] at q
      exact ⟨_, rfl, rfl, q.1, by simpa [h.len] using q.2⟩
  step with lp as ⟨r, s, b, hr, hs, hb⟩
  subst hr
  have tri (l : x.lists.length = x.line.count) (k : x.line.kind = 2) : x.lists.map size = .replicate (x.row.f - 1) 2 ++ [3] ↔
      ∀ m < x.lists.length, size x.lists[m]! = if m + 1 = x.lists.length then 3 else 2 := by
    have l : x.lists.length = x.row.f := by rw [l, Line.count, if_neg (by omega), if_neg (by omega)]
    have : 2 ≤ x.row.f := by have := f.1; simp only [Plan.row]; omega
    have g (m) (hm : m < x.lists.length) : (List.replicate (x.row.f - 1) 2 ++ [3])[m]'(by simp; omega) = if m + 1 = x.lists.length then 3 else 2 := by
      by_cases c : m < x.row.f - 1
      · rw [List.getElem_append_left (by simpa using c), List.getElem_replicate, if_neg (by omega)]
      · rw [List.getElem_append_right (by simpa using c), List.getElem_singleton, if_pos (by omega)]
    constructor
    · intro q m hm
      rw [← g m hm, getElem!_pos x.lists _ hm, ← List.getElem_of_eq q (by simpa using hm), List.getElem_map]
    · intro q
      refine List.ext_getElem (by simp; omega) fun m h1 h2 => ?_
      have hm : m < x.lists.length := by simpa using h1
      rw [g m hm, ← q m hm, getElem!_pos x.lists _ hm, List.getElem_map]
  unfold Plan.Parted
  split
  · obtain ⟨a1, a2, a3, a4⟩ := hb.1 ‹_›
    split
    · have : x.lists = [] := List.length_eq_zero_iff.1 (by have := h.len; scalar_tac)
      exact (spec_ok _).2 ⟨fun _ => ⟨a1, a2, a3, fun q => (q this).elim, fun k => (tri a1 k).2 (a4 k)⟩, fun _ => rfl⟩
    · have : x.lists ≠ [] := fun z => by have := h.len; rw [z] at this; scalar_tac
      step with all_at h hn as ⟨a, ha⟩
      rw [decide_eq_true_iff, UScalar.eq_equiv, hs, ha]
      exact ⟨fun q => ⟨a1, a2, a3, fun _ => q, fun k => (tri a1 k).2 (a4 k)⟩, fun q => q.2.2.2.1 this⟩
  · rename_i c
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    exact fun q => c (hb.2 ⟨q.1, q.2.1, q.2.2.1, fun k => (tri q.1 k).1 (q.2.2.2.2 k)⟩)
variable (hv : x.Valid)
include hv
theorem level_at : rows.Plan.level p ⦃ v => v.val = x.level ⦄ := by
  have := h.nums; have := hv.rowed; have l := hv.small.level
  unfold rows.Plan.level Plan.level at *
  step with widest_at h (by omega) as ⟨w, hw⟩
  have : rows.Plan.signing p ⦃ s => s.val = if x.line.dealt then x.receivers + 1 else x.row.T - x.row.f ⦄ := by
    have := h.2.2.2.2.1
    unfold rows.Plan.signing
    rw [h.1.2.2.2.2.2.1]
    split
    · rw [if_pos ‹_›] at l
      have := (le_max_right ..).trans l.2.2.2
      step*
    · step*
  step with this as ⟨s, hs⟩
  step as ⟨y, hy⟩
  rw [hy, max_val, hw, hs]
theorem held_at : rows.Plan.held p ⦃ _ => True ⦄ := by
  have := h.nums; have := hv.rowed; have l := hv.small.level
  unfold rows.Plan.held
  step as ⟨a, ha⟩
  step with level_at h hv as ⟨g, hg⟩
  step as ⟨b, hb⟩
  exact spec_mono (choose_spec a b (by omega) (by omega)) fun _ _ => trivial
theorem seeded_at : rows.Plan.seeded p ⦃ r => ∃ v, r = .Ok v ∧ nats v.val = x.seeded ⦄ := by
  have := h.nums; have := hv.rowed; have l := hv.small.level
  unfold rows.Plan.seeded Plan.seeded
  step with level_at h hv as ⟨g, hg⟩
  refine spec_mono (try_subsets_spec _ g (by omega) (by omega) (by omega)) fun _ ⟨v, q, e⟩ => ⟨v, q, by rw [e, hg, h.nums.2.1]⟩

end Refine.PingoHelped
