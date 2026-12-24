import Refine.RimeEarned.Proof.Groups.Copies.Sample
import Refine.RimeEarned.Proof.Groups.First
/-! # Roots and copies -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
open Signed
variable {x : groups.copies.Source} {i : Usize} {s : groups.copies.Seeds} {k : Seeds}
theorem named_le (G : U32) : groups.copies.named G ⦃ a => bytes a.val = le 8 G.val ⦄ := by
  unfold groups.copies.named
  simp only [lift, bind_tc_ok, spec_ok]
  rw [u64_to_le]; rfl
omit [rime_earned.Ext] in
theorem all_lt {n : ℕ} (h : n ≤ 32) : all n < 2 ^ 32 := lt_of_bits fun u b => by rw [testBit_all] at b; simp at b; omega
omit [rime_earned.Ext] in
theorem bit_not (w : U32) (p : ℕ) : (~~~ w).val.testBit p = (decide (p < 32) && !w.val.testBit p) := by
  have : (~~~ w).val = (~~~ w.bv).toNat := rfl
  rw [this, BitVec.testBit_toNat, BitVec.getLsbD_not, show w.val = w.bv.toNat from rfl, BitVec.testBit_toNat]
omit [rime_earned.Ext] in
theorem idxOf_map_or {a : ℕ} {M : ℕ} (hM : M.testBit a = false) : ∀ l : List ℕ, (∀ y ∈ l, y.testBit a = false) →
    (l.map (2 ^ a ||| ·)).idxOf (2 ^ a ||| M) = l.idxOf M
  | [], _ => rfl
  | y :: l, h => by
    have ih := idxOf_map_or hM l fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hy := h y List.mem_cons_self
    by_cases e : y = M
    · subst e; simp
    · have : 2 ^ a ||| y ≠ 2 ^ a ||| M := fun c => e (Nat.eq_of_testBit_eq fun u => by
        have := congrArg (·.testBit u) c
        simp only [Nat.testBit_or, Nat.testBit_two_pow] at this
        by_cases d : a = u
        · rw [← d, hy, hM]
        · simpa [d] using this)
      rw [List.map_cons, List.idxOf_cons_ne _ this, List.idxOf_cons_ne _ e, ih]
omit [rime_earned.Ext] in
/-- The seed of a set H of h that holds the party stands at the rank of H less the party among the sets of h - 1 others. -/
theorem seed_place (h3 : Three ρ) {a H : ℕ} (ha : a < ρ.N) (hH : H ∈ ordered (all ρ.N) ρ.h) (hb : H.testBit a = true) :
    let O := all ρ.N ^^^ 2 ^ a; let M := H &&& O
    M &&& O = M ∧ (ordered O (size M)).idxOf M = (holding ρ (2 ^ a)).idxOf H ∧ H ∈ holding ρ (2 ^ a) := by
  intro O M
  obtain ⟨nums, -⟩ := h3.nums
  obtain ⟨h1, h2⟩ := (mem_ordered (all_lt (by omega))).1 hH
  have bO (u) : O.testBit u = (decide (u < ρ.N) && !decide (a = u)) := by
    rw [Nat.testBit_xor, testBit_all, Nat.testBit_two_pow]
    by_cases d : a = u
    · simp [← d, ha]
    · simp [d]
  have bH (u) (b : H.testBit u = true) : u < ρ.N := by simpa [testBit_all] using sub_iff.1 h1 u b
  have e : 2 ^ a ||| M = H := bits_ext fun u => by
    rw [Nat.testBit_or, Nat.testBit_and, bO, Nat.testBit_two_pow]
    by_cases d : a = u
    · simp [← d, hb]
    · simpa [d] using bH u
  have nM : M.testBit a = false := by rw [Nat.testBit_and, bO]; simp
  have sM : size M = ρ.h - 1 := by
    have := size_or (A := 2 ^ a) (B := M) (Nat.eq_of_testBit_eq fun u => by
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases d : a = u
      · simp [← d, nM]
      · simp [d])
    rw [e, h2, size_pow (by omega)] at this; omega
  refine ⟨by rw [Nat.and_assoc, Nat.and_self], ?_, List.mem_filter.2 ⟨hH, by
    simp only [decide_eq_true_eq]; exact sub_iff.2 fun u b => by rw [Nat.testBit_two_pow] at b; simp at b; rwa [← b]⟩⟩
  rw [(holding_one h3 ha).1, sM, ← e, idxOf_map_or nM]
  intro y hy
  have := ((mem_ordered (Z := O) (lt_of_bits fun u b => by rw [bO] at b; simp at b; omega)).1 hy).1
  rw [← this, Nat.testBit_and, bO]; simp
theorem common_spec (h : Knows x i s k) (G : U32) (hG : G.val < 2 ^ k.ρ.N ∧ G.val.testBit k.i = true ∧ size G.val ≤ k.ρ.h) :
    groups.copies.Source.common x i s G ⦃ r => bytes r.val = (holding k.ρ G.val).flatMap k.shared ∧ r.length ≤ 2 ^ 31 ⦄ := by
  have big := @usize_big
  have hc := h.source.cls; have h3 := hc.three
  obtain ⟨nums, -⟩ := h3.nums
  have N25 : k.ρ.N ≤ 25 := by omega
  have h5 : k.ρ.h ≤ 5 := by omega
  obtain ⟨hi, hN⟩ := h.party
  clear nums
  unfold groups.copies.Source.common
  refine spec_bind (class_n hc) fun n hn => spec_bind (all_spec n (by omega)) fun a ha => spec_bind (one_shl i (by omega)) fun b hb => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (class_h hc) fun hh e6 => spec_bind (ones_spec G) fun c ⟨_, e8⟩ => ?_
  step as ⟨i9, e9⟩
  have eO : (a ^^^ b).val = all k.ρ.N ^^^ 2 ^ k.i := by rw [UScalar.val_xor, ha, hb, hn, hi]
  have sO := (holding_one h3 hN).2
  have bY (u) : ((a ^^^ b) &&& ~~~G).val.testBit u = ((all k.ρ.N).testBit u && !G.val.testBit u) := by
    rw [UScalar.val_and, Nat.testBit_and, eO, bit_not, Nat.testBit_xor, testBit_all, Nat.testBit_two_pow]
    by_cases d : k.i = u
    · simp [← d, hG.2.1]
    · by_cases d' : u < k.ρ.N <;> simp [d, d']; omega
  have sY : size ((a ^^^ b) &&& ~~~G).val ≤ 25 := (size_le (n := 25) (lt_of_bits fun u c => by rw [bY, testBit_all] at c; simp at c; omega))
  refine spec_bind (subsets_spec _ i9 sY) fun more hm => ?_
  have sub : G.val &&& all k.ρ.N = G.val := sub_iff.2 fun u c => by rw [testBit_all]; simpa using bit_lt hG.1 c
  have F := filter_ordered (all_lt (by omega)) sub hG.2.2 bY
  rw [← holding, ← e6, ← e8, ← e9, ← hm] at F
  have lm : more.val.length ≤ 5200300 := by rw [← nats_length, hm, ordered_length]; exact choose_small _ sY _ (by omega)
  step as ⟨i11, _⟩
  simp only [wipe.Wiped.new, bind_tc_ok]
  have l32 (H) (m : H ∈ holding k.ρ (2 ^ k.i)) : ∃ a : Array U8 32#usize, s.shared.val[(holding k.ρ (2 ^ k.i)).idxOf H]? = some a ∧
      bytes a.val = k.shared H := by
    have lt := List.idxOf_lt_length_of_mem m
    have e := congrArg (·[(holding k.ρ (2 ^ k.i)).idxOf H]?) h.shared
    simp only [List.getElem?_map, List.getElem?_eq_getElem lt, List.getElem_idxOf, Option.map_some] at e
    obtain ⟨a, a1, a2⟩ := Option.map_eq_some_iff.1 e
    exact ⟨a, a1, a2⟩
  unfold groups.copies.Source.common_loop
  refine index_loop _ (fun j (r : alloc.vec.Vec U8) => bytes r.val = (((nats more.val).take j).map (G.val ||| ·)).flatMap k.shared ∧
    r.val.length ≤ 32 * j) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro j it it' r hj en ⟨r1, r2⟩
    have hj : j.val < more.val.length := by simpa using hj
    simp only [groups.copies.Source.common_loop.body, en, bind_tc_ok, lift]
    refine spec_bind (vec_read more j hj) fun u hu => ?_
    have eu : u.val = (nats more.val)[j.val]! := by
      rw [hu, getElem!_pos (nats _) _ (by simpa using hj), getElem!_pos more.val _ hj]; simp [nats]
    have mem : G.val ||| u.val ∈ holding k.ρ G.val := by
      rw [F]; exact List.mem_map.2 ⟨_, eu ▸ get_mem (by simpa using hj), rfl⟩
    obtain ⟨p1, p2, p3⟩ := seed_place h3 hN (List.mem_filter.1 mem).1 (by rw [Nat.testBit_or, hG.2.1]; rfl)
    have eM : ((G ||| u) &&& (a ^^^ b)).val = (G.val ||| u.val) &&& (all k.ρ.N ^^^ 2 ^ k.i) := by rw [UScalar.val_and, UScalar.val_or, eO]
    refine spec_bind (rank_spec _ _ (by rw [eO]; exact sO) (by rw [eM, eO]; exact p1)) fun z hz => ?_
    rw [eM, eO, p2] at hz
    obtain ⟨w, w1, w2⟩ := l32 _ p3
    rw [← hz] at w1
    have lz := (List.getElem?_eq_some_iff.1 w1).1
    refine spec_bind (vec_read s.shared z lz) fun w' hw => ?_
    obtain rfl : w' = w := by rw [hw, List.getElem!_eq_getElem?_getD, w1]; rfl
    step as ⟨r', hr⟩
    refine ⟨_, rfl, ?_, by rw [hr]; simp; omega⟩
    rw [hr, bytes_append, r1, take_succ_get _ _ (by simpa using hj), ← eu, to_slice_val, w2]; simp
  · rintro it it' r en ⟨r1, r2⟩
    simp only [groups.copies.Source.common_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, by simp at r2; show r.val.length ≤ _; omega⟩
    rw [r1, List.take_of_length_le (by simp), F]
theorem root_spec' (h : Knows x i s k) (G : U32) (hG : G.val < 2 ^ k.ρ.N ∧ G.val.testBit k.i = true ∧ size G.val ≤ k.ρ.h) :
    groups.copies.Source.root x i s G ⦃ r => bytes r.val = k.root G.val ⦄ := by
  obtain ⟨nums, -⟩ := h.source.cls.three.nums
  obtain ⟨hi, hN⟩ := h.party
  unfold groups.copies.Source.root
  simp only [lift, bind_tc_ok, whole_index]
  refine spec_bind (hx_spec _ "root" (by decide) (by decide)) fun x0 h0 => spec_bind (h0.part _ (by simp)) fun x1 h1 => ?_
  refine spec_bind (named_le G) fun a ha => spec_bind (h1.part _ (by simp)) fun x2 h2 => spec_bind (one_shl i (by omega)) fun b hb => ?_
  rw [to_slice_val, to_slice_val, ha, h.source.names.1] at h2
  unfold Seeds.root
  split_ifs with c d d
  · refine spec_bind (h2.part _ (by simp)) fun x3 h3 => spec_mono (h3.secret _) fun r hr => ?_
    rw [hr, to_slice_val, h.own]; rfl
  · exact absurd (by rw [c, hb, hi]) d
  · exact absurd (UScalar.eq_of_val_eq (by rw [d, hb, hi])) c
  · refine spec_bind (common_spec h G hG) fun w ⟨w1, w2⟩ => spec_bind (h2.part _ (by simp at w2 ⊢; omega)) fun x3 h3 =>
      spec_mono (h3.secret _) fun r hr => ?_
    rw [hr, deref_val, w1]; rfl
theorem copy_spec' (h : Knows x i s k) (Z H : U32) (hZ : 1 ≤ size Z.val ∧ size Z.val ≤ m k.ρ)
    (hH : H.val < 2 ^ k.ρ.N ∧ H.val.testBit k.i = true ∧ size H.val ≤ k.ρ.h) (out : Slice SignedPoly) (ho : out.length = 15) :
    groups.copies.Source.copy x i s Z H out ⦃ good r => r.length = 15 ∧ (good = true ↔ (k.copy Z.val H.val).isSome) ∧
      ∀ y ∈ k.copy Z.val H.val, Holds 15 r.val y ⦄ := by
  have hc := h.source.cls
  unfold groups.copies.Source.copy
  refine spec_bind (root_spec' h H hH) fun root hr => ?_
  simp only [lift, bind_tc_ok, whole_index]
  refine spec_bind (hx_spec _ "copy" (by decide) (by decide)) fun x0 h0 => spec_bind (h0.part _ (by simp)) fun x1 h1 => ?_
  refine spec_bind (named_le Z) fun a ha => spec_bind (h1.part _ (by simp)) fun x2 h2 => ?_
  refine spec_bind (named_le H) fun a' ha' => spec_bind (h2.part _ (by simp)) fun x3 h3 => spec_bind (h3.part _ (by simp)) fun x4 h4 => ?_
  simp only [to_slice_val, ha, ha', hr, h.source.names.2, List.nil_append, List.cons_append] at h4
  refine spec_bind h4.stream fun d hd => spec_bind (ones_spec Z) fun c ⟨_, e7⟩ => ?_
  step as ⟨i8, e8⟩
  obtain ⟨sh, s1, s2⟩ := h.source.shapes i8.val (by omega)
  rw [show i8.val + 1 = size Z.val by omega] at s2
  have lz := (List.getElem?_eq_some_iff.1 s1).1
  step as ⟨sh', e5⟩
  obtain rfl : sh' = sh := by rw [e5]; exact (List.getElem?_eq_some_iff.1 s1).2
  refine spec_bind (class_l hc) fun l hl => spec_bind (sample_spec' hc.three s2 l hl hd out ho) ?_
  rintro ⟨good, r⟩ D
  cases good
  · exact (spec_ok _).2 D
  · simp only [groups.copies.Source.draws, if_true, bind_tc_ok]
    exact (spec_ok _).2 D
end Refine.RimeEarned.Groups
