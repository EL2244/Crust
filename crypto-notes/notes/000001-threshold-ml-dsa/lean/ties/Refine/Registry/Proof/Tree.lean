import Aggregate.Outer.Proof.Opening.Defs
import Refine.Registry.Proof.Code
import Refine.Registry.Proof.Hash
import Refine.Registry.Proof.Rows
open Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.Mod Aggregate.Iop.Mod.Fidelity

/-! # The tree -/

noncomputable section
namespace Refine.Registry
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset aggregate_registry Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Mod Aggregate.Iop.Mod.Fidelity.End Rust
open Aggregate.Iop.Inner (prime gen regPoint powExp np)
open _root_.Aggregate Aggregate.Built

/-! ## The model's digests -/

/-- The digest of node i of a tree with the steps rest below it. -/
def dig (T : Built.Tree) (rest : List ℕ) (i : ℕ) : List K :=
  Built.hashed limbs T.salt 1 (dom T rest) (node limbs T rest i)

theorem dig_nil (T : Built.Tree) (i : ℕ) :
    dig T [] i = Built.hashed limbs T.salt 1 (doms.regLeaf T.x.pins.n) (leaf T i) := by
  simp [dig, dom, node]

theorem dig_cons (T : Built.Tree) (a : ℕ) (rest : List ℕ) (i : ℕ) :
    dig T (a :: rest) i = Built.hashed limbs T.salt 1 (doms.regNode T.x.pins.n)
      ((List.range (2 ^ a)).flatMap fun j => dig T rest (2 ^ a * i + j)) := by
  simp [dig, dom, node]

/-- The index at height h of place s of coset k, where a run of 2^r leaves shares a coset. -/
def gIdx (r h k s : ℕ) : ℕ := (s / 2 ^ (r - h) * 512 + k) * 2 ^ (r - h) + s % 2 ^ (r - h)

theorem gIdx_four (r h k s j : ℕ) (hr : h + 2 ≤ r) (hj : j < 4) :
    gIdx r h k (4 * s + j) = 4 * gIdx r (h + 2) k s + j := by
  unfold gIdx
  obtain ⟨d, hd⟩ : ∃ d, r - h = d + 2 := ⟨r - h - 2, by omega⟩
  rw [hd, show r - (h + 2) = d by omega, pow_add]
  have hM : 0 < 2 ^ d := pow_pos two_pos d
  have hs := Nat.div_add_mod s (2 ^ d)
  have ht := Nat.mod_lt s hM
  generalize s / 2 ^ d = q at hs ⊢
  generalize s % 2 ^ d = t at hs ht ⊢
  subst hs
  have e : 4 * (2 ^ d * q + t) + j = (4 * t + j) + 2 ^ d * 2 ^ 2 * q := by ring
  have h4 : 4 * t + j < 2 ^ d * 2 ^ 2 := by norm_num; omega
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h4, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt h4]
  norm_num
  ring

/-- Place s of coset k at height 6 in runs of run places, and back. -/
theorem place_idx (run k s : ℕ) (hr : 0 < run) (hk : k < 512) :
    ((s / run * 512 + k) * run + s % run) / run % 512 = k ∧
      ((s / run * 512 + k) * run + s % run) / (512 * run) * run + ((s / run * 512 + k) * run + s % run) % run = s := by
  have hm := Nat.mod_lt s hr
  have e1 : ((s / run * 512 + k) * run + s % run) / run = s / run * 512 + k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hm, Nat.zero_add]
  have e2 : ((s / run * 512 + k) * run + s % run) % run = s % run := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
  refine ⟨by rw [e1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk], ?_⟩
  rw [Nat.mul_comm 512 run, ← Nat.div_div_eq_div_mul, e1, e2, Nat.add_comm (s / run * 512), Nat.add_mul_div_right _ _ (by norm_num),
    Nat.div_eq_of_lt hk, Nat.zero_add, Nat.div_add_mod']

theorem place_inv (run J : ℕ) (hr : 0 < run) :
    let s := J / (512 * run) * run + J % run
    (s / run * 512 + J / run % 512) * run + s % run = J := by
  intro s
  have hm := Nat.mod_lt J hr
  have e1 : s / run = J / (512 * run) := by
    show (J / (512 * run) * run + J % run) / run = _
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hm, Nat.zero_add]
  have e2 : s % run = J % run := by
    show (J / (512 * run) * run + J % run) % run = _
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
  rw [e1, e2, Nat.mul_comm 512 run, ← Nat.div_div_eq_div_mul, Nat.div_add_mod', Nat.div_add_mod']

/-! ## Hashing -/

theorem hash_words (ws : Slice U64) (domain : U64) (salt : Array U64 7#usize) (h1 : ws.length < 2 ^ 24)
    (h2 : domain.val < 2 ^ 24) (h3 : domain.val ≠ 0x29) :
    hash.hash ws domain 1#u64 salt ⦃ d => words d.val = Built.hashed limbs (saltOf salt) 1 domain.val (words ws.val) ⦄ :=
  hashes ws domain 1#u64 salt h1 h2 h3 (by decide)

theorem joined_spec (digests : Slice (Array U64 7#usize)) (start count : Usize)
    (h : start.val + count.val ≤ digests.length) (hc : 7 * count.val ≤ 2 ^ 20) :
    tree.joined digests start count ⦃ v => v.val = ((digests.val.drop start.val).take count.val).flatMap (·.val) ⦄ := by
  have hmax : 2 ^ 20 < Usize.max := by scalar_tac
  unfold tree.joined
  step as ⟨c7, hc7⟩
  step as ⟨e, he⟩
  unfold tree.joined_loop
  refine index_loop _ (fun i (v : alloc.vec.Vec U64) => start.val ≤ i ∧
    v.val = ((digests.val.drop start.val).take (i - start.val)).flatMap (·.val)) _ _ _ _ (by omega) (by simp) ?_ ?_
  · rintro i it it' v hi en ⟨hs, hI⟩
    unfold tree.joined_loop.body
    simp only [en, bind_tc_ok]
    have hl : i.val < digests.length := by omega
    step with Slice.index_usize_spec digests i hl as ⟨a, ha⟩
    step as ⟨sl, hsl⟩
    have len : (((digests.val.drop start.val).take (i.val - start.val)).flatMap (·.val)).length = 7 * (i.val - start.val) := by
      have h7 : ∀ x : Array U64 7#usize, x.val.length = 7 := fun x => by simp
      rw [List.length_flatMap, List.map_congr_left (fun x _ => h7 x), List.map_const', List.sum_replicate, List.length_take,
        List.length_drop, smul_eq_mul]
      have e : digests.length = digests.val.length := rfl
      rw [Nat.min_eq_left (by omega), Nat.mul_comm]
    step with extend_spec' core.clone.CloneU64 (fun _ => rfl) v sl (by rw [hI, len, hsl]; simp; omega) as ⟨w, hw⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [hw, hI, show i.val + 1 - start.val = (i.val - start.val) + 1 by omega, List.take_add_one, List.flatMap_append]
    congr 1
    rw [List.getElem?_drop, Nat.add_sub_cancel' hs, List.getElem?_eq_getElem hl]
    subst hsl ha
    simp
  · rintro it it' v en ⟨_, hI⟩
    unfold tree.joined_loop.body
    simp only [en, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [hI, he, Nat.add_sub_cancel_left]

theorem words_append (a b : List U64) : words (a ++ b) = words a ++ words b := List.map_append

theorem words_block (below : List (Array U64 7#usize)) (a : ℕ) (D : ℕ → List K)
    (hD : ∀ j < below.length, words below[j]!.val = D j) : ∀ c, a + c ≤ below.length →
    words (((below.drop a).take c).flatMap (·.val)) = (List.range c).flatMap fun j => D (a + j)
  | 0, _ => by simp [words]
  | c + 1, h => by
    have hl : a + c < below.length := by omega
    rw [List.take_add_one, List.flatMap_append, words_append, words_block below a D hD c (by omega), List.range_succ,
      List.flatMap_append, List.getElem?_drop, List.getElem?_eq_getElem hl]
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [← hD _ hl, getElem!_pos below _ hl]

theorem above_spec (below : Slice (Array U64 7#usize)) (arity : Usize) (domain : U64) (salt : Array U64 7#usize)
    (m : ℕ) (D : ℕ → List K) (hl : below.length = arity.val * m) (ha : 0 < arity.val ∧ arity.val ≤ 4)
    (hm : below.length ≤ 2 ^ 16) (hd : domain.val < 2 ^ 24) (hd' : domain.val ≠ 0x29)
    (hD : ∀ j < below.length, words below.val[j]!.val = D j) :
    tree.above below arity domain salt ⦃ out => out.val.length = m ∧ ∀ i < m, words out.val[i]!.val =
      Built.hashed limbs (saltOf salt) 1 domain.val ((List.range arity.val).flatMap fun j => D (arity.val * i + j)) ⦄ := by
  have hmax : 2 ^ 20 < Usize.max := by scalar_tac
  have hm' : m ≤ below.length := by rw [hl]; exact Nat.le_mul_of_pos_left m ha.1
  unfold tree.above
  step as ⟨i1, hi1⟩
  step as ⟨i3, hi3⟩
  have e3 : i3.val = m := by rw [hi3, Slice.len_val, hl, Nat.mul_div_cancel_left _ ha.1]
  unfold tree.above_loop
  refine index_loop _ (fun i (out : alloc.vec.Vec (Array U64 7#usize)) => out.val.length = i ∧ ∀ i' < i,
    words out.val[i']!.val = Built.hashed limbs (saltOf salt) 1 domain.val
      ((List.range arity.val).flatMap fun j => D (arity.val * i' + j))) _ _ _ _ (Nat.zero_le _) (by simp) ?_ ?_
  · rintro i it it' out hi en ⟨h1, h2⟩
    unfold tree.above_loop.body
    simp only [en, bind_tc_ok]
    have hi' : i.val < m := by omega
    have hb : arity.val * i.val + arity.val ≤ below.length := by
      rw [hl, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi'
    step as ⟨i1, hi1⟩
    step with joined_spec below i1 arity (by omega) (by omega) as ⟨v, hv⟩
    have len : (alloc.vec.Vec.deref v).length = 7 * arity.val := by
      have h7 : ∀ x : Array U64 7#usize, x.val.length = 7 := fun x => by simp
      simp only [Slice.length, deref_val]
      rw [hv, List.length_flatMap, List.map_congr_left (fun x _ => h7 x), List.map_const', List.sum_replicate, List.length_take,
        List.length_drop, smul_eq_mul, Nat.min_eq_left (by rw [hi1]; simp only [Slice.length] at hb; omega), Nat.mul_comm]
    step with hash_words _ domain salt (by rw [len]; omega) hd hd' as ⟨a, ha'⟩
    step with alloc.vec.Vec.push_spec out a (by omega) as ⟨o1, ho1⟩
    refine ⟨_, rfl, by rw [ho1, List.length_append, h1]; rfl, fun i' hi'' => ?_⟩
    rw [ho1]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi'' with lt | rfl
    · rw [getElem!_pos _ _ (by simp [h1]; omega), List.getElem_append_left (by omega), ← getElem!_pos, h2 i' lt]
    · rw [getElem!_pos _ _ (by simp [h1]), List.getElem_append_right (by omega)]
      simp only [h1, Nat.sub_self, List.getElem_cons_zero]
      rw [ha', deref_val, hv, hi1, words_block below.val (arity.val * i.val) D hD arity.val (by simp only [Slice.length] at hb; omega)]
  · rintro it it' out en ⟨h1, h2⟩
    unfold tree.above_loop.body
    simp only [en, bind_tc_ok]
    exact ⟨_, rfl, by rw [h1, e3], fun i hi => h2 i (by omega)⟩

theorem above_by_fours_spec (level : alloc.vec.Vec (Array U64 7#usize)) (steps : Usize) (domain : U64)
    (salt : Array U64 7#usize) (m : ℕ) (D : ℕ → ℕ → List K) (hl : level.val.length = 4 ^ steps.val * m)
    (hm : level.val.length ≤ 2 ^ 16) (hd : domain.val < 2 ^ 24) (hd' : domain.val ≠ 0x29)
    (h0 : ∀ j < level.val.length, words level.val[j]!.val = D 0 j)
    (hs : ∀ t < steps.val, ∀ i, D (t + 1) i = Built.hashed limbs (saltOf salt) 1 domain.val ((List.range 4).flatMap fun j => D t (4 * i + j))) :
    tree.above_by_fours level steps domain salt ⦃ out => out.val.length = m ∧ ∀ i < m, words out.val[i]!.val = D steps.val i ⦄ := by
  unfold tree.above_by_fours tree.above_by_fours_loop
  refine index_loop _ (fun t (lvl : alloc.vec.Vec (Array U64 7#usize)) => lvl.val.length = 4 ^ (steps.val - t) * m ∧
    ∀ j < lvl.val.length, words lvl.val[j]!.val = D t j) _ _ _ _ (Nat.zero_le _) ⟨by simpa using hl, h0⟩ ?_ ?_
  · rintro t it it' lvl ht en ⟨h1, h2⟩
    unfold tree.above_by_fours_loop.body
    simp only [en, bind_tc_ok]
    have e : steps.val - t.val = (steps.val - (t.val + 1)) + 1 := by omega
    have hle : 4 ^ (steps.val - t.val) * m ≤ 4 ^ steps.val * m :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    step with above_spec (alloc.vec.Vec.deref lvl) 4#usize domain salt (4 ^ (steps.val - (t.val + 1)) * m) (D t.val)
      (by simp only [Slice.length, deref_val]; rw [h1, e, pow_succ, show (4#usize).val = 4 from rfl]; ring) (by simp) (by simp only [Slice.length, deref_val]; omega)
      hd hd' (by simp only [Slice.length, deref_val]; exact h2) as ⟨o, ho1, ho2⟩
    refine ⟨_, rfl, ho1, fun j hj => ?_⟩
    rw [ho2 j (by omega), hs t.val ht]
  · rintro it it' lvl en ⟨h1, h2⟩
    unfold tree.above_by_fours_loop.body
    simp only [en, bind_tc_ok]
    exact ⟨_, rfl, by rw [h1]; simp, fun i hi => h2 i (by rw [h1]; simpa using hi)⟩

/-! ## Columns and leaves -/

/-- The leaf of the model for rows R. -/
abbrev leafOf (R : ℕ → ℕ → ℕ → ℕ → ℤ) : Mod.InnerStmt := ⟨R, ∅, fun _ => [], 0⟩

/-- The columns at coset k are the values of half 0, then those of half 1. -/
def ColsOk (n k : ℕ) (R : ℕ → ℕ → ℕ → ℕ → ℤ) (cols : List Column) : Prop :=
  cols.length = 436 + 2 * np n ∧ (∀ i < 292 + np n, Values 0 k cols[i]! fun z => Mod.leafVal Mod.pinned (leafOf R) n 0 z i) ∧
    ∀ i < 144 + np n, Values 1 k cols[292 + np n + i]! fun z => Mod.leafVal Mod.pinned (leafOf R) n 1 z i

theorem getElem!_app_left {α : Type} [Inhabited α] (l1 l2 : List α) (i : ℕ) (h : i < l1.length) :
    (l1 ++ l2)[i]! = l1[i]! := by
  rw [getElem!_pos (l1 ++ l2) i (by simp; omega), getElem!_pos l1 i h, List.getElem_append_left h]

theorem getElem!_app_right {α : Type} [Inhabited α] (l1 l2 : List α) (i : ℕ) (h : l1.length ≤ i) (h' : i < l1.length + l2.length) :
    (l1 ++ l2)[i]! = l2[i - l1.length]! := by
  rw [getElem!_pos (l1 ++ l2) i (by simp; omega), getElem!_pos l2 (i - l1.length) (by omega), List.getElem_append_right h]

theorem Values.congr {π : Fin 2} {k : ℕ} {c : Column} {f g : ZMod (prime π) → ZMod (prime π)} (h : Values π k c f)
    (e : ∀ z, f z = g z) : Values π k c g := ⟨h.1, fun y hy => by rw [h.2 y hy, e]⟩

theorem columns_spec (v : rows.Rows) (n k : Usize) (R : ℕ → ℕ → ℕ → ℕ → ℤ) (hn : n.val = 8 ∨ n.val = 10 ∨ n.val = 12)
    (hk : k.val < 512) (hR : HoldsRows (2 ^ n.val) v R) :
    tree.columns v n k ⦃ cols => ColsOk n.val k.val R cols.val ⦄ := by
  obtain ⟨⟨lk, lf, ls⟩, hK, hF, hS⟩ := hR
  have hnp : np n.val ≤ 140 := by rcases hn with e | e | e <;> rw [e] <;> decide
  have hn7 : 7 ≤ n.val ∧ n.val ≤ 12 := by omega
  have m36 : rows.MATRIX_ROWS.val = 36 := by unfold rows.MATRIX_ROWS; rfl
  have k37 : rows.KEY_ROWS.val = 37 := by unfold rows.KEY_ROWS; rfl
  have g0 : code.G0.val = gen 0 := by unfold code.G0; rfl
  have g1 : code.G1.val = gen 1 := by unfold code.G1; rfl
  have pts : code.POINTS.val = 8192 := by unfold code.POINTS; rfl
  have hn64 : n.val < 64 := by omega
  have hn64' : n.val < 32 := by omega
  have hnb : n.val < System.Platform.numBits := by have := System.Platform.numBits_eq; omega
  unfold tree.columns
  step as ⟨i, hi⟩
  have ei : i.val = 64 * 2 ^ n.val := by
    rw [hi, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    rcases hn with e | e | e <;> rw [e] <;> scalar_tac
  step as ⟨blocks, hb⟩
  have eb : 8192 * blocks.val = 64 * 2 ^ n.val := by
    rw [hb, ei, pts]; rcases hn with e | e | e <;> rw [e] <;> norm_num
  step with coset_spec 0 8380417#u64 code.G0 k rfl g0 hk as ⟨c0, hc0⟩
  step with coset_spec 1 8257537#u64 code.G1 k rfl g1 hk as ⟨c1, hc1⟩
  refine spec_bind (push_columns_spec 0 8380417#u64 rfl hc0 (alloc.vec.Vec.new _) (by simp) (alloc.vec.Vec.deref v.first)
    rows.MATRIX_ROWS blocks n.val hn7 eb (by omega) (by simp only [deref_val]; rw [lf, m36])
   ) ?_
  rintro o0 ⟨new0, e0, l0, v0⟩
  refine spec_bind (push_powers_spec 0 8380417#u64 rfl hc0 o0 (by rw [e0]; simp [alloc.vec.Vec.new, l0, m36]) n (by omega)) ?_
  rintro o1 ⟨new1, e1, l1, v1⟩
  refine spec_bind (push_columns_spec 0 8380417#u64 rfl hc0 o1 (by rw [e1, e0]; simp [alloc.vec.Vec.new, l0, l1, m36]; omega) (alloc.vec.Vec.deref v.keys)
    rows.KEY_ROWS blocks n.val hn7 eb (by omega) (by simp only [deref_val]; rw [lk, k37])
   ) ?_
  rintro o2 ⟨new2, e2, l2, v2⟩
  refine spec_bind (push_columns_spec 1 8257537#u64 rfl hc1 o2 (by rw [e2, e1, e0]; simp [alloc.vec.Vec.new, l0, l1, l2, m36, k37]; omega)
    (alloc.vec.Vec.deref v.second) rows.MATRIX_ROWS blocks n.val hn7 eb (by omega)
    (by simp only [deref_val]; rw [ls, m36])) ?_
  rintro o3 ⟨new3, e3, l3, v3⟩
  refine spec_mono (push_powers_spec 1 8257537#u64 rfl hc1 o3 (by rw [e3, e2, e1, e0]; simp [alloc.vec.Vec.new, l0, l1, l2, l3, m36, k37]; omega) n
    (by omega)) ?_
  rintro o4 ⟨new4, e4, l4, v4⟩
  rw [m36] at l0 v0 l3 v3
  rw [k37] at l2 v2
  simp only [deref_val] at v0 v2 v3
  have ecols : o4.val = new0 ++ (new1 ++ (new2 ++ (new3 ++ new4))) := by
    rw [e4, e3, e2, e1, e0]; simp [alloc.vec.Vec.new]
  have tot : (new1 ++ (new2 ++ (new3 ++ new4))).length = np n.val + 148 + 144 + np n.val := by simp [l1, l2, l3, l4]; omega
  have tot2 : (new2 ++ (new3 ++ new4)).length = 148 + 144 + np n.val := by simp [l2, l3, l4]; omega
  have tot3 : (new3 ++ new4).length = 144 + np n.val := by simp [l3, l4]
  refine ⟨by rw [ecols]; simp [l0, l1, l2, l3, l4]; omega, fun i hi' => ?_, fun i hi' => ?_⟩
  · rw [ecols]
    by_cases a0 : i < 144
    · rw [getElem!_app_left new0 _ i (by omega)]
      refine (v0 i (by omega)).congr fun z => ?_
      simp only [Mod.leafVal, show Mod.pinned.cols = 144 from rfl, if_pos a0, keyCol]
      refine sum_congr rfl fun a ha => sum_congr rfl fun l hl => ?_
      rw [mem_range] at ha hl
      rw [hF a ha (i / 4) (by omega) (64 * (i % 4) + l) (by omega)]
      rfl
    rw [getElem!_app_right new0 _ i (by omega) (by rw [tot]; omega), l0]
    by_cases a1 : i < 144 + np n.val
    · rw [getElem!_app_left new1 _ (i - 4 * 36) (by omega)]
      refine (v1 (i - 144) (by omega)).congr fun z => ?_
      simp only [Mod.leafVal, show Mod.pinned.cols = 144 from rfl, if_neg a0, if_pos a1]
    rw [getElem!_app_right new1 _ (i - 4 * 36) (by omega) (by rw [tot2]; omega), l1,
      getElem!_app_left new2 _ (i - 4 * 36 - np n.val) (by omega)]
    refine (v2 (i - 144 - np n.val) (by omega)).congr fun z => ?_
    simp only [Mod.leafVal, show Mod.pinned.cols = 144 from rfl, if_neg a0, if_neg a1, keyCol]
    refine sum_congr rfl fun a ha => sum_congr rfl fun l hl => ?_
    rw [mem_range] at ha hl
    rw [hK a ha ((i - 144 - np n.val) / 4) (by omega) (64 * ((i - 144 - np n.val) % 4) + l) (by omega)]
    rfl
  · rw [ecols, getElem!_app_right new0 _ _ (by omega) (by rw [tot]; omega), l0,
      getElem!_app_right new1 _ _ (by omega) (by rw [tot2]; omega), l1,
      getElem!_app_right new2 _ _ (by omega) (by rw [tot3]; omega), l2,
      show 292 + np n.val + i - 4 * 36 - np n.val - 4 * 37 = i by omega]
    by_cases a0 : i < 144
    · rw [getElem!_app_left new3 _ i (by omega)]
      refine (v3 i (by omega)).congr fun z => ?_
      simp only [Mod.leafVal, show Mod.pinned.cols = 144 from rfl, if_pos a0, keyCol]
      refine sum_congr rfl fun a ha => sum_congr rfl fun l hl => ?_
      rw [mem_range] at ha hl
      rw [hS a ha (i / 4) (by omega) (64 * (i % 4) + l) (by omega)]
      rfl
    · rw [getElem!_app_right new3 _ i (by omega) (by rw [l3, l4]; omega), l3]
      refine (v4 (i - 144) (by omega)).congr fun z => ?_
      simp only [Mod.leafVal, show Mod.pinned.cols = 144 from rfl, if_neg a0, if_pos (show i < 144 + np n.val by omega)]

theorem wordOf_word' (x : ℕ) : wordOf β x = Fields.word x := by
  rw [wordOf, Fields.word, ← Fin.sum_univ_eq_sum_range (fun k => if x.testBit k then Circuit.xK ^ k else 0) 64]
  exact sum_congr rfl fun z _ => by rw [β_apply]

theorem np_even (n : ℕ) : np n % 2 = 0 := by unfold np; omega

/-- The place of leaf gIdx r 0 k y is (k, y). -/
theorem gIdx_leaf (r k y : ℕ) (hk : k < 512) :
    (gIdx r 0 k y / 2 ^ r % 512, gIdx r 0 k y / 2 ^ (9 + r) * 2 ^ r + gIdx r 0 k y % 2 ^ r) = (k, y) := by
  unfold gIdx
  simp only [Nat.sub_zero]
  have hM : 0 < 2 ^ r := pow_pos two_pos r
  have hm := Nat.mod_lt y hM
  have e1 : ((y / 2 ^ r * 512 + k) * 2 ^ r + y % 2 ^ r) / 2 ^ r = y / 2 ^ r * 512 + k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hm, Nat.zero_add]
  have e2 : ((y / 2 ^ r * 512 + k) * 2 ^ r + y % 2 ^ r) % 2 ^ r = y % 2 ^ r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
  rw [pow_add, Nat.mul_comm (2 ^ 9), ← Nat.div_div_eq_div_mul, e1, e2]
  refine Prod.ext (by simp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]) ?_
  simp only
  rw [Nat.add_comm (y / 2 ^ r * 512)]
  show (k + y / 2 ^ r * 512) / 512 * 2 ^ r + y % 2 ^ r = y
  rw [Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt hk, Nat.zero_add, Nat.div_add_mod']

/-- Word w of a leaf as the code packs it. -/
def codeWord (cols : List Column) (y w : ℕ) : ℕ := cols[2 * w]!.val[y]!.val + 2 ^ 32 * cols[2 * w + 1]!.val[y]!.val

theorem leaf_words (T : Built.Tree) (cols : List Column) (k y : ℕ) (hk : k < 512) (hy : y < 8192)
    (h : ColsOk T.x.pins.n k T.rows cols) :
    (List.range (218 + np T.x.pins.n)).map (fun w => Fields.word (codeWord cols y w)) =
      leaf T (gIdx (13 - T.x.pins.capLog) 0 k y) := by
  obtain ⟨hl, h0, h1⟩ := h
  have he := np_even T.x.pins.n
  unfold End.leaf
  simp only
  rw [gIdx_leaf _ _ _ hk, show 218 + np T.x.pins.n = (292 + np T.x.pins.n) / 2 + (144 + np T.x.pins.n) / 2 by omega,
    List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun w hw => ?_
    rw [List.mem_range] at hw
    have c0 := (h0 (2 * w) (by omega)).2 y hy
    have c1 := (h0 (2 * w + 1) (by omega)).2 y hy
    simp only [Mod.leafItem, if_true, show Mod.pinned.cols = 144 from rfl,
      if_pos (show 2 * w < 148 + 144 + np T.x.pins.n by omega), wordOf_word', codeWord, c0, c1]
  · refine List.map_congr_left fun w hw => ?_
    rw [List.mem_range] at hw
    have c0 := (h1 (2 * w) (by omega)).2 y hy
    have c1 := (h1 (2 * w + 1) (by omega)).2 y hy
    rw [show 292 + np T.x.pins.n + 2 * w = 2 * ((292 + np T.x.pins.n) / 2 + w) by omega] at c0
    rw [show 292 + np T.x.pins.n + (2 * w + 1) = 2 * ((292 + np T.x.pins.n) / 2 + w) + 1 by omega] at c1
    simp only [Function.comp, Mod.leafItem, show ((1 : Fin 2) = 0) = False from by decide, if_false, show Mod.pinned.cols = 144 from rfl,
      if_pos (show 2 * w < 144 + np T.x.pins.n by omega), wordOf_word', codeWord, c0, c1]

theorem from_u32 (x : U32) : lift (core.convert.num.FromU64U32.from x) ⦃ y => y.val = x.val ⦄ := by
  refine (spec_ok _).2 ?_
  simp only [core.convert.num.FromU64U32.from]
  show (x.bv.setWidth 64).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (x.bv.isLt.trans_le (by decide))]

theorem leaf_spec (T : Built.Tree) (hn : T.x.pins.n = 8 ∨ T.x.pins.n = 10 ∨ T.x.pins.n = 12)
    (_hc : T.x.pins.capLog = 4 ∨ T.x.pins.capLog = 5) (cols : Slice Column) (k y : Usize) (hk : k.val < 512)
    (hy : y.val < 8192) (h : ColsOk T.x.pins.n k.val T.rows cols.val) :
    tree.leaf cols y ⦃ w => w.val.length = 218 + np T.x.pins.n ∧
      words w.val = leaf T (gIdx (13 - T.x.pins.capLog) 0 k.val y.val) ⦄ := by
  have hmax : 2 ^ 20 < Usize.max := by scalar_tac
  have hnp : np T.x.pins.n ≤ 140 := by rcases hn with e | e | e <;> rw [e] <;> decide
  obtain ⟨hl, h0, h1⟩ := h
  have vlen : ∀ i < 436 + 2 * np T.x.pins.n, cols.val[i]!.val.length = 8192 := by
    intro i hi
    by_cases c : i < 292 + np T.x.pins.n
    · exact (h0 i c).1
    · have := (h1 (i - (292 + np T.x.pins.n)) (by omega)).1
      rwa [show 292 + np T.x.pins.n + (i - (292 + np T.x.pins.n)) = i by omega] at this
  have vidx : ∀ (v : alloc.vec.Vec U32) (i : Usize), i.val < v.val.length →
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i = ok v.val[i.val]! := by
    intro v i hi
    obtain ⟨x, e, hx⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i hi)
    rw [alloc.vec.Vec.index_slice_index, e, hx, getElem!_pos]
  unfold tree.leaf
  step as ⟨i1, hi1⟩
  step as ⟨i3, hi3⟩
  have e3 : i3.val = 218 + np T.x.pins.n := by rw [hi3, Slice.len_val]; simp only [Slice.length] at hl ⊢; omega
  unfold tree.leaf_loop
  refine index_loop _ (fun w (ws : alloc.vec.Vec U64) => ws.val.length = w ∧
    ∀ w' < w, (ws.val[w']!).val = codeWord cols.val y.val w') _ _ _ _ (Nat.zero_le _) (by simp) ?_ ?_
  · rintro w it it' ws hw en ⟨e1, e2⟩
    unfold tree.leaf_loop.body
    simp only [en, bind_tc_ok]
    have hw' : w.val < 218 + np T.x.pins.n := by omega
    have l0 := vlen (2 * w.val) (by omega)
    have l1 := vlen (2 * w.val + 1) (by omega)
    step as ⟨a, ha⟩
    have ba : a.val < cols.val.length := by omega
    step with Slice.index_usize_spec cols a (by simp only [Slice.length]; omega) as ⟨v, hv⟩
    have lv : y.val < v.val.length := by rw [hv, ← getElem!_pos cols.val a.val ba, ha, l0]; exact hy
    step with alloc.vec.Vec.index_usize_spec v y lv as ⟨u0, hu0⟩
    step with from_u32 u0 as ⟨c0, hc0⟩
    step as ⟨b, hb⟩
    step as ⟨b1, hb1⟩
    have bb : b1.val < cols.val.length := by omega
    step with Slice.index_usize_spec cols b1 (by simp only [Slice.length]; omega) as ⟨v1, hv1⟩
    have lv1 : y.val < v1.val.length := by rw [hv1, ← getElem!_pos cols.val b1.val bb, hb1, hb, l1]; exact hy
    step with alloc.vec.Vec.index_usize_spec v1 y lv1 as ⟨u1, hu1⟩
    have x1 : u1.val < 2 ^ 32 := u1.hBounds
    have x0 : u0.val < 2 ^ 32 := u0.hBounds
    step with from_u32 u1 as ⟨c1, hc1⟩
    step as ⟨c2, hc2⟩
    have ec2 : c2.val = c1.val * 2 ^ 32 := by
      rw [hc2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      have : c1.val * 2 ^ 32 < 2 ^ 64 := by omega
      scalar_tac
    step as ⟨c3, hc3⟩
    step with alloc.vec.Vec.push_spec ws c3 (by omega) as ⟨ws1, hws⟩
    refine ⟨_, rfl, by rw [hws, List.length_append, e1]; rfl, fun w' hw'' => ?_⟩
    rw [hws]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hw'' with lt | rfl
    · rw [getElem!_pos _ _ (by simp [e1]; omega), List.getElem_append_left (by omega), ← getElem!_pos, e2 w' lt]
    · rw [getElem!_pos _ _ (by simp [e1]), List.getElem_append_right (by omega)]
      simp only [e1, Nat.sub_self, List.getElem_cons_zero]
      have g0 : cols.val[2 * w.val]!.val[y.val]! = u0 := by
        rw [← ha]; subst hu0 hv; simp [getElem!_pos, ba, lv]
      have g1 : cols.val[2 * w.val + 1]!.val[y.val]! = u1 := by
        rw [show 2 * w.val + 1 = b1.val by omega]; subst hu1 hv1; simp [getElem!_pos, bb, lv1]
      rw [hc3, ec2, hc1, hc0, codeWord, g0, g1]
      ring
  · rintro it it' ws en ⟨e1, e2⟩
    unfold tree.leaf_loop.body
    simp only [en, bind_tc_ok]
    refine ⟨_, rfl, by rw [e1, e3], ?_⟩
    rw [← leaf_words T cols.val k.val y.val hk hy ⟨hl, h0, h1⟩]
    refine List.ext_getElem (by simp [words, e1, e3]) fun j ha hb => ?_
    simp only [words, List.getElem_map, List.getElem_range]
    rw [← getElem!_pos, e2 j (by simp [words] at ha; omega)]

theorem leaves_spec (T : Built.Tree) (salt : Array U64 7#usize) (hs : T.salt = saltOf salt)
    (hn : T.x.pins.n = 8 ∨ T.x.pins.n = 10 ∨ T.x.pins.n = 12) (hc : T.x.pins.capLog = 4 ∨ T.x.pins.capLog = 5)
    (cols : Slice Column) (k : Usize) (hk : k.val < 512) (domain : U64) (hd : domain.val = doms.regLeaf T.x.pins.n)
    (h : ColsOk T.x.pins.n k.val T.rows cols.val) :
    tree.leaves cols domain salt ⦃ out => out.val.length = 8192 ∧
      ∀ y < 8192, words out.val[y]!.val = dig T [] (gIdx (13 - T.x.pins.capLog) 0 k.val y) ⦄ := by
  have hmax : 2 ^ 20 < Usize.max := by scalar_tac
  have hnp : np T.x.pins.n ≤ 140 := by rcases hn with e | e | e <;> rw [e] <;> decide
  have hd1 : domain.val < 2 ^ 24 ∧ domain.val ≠ 0x29 := by
    rw [hd]; rcases hn with e | e | e <;> rw [e] <;> decide
  unfold tree.leaves
  simp only [global_simps]
  unfold tree.leaves_loop
  refine index_loop _ (fun y (out : alloc.vec.Vec (Array U64 7#usize)) => out.val.length = y ∧
    ∀ y' < y, words out.val[y']!.val = dig T [] (gIdx (13 - T.x.pins.capLog) 0 k.val y')) _ _ _ _ (Nat.zero_le _) (by simp) ?_ ?_
  · rintro y it it' out hy en ⟨e1, e2⟩
    unfold tree.leaves_loop.body
    simp only [en, bind_tc_ok]
    have hy' : y.val < 8192 := hy
    step with leaf_spec T hn hc cols k y hk hy' h as ⟨v, hv1, hv2⟩
    step with hash_words (alloc.vec.Vec.deref v) domain salt (by simp only [Slice.length, deref_val]; omega) hd1.1 hd1.2 as ⟨a, ha⟩
    step with alloc.vec.Vec.push_spec out a (by omega) as ⟨o1, ho1⟩
    refine ⟨_, rfl, by rw [ho1, List.length_append, e1]; rfl, fun y' hy'' => ?_⟩
    rw [ho1]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hy'' with lt | rfl
    · rw [getElem!_pos _ _ (by simp [e1]; omega), List.getElem_append_left (by omega), ← getElem!_pos, e2 y' lt]
    · rw [getElem!_pos _ _ (by simp [e1]), List.getElem_append_right (by omega)]
      simp only [e1, Nat.sub_self, List.getElem_cons_zero]
      rw [ha, deref_val, hv2, dig_nil, hs, hd]
  · rintro it it' out en ⟨e1, e2⟩
    unfold tree.leaves_loop.body
    simp only [en, bind_tc_ok]
    exact ⟨_, rfl, e1, fun y hy => e2 y hy⟩

/-! ## Placing and the whole tree -/

theorem place_spec (level nodes : Slice (Array U64 7#usize)) (run k : Usize) (hl : level.length = 2 ^ 16)
    (hn : nodes.length = 128) (hr : run.val = 4 ∨ run.val = 8) (hk : k.val < 512) :
    tree.place level nodes run k ⦃ out => out.length = 2 ^ 16 ∧ ∀ J < 2 ^ 16, out.val[J]! =
      if J / run.val % 512 = k.val then nodes.val[J / (512 * run.val) * run.val + J % run.val]! else level.val[J]! ⦄ := by
  have hr0 : 0 < run.val := by omega
  have hs128 : ∀ J < 2 ^ 16, J / (512 * run.val) * run.val + J % run.val < 128 := by
    intro J hJ; rcases hr with h | h <;> rw [h] <;> omega
  have hidx : ∀ s < 128, (s / run.val * 512 + k.val) * run.val + s % run.val < 2 ^ 16 := by
    intro s hs; rcases hr with h | h <;> rw [h] <;> omega
  unfold tree.place tree.place_loop
  refine index_loop _ (fun s (lvl : Slice (Array U64 7#usize)) => lvl.length = 2 ^ 16 ∧ ∀ J < 2 ^ 16, lvl.val[J]! =
    if J / run.val % 512 = k.val ∧ J / (512 * run.val) * run.val + J % run.val < s
    then nodes.val[J / (512 * run.val) * run.val + J % run.val]! else level.val[J]!) _ _ _ _ (Nat.zero_le _)
    ⟨hl, fun J _ => by simp⟩ ?_ ?_
  · rintro s it it' lvl hs en ⟨h1, h2⟩
    unfold tree.place_loop.body
    simp only [en, bind_tc_ok]
    have hs' : s.val < 128 := hs
    have hmax : 2 ^ 20 < Usize.max := by scalar_tac
    step with Slice.index_usize_spec nodes s (by rw [hn]; exact hs') as ⟨a, ha⟩
    step as ⟨i, hi⟩
    have hi' : i.val ≤ 128 := by rw [hi]; exact (Nat.div_le_self _ _).trans (by omega)
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have e5 : i3.val + i4.val = (s.val / run.val * 512 + k.val) * run.val + s.val % run.val := by
      rw [hi3, hi2, hi1, hi, hi4]
    have h5 := hidx s.val hs'
    step as ⟨i5, hi5⟩
    step with Slice.update_spec lvl i5 a (by rw [h1]; omega) as ⟨s1, hs1⟩
    obtain ⟨p1, p2⟩ := place_idx run.val k.val s.val hr0 hk
    refine ⟨_, rfl, by rw [hs1]; simpa using h1, fun J hJ => ?_⟩
    have hlen : J < lvl.val.length := by simp only [Slice.length] at h1; omega
    rw [hs1]
    by_cases eJ : J = i5.val
    · subst eJ
      rw [Slice.set_val_eq, getElem!_pos _ _ (by simpa using hlen), List.getElem_set_self, hi5, e5, p1, p2, if_pos ⟨rfl, by omega⟩,
        ha, getElem!_pos]
    · rw [Slice.set_val_eq, getElem!_pos _ _ (by simpa using hlen), List.getElem_set_ne (by omega), ← getElem!_pos, h2 J hJ]
      have : ¬ (J / run.val % 512 = k.val ∧ J / (512 * run.val) * run.val + J % run.val = s.val) := by
        rintro ⟨c1, c2⟩
        have := place_inv run.val J hr0
        dsimp only at this
        rw [c1, c2, ← e5, ← hi5] at this
        exact eJ this.symm
      by_cases c : J / run.val % 512 = k.val
      · simp only [c, true_and]
        split_ifs with a b b <;> first | rfl | omega
      · simp [c]
  · rintro it it' lvl en ⟨h1, h2⟩
    unfold tree.place_loop.body
    simp only [en, bind_tc_ok]
    refine ⟨_, rfl, h1, fun J hJ => ?_⟩
    rw [h2 J hJ]
    simp only [show (128#usize : Usize).val = 128 from rfl, hs128 J hJ, and_true]

theorem deref_mut_spec' {α : Type} (v : alloc.vec.Vec α) :
    lift (alloc.vec.Vec.deref_mut v) ⦃ s back => s.val = v.val ∧ ∀ s', (back s').val = s'.val ⦄ :=
  (spec_ok _).2 ⟨rfl, fun _ => rfl⟩

/-- The level at height 6 over the cosets below kk. -/
theorem commitment_loop_spec (T : Built.Tree) (salt : Array U64 7#usize) (hs : T.salt = saltOf salt)
    (hn : T.x.pins.n = 8 ∨ T.x.pins.n = 10 ∨ T.x.pins.n = 12)
    (hc : (T.x.pins.n = 8 ∧ T.x.pins.capLog = 4) ∨ (T.x.pins.n ≠ 8 ∧ T.x.pins.capLog = 5))
    (n cap : Usize) (hnn : n.val = T.x.pins.n) (hcc : cap.val = T.x.pins.capLog) (v : rows.Rows)
    (hR : HoldsRows (2 ^ n.val) v T.rows) (domain : U64) (hd : domain.val = doms.regLeaf T.x.pins.n)
    (level : alloc.vec.Vec (Array U64 7#usize)) (hl : level.val.length = 2 ^ 16) :
    tree.commitment_loop ⟨0#usize, 512#usize⟩ n cap salt v domain level ⦃ out => out.val.length = 2 ^ 16 ∧
      ∀ J < 2 ^ 16, words out.val[J]!.val = dig T [2, 2, 2] J ⦄ := by
  have hc' : T.x.pins.capLog = 4 ∨ T.x.pins.capLog = 5 := by omega
  have hmax : 2 ^ 20 < Usize.max := by scalar_tac
  set r := 13 - T.x.pins.capLog with hr
  set run := 2 ^ (r - 6) with hrun
  have hrun' : run = 4 ∨ run = 8 := by rcases hc' with e | e <;> simp [hrun, hr, e]
  have hr8 : 8 ≤ r := by omega
  have hdn : (domain.val + 1) = doms.regNode T.x.pins.n := by rw [hd]; simp only [doms]; omega
  have hd1 : domain.val + 1 < 2 ^ 24 ∧ domain.val + 1 ≠ 0x29 := by
    rw [hdn]; rcases hn with e | e | e <;> rw [e] <;> decide
  unfold tree.commitment_loop
  refine index_loop _ (fun kk (lvl : alloc.vec.Vec (Array U64 7#usize)) => lvl.val.length = 2 ^ 16 ∧
    ∀ J < 2 ^ 16, J / run % 512 < kk → words lvl.val[J]!.val = dig T [2, 2, 2] J) _ _ _ _ (Nat.zero_le _)
    ⟨hl, fun J _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro k it it' lvl hk en ⟨e1, e2⟩
    unfold tree.commitment_loop.body
    simp only [en, bind_tc_ok]
    have hk' : k.val < 512 := hk
    step with columns_spec v n k T.rows (by omega) hk' hR as ⟨cols, hcols⟩
    rw [hnn] at hcols
    step with leaves_spec T salt hs hn hc' (alloc.vec.Vec.deref cols) k hk' domain hd (by simpa using hcols)
      as ⟨lv, hl1, hl2⟩
    step as ⟨d1, hd1'⟩
    have ed1 : d1.val = doms.regNode T.x.pins.n := by rw [hd1', hdn]
    have hD0 : ∀ j < lv.val.length, words lv.val[j]!.val = dig T (List.replicate 0 2) (gIdx r (2 * 0) k.val j) := by
      intro j hj; rw [hl1] at hj; exact hl2 j hj
    have hDs : ∀ t < (3#usize).val, ∀ i, dig T (List.replicate (t + 1) 2) (gIdx r (2 * (t + 1)) k.val i) =
        Built.hashed limbs (saltOf salt) 1 d1.val
          ((List.range 4).flatMap fun j => dig T (List.replicate t 2) (gIdx r (2 * t) k.val (4 * i + j))) := by
      intro t ht i
      have ht' : t < 3 := ht
      rw [List.replicate_succ, dig_cons, ed1, ← hs]
      refine congrArg (Built.hashed limbs T.salt 1 (doms.regNode T.x.pins.n)) ?_
      rw [show (2 : ℕ) ^ 2 = 4 from rfl]
      refine List.flatMap_congr fun j hj => ?_
      rw [List.mem_range] at hj
      rw [gIdx_four r (2 * t) k.val i j (by omega) hj, show 2 * t + 2 = 2 * (t + 1) by ring]
    have hlen : lv.val.length = 4 ^ (3#usize).val * 128 := by rw [hl1]; rfl
    step with above_by_fours_spec lv 3#usize d1 salt 128
      (fun t s => dig T (List.replicate t 2) (gIdx r (2 * t) k.val s)) hlen (by rw [hl1]; decide)
      (by rw [ed1, ← hdn]; exact hd1.1) (by rw [ed1, ← hdn]; exact hd1.2) hD0 hDs as ⟨nodes, hn1, hn2⟩
    step with deref_mut_spec' lvl as ⟨s1, back, hs1, hback⟩
    have hcb : cap.val < System.Platform.numBits := by have := System.Platform.numBits_eq; omega
    step as ⟨i1, hi1⟩
    have ei1 : i1.val = run := by
      rw [hi1, hcc, hrun, hr]; rcases hc' with e | e <;> rw [e] <;> rfl
    step with place_spec s1 (alloc.vec.Vec.deref nodes) i1 k (by simp [Slice.length, hs1, e1])
      (by simp [Slice.length, hn1]) (by omega) hk' as ⟨s3, hs3a, hs3b⟩
    refine ⟨_, rfl, by rw [hback]; simpa [Slice.length] using hs3a, fun J hJ hJk => ?_⟩
    rw [hback, hs3b J hJ, ei1]
    split_ifs with c
    · have hs' := place_inv run J (by omega)
      simp only at hs'
      have l128 : J / (512 * run) * run + J % run < 128 := by rcases hrun' with e | e <;> rw [e] <;> omega
      simp only [deref_val]
      rw [hn2 _ l128]
      simp only [List.replicate, show 2 * 3 = 6 from rfl]
      congr 1
      unfold gIdx
      rw [← hrun, ← c]
      exact hs'
    · simp only [hs1]
      exact e2 J hJ (by omega)
  · rintro it it' lvl en ⟨e1, e2⟩
    unfold tree.commitment_loop.body
    simp only [en, bind_tc_ok]
    exact ⟨_, rfl, e1, fun J hJ => e2 J hJ (Nat.mod_lt _ (by norm_num))⟩

theorem clone_array7 (a : Array U64 7#usize) : (core.clone.CloneArray 7#usize core.clone.CloneU64).clone a = ok a := by
  obtain ⟨a', e, h⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 a fun _ _ => rfl)
  rw [← h] at e; exact e

theorem known_spec (size cap : Usize) : (if size = 8#usize then if cap = 4#usize then ok true else
      if size = 10#usize then ok (cap = 5#usize) else if size = 12#usize then ok (cap = 5#usize) else ok false
    else if size = 10#usize then ok (cap = 5#usize) else if size = 12#usize then ok (cap = 5#usize) else ok false : Result Bool)
    ⦃ b => b = true ↔ (size.val = 8 ∧ cap.val = 4) ∨ (size.val = 10 ∧ cap.val = 5) ∨ (size.val = 12 ∧ cap.val = 5) ⦄ := by
  split_ifs <;> simp only [spec_ok, decide_eq_true_eq, Bool.false_eq_true] <;> scalar_tac

theorem refuses : Refuses := by
  intro X size cap salt keys h
  unfold tree.commitment
  refine spec_bind (known_spec size cap) fun known hknown => ?_
  split
  · have hk := hknown.1 ‹_›
    have hsb : size.val < System.Platform.numBits := by have := System.Platform.numBits_eq; omega
    step as ⟨sz, hsz⟩
    have esz : sz.val = 2 ^ size.val := by
      rw [hsz, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
      rcases hk with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> scalar_tac
    rw [if_pos (by have := mt (And.intro hk) h; scalar_tac)]
    simp
  · simp

set_option maxHeartbeats 400000 in
theorem commits : Commits := by
  intro h X hX x hx size cap salt keys S hsz hcap hk l hS
  have hcls : (x.pins.n = 8 ∧ x.pins.capLog = 4) ∨ (x.pins.n = 10 ∧ x.pins.capLog = 5) ∨
      (x.pins.n = 12 ∧ x.pins.capLog = 5) := by
    simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨T, hT⟩ : ∃ T : Built.Tree, T = ⟨x, rowsOf expand S, saltOf salt⟩ := ⟨_, rfl⟩
  have hTx : T.x = x := by rw [hT]
  have hTr : T.rows = rowsOf expand S := by rw [hT]
  have hTs : T.salt = saltOf salt := by rw [hT]
  have hn : T.x.pins.n = 8 ∨ T.x.pins.n = 10 ∨ T.x.pins.n = 12 := by rw [hTx]; omega
  have hc : (T.x.pins.n = 8 ∧ T.x.pins.capLog = 4) ∨ (T.x.pins.n ≠ 8 ∧ T.x.pins.capLog = 5) := by rw [hTx]; omega
  have hmax : 2 ^ 20 < Usize.max := by scalar_tac
  have hsb : size.val < System.Platform.numBits := by have := System.Platform.numBits_eq; omega
  unfold tree.commitment
  refine spec_bind (known_spec size cap) fun known hknown => ?_
  rw [if_pos (hknown.2 (by omega))]
  step as ⟨sz0, hsz0, hbv0⟩
  have esz0 : sz0.val = 2 ^ size.val := by
    rw [hsz0, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
    rcases hcls with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [hsz, e] <;> scalar_tac
  rw [if_neg (by scalar_tac)]
  clear esz0 hsz0 hbv0 hknown known sz0
  step as ⟨sz, hsz'⟩
  have esz : sz.val = 2 ^ size.val := by
    rw [hsz', Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
    rcases hcls with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [hsz, e] <;> scalar_tac
  refine spec_bind (rows_spec h hX keys sz (by rw [esz]; exact hk) (by rw [esz, hsz]; rcases hcls with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> norm_num) S hS) ?_
  rintro r hr
  cases r with
  | Err i =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    simp only [spec_ok]
    exact hr
  | Ok val =>
    obtain ⟨hw, ha, hR⟩ := hr
    rw [esz] at hR
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have hsz12 : size.val ≤ 12 := by omega
    step as ⟨i1, hi1⟩
    have ei1 : i1.val = size.val := by rw [hi1]; simp only [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; scalar_tac
    step as ⟨i2, hi2⟩
    have ei2 : i2.val = size.val * 256 := by
      have : size.val * 2 ^ 8 < 2 ^ 64 := by omega
      rw [hi2, ei1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by scalar_tac)]
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have ei4 : i4.val = 6 * 2 ^ 14 := by rw [hi4, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by scalar_tac)]
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    have ei6 : i6.val = 3 * 2 ^ 18 := by rw [hi6, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by scalar_tac)]
    step as ⟨domain, hdom⟩
    have hd : domain.val = doms.regLeaf T.x.pins.n := by
      rw [hdom, hi5, hi3, ei2, ei4, ei6, hTx, ← hsz]
      simp only [doms]
      omega
    have hdn : domain.val + 1 = doms.regNode T.x.pins.n := by rw [hd]; simp only [doms]; omega
    have hd1 : domain.val + 1 < 2 ^ 24 ∧ domain.val + 1 ≠ 0x29 := by
      rw [hdn]; rcases hn with e | e | e <;> rw [e] <;> decide
    have h16 : 16 < System.Platform.numBits := by have := System.Platform.numBits_eq; omega
    step as ⟨i7, hi7⟩
    have ei7 : i7.val = 2 ^ 16 := by rw [hi7, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by scalar_tac)]
    step with alloc.vec.from_elem_spec _ (Array.repeat 7#usize 0#u64) i7 (clone_array7 _) as ⟨level, hl1, hl2⟩
    step with commitment_loop_spec T salt hTs hn hc size cap (by rw [hTx, hsz]) (by rw [hTx, hcap]) val
      (by rw [hTr]; exact hR) domain hd level (by rw [hl1, List.length_replicate, ei7]) as ⟨level1, hL1, hL2⟩
    have hcap' : cap.val = T.x.pins.capLog := by rw [hTx, hcap]
    have hc16 : cap.val ≤ 16 := by rw [hcap']; omega
    step as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    step as ⟨i10, hi10⟩
    have e10 : i10.val = doms.regNode T.x.pins.n := by rw [hi10, hdn]
    have ei9 : i9.val = (16 - T.x.pins.capLog) / 2 := by rw [hi9, hi8, hcap']
    have hlen2 : level1.val.length = 4 ^ i9.val * 2 ^ (16 - 2 * i9.val) := by
      rw [hL1, ei9]; rcases hc with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> norm_num
    have hD0 : ∀ j < level1.val.length, words level1.val[j]!.val = dig T (List.replicate (0 + 3) 2) j := by
      intro j hj; rw [hL1] at hj; exact hL2 j hj
    have hDs : ∀ t < i9.val, ∀ i, dig T (List.replicate (t + 1 + 3) 2) i = Built.hashed limbs (saltOf salt) 1 i10.val
        ((List.range 4).flatMap fun j => dig T (List.replicate (t + 3) 2) (4 * i + j)) := by
      intro t _ i
      rw [show t + 1 + 3 = (t + 3) + 1 by ring, List.replicate_succ, dig_cons, e10, ← hTs]
      rfl
    step with above_by_fours_spec level1 i9 i10 salt (2 ^ (16 - 2 * i9.val))
      (fun t J => dig T (List.replicate (t + 3) 2) J) hlen2 (by rw [hL1]) (by rw [e10, ← hdn]; exact hd1.1)
      (by rw [e10, ← hdn]; exact hd1.2) hD0 hDs as ⟨level2, hM1, hM2⟩
    step as ⟨i11, hi11⟩
    refine spec_bind (Pₘ := fun l3 : alloc.vec.Vec (Array U64 7#usize) => l3.val.length = 2 ^ T.x.pins.capLog ∧
      ∀ e < 2 ^ T.x.pins.capLog, words l3.val[e]!.val = dig T (Built.Tree.steps T) e) ?_ ?_
    · rcases hc with ⟨_, e⟩ | ⟨_, e⟩
      · have n1 : ¬ (i11 = 1#usize) := by
          intro c; have := congrArg UScalar.val c; rw [hi11, hcap', e] at this; simp at this
        rw [if_neg n1, spec_ok]
        have s9 : Built.Tree.steps T = List.replicate (i9.val + 3) 2 := by simp [Built.Tree.steps, e, ei9]
        refine ⟨by rw [hM1, ei9, e], fun e' he' => ?_⟩
        rw [s9]
        exact hM2 e' (by rw [ei9, e]; rw [e] at he'; simpa using he')
      · have n1 : i11 = 1#usize := by
          apply UScalar.eq_of_val_eq; rw [hi11, hcap', e]; rfl
        rw [if_pos n1]
        step as ⟨i12, hi12⟩
        have e12 : i12.val = doms.regNode T.x.pins.n := by rw [hi12, hdn]
        have ei9' : i9.val = 5 := by rw [ei9, e]
        refine spec_mono (above_spec (alloc.vec.Vec.deref level2) 2#usize i12 salt (2 ^ 5) (fun j => dig T (List.replicate 8 2) j)
          (by simp only [Slice.length, deref_val]; rw [hM1, ei9']; rfl) (by decide)
          (by simp only [Slice.length, deref_val]; rw [hM1, ei9']; norm_num) (by rw [e12, ← hdn]; exact hd1.1)
          (by rw [e12, ← hdn]; exact hd1.2)
          (fun j hj => by simp only [Slice.length, deref_val] at hj; simp only [deref_val]; rw [hM2 j (by rw [hM1] at hj; exact hj), ei9'])) ?_
        rintro l3 ⟨h1, h2⟩
        refine ⟨by rw [h1, e], fun e' he' => ?_⟩
        rw [h2 e' (by rw [e] at he'; exact he'), e12, ← hTs]
        have s : Built.Tree.steps T = 1 :: List.replicate 8 2 := by simp [Built.Tree.steps, e]
        rw [s, dig_cons]
        rfl
    · rintro level3 ⟨h3a, h3b⟩
      have hcl : 2 ^ T.x.pins.capLog ≤ 32 := by rcases hc with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> norm_num
      step as ⟨i13, hi13⟩
      have hkTop : keys.length ≤ 4096 := hk.trans ((Nat.pow_le_pow_right (by norm_num) hsz12).trans (by norm_num))
      have ei13 : i13.val = keys.length := by
        rw [hi13]; simp only [UScalar.cast_val_eq, Slice.len_val]; apply Nat.mod_eq_of_lt; scalar_tac
      have hl3 : level3.length = 2 ^ T.x.pins.capLog := h3a
      step as ⟨y, hy⟩
      step with joined_spec (alloc.vec.Vec.deref level3) 0#usize (alloc.vec.Vec.len level3)
        (by simp [Slice.length]) (by rw [alloc.vec.Vec.len_val, hl3]; omega) as ⟨v, hv⟩
      step with extend_spec' core.clone.CloneU64 (fun _ => rfl) (alloc.slice.Slice.into_vec y) (alloc.vec.Vec.deref v)
        (by
          simp only [deref_val, hv, alloc.slice.Slice.into_vec, hy]
          have h7 : ∀ x : Array U64 7#usize, x.val.length = 7 := fun x => by simp
          simp only [List.drop_zero, alloc.vec.Vec.len_val, List.length_flatMap,
            List.map_congr_left (fun x _ => h7 x), List.map_const', List.sum_replicate, smul_eq_mul, h3a]
          simp; omega) as ⟨ret1, hret⟩
      refine ⟨hw, ha, ?_⟩
      rw [← hT, hret]
      simp only [deref_val, alloc.slice.Slice.into_vec, hy, hv, List.drop_zero, alloc.vec.Vec.len_val, List.take_length]
      unfold End.descriptor
      rw [hTx]
      simp only [Array.to_slice, Array.make, words, List.map_append]
      refine congrArg (List.map Fields.word x.c.descPre ++ ·) ?_
      have wb := words_block level3.val 0 (dig T T.steps) (fun j hj => h3b j (by rw [← hl3]; exact hj)) level3.val.length (by omega)
      simp only [List.drop_zero, List.take_length, Nat.zero_add] at wb
      rw [show (List.map (fun x => Fields.word x.val) (List.flatMap (fun x => x.val) level3.val)) =
        words (List.flatMap (fun x => x.val) level3.val) from rfl, wb]
      simp only [Array.from_val]
      rw [show l.length = keys.length by simp [l], show level3.val.length = 2 ^ x.pins.capLog by rw [← hTx]; exact hl3]
      show [Fields.word i13.val] ++ _ = _
      rw [List.singleton_append, ei13]
      simp only [dig]

end Refine.Registry
