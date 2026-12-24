import Refine.StatelessKeygen.Proof.KeyFactors
import Refine.StatelessKeygen.Proof.Copies
import Refine.StatelessKeygen.Proof.ReadFields
import Refine.Stateless.Proof.KeysRead
import Refine.Stateless.Proof.Tags
/-! # Givers, and sets of key tags as bytes -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives xor)
open Refine.Nunatak (RustTag)

theorem givers_facts {p w : ℕ} (hp : p < 4) (hw : w < 4) (ne : w ≠ p) : others p w = [(givers p w).1, (givers p w).2] ∧
    (givers p w).1 < (givers p w).2 ∧ (givers p w).2 < 4 ∧ (givers p w).1 ≠ p ∧ (givers p w).1 ≠ w ∧
    (givers p w).2 ≠ p ∧ (givers p w).2 ≠ w := by
  interval_cases p <;> interval_cases w <;> first | exact absurd rfl ne | decide
theorem givers_spec (p w : Usize) (hp : p.val < 4) (hw : w.val < 4) (ne : w.val ≠ p.val) :
    keys.givers p w ⦃ g => (g.val[0]!).val = (givers p.val w.val).1 ∧ (g.val[1]!).val = (givers p.val w.val).2 ⦄ :=
  Stateless.Stored.givers_spec p w hp hw ne
theorem full_giver_spec (p w : Usize) (hp : p.val < 4) (hw : w.val < 4) (ne : w.val ≠ p.val) :
    keygen.key.full_giver p w ⦃ g => g.val = if p.val < w.val then (givers p.val w.val).1 else (givers p.val w.val).2 ⦄ := by
  unfold keygen.key.full_giver
  step with givers_spec p w hp hw ne as ⟨g, g0, g1⟩
  refine key_ite (fun c => ?_) fun c => ?_
  · step with Nunatak.at_array as ⟨x, ex⟩
    rw [if_pos (by scalar_tac), ex]; exact g0
  · step with Nunatak.at_array as ⟨x, ex⟩
    rw [if_neg (by scalar_tac), ex]; exact g1
@[step] theorem given_len_spec (full : Bool) : keygen.key.given_len full ⦃ r => r.val = if full then 76032 else 64 ⦄ := by
  have big := usize_big
  unfold keygen.key.given_len
  cases full
  · simp
  · simp only [if_true]
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    step as ⟨c, ec⟩
    rw [ec, ea, eb]
theorem block_len_spec (full : Bool) : keygen.key.block_len full ⦃ r => r.val = if full then 6912 else 64 ⦄ := by
  have big := usize_big
  unfold keygen.key.block_len
  cases full
  · simp
  · simp only [if_true]
    step as ⟨b, eb⟩
    step as ⟨c, ec⟩
    rw [ec, eb]

theorem tag_length (x : RustTag) : (x.val.flatMap (le 3 ·.val)).length = 27 := by
  rw [List.length_flatMap]; simp
theorem tagged_length (t : List RustTag) : (tagged t).length = 27 * t.length := by
  induction t with
  | nil => rfl
  | cons x t ih => rw [tagged, List.flatMap_cons, List.length_append, tag_length, ← tagged, ih, List.length_cons]; omega
theorem digits_le (l : List ℕ) (h : ∀ x ∈ l, x < 2 ^ 24) : le (3 * l.length) (Nat.ofDigits (2 ^ 24) l) = l.flatMap (le 3) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    rw [List.length_cons, Nat.mul_succ, add_comm, Nunatak.Gf.le_add, List.flatMap_cons, ← ih fun x hx => h x (by simp [hx]),
      Nat.ofDigits_cons, ← Nunatak.Gf.le_mod 3, show 256 ^ 3 = 2 ^ 24 by norm_num, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt ha, Nat.zero_add]
theorem tagBytes_eq {t : RustTag} {x} (h : Nunatak.IsTag t x) : Nunatak.tagBytes x = t.val.flatMap (le 3 ·.val) := by
  have e : nats t.val = List.ofFn fun r => (x r).val := h
  have := digits_le (List.ofFn fun r => (x r).val) fun y hy => by
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hy
    exact lt_trans (ZMod.val_lt (x k)) (by norm_num [q])
  rw [Nunatak.tagBytes, Nunatak.bitPack_eq]
  refine this.trans ?_
  rw [← e, nats, List.flatMap_map]
theorem isTag_of_low {t : RustTag} (h : Low t.val) : Nunatak.IsTag t fun r => ((t.val[r.val]!).val : Fq) :=
  Nunatak.below_iff.2 ⟨by simp, fun r => (val_cast (h.get _)).symm⟩
theorem low_of_isTag {t : RustTag} {x} (h : Nunatak.IsTag t x) : Low t.val := fun y hy => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  rw [← getElem!_pos t.val i hi, (Nunatak.below_iff.1 h).2 ⟨i, by simpa using hi⟩]
  exact ZMod.val_lt _
theorem tag_bytes_spec (t : Slice RustTag) (h : t.val.length ≤ 2816) (lo : ∀ x ∈ t.val, Low x.val) :
    keygen.key.tag_bytes t ⦃ r => bytes r.val = tagged t.val ∧ r.val.length = 27 * t.val.length ⦄ := by
  have big := usize_big
  unfold keygen.key.tag_bytes keygen.key.tag_bytes_loop
  step as ⟨b, eb⟩
  step as ⟨n, en⟩
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = tagged (t.val.take k)) _ _ _ _ (by simp)
    (by simp [tagged, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' o hi e hI
    have hi' : i.val < t.val.length := by simpa using hi
    have l : o.val.length = 27 * i.val := by
      rw [← bytes_length, hI, tagged_length, List.length_take, min_eq_left hi'.le]
    simp only [keygen.key.tag_bytes_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    have hx := isTag_of_low (ex ▸ lo _ (List.getElem_mem hi') : Low x.val)
    step with Nunatak.encode_spec x o hx (by omega) as ⟨o', eo⟩
    refine ⟨_, rfl, ?_⟩
    rw [eo, hI, tagBytes_eq hx, List.take_succ_eq_append_getElem hi', ← ex]
    simp only [tagged, List.flatMap_append, List.flatMap_singleton]
  · intro it it' o e hI
    simp only [keygen.key.tag_bytes_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at hI
    exact (spec_ok _).2 ⟨_, rfl, hI, by rw [← bytes_length, hI, tagged_length]⟩

/-- Value j of a string of values of three bytes. -/
def valueAt (b : List U8) (j : ℕ) : ℕ := number (((bytes b).drop (3 * j)).take 3)
theorem le_valueAt (b : List U8) (j : ℕ) (h : 3 * j + 3 ≤ b.length) :
    (bytes b).take (3 * j) ++ le 3 (valueAt b j) = (bytes b).take (3 * (j + 1)) := by
  have l : (((bytes b).drop (3 * j)).take 3).length = 3 := by simp; omega
  have (x : Bytes) : le x.length (number x) = x := by
    induction x with
    | nil => rfl
    | cons a x ih =>
      have := a.isLt
      rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number x) / 256 = number x by omega, ih]
      exact congrArg (· :: x) (Fin.ext (by simp))
  have e := this (((bytes b).drop (3 * j)).take 3)
  rw [l] at e
  rw [Nat.mul_succ, List.take_add, valueAt, e]
theorem read_tag_loop (b : Slice U8) (high : U32) (k : Usize) (t : RustTag) (hk : 27 * k.val + 27 ≤ b.val.length) :
    keygen.key.read_key_tags_loop0_loop0 ⟨0#usize, nunatak.params.TAG_ROWS⟩ b high k t ⦃ g u =>
      (∀ r < 9, (u.val[r]!).val = valueAt b.val (9 * k.val + r)) ∧
      (g.val = 0 ↔ high.val = 0 ∧ ∀ r < 9, valueAt b.val (9 * k.val + r) < q) ⦄ := by
  have hq := ring_q; have hb := b.property
  unfold keygen.key.read_key_tags_loop0_loop0
  rw [Nunatak.tag_rows]
  refine index_loop _ (fun n (x : U32 × RustTag) => (∀ r < n, (x.2.val[r]!).val = valueAt b.val (9 * k.val + r)) ∧
    (x.1.val = 0 ↔ high.val = 0 ∧ ∀ r < n, valueAt b.val (9 * k.val + r) < q)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro r it it' ⟨g, u⟩ hr e ⟨h1, h2⟩
    dsimp only at h1 h2
    have hr' : r.val < 9 := by simpa using hr
    simp only [keygen.key.read_key_tags_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨n, en⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨a, ea⟩
    have va : a.val = 3 * (9 * k.val + r.val) := by rw [ea, e1, e2, en]; ring
    step with Nunatak.slice_read b a (by omega) as ⟨x, ex⟩
    step as ⟨a1, ea1⟩
    step with Nunatak.slice_read b a1 (by omega) as ⟨y, ey⟩
    step as ⟨s, es, _⟩
    step as ⟨a2, ea2⟩
    step with Nunatak.slice_read b a2 (by omega) as ⟨z, ez⟩
    step as ⟨w, ew, _⟩
    have v := or_three (x := x) es ew
    rw [ex, ey, ez, ea1, ea2, ← three_at b.val a.val (by omega), ← ex, va, ← valueAt] at v
    have lt : valueAt b.val (9 * k.val + r.val) < 2 ^ 24 :=
      (number_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (by simp) : 256 ^ _ ≤ 256 ^ 3)
    generalize UScalar.cast .U32 x ||| s ||| w = val at v ⊢
    step as ⟨u', eu⟩
    have at' (j : ℕ) : u'.val[j]! = if j = r.val then val else u.val[j]! := by
      rw [eu, Array.set_val_eq, Nunatak.set_at _ _ _ _ (by simpa using hr')]
    step as ⟨m, em⟩
    step with Nunatak.at_array as ⟨c, ec⟩
    rw [at', if_pos rfl] at ec
    step as ⟨top, et, _⟩
    have vt : top.val = 0 ↔ valueAt b.val (9 * k.val + r.val) < q := by
      rw [et, core.num.U32.wrapping_sub_val_eq, em, hq, ec, v, Mldsa.size32, Nat.shiftRight_eq_div_pow, Mldsa.q_val]; omega
    refine ⟨_, rfl, fun j hj => ?_, ?_⟩
    · rw [at']; split_ifs with d
      exacts [d ▸ v, h1 j (by omega)]
    · rw [UScalar.val_or, Nat.or_eq_zero_iff, h2, vt, Nat.forall_lt_succ_right, and_assoc]
  · rintro it it' ⟨g, u⟩ e hI
    simp only [keygen.key.read_key_tags_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
theorem read_key_tags_spec (b : Slice U8) : keygen.key.read_key_tags b ⦃ r => match r with
    | some t => IsSet (bytes b.val) ∧ tagged t.val = bytes b.val ∧ t.val.length = 2816 ∧ ∀ x ∈ t.val, Low x.val
    | none => ¬ IsSet (bytes b.val) ⦄ := by
  have big := usize_big
  unfold keygen.key.read_key_tags keygen.key.read_key_tags_loop0
  simp only [Stateless.vec_wipe]
  step as ⟨l, el⟩
  step as ⟨c, ec⟩
  step as ⟨n, en⟩
  refine key_ite (fun d => (spec_ok _).2 fun h => ?_) fun d => ?_
  · have := h.1; rw [bytes_length] at this; scalar_tac
  have lb : b.val.length = 76032 := by scalar_tac
  step as ⟨_, _⟩
  step as ⟨m, em⟩
  let I (k : ℕ) (x : alloc.vec.Vec RustTag × U32) := x.1.val.length = k ∧ tagged x.1.val = (bytes b.val).take (27 * k) ∧
    (x.2.val = 0 ↔ ∀ j < 9 * k, valueAt b.val j < q) ∧ (x.2.val = 0 → ∀ y ∈ x.1.val, Low y.val)
  refine spec_bind (Pₘ := I 2816) (index_loop _ I _ _ _ _ (by simp) (by simp [I, tagged, alloc.vec.Vec.with_capacity]) ?_ ?_) ?_
  · rintro k it it' ⟨o, g⟩ hk e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [keygen.key.read_key_tags_loop0.body, e, bind_tc_ok]
    step with read_tag_loop b g k _ (by omega) as ⟨g', u, hu, hg⟩
    step as ⟨o', eo⟩
    have rows (n : ℕ) (hn : n ≤ 9) : (bytes b.val).take (27 * k.val) ++ (u.val.take n).flatMap (le 3 ·.val) =
        (bytes b.val).take (3 * (9 * k.val + n)) := by
      induction n with
      | zero => simp [← mul_assoc]
      | succ n ih =>
        rw [List.take_succ_eq_append_getElem (by simp; omega), List.flatMap_append, List.flatMap_singleton, ← List.append_assoc,
          ih (by omega), ← getElem!_pos u.val n, hu n (by omega), le_valueAt _ _ (by omega), add_assoc]
    refine ⟨_, rfl, by simp [eo, h1], ?_, ?_, fun z y hy => ?_⟩
    · have := rows 9 le_rfl
      rw [List.take_of_length_le (l := u.val) (by simp)] at this
      simp only [eo, tagged, List.flatMap_append, List.flatMap_singleton] at h2 ⊢
      rw [h2, this]; congr 1; ring
    · rw [hg, h3]
      refine ⟨fun h j hj => ?_, fun h => ⟨fun j hj => h j (by omega), fun r hr => h _ (by omega)⟩⟩
      by_cases c : j < 9 * k.val
      exacts [h.1 j c, by have := h.2 (j - 9 * k.val) (by omega); rwa [show 9 * k.val + (j - 9 * k.val) = j by omega] at this]
    · obtain ⟨z1, z2⟩ := hg.1 z
      rcases List.mem_append.1 (eo ▸ hy) with c | c
      · exact h4 z1 y c
      · intro a ha
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem (List.mem_singleton.1 c ▸ ha)
        have hr' : r < 9 := by simpa using hr
        rw [← getElem!_pos u.val r hr, hu r hr']; exact z2 r hr'
  · rintro it it' ⟨o, g⟩ e hI
    simp only [keygen.key.read_key_tags_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, em ▸ hI⟩
  · rintro ⟨o, g⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    step as ⟨g', eg⟩
    refine key_ite (fun z => (spec_ok _).2 ?_) fun z => (spec_ok _).2 fun h => z ?_
    · have z' : g.val = 0 := by scalar_tac
      exact ⟨⟨by simp [lb], h3.1 z'⟩, by rw [h2, List.take_of_length_le (by simp [lb])], h1, h4 z'⟩
    · have := h3.2 h.2
      scalar_tac
theorem range_blocks {α : Type} (f : ℕ → List α) (m n : ℕ) :
    (List.range (m * n)).flatMap f = (List.range m).flatMap fun a => (List.range n).flatMap fun b => f (n * a + b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, List.range_add, List.flatMap_append, ih, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.flatMap_map, mul_comm m n]
theorem tagged_lasting {t : List RustTag} {U} (h : Stateless.IsLasting t U) : tagged t =
    (Stateless.highs ++ Stateless.lows).flatMap fun p => (List.finRange 256).flatMap fun n => Nunatak.tagBytes (U p n) := by
  have e : t = (List.range (11 * 256)).map (t[·]!) :=
    List.ext_getElem (by rw [h.1, List.length_map, List.length_range]) fun i h1 _ => by
      rw [List.getElem_map, List.getElem_range, getElem!_pos t i h1]
  have ps : Stateless.highs ++ Stateless.lows = (List.range 11).map Stateless.polyAt := by decide
  rw [tagged, e, List.flatMap_map, range_blocks, ps, List.flatMap_map]
  refine List.flatMap_congr fun a ha => ?_
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun n _ => ?_
  have := h.2 (Stateless.polyAt a) n
  rw [Stateless.place_polyAt (List.mem_range.1 ha)] at this
  exact (tagBytes_eq this).symm

variable [Outside] {C : Calls} (law : Laws C)
include law
theorem make_key_tags_spec (seed kd) (w : Usize) (piece : Slice U32) {S} (hw : w.val < 4) (hs : Has 2816 piece.val S) :
    keygen.key.make_key_tags seed kd w piece ⦃ t => tagged t.val = C.tagSet (bytes seed.val) (bytes kd.val) w.val S ∧
      t.val.length = 2816 ∧ ∀ x ∈ t.val, Low x.val ⦄ := by
  unfold keygen.key.make_key_tags tags.lasting nunatak.tags.Chi.from_values
  simp only [Stateless.vec_wipe, Stateless.bind_ok_id]
  refine spec_bind law.rules fun v ev => ?_
  step as ⟨i, ei⟩
  have e : i.val = w.val := by rw [ei, cast_small _ (by omega)]
  obtain ⟨⟨a, b⟩, er, h⟩ := spec_imp_exists (law.lasting seed kd v i)
  rw [e, ev] at h
  simp only [er, bind_tc_ok]
  have lp := hs.length
  have hp : Stateless.IsPiece piece.val (fun i => S i, fun i => S (1280 + i)) := by
    refine ⟨Nunatak.below_iff.2 ⟨by simp [lp], fun i => ?_⟩, Nunatak.below_iff.2 ⟨by simp [lp], fun i => ?_⟩⟩
    · have := i.isLt
      rw [← Nunatak.val_of_cast (hs.get (i := i) (by omega)).1 (hs.get (by omega)).2]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (show i.val < 1280 by omega)]
    · have := i.isLt
      rw [← Nunatak.val_of_cast (hs.get (i := 1280 + i) (by omega)).1 (hs.get (by omega)).2]
      simp [List.getElem!_eq_getElem?_getD]
  show (ok ((⟨a⟩ : nunatak.tags.Chi), b) >>= fun x => tags.key_tags x.1 x.2.deref piece) ⦃ _ ⦄
  rw [bind_tc_ok]
  refine spec_mono (Stateless.key_tags_spec ⟨a⟩ b.deref piece (κ := (_, _, 0)) h.1 (by rw [Stateless.deref_val]; exact h.2) hp)
    fun t ht => ⟨tagged_lasting ht, ht.1, fun x hx => ?_⟩
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
  have := ht.2 (Stateless.polyAt (n / 256)) ⟨n % 256, by omega⟩
  rw [Stateless.place_polyAt (by have := ht.1; omega), show 256 * (n / 256) + n % 256 = n by omega, getElem!_pos _ n hn] at this
  exact low_of_isTag this

end Refine.StatelessKeygen
