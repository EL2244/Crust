import Refine.Gyre.Proof.Apply
import Refine.Gyre.Proof.Field
import Refine.Gyre.Statement.Records
import Rust.Gyre.Funs.Poly
/-! # poly.rs: Lagrange weights and sums of vectors -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common gyre Rust Finset
open _root_.Gyre.Party (weight through)

/-- Interpolation is a sum of vectors under the Lagrange weights. -/
theorem through_eq (P : List ℕ) (v : List (List Fq)) (x n : ℕ) :
    through P v x n = (List.range n).map fun c => (((P.map (weight P x)).zip v).map fun a => a.1 * a.2.getD c 0).sum := by
  simp [through, List.zip_map_left, Function.comp_def]
/-- A sum over two lists in step, by places. -/
theorem sum_zip {α β : Type} (a : List α) (b : List β) (x : α) (y : β) (g : α → β → Fq) (h : a.length ≤ b.length) :
    ((a.zip b).map fun p => g p.1 p.2).sum = ∑ i ∈ range a.length, g (a.getD i x) (b.getD i y) := by
  induction a generalizing b with
  | nil => simp
  | cons u a ih =>
    obtain _ | ⟨w, b⟩ := b
    · simp at h
    · simp [sum_range_succ', ih b (by simpa using h), add_comm]
theorem prod_eraseIdx (P : List ℕ) (g : ℕ → Fq) (i : ℕ) :
    ((P.eraseIdx i).map g).prod = ∏ j ∈ range P.length, if j = i then 1 else g (P.getD j 0) := by
  induction P generalizing i with
  | nil => simp
  | cons u P ih =>
    obtain _ | i := i
    · have := ih P.length
      rw [List.eraseIdx_of_length_le le_rfl] at this
      simp only [List.eraseIdx_cons_zero, List.length_cons, prod_range_succ', this, if_true, mul_one, List.getD_cons_succ]
      exact prod_congr rfl fun j hj => by rw [if_neg (mem_range.1 hj).ne, if_neg (by omega)]
    · simp [prod_range_succ', ih i, mul_comm]
/-- The weight of the point at place `i`, as the code forms it. -/
theorem weight_places {P : List ℕ} (hd : P.Nodup) (x : ℕ) {i : ℕ} (hi : i < P.length) : weight P x (P.getD i 0) =
    (∏ j ∈ range P.length, if j = i then 1 else (x : Fq) - P.getD j 0) *
      (∏ j ∈ range P.length, if j = i then 1 else (P.getD i 0 : Fq) - P.getD j 0)⁻¹ := by
  have := primeQ
  have e (i : ℕ) : weight P x i = ((P.erase i).map fun j : ℕ => ((x : Fq) - j) * ((i : Fq) - j)⁻¹).prod := by
    simp [_root_.Gyre.Party.weight, ← List.map_eq_flatMap, Function.comp_def]
  rw [e, List.getD_eq_getElem _ _ hi, hd.erase_getElem i hi, prod_eraseIdx, ← prod_inv_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by split <;> simp
theorem reads_nats {l : List U32} (hq : ∀ p ∈ nats l, p < q) : Reads l l.length fun j => ((nats l).getD j 0 : Fq) :=
  ⟨le_rfl, fun j hj => by
    have e : (nats l).getD j 0 = (l[j]!).val := by simp [nats, List.getD_eq_getElem?_getD, hj]
    exact ⟨hq _ (by rw [getElem!_pos l j hj]; exact List.mem_map_of_mem (List.getElem_mem hj)), by rw [← e]⟩⟩
/-- The Lagrange weights of distinct points below `q`, at a point below `q`. -/
@[step] theorem weights_spec (P : Slice U32) (x : U32) (hd : (nats P.val).Nodup) (hq : ∀ p ∈ nats P.val, p < q) (hx : x.val < q)
    (hn : P.val.length < 2 ^ 31) : poly.weights P x ⦃ r => Holds r.val ((nats P.val).map (weight (nats P.val) x.val)) ⦄ := by
  unfold poly.weights poly.weights_loop0
  have hP := reads_nats hq
  have hx : Is x x.val := ⟨hx, rfl⟩
  have hl : (Slice.len P).val = P.val.length := rfl
  refine index_loop _ (fun k (o : alloc.vec.Vec U32) => Has o.val k fun i => weight (nats P.val) x.val ((nats P.val).getD i 0)) _
    _ _ _ (by simp) has_nil ?_ ?_
  · rintro i it it' o hi e ho
    simp only [poly.weights_loop0.body, e, bind_tc_ok]
    unfold poly.weights_loop0_loop0
    refine spec_bind (index_loop _ (fun k (s : U32 × U32) =>
        Is s.1 (∏ j ∈ range k, if j = i.val then 1 else (x.val : Fq) - (nats P.val).getD j 0) ∧
        Is s.2 (∏ j ∈ range k, if j = i.val then 1 else ((nats P.val).getD i.val 0 : Fq) - (nats P.val).getD j 0))
      (fun s => Is s.1 (∏ j ∈ range P.val.length, if j = i.val then 1 else (x.val : Fq) - (nats P.val).getD j 0) ∧
        Is s.2 (∏ j ∈ range P.val.length, if j = i.val then 1 else ((nats P.val).getD i.val 0 : Fq) - (nats P.val).getD j 0))
      _ _ _ (by simp) ⟨is_one, is_one⟩ ?_ ?_) ?_
    · rintro j jt jt' ⟨a, b⟩ hj e ⟨ha, hb⟩
      simp only [poly.weights_loop0_loop0.body, e, bind_tc_ok]
      show (if (j != i) = true then _ else _) ⦃ _ ⦄
      by_cases c : j = i
      · rw [if_neg (by simp [c])]
        exact (spec_ok _).2 ⟨_, rfl, ha.of_eq (by rw [prod_range_succ, if_pos (by rw [c]), mul_one]),
          hb.of_eq (by rw [prod_range_succ, if_pos (by rw [c]), mul_one])⟩
      · have c' : j.val ≠ i.val := fun h => c (UScalar.eq_of_val_eq h)
        rw [if_pos (by simpa using c)]
        refine spec_bind (read_slice hP rfl hj) fun y hy => spec_bind (sub_is hx hy) fun d hd => spec_bind (mul_is ha hd) fun a' ha' =>
          spec_bind (read_slice hP rfl hi) fun z hz => spec_bind (read_slice hP rfl hj) fun y' hy' =>
          spec_bind (sub_is hz hy') fun d' hd' => spec_bind (mul_is hb hd') fun b' hb' => ?_
        exact (spec_ok _).2 ⟨_, rfl, ha'.of_eq (by rw [prod_range_succ, if_neg c']), hb'.of_eq (by rw [prod_range_succ, if_neg c'])⟩
    · rintro jt jt' ⟨a, b⟩ e h
      simp only [poly.weights_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
    · rintro ⟨a, b⟩ ⟨ha, hb⟩
      refine spec_bind (inverse_is hb) fun c hc => spec_bind (mul_is ha hc) fun d hd' => spec_bind (push_has ho (hd'.of_eq ?_) (by omega))
        fun o' ho' => (spec_ok _).2 ⟨_, rfl, ho'⟩
      rw [weight_places hd _ (by simpa using hi), nats_length]
  · rintro it it' o e ho
    simp only [poly.weights_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, holds_iff.2 ?_⟩
    rw [List.length_map, nats_length]
    exact ho.congr fun i hi => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (nats P.val).length by simpa using hi)]

/-- The `n` wide sums are below `B` and have the residues `g`. -/
def WideSums (s : List U64) (n B : ℕ) (g : ℕ → Fq) : Prop := s.length = n ∧ ∀ c < n, (s[c]!).val ≤ B ∧ ((s[c]!).val : Fq) = g c
/-- A loop that rewrites each place from its old value. -/
theorem sums_set {s t : List U64} {n k : ℕ} {P : ℕ → U64 → Prop} {y : U64} (hk : k < n)
    (h : t.length = n ∧ (∀ c < k, P c t[c]!) ∧ ∀ c, k ≤ c → t[c]! = s[c]!) (hy : P k y) :
    (t.set k y).length = n ∧ (∀ c < k + 1, P c (t.set k y)[c]!) ∧ ∀ c, k + 1 ≤ c → (t.set k y)[c]! = s[c]! := by
  have ne (c : ℕ) (e : k ≠ c) : (t.set k y)[c]! = t[c]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne e]
  refine ⟨by simp [h.1], fun c hc => ?_, fun c hc => by rw [ne c (by omega), h.2.2 c (by omega)]⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hc with l | rfl
  · rw [ne c (by omega)]; exact h.2.1 c l
  · rwa [getElem!_pos _ c (by simp [h.1, hk]), List.getElem_set_self]
theorem combine_add {s : alloc.vec.Vec U64} {v : alloc.vec.Vec U32} {w : U64} {len : Usize} {B : ℕ} {g f : ℕ → Fq}
    (hs : WideSums s.val len.val B g) (hv : Reads v.val len.val f) (hw : w.val < q) (hB : B ≤ 2 ^ 52) :
    poly.combine_loop0_loop0 ⟨0#usize, len⟩ s w v ⦃ r => WideSums r.val len.val (B + 2 ^ 46) fun c => g c + w.val * f c ⦄ := by
  unfold poly.combine_loop0_loop0
  refine index_loop _ (fun k (t : alloc.vec.Vec U64) => t.val.length = len.val ∧
    (∀ c < k, (fun c (y : U64) => y.val ≤ B + 2 ^ 46 ∧ (y.val : Fq) = g c + w.val * f c) c t.val[c]!) ∧ ∀ c, k ≤ c → t.val[c]! = s.val[c]!)
    _ _ _ _ (by simp) ⟨hs.1, by simp, by simp⟩ ?_ ?_
  · rintro c it it' t hc e h
    simp only [poly.combine_loop0_loop0.body, e, bind_tc_ok]
    have hl := h.1
    step as ⟨a, ea⟩
    rw [← getElem!_pos t.val c.val (by omega), h.2.2 _ le_rfl] at ea
    obtain ⟨a1, a2⟩ := ea ▸ hs.2 _ hc
    refine spec_bind (read_vec hv rfl hc) fun b hb => ?_
    have hm : w.val * b.val ≤ 2 ^ 23 * 2 ^ 23 := Nat.mul_le_mul (by unfold q at hw; omega) (by have := hb.1; unfold q at this; omega)
    step as ⟨b', eb⟩
    step as ⟨m, em⟩
    step as ⟨y, ey⟩
    have ey : y.val = a.val + w.val * b.val := by
      simp only [ey, em, eb, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U32.cast_U64_val_eq,
        UScalar.size_UScalarTyU64, U64.size, U64.numBits, UScalarTy.U64_numBits_eq]
      omega
    step as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, ?_⟩
    rw [eb]
    show ((t.set c y).val.length = _ ∧ _)
    simp only [alloc.vec.Vec.set_val_eq]
    exact sums_set (s := s.val) (t := t.val) (P := fun c y => y.val ≤ B + 2 ^ 46 ∧ (y.val : Fq) = g c + w.val * f c) hc h
      ⟨by omega, by rw [ey]; push_cast; rw [a2, hb.2]⟩
  · rintro it it' t e h
    simp only [poly.combine_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1, h.2.1⟩
theorem combine_reduce {s : alloc.vec.Vec U64} {len : Usize} {B : ℕ} {g : ℕ → Fq} (hs : WideSums s.val len.val B g) (hB : B < 2 ^ 52) :
    poly.combine_loop0_loop1 ⟨0#usize, len⟩ s ⦃ r => WideSums r.val len.val (2 ^ 23) g ⦄ := by
  unfold poly.combine_loop0_loop1
  refine index_loop _ (fun k (t : alloc.vec.Vec U64) => t.val.length = len.val ∧
    (∀ c < k, (fun c (y : U64) => y.val ≤ 2 ^ 23 ∧ (y.val : Fq) = g c) c t.val[c]!) ∧ ∀ c, k ≤ c → t.val[c]! = s.val[c]!)
    _ _ _ _ (by simp) ⟨hs.1, by simp, by simp⟩ ?_ ?_
  · rintro c it it' t hc e h
    simp only [poly.combine_loop0_loop1.body, e, bind_tc_ok]
    have hl := h.1
    step as ⟨a, ea⟩
    rw [← getElem!_pos t.val c.val (by omega), h.2.2 _ le_rfl] at ea
    obtain ⟨a1, a2⟩ := ea ▸ hs.2 _ hc
    refine spec_bind (Mldsa.reduce_spec a (by omega)) fun r er => ?_
    step as ⟨_, back, _, eb⟩
    step as ⟨y, ey⟩
    have ey : y.val = a.val % q := by rw [ey, U32.cast_U64_val_eq, er]
    refine ⟨_, rfl, ?_⟩
    rw [eb]
    show ((t.set c y).val.length = _ ∧ _)
    simp only [alloc.vec.Vec.set_val_eq]
    exact sums_set (s := s.val) (t := t.val) (P := fun c y => y.val ≤ 2 ^ 23 ∧ (y.val : Fq) = g c) hc h ⟨by rw [ey]; unfold q; omega, by rw [ey, ZMod.natCast_mod, a2]⟩
  · rintro it it' t e h
    simp only [poly.combine_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1, h.2.1⟩
/-- The sum of weight `i` times vector `i`, by places. -/
theorem combine_has (W : Slice U32) (V : Slice field.Shares) (len : Usize) (w : ℕ → Fq) (v : ℕ → ℕ → Fq)
    (hw : Reads W.val W.val.length w) (hl : W.val.length ≤ V.val.length) (hv : ∀ i < W.val.length, Reads (V.val[i]!).val len.val (v i))
    (hn : len.val < 2 ^ 31) : poly.combine W V len ⦃ r => Has r.val len.val fun c => ∑ i ∈ range W.val.length, w i * v i c ⦄ := by
  unfold poly.combine poly.combine_loop0 poly.combine_loop1
  step as ⟨s, es⟩
  refine spec_bind (index_loop _ (fun k (t : alloc.vec.Vec U64) =>
      WideSums t.val len.val (2 ^ 23 + k % 32 * 2 ^ 46) fun c => ∑ i ∈ range k, w i * v i c)
    (fun t => WideSums t.val len.val (2 ^ 23 + 31 * 2 ^ 46) fun c => ∑ i ∈ range W.val.length, w i * v i c) _ _ _ (by simp)
    ⟨by simp [es], fun c hc => by simp [es, hc]⟩ ?_ ?_) ?_
  · rintro i it it' t hi e h
    simp only [poly.combine_loop0.body, e, bind_tc_ok]
    have hi : i.val < W.val.length := hi
    refine spec_bind (read_slice hw rfl hi) fun x hx => ?_
    step as ⟨y, ey⟩
    have ey : y.val = x.val := by rw [ey, U32.cast_U64_val_eq]
    step as ⟨z, ez⟩
    rw [← getElem!_pos V.val i.val (by omega)] at ez
    refine spec_bind (combine_add h (ez ▸ hv _ hi) (ey ▸ hx.1) (by omega)) fun t' h' => ?_
    have h' : WideSums t'.val len.val (2 ^ 23 + (i.val % 32 + 1) * 2 ^ 46) fun c => ∑ i ∈ range (i.val + 1), w i * v i c :=
      ⟨h'.1, fun c hc => ⟨by have := (h'.2 c hc).1; omega, by rw [(h'.2 c hc).2]; simp only [sum_range_succ, ey, hx.2]⟩⟩
    step as ⟨m, em⟩
    split
    · have : i.val % 32 = 31 := by scalar_tac
      refine spec_bind (combine_reduce h' (by omega)) fun t'' h'' => (spec_ok _).2 ⟨_, rfl, h''.1, fun c hc => ⟨?_, (h''.2 c hc).2⟩⟩
      have := (h''.2 c hc).1; omega
    · have : i.val % 32 ≠ 31 := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by rwa [show (i.val + 1) % 32 = i.val % 32 + 1 by omega]⟩
  · rintro it it' t e h
    simp only [poly.combine_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1, fun c hc => ⟨(h.2 c hc).1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _), (h.2 c hc).2⟩⟩
  intro t h
  unfold field.Shares.with_room
  simp only [bind_tc_ok]
  refine spec_bind (index_loop _ (fun k (o : alloc.vec.Vec U32) => Has o.val k fun c => ∑ i ∈ range W.val.length, w i * v i c)
    (fun o => Has o.val len.val fun c => ∑ i ∈ range W.val.length, w i * v i c) _ _ _ (by simp) has_nil ?_ ?_) ?_
  · rintro c it it' o hc e ho
    simp only [poly.combine_loop1.body, e, bind_tc_ok]
    have hl := h.1
    step as ⟨a, ea⟩
    rw [← getElem!_pos t.val c.val (by omega)] at ea
    obtain ⟨a1, a2⟩ := ea ▸ h.2 _ hc
    refine spec_bind (Mldsa.reduce_spec a (by omega)) fun r er => spec_bind (push_has ho
      ⟨by rw [er]; exact Nat.mod_lt _ (by decide), by rw [er, ZMod.natCast_mod, a2]⟩ (by omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ho'⟩
  · rintro it it' o e ho
    simp only [poly.combine_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩
  · intro o ho
    exact spec_bind (spec_bind (each_ends _ (fun _ => (spec_ok _).2 trivial) _) fun _ _ => (spec_ok _).2 trivial)
      fun _ (_ : True) => (spec_ok _).2 ho
theorem forall₂_place {α β : Type} [Inhabited α] {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) (y : β) {i : ℕ}
    (hi : i < a.length) : R a[i]! (b.getD i y) := by
  have l := h.length_eq
  rw [getElem!_pos a i hi, List.getD_eq_getElem _ _ (l ▸ hi)]
  exact List.forall₂_iff_get.1 h |>.2 i hi (l ▸ hi)
/-- The sum of weight `i` times vector `i` on the first `len` places. -/
@[step] theorem combine_spec (W : Slice U32) (V : Slice field.Shares) (len : Usize) (w : List Fq) (v : List (List Fq))
    (hw : Holds W.val w) (hv : List.Forall₂ (fun s a => len.val ≤ s.val.length ∧ Holds (s.val.take len.val) a) V.val v)
    (hl : w.length ≤ v.length) (hn : len.val < 2 ^ 31) (hm : W.val.length < 2 ^ 31) :
    poly.combine W V len ⦃ r => Holds r.val ((List.range len.val).map fun c => ((w.zip v).map fun a => a.1 * a.2.getD c 0).sum) ⦄ := by
  have l1 := hw.length; have l2 := hv.length_eq
  refine spec_mono (combine_has W V len (w.getD · 0) (fun i c => (v.getD i []).getD c 0) (l1 ▸ hw.reads) (by omega) (fun i hi => ?_) hn)
    fun r h => holds_range.2 (h.congr fun c _ => by rw [sum_zip w v 0 [] (fun a b => a * b.getD c 0) hl, l1])
  obtain ⟨h1, h2⟩ := forall₂_place hv [] (show i < V.val.length by omega)
  refine ⟨h1, fun c hc => ?_⟩
  have := h2.place (i := c) (by rw [← h2.length, List.length_take]; omega)
  rwa [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hc, ← List.getElem!_eq_getElem?_getD] at this
/-- The same on whole vectors of `len` values or more. -/
theorem combine_full (W : Slice U32) (V : Slice field.Shares) (len : Usize) (w : List Fq) (v : List (List Fq))
    (hw : Holds W.val w) (hv : List.Forall₂ (fun s a => Holds s.val a ∧ len.val ≤ a.length) V.val v)
    (hl : w.length ≤ v.length) (hn : len.val < 2 ^ 31) :
    poly.combine W V len ⦃ r => Holds r.val ((List.range len.val).map fun c => ((w.zip v).map fun a => a.1 * a.2.getD c 0).sum) ⦄ := by
  have l1 := hw.length; have l2 := hv.length_eq
  refine spec_mono (combine_has W V len (w.getD · 0) (fun i c => (v.getD i []).getD c 0) (l1 ▸ hw.reads) (by omega) (fun i hi => ?_) hn)
    fun r h => holds_range.2 (h.congr fun c _ => by rw [sum_zip w v 0 [] (fun a b => a * b.getD c 0) hl, l1])
  obtain ⟨h1, h2⟩ := forall₂_place hv [] (show i < V.val.length by omega)
  exact h1.reads.mono h2
/-- On the weights of the points `P` at `x`, the sum is the interpolation. -/
theorem combine_through (W : Slice U32) (V : Slice field.Shares) (len : Usize) (P : List ℕ) (x : ℕ) (v : List (List Fq))
    (hw : Holds W.val (P.map (weight P x))) (hv : List.Forall₂ (fun s a => Holds s.val a ∧ len.val ≤ a.length) V.val v)
    (hl : P.length ≤ v.length) (hn : len.val < 2 ^ 31) : poly.combine W V len ⦃ r => Holds r.val (through P v x len.val) ⦄ :=
  through_eq P v x len.val ▸ combine_full W V len _ v hw hv (by simpa using hl) hn
end Refine.Gyre
