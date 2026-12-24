import Refine.GyreHelped.Proof.Base
import Refine.Mldsa.Main
import Fips204.Main
/-! # From mldsa's rows to the model's algebra, and loops that fill and push -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open Refine.Mldsa (Poly SignedPoly Red AllRed AllUnder Under rq ri si r2 vq vi v2 centre1 norm1 IsMatrix)
open Fips204.Ntt (ntt intt elt)

/-! ## Loops -/
section Loops
variable {T β : Type} [Inhabited T]
/-- A loop that appends `w` items at each turn, where item `j` of turn `i` meets `P i j`. The vector sits in the state by `into`
and in the result by `out`. -/
theorem rows_loop' {σ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (into : alloc.vec.Vec T → σ)
    (out : alloc.vec.Vec T → β) (w : ℕ) (P : ℕ → ℕ → T → Prop) (b : Usize) (s : alloc.vec.Vec T)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec T), i.val < b.val → nextOf it = ok (some i, it') →
      x.val.length = s.val.length + w * i.val → body (it, into x) ⦃ r => ∃ (l : List T) (x' : alloc.vec.Vec T), l.length = w ∧
        (∀ j < w, P i.val j l[j]!) ∧ x'.val = x.val ++ l ∧ r = cont (it', into x') ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, into x) ⦃ r => r = done (out x) ⦄) :
    loop body (⟨0#usize, b⟩, into s) ⦃ r => ∃ x l, r = out x ∧ x.val = s.val ++ l ∧ l.length = w * b.val ∧
      ∀ i < b.val, ∀ j < w, P i j l[w * i + j]! ⦄ := by
  refine index_loop body (fun k y => ∃ x l, y = into x ∧ x.val = s.val ++ l ∧ l.length = w * k ∧
    ∀ i < k, ∀ j < w, P i j l[w * i + j]!) _ _ b _ (by simp) ⟨s, [], rfl, by simp, by simp, by simp⟩ ?_ ?_
  · rintro i it it' _ hi e ⟨x, l, rfl, h1, h2, h3⟩
    refine spec_mono (hs i it it' x hi e (by rw [h1, List.length_append, h2])) ?_
    rintro _ ⟨l', x', g1, g2, g3, rfl⟩
    refine ⟨_, rfl, x', l ++ l', rfl, by rw [g3, h1, List.append_assoc], by rw [List.length_append, h2, g1]; ring,
      fun k hk j hj => ?_⟩
    by_cases c : k < i.val
    · have : w * k + j < l.length := by rw [h2]; nlinarith
      rw [getElem!_pos (l ++ l') _ (by rw [List.length_append]; omega), List.getElem_append_left this, ← getElem!_pos l _ this]
      exact h3 k c j hj
    · obtain rfl : k = i.val := by omega
      rw [getElem!_pos (l ++ l') _ (by rw [List.length_append]; omega), List.getElem_append_right (by omega)]
      simp only [h2, Nat.add_sub_cancel_left]
      rw [← getElem!_pos l' j (by omega)]
      exact g2 j hj
  · rintro it it' _ e ⟨x, l, rfl, h⟩
    exact spec_mono (hd it it' x e) fun _ h' => ⟨_, h', x, l, rfl, h⟩
/-- A loop that pushes one item at each turn. -/
theorem append_loop' {σ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (into : alloc.vec.Vec T → σ)
    (out : alloc.vec.Vec T → β) (P : ℕ → T → Prop) (b : Usize) (s : alloc.vec.Vec T)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec T), i.val < b.val → nextOf it = ok (some i, it') →
      x.val.length = s.val.length + i.val → body (it, into x) ⦃ r => ∃ (v : T) (x' : alloc.vec.Vec T), P i.val v ∧
        x'.val = x.val ++ [v] ∧ r = cont (it', into x') ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, into x) ⦃ r => r = done (out x) ⦄) :
    loop body (⟨0#usize, b⟩, into s) ⦃ r => ∃ x l, r = out x ∧ x.val = s.val ++ l ∧ l.length = b.val ∧ ∀ i < b.val, P i l[i]! ⦄ := by
  refine spec_mono (rows_loop' body into out 1 (fun i _ v => P i v) b s
    (fun i it it' x hi e h => spec_mono (hs i it it' x hi e (by omega)) ?_) hd) ?_
  · rintro _ ⟨v, x', h1, h2, rfl⟩
    exact ⟨[v], x', rfl, fun j hj => by obtain rfl : j = 0 := by omega
                                        exact h1, h2, rfl⟩
  · rintro r ⟨x, l, h0, h1, h2, h3⟩
    exact ⟨x, l, h0, h1, by omega, fun i hi => by simpa using h3 i hi 0 (by omega)⟩
theorem rows_loop (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (w : ℕ) (P : ℕ → ℕ → T → Prop) (b : Usize) (s : alloc.vec.Vec T)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec T), i.val < b.val → nextOf it = ok (some i, it') →
      x.val.length = s.val.length + w * i.val → body (it, x) ⦃ r => ∃ (l : List T) (x' : alloc.vec.Vec T), l.length = w ∧
        (∀ j < w, P i.val j l[j]!) ∧ x'.val = x.val ++ l ∧ r = cont (it', x') ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => ∃ l, r.val = s.val ++ l ∧ l.length = w * b.val ∧
      ∀ i < b.val, ∀ j < w, P i j l[w * i + j]! ⦄ :=
  spec_mono (rows_loop' body id id w P b s hs hd) fun _ ⟨_, l, e, h⟩ => ⟨l, e ▸ h⟩
theorem append_loop (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (P : ℕ → T → Prop) (b : Usize) (s : alloc.vec.Vec T)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec T), i.val < b.val → nextOf it = ok (some i, it') →
      x.val.length = s.val.length + i.val → body (it, x) ⦃ r => ∃ (v : T) (x' : alloc.vec.Vec T), P i.val v ∧
        x'.val = x.val ++ [v] ∧ r = cont (it', x') ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => ∃ l, r.val = s.val ++ l ∧ l.length = b.val ∧ ∀ i < b.val, P i l[i]! ⦄ :=
  spec_mono (append_loop' body id id P b s hs hd) fun _ ⟨_, l, e, h⟩ => ⟨l, e ▸ h⟩
/-- A loop that writes place `o + i` of an array at turn `i`. -/
theorem fill_at {N : Usize} (body : Span × Array T N → Result (ControlFlow (Span × Array T N) β)) (out : Array T N → β)
    (o : ℕ) (P : ℕ → T → Prop) (b : Usize) (s : Array T N) (hb : o + b.val ≤ N.val)
    (hs : ∀ (i : Usize) it it' (x : Array T N), i.val < b.val → nextOf it = ok (some i, it') → x.val[o + i.val]! = s.val[o + i.val]! →
      body (it, x) ⦃ r => ∃ (k : Usize) (v : T), k.val = o + i.val ∧ P i.val v ∧ r = cont (it', x.set k v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done (out x) ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => ∃ x, r = out x ∧ (∀ j < b.val, P j x.val[o + j]!) ∧
      ∀ j, j < o ∨ o + b.val ≤ j → x.val[j]! = s.val[j]! ⦄ := by
  refine index_loop body (fun k x => (∀ j < k, P j x.val[o + j]!) ∧ ∀ j, j < o ∨ o + k ≤ j → x.val[j]! = s.val[j]!) _ _ b s
    (by simp) ⟨by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' x hi e (h2 _ (.inr le_rfl))) ?_
    rintro _ ⟨k, v, hk, hv, rfl⟩
    refine ⟨_, rfl, fun j hj => ?_, fun j hj => ?_⟩ <;> rw [Mldsa.set_get x k v _ (by omega)]
    · split_ifs with c
      · obtain rfl : j = i.val := by omega
        exact hv
      · exact h1 j (by omega)
    · rw [if_neg (by omega)]; exact h2 j (by omega)
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun _ h' => ⟨_, h', x, rfl, h⟩
end Loops

/-! ## Wiping -/
theorem each_ok {Z : Type} {f : Z → Result Z} {d : Z} (h : ∀ x, f x = ok d) :
    ∀ l : List Z, zeroize.each f l = ok ⟨List.replicate l.length d, by simp⟩
  | [] => rfl
  | x :: l => by simp only [zeroize.each, h, each_ok h l, bind_tc_ok]; rfl
theorem wipe_eq {Z : Type} {N : Usize} {inst : zeroize.Zeroize Z} {d : Z} (h : ∀ x, inst.zeroize x = ok d) (a : Array Z N) :
    Array.Insts.ZeroizeZeroize.zeroize inst a = ok (.repeat N d) := by
  simp only [Array.Insts.ZeroizeZeroize.zeroize, each_ok h, bind_tc_ok]
  congr 1
  apply Aeneas.Std.Array.ext
  simp
theorem wipe_row {N} (a : Array U32 N) : Array.Insts.ZeroizeZeroize.zeroize
    (gyre_helped.zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) a = ok (.repeat N 0#u32) := wipe_eq (fun _ => rfl) a
theorem wipe_rows {N M} (a : Array (Array U32 M) N) : Array.Insts.ZeroizeZeroize.zeroize (gyre_helped.Array.Insts.ZeroizeZeroize M
    (gyre_helped.zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) a = ok (.repeat N (.repeat M 0#u32)) :=
  wipe_eq wipe_row a

/-! ## Rows -/
/-- The row `a` holds the 256 values `f`. -/
def Row (a : Poly) (f : Fin 256 → Fq) : Prop := Holds a.val (ofFn f)
theorem Row.is {a f} (h : Row a f) (j : Fin 256) : Is a.val[j.val]! (f j) := Holds.ofFn_get h j
theorem row_of {a : Poly} {f} (h : ∀ j : Fin 256, Is a.val[j.val]! (f j)) : Row a f := holds_ofFn (by simp) h
theorem Row.red {a f} (h : Row a f) : Red a := fun j hj => (h.is ⟨j, hj⟩).lt
theorem Row.get {a f} (h : Row a f) : (rq a).get = f := funext fun j => by
  rw [Mldsa.rq_get]; exact (h.is j).cast
theorem row_of_red {a : Poly} (h : Red a) : Row a (rq a).get := row_of fun j => by
  rw [Mldsa.rq_get]; exact is_of_lt (h j j.isLt)
theorem is_cast {a : U32} {x : Fq} (h : a.val < q) (e : (a.val : Fq) = x) : Is a x := e ▸ is_of_lt h
theorem is_lit (a : U32) (n : ℕ) (h : a.val = n) (hn : n < q) : Is a (n : Fq) := is_cast (h ▸ hn) (by rw [h])

theorem ntt_row {a f} (h : Row a f) : mldsa.ring.ntt a ⦃ r => Row r (ntt f) ⦄ :=
  spec_mono (Mldsa.ntt_spec a h.red) fun r ⟨h1, h2⟩ => by
    have := row_of_red h1; rwa [h2, Fips204.ntt_get, h.get] at this
theorem intt_row {a f} (h : Row a f) : mldsa.ring.intt a ⦃ r => Row r (intt f) ⦄ :=
  spec_mono (Mldsa.intt_spec a h.red) fun r ⟨h1, h2⟩ => by
    have := row_of_red h1; rwa [h2, Fips204.intt_get, h.get] at this
theorem product_row {a b f g} (ha : Row a f) (hb : Row b g) : mldsa.ring.product a b ⦃ r => Row r (f * g) ⦄ :=
  spec_mono (Mldsa.product_spec a b ha.red hb.red) fun r ⟨h1, h2⟩ => by
    have := row_of_red h1; rwa [h2, Fips204.multiplyNTT_get, ha.get, hb.get] at this
theorem ntt_scale {n : ℕ} (c : Fin 256 → ℤ) (v : Vec n Fq) (j : Fin n) :
    ntt (elt (scale c v) j) = ntt (fun k => (c k : Fq)) * ntt (elt v j) := by
  rw [Fips204.elt_scale, Fips204.ntt_mul1]
theorem intt_scale {n : ℕ} (c : Fin 256 → ℤ) (v : Vec n Fq) (j : Fin n) :
    intt (ntt (fun k => (c k : Fq)) * ntt (elt v j)) = elt (scale c v) j := Fips204.Ntt.intt_eq (ntt_scale c v j)
theorem pair_val {n : ℕ} (r : Fin n) (j : Fin 256) : (finProdFinEquiv (r, j)).val = 256 * r.val + j.val := by
  simp [finProdFinEquiv]; omega
theorem elt_eq {n : ℕ} {S : Type} (v : Vec n S) (r : Fin n) (j : Fin 256) (i : Fin (n * 256)) (h : i.val = 256 * r.val + j.val) :
    elt v r j = v i := congrArg v (Fin.ext (by rw [pair_val, h]))
theorem split_lt {n : ℕ} (i : Fin (n * 256)) : i.val / 256 < n := by have := i.isLt; omega
theorem elt_split {n : ℕ} {S : Type} (v : Vec n S) (i : Fin (n * 256)) :
    elt v ⟨i.val / 256, split_lt i⟩ ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩ = v i := elt_eq _ _ _ _ (by simp only; omega)
/-- A flat list from its rows. -/
theorem holds_rows {n : ℕ} {l : List U32} {v : Vec n Fq} (hl : l.length = 256 * n)
    (h : ∀ (i : Fin n) (j : Fin 256), Is l[256 * i.val + j.val]! (elt v i j)) : Holds l (ofFn v) :=
  holds_ofFn (by omega) fun i => by
    have := h ⟨i.val / 256, split_lt i⟩ ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩
    rwa [elt_split, Nat.div_add_mod] at this
theorem Holds.elt {n : ℕ} {l : List U32} {v : Vec n Fq} (h : Holds l (ofFn v)) (i : Fin n) (j : Fin 256) :
    Is l[256 * i.val + j.val]! (elt v i j) := by
  have := h.ofFn_get (finProdFinEquiv (i, j))
  rwa [pair_val] at this
theorem forall₂_finRange {α : Type} [Inhabited α] {n : ℕ} {R : α → Fin n → Prop} {l : List α} :
    List.Forall₂ R l (List.finRange n) ↔ l.length = n ∧ ∀ i : Fin n, R l[i.val]! i := by
  rw [List.forall₂_iff_get]
  refine (and_congr_left' (by rw [List.length_finRange])).trans (and_congr_right fun hl => ⟨fun h i => ?_, fun h i h1 h2 => ?_⟩)
  · have := h i (by omega) (by simp)
    rw [getElem!_pos l i.val (by omega)]
    simpa using this
  · have := h ⟨i, by omega⟩
    rw [getElem!_pos l i h1] at this
    simpa using this
theorem Transforms.row {n : ℕ} {l : List Poly} {v : Vec n Fq} (h : Transforms l v) (i : Fin n) : Row l[i.val]! (ntt (elt v i)) :=
  (forall₂_finRange.1 h).2 i
/-- The product with the matrix, on transforms. -/
theorem times_ntt_rows {A : Vector (Vector Fips204.Rq 5) 6} {v : Vec 5 Fq} (m : mldsa.ring.Matrix) (s out : Slice Poly)
    (hm : IsMatrix m A) (hl : 5 ≤ s.val.length) (hs : ∀ i : Fin 5, Row s.val[i.val]! (ntt (elt v i))) (ho : out.val.length = 6) :
    mldsa.ring.Matrix.times_ntt m s out ⦃ r => r.val.length = 6 ∧
      ∀ i : Fin 6, Row r.val[i.val]! (ntt (elt ((Fips204.toMat A).app v) i)) ⦄ := by
  refine spec_mono (Mldsa.times_ntt_spec m A s out hm ⟨hl, fun i hi => (hs ⟨i, hi⟩).red⟩ ho.ge) fun r ⟨h1, h2, h3⟩ =>
    ⟨h3.1.trans ho, fun i => ?_⟩
  have := row_of_red (h1.2 i i.isLt)
  rw [← Mldsa.vq_getElem _ 6 i i.isLt, h2, Fips204.matrix_get] at this
  have e (j : Fin 5) : ntt (Fips204.toMat A i j) * ntt (elt v j) = A[i.val][j.val].get * (vq s.val 5)[j.val].get := by
    have : Fips204.toMat A i j = (Fips204.intt A[i.val][j.val]).get := rfl
    rw [Mldsa.vq_getElem _ 5 j j.isLt, (hs j).get, this, Fips204.intt_get, Fips204.Ntt.ntt_intt]
  rw [Fips204.Ntt.ntt_app, Finset.sum_congr rfl fun j _ => e j]
  exact this

/-! ## The challenge -/
theorem ball_after (f : ℕ → Fin 256) (j : Fin 256) : sampleInBall (fun i => f i) j = (Fips204.ballAfter 49 f 256).1 j := by
  have l : (List.ofFn fun i : Fin 256 => f i).drop 8 = (List.range' 8 (256 - 8)).map f :=
    List.ext_getElem (by rw [List.length_drop, List.length_ofFn, List.length_map, List.length_range'])
      fun i _ _ => by simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_map, List.getElem_range', one_mul]
  unfold sampleInBall Fips204.ballAfter
  rw [l]
  generalize (List.range' 8 (256 - 8)).map f = L
  refine congrArg (fun f => (List.foldl f ((fun _ => 0 : ℕ → ℤ), 256 - 49) L).1 j) ?_
  funext ⟨c, i⟩ k
  unfold Fips204.ballStep
  by_cases h : i < 256 ∧ k.val ≤ i
  · have e2 : f (Fin.ofNat 256 ((i - 207) / 8)).val = f ((i - (256 - 49)) / 8) := congrArg f (Nat.mod_eq_of_lt (by omega))
    simp only [if_pos h, e2]
  · simp only [h, if_false]
theorem after_facts (f : ℕ → Fin 256) (n : ℕ) : (∀ k, ((Fips204.ballAfter 49 f n).1 k).natAbs ≤ 1) ∧
    ∑ k ∈ Finset.range 256, ((Fips204.ballAfter 49 f n).1 k).natAbs ≤ 49 := by
  obtain ⟨w1, ws⟩ := Fips204.ballStep_weight 49 f ((List.range' 8 (n - 8)).map f)
    (fun _ => 0, 256 - 49) (by simp) (by simp) (by simp)
  have : (Fips204.ballAfter 49 f n).2 ≤ 256 := by
    unfold Fips204.ballAfter
    refine List.foldlRecOn (motive := fun s : (ℕ → ℤ) × ℕ => s.2 ≤ 256) _ _ (by decide) fun s hs k _ => ?_
    unfold Fips204.ballStep
    by_cases c : s.2 < 256 ∧ k.val ≤ s.2
    · rw [if_pos c]; exact c.1
    · rw [if_neg c]; exact hs
  have ws' : ∑ k ∈ Finset.range 256, ((Fips204.ballAfter 49 f n).1 k).natAbs + 207 = (Fips204.ballAfter 49 f n).2 := ws
  exact ⟨w1, by omega⟩
attribute [local irreducible] Fips204.ballAfter sampleInBall
theorem ball_weight (o : Out) : ∑ j, (sampleInBall o j).natAbs ≤ 49 := by
  have e : o = fun i : Fin 256 => (fun n => o (Fin.ofNat 256 n)) i := funext fun i => by simp
  rw [e, Finset.sum_congr rfl fun j _ => congrArg Int.natAbs (ball_after (fun n => o (Fin.ofNat 256 n)) j),
    Fin.sum_univ_eq_sum_range fun k => ((Fips204.ballAfter 49 (fun n => o (Fin.ofNat 256 n)) 256).1 k).natAbs]
  exact (after_facts _ 256).2
theorem size_ball {n B : ℕ} (o : Out) {v : Vec n ℤ} (hv : size v ≤ B) : size (scale (sampleInBall o) v) ≤ 49 * B := by
  refine (size_scale_le (w := 49) ?_ v).trans (Nat.mul_le_mul_left _ hv)
  simp only [Int.abs_eq_natAbs]
  exact_mod_cast ball_weight o
/-- The code's SampleInBall gives the model's, also where its bytes run out. -/
theorem challenge_row (ct : Slice U8) (h : 48 ≤ ct.val.length) : mldsa.sample.challenge .MlDsa65 ct ⦃ c =>
    Row c fun k => (sampleInBall (H ((bytes ct.val).take 48)) k : Fq) ⦄ := by
  refine spec_mono (Mldsa.challenge_exact .MlDsa65 ct h) fun c ⟨h1, h2⟩ => ?_
  have := row_of_red h1
  convert this using 2 with k
  have e := (Mldsa.ballLoop_after (X := Fips204.real) (b := Mldsa.used) (rho := (bytes ct.val).take 48) (tau := 49) (by decide)).2 k
  change _ = (Fips204.ballAfter 49 (Fips204.real.H _) 256).1 k at e
  rw [h2]
  refine (congrArg _ ((ball_after _ k).trans e.symm)).trans ?_
  simp [Fips204.toRq]
  rfl
/-- The encoding of `w₁`. -/
theorem w1Encode_rows {w1 : List Poly} {w : Vec 6 (ZMod 16)} (h : ∀ (i : Fin 6) (j : Fin 256), (w1[i.val]!).val[j.val]!.val = (elt w i j).val) :
    Fips204.w1Encode Fips204.ml65 (vi w1 6) = w1Encode w := by
  have f : (q - 1) / (2 * Fips204.ml65.gamma2) - 1 = 15 := rfl
  have f4 : Fips204.bitlen 15 = 4 := Fips204.bitlens.2.2.2.2.2.2.2.2.2.1
  rw [Fips204.w1Encode, f, w1Encode_form, ← Fips204.flatMap_bitPack 4 _ fun _ => ZMod.val_lt _, vi, Vector.toList_ofFn,
    List.ofFn_eq_map, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  have g (j : Fin 256) : (ri w1[i.val]!)[j].toNat = ((w1[i.val]!).val[j.val]!).val := by simp [ri]
  rw [Fips204.simpleBitPack_eq _ _ fun j => by rw [g, f4, h]; exact ZMod.val_lt _, f4]
  exact congrArg _ (funext fun j => (g j).trans (h i j))
end Refine.GyreHelped
