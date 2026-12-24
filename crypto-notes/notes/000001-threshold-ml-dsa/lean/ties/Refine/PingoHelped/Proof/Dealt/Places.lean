import Refine.PingoHelped.Proof.Dealt.Spin
import Refine.Pingo.Proof.Claim.Sums
import Refine.Pingo.Proof.Rows.Tables
/-! # The places of the claim -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open AdjoinRoot (of)
open dealt ControlFlow

namespace Pt
theorem bit_places (γ : List K) (e : List Fp) (h : e.length ≤ γ.length) :
    bitPlaces γ e = (List.range e.length).map fun i => (e[i]!, γ[i]! * of _ e[i]!) := by
  refine List.ext_getElem (by simp [bitPlaces, h]) fun j h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h2
  simp [bitPlaces, List.getElem?_eq_getElem (show j < γ.length by omega), List.getElem?_eq_getElem h2]
/-- A loop that adds the places g a, g (a + 1), and so on. -/
theorem place_loop (body : Span × fold.Claim → Result (ControlFlow (Span × fold.Claim) fold.Claim)) (g : ℕ → Fp × K) (a b : Usize) (n : ℕ) {c P z}
    (hn : a.val + n = b.val) (h0 : Has c P z) (hl : P.length + n < 2 ^ 20)
    (hs : ∀ (i : Usize) it it' c Q, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → Q.length < 2 ^ 20 → Has c Q z →
      body (it, c) ⦃ r => ∃ c', r = cont (it', c') ∧ Has c' (Q ++ [g i.val]) z ⦄)
    (hd : ∀ it it' c, nextOf it = ok (none, it') → body (it, c) ⦃ r => r = .done c ⦄) :
    loop body (⟨a, b⟩, c) ⦃ r => Has r (P ++ (List.range' a.val n).map g) z ⦄ := by
  refine index_loop _ (fun k c => a.val ≤ k ∧ Has c (P ++ (List.range' a.val (k - a.val)).map g) z) _ _ _ _ (by omega) ⟨le_rfl, by simpa using h0⟩ ?_ ?_
  · rintro i it it' c hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' c _ h1 hi e (by simp; omega) h2) ?_
    rintro _ ⟨c', rfl, h⟩
    refine ⟨_, rfl, by omega, h.eq ?_ rfl⟩
    rw [show i.val + 1 - a.val = i.val - a.val + 1 by omega, List.range'_concat, List.map_append, List.append_assoc]
    simp [show a.val + (i.val - a.val) = i.val by omega]
  · rintro it it' c e ⟨-, h⟩
    exact spec_mono (hd it it' c e) fun _ q => ⟨c, q, by rwa [show b.val - a.val = n by omega] at h⟩
theorem ofFn_range {α : Type} {n : ℕ} (f : Fin n → α) (g : ℕ → α) (h : ∀ i : Fin n, f i = g i.val) : List.ofFn f = (List.range' 0 n).map g :=
  List.ext_getElem (by rw [List.length_ofFn, List.length_map, List.length_range']) fun j h1 h2 => by
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range', h]; simp
theorem ofFn_get {α : Type} [Inhabited α] {n : ℕ} (f : Fin n → α) (i : ℕ) (h : i < n) : (List.ofFn f)[i]! = f ⟨i, h⟩ := by
  rw [getElem!_pos (List.ofFn f) i (by rwa [List.length_ofFn]), List.getElem_ofFn]
theorem are_set {l : List fp.Fp} {v a x} (h : AreFp l v) (i : ℕ) (ha : IsFp a x) : AreFp (l.set i a) (v.set i x) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons h t ih => cases i with
    | zero => exact .cons ha t
    | succ i => exact .cons h (ih i)
theorem farr_get {N : Usize} {a : Std.Array fp.Fp N} {v} (h : AreFp a.val v) (i : Usize) (hi : i.val < N.val) :
    Std.Array.index_usize a i ⦃ r => IsFp r v[i.val]! ⦄ := by
  step as ⟨r, hr⟩
  rw [hr]; exact forall_get h _ _
theorem farr_set {N : Usize} {a : Std.Array fp.Fp N} {v y z} (h : AreFp a.val v) (i : Usize) (hi : i.val < N.val) (hy : IsFp y z) :
    Std.Array.update a i y ⦃ r => AreFp r.val (v.set i.val z) ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, Array.set_val_eq]; exact are_set h _ hy
theorem turned (kc : Fin 256 → Fp) (z : Fp) (M : Fin 257 → Fp) :
    ∑ j : Fin 257, (List.ofFn kc ++ [z])[j.val]! * M j = ∑ j : Fin 257, (if h : j.val < 256 then kc ⟨j, h⟩ else z) * M j := by
  refine Finset.sum_congr rfl fun j _ => congrArg (· * M j) ?_
  split_ifs with h
  · rw [List.getElem!_append_left _ _ _ (by rwa [List.length_ofFn]), ofFn_get _ _ h]
  · rw [List.getElem!_append_right _ _ _ (by rw [List.length_ofFn]; omega), List.length_ofFn, show j.val - 256 = 0 by omega]; rfl
theorem limits_spec : attempt.LIMITS ⦃ s => ∀ t : Fin 2, ∀ l < 16, (((s.val[t.val]!).val[l]!).val : ℤ) = limit t l ⦄ := by
  unfold attempt.LIMITS attempt.limits
  have B : attempt.LIMB_BITS.val = 17 := by simp [attempt.LIMB_BITS]
  refine spec_bind (Pₘ := fun s => ∀ l < 16, ((s.val[0]!).val[l]!).val = (if l < 13 then Scores.start l / 2 ^ 15 else 2) ∧
    ((s.val[1]!).val[l]!).val = if l < 13 then 2 ^ 17 else 2) ?_ fun s hs => ?_
  · unfold attempt.limits_loop
    refine loop.spec_decr_nat (fun x => 13 - x.2.val) (fun x => x.2.val ≤ 13 ∧ ∀ l < 16,
      ((x.1.val[0]!).val[l]!).val = (if l < x.2.val then Scores.start l / 2 ^ 15 else 2) ∧
      ((x.1.val[1]!).val[l]!).val = if l < x.2.val then 2 ^ 17 else 2) _ _ _ ?_ ⟨by simp, by decide⟩
    rintro ⟨o, l⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [attempt.limits_loop.body]
    split
    · rename_i c
      have c : l.val < 13 := by scalar_tac
      step with Refine.Pingo.tails_spec as ⟨a, ha⟩
      step with arr_get a l (by simp; omega) as ⟨u, hu⟩
      step as ⟨u1, e1⟩
      have v1 : u1.val = Scores.start l.val / 2 ^ 15 := by rw [e1, hu, ha _ (by omega), Nat.shiftRight_eq_div_pow]
      have b1 : u1.val < 2 ^ 32 := by have : ∀ l < 13, Scores.start l / 2 ^ 15 < 2 ^ 32 := by decide
                                      rw [v1]; exact this _ c
      step as ⟨a1, k1, f1, g1⟩
      step as ⟨u2, e2⟩
      step as ⟨a2, f2⟩
      step as ⟨a3, k3, f3, g3⟩
      step as ⟨u3, e3⟩
      step as ⟨a4, f4⟩
      step as ⟨l1, el⟩
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      obtain ⟨p1, p2⟩ := h2 j hj
      have v2 : u2.val = Scores.start l.val / 2 ^ 15 := by rw [e2, UScalar.cast_val_eq, ← v1]; exact Nat.mod_eq_of_lt b1
      have v3 : u3.val = 2 ^ 17 := by rw [e3, B]; simp [U32.size, U32.numBits, Nat.shiftLeft_eq]
      simp only [g3, f4, f3, g1, f2, f1, el]
      by_cases q : j = l.val
      · subst q; simp [v2, v3, hj]
      · have : (j < l.val + 1) = (j < l.val) := by rw [eq_iff_iff]; omega
        simp only [this, ← p1, ← p2]
        simp [Ne.symm q]
    · rename_i c
      have c : l.val = 13 := by scalar_tac
      exact (spec_ok _).2 (by simpa [c] using h2)
  step as ⟨a1, k1, f1, g1⟩
  step as ⟨u1, e1⟩
  step as ⟨a2, f2⟩
  step as ⟨a3, k3, f3, g3⟩
  step as ⟨u3, e3⟩
  step as ⟨a4, f4⟩
  have v1 : u1.val = 2 ^ 16 := by rw [e1]; simp [U32.size, U32.numBits, Nat.shiftLeft_eq]
  have v3 : u3.val = 2 ^ 10 := by rw [e3]; simp [U32.size, U32.numBits, Nat.shiftLeft_eq]
  intro t l hl
  obtain ⟨p1, p2⟩ := hs l hl
  simp only [g3, f4, f3, g1, f2, f1]
  fin_cases t
  · simp at p1 ⊢; rw [p1, limit]; split_ifs <;> omega
  · interval_cases l <;> simp [limit, v1, v3] at p2 ⊢ <;> simp [p2]

variable (hw : Words64) {b : Slice fp.Ext} {x κ tw : Slice fp.Fp} {γ : List K} {u k t : List Fp} {c : fold.Claim}
include hw
theorem whole_spec' (hk : AreFp κ.val k) (lk : k.length = 128) (v : alloc.vec.Vec fp.Fp) (h0 : AreFp v.val ((List.replicate 256 0).set 0 k[0]!)) :
    relation.squares_loop0 ⟨1#usize, pingo.params.KAPPA⟩ κ ⟨v⟩ ⦃ r => AreFp r.val.val (List.ofFn (Relation.whole fun t : Fin 128 => k[t.val]!)) ⦄ := by
  have KA : pingo.params.KAPPA.val = 128 := by simp [pingo.params.KAPPA]
  let Wh := Relation.whole fun t : Fin 128 => k[t.val]!
  unfold relation.squares_loop0
  refine index_loop _ (fun j (r : zeroize.Zeroizing (alloc.vec.Vec fp.Fp)) => 1 ≤ j ∧ ∃ w, AreFp r.val.val w ∧ w.length = 256 ∧
    ∀ i : Fin 256, w[i.val]! = if i.val < j ∨ 256 - j < i.val then Wh i else 0) _ _ _ _ (by simp [KA]) ?_ ?_ ?_
  · refine ⟨le_rfl, _, h0, by rw [List.length_set, List.length_replicate], fun i => ?_⟩
    by_cases q : i.val = 0
    · rw [q, List.set_getElem!_eq _ _ _ _ ⟨by rw [List.length_replicate]; omega, rfl⟩, if_pos (by simp)]
      simp [Wh, Relation.whole, q]
    · rw [List.set_getElem!_ne _ _ _ _ (by omega), if_neg (by simp; omega), getElem!_pos (List.replicate 256 (0 : Fp)) _ (by rw [List.length_replicate]; omega),
        List.getElem_replicate]
  · rintro j it it' r hj en ⟨h1, w, w1, w2, w3⟩
    rw [KA] at hj
    have lr := w1.length_eq
    simp only [relation.squares_loop0.body, en, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with slice_get hk j _ rfl (by omega) as ⟨a, ha⟩
    step as ⟨_, b1, _, e1⟩
    step with slice_get hk j _ rfl (by omega) as ⟨a', ha'⟩
    step with fneg hw ha' as ⟨n, hn⟩
    step as ⟨i, hi⟩
    step as ⟨_, b2, _, e2⟩
    · simp [e1]; omega
    refine ⟨_, rfl, by omega, (w.set j.val k[j.val]!).set i.val (-k[j.val]!), ?_, by simpa using w2, fun m => ?_⟩
    · simp only [e2, e1, alloc.vec.Vec.set_val_eq]; exact are_set (are_set w1 _ ha) _ hn
    · have := w3 m
      by_cases q : m.val = i.val
      · rw [q, List.set_getElem!_eq _ _ _ _ ⟨by simp; omega, rfl⟩, if_pos (by omega)]
        simp only [Wh, Relation.whole, dif_neg (show ¬ m.val < 128 by omega), dif_pos (show 128 < m.val by omega), show 256 - m.val = j.val by omega]
      · rw [List.set_getElem!_ne _ _ _ _ (by omega)]
        by_cases q' : m.val = j.val
        · rw [q', List.set_getElem!_eq _ _ _ _ ⟨by omega, rfl⟩, if_pos (by omega)]
          simp only [Wh, Relation.whole, q', dif_pos hj]
        · rw [List.set_getElem!_ne _ _ _ _ (by omega), this]; exact if_congr (by omega) rfl rfl
  · rintro it it' r en ⟨-, w, w1, w2, w3⟩
    simp only [relation.squares_loop0.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rwa [show List.ofFn (Relation.whole fun t : Fin 128 => k[t.val]!) = w from List.ext_getElem (by rw [List.length_ofFn, w2]) fun i h1 h2 => by
      have := w3 ⟨i, w2 ▸ h2⟩
      rw [getElem!_pos w _ h2] at this
      rw [List.getElem_ofFn, this, KA]
      split_ifs with q
      · rfl
      · rw [Relation.whole, dif_neg (by dsimp only at q ⊢; omega), dif_neg (by dsimp only at q ⊢; omega)]]
theorem roots_spec (hb : AreK b.val γ) (hx : AreFp x.val u) (lb : 29 ≤ γ.length) (lx : 309 ≤ u.length) {P0} (q3 : Has c P0 0) (lP : P0.length = 386) :
    relation.squares_loop3 ⟨0#usize, 9#usize⟩ b x c ⦃ r => Has r (P0 ++ (List.range 27).map fun i => let g := i / 3
      (u[264 + i]!, (if g = 0 ∨ g = 4 then 1 else -1) * γ[if g < 6 then g else g + 1]! * of _ u[264 + i]!)) 0 ⦄ := by
  have := @usize_big
  unfold relation.squares_loop3
  let G (i : ℕ) : Fp × K := (u[264 + i]!, (if i / 3 = 0 ∨ i / 3 = 4 then 1 else -1) * γ[if i / 3 < 6 then i / 3 else i / 3 + 1]! * of _ u[264 + i]!)
  refine index_loop _ (fun g r => Has r (P0 ++ (List.range (3 * g)).map G) 0) _ _ _ _ (by simp) (by simpa using q3) ?_ ?_
  · intro g it it' c hg en q
    have hg : g.val < 9 := hg
    have R : relation.at.ROOTS.val = 264 := by simp [relation.at.ROOTS]
    simp only [relation.squares_loop3.body, en, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Pₘ := fun j : Usize => j.val = if g.val < 6 then g.val else g.val + 1) ?_ fun j hj => ?_
    · have S : relation.rule.SPLIT.val = 6 := by simp [relation.rule.SPLIT]
      split
      · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)])
      · step as ⟨j, hj⟩
        rw [if_neg (by scalar_tac), hj]
    step with slice_get hb j _ hj (by split_ifs <;> omega) as ⟨w, gw⟩
    refine spec_bind (Pₘ := fun s => IsK s ((if g.val = 0 ∨ g.val = 4 then 1 else -1) * γ[if g.val < 6 then g.val else g.val + 1]!)) ?_ fun s gs => ?_
    · have N : relation.rule.NORM.val = 0 := by simp [relation.rule.NORM]
      have L : relation.rule.PAD_LONG.val = 4 := by simp [relation.rule.PAD_LONG]
      split
      · exact (spec_ok _).2 (IsK.eq gw (by rw [if_pos (c := g.val = 0 ∨ g.val = 4) (by scalar_tac), one_mul]))
      · split
        · exact (spec_ok _).2 (IsK.eq gw (by rw [if_pos (c := g.val = 0 ∨ g.val = 4) (by scalar_tac), one_mul]))
        · exact spec_mono (kneg hw gw) fun _ h => IsK.eq h (by rw [if_neg (c := g.val = 0 ∨ g.val = 4) (by scalar_tac), neg_one_mul])
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    refine spec_bind (place_loop _ (fun i => G (i - 264)) i1 i4 3 (by omega) q (by simp; omega) ?_ ?_) fun c' q' => (spec_ok _).2 ⟨_, rfl, q'.eq ?_ rfl⟩
    · intro i it it' c Q h1 h2 en lQ q
      simp only [relation.squares_loop3_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
      step with slice_get hx i _ rfl (by omega) as ⟨f0, g0⟩
      step with slice_get hx i _ rfl (by omega) as ⟨f1, g1⟩
      step with kscale hw gs g1 as ⟨e, ge⟩
      step with push_spec hw q g0 ge (by omega) as ⟨c', q'⟩
      exact ⟨_, rfl, q'.eq (by simp only [G, show (i.val - 264) / 3 = g.val by omega, show 264 + (i.val - 264) = i.val by omega]) rfl⟩
    · intro it it' c en; simp only [relation.squares_loop3_loop0.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    · rw [show 3 * (g.val + 1) = 3 * g.val + 1 + 1 + 1 by ring, show i1.val = 264 + 3 * g.val by omega]
      simp [List.range_succ, List.range'_succ, Nat.add_assoc]
  · intro it it' c en q
    simp only [relation.squares_loop3.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, q⟩
theorem squares_spec {A st} (hA : IsPublic A st) (hb : AreK b.val γ) (hx : AreFp x.val u) (hk : AreFp κ.val k) (lb : 29 ≤ γ.length) (lx : 309 ≤ u.length)
    (lk : k.length = 128) (hc : Has c [] 0) : let kc := Relation.spin A.c (Relation.whole fun t => k[t.val]!)
    relation.squares st b x κ c ⦃ r => Has r ((List.ofFn fun i : Fin 257 => (u[i.val]!, (4 : K) * γ[0]! * of _ u[i.val]! +
        γ[6]! * of _ (∑ j : Fin 257, (if h : j.val < 256 then kc ⟨j, h⟩ else u[260]!) * A.rot j i))) ++
      (List.ofFn fun t : Fin 128 => (k[t.val]!, (4 : K) * (γ[4]! + γ[5]!) * of _ ((if t = 0 then 1 else 2) * Relation.spin (Relation.adjoint A.c) kc (t.castLE (by omega))))) ++
      [(u[260]!, (4 : K) * (γ[4]! + γ[5]!) * of _ u[260]!)] ++ (List.range 27).map fun i => let g := i / 3
        (u[264 + i]!, (if g = 0 ∨ g = 4 then 1 else -1) * γ[if g < 6 then g else g + 1]! * of _ u[264 + i]!)) 0 ⦄ := by
  intro kc
  obtain ⟨-, -, c1, c2, r1, r2, -⟩ := hA
  have := @usize_big
  have KA : pingo.params.KAPPA.val = 128 := by simp [pingo.params.KAPPA]
  have DI : pingo.params.DIM.val = 257 := by simp [pingo.params.DIM]
  have four (z : K) : z * of _ ((4 : ℤ) : Fp) = 4 * z := by rw [mul_comm, Int.cast_ofNat, map_ofNat]
  unfold relation.squares
  step with fsmall hw 4#u64 4 (by simp) as ⟨f4, h4⟩
  refine spec_bind (alloc.vec.from_elem_spec fp.Fp.Insts.CoreCloneClone fp.Fp.ZERO 256#usize rfl) fun v ⟨ev, lv⟩ => ?_
  simp only [zeroize.Zeroizing.new, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
  step with slice_get hk 0#usize 0 rfl (by omega) as ⟨f, hf⟩
  step as ⟨_, back, _, eb⟩
  let Wh := Relation.whole fun t : Fin 128 => k[t.val]!
  refine spec_bind (whole_spec' hw hk lk _ (by
    rw [eb, alloc.vec.Vec.set_val_eq, ev]
    exact are_set (List.forall₂_iff_get.2 ⟨by rw [List.length_replicate, List.length_replicate]; rfl, fun _ _ _ => by
      simp only [List.get_eq_getElem, List.getElem_replicate]; exact fzero⟩) _ hf)) fun full hfull => ?_
  refine spec_bind (spin_spec hw _ st.c 256#usize (a := Wh) (by rw [deref_val]; exact hfull) c1 c2 (by simp)) fun kk hkk => ?_
  rw [List.take_of_length_le (by rw [List.length_ofFn]; simp)] at hkk
  refine spec_bind (Refine.Pingo.Cl.adjoint_is st.c c1 c2) fun a ha => ?_
  refine spec_bind (spin_spec hw _ a pingo.params.KAPPA (a := kc) (by rw [deref_val]; exact hkk) ha (fun m => by
    unfold Relation.adjoint; split_ifs; exacts [c2 _, by rw [abs_neg]; exact c2 _]) (by omega)) fun form hform => ?_
  step with slice_get hx relation.at.PAD 260 (by simp [relation.at.PAD]) (by omega) as ⟨pad, hpad⟩
  refine spec_bind (vec_push hkk hpad (by rw [List.length_ofFn]; norm_num)) fun k1 hk1 => ?_
  refine spec_bind (turn_spec hw _ st.rotation (a := List.ofFn kc ++ [u[260]!]) (by rw [deref_val]; exact hk1)
    (by rw [List.length_append, List.length_ofFn]; rfl) r1 r2) fun tu htu => ?_
  step with slice_get hb relation.rule.NORM 0 (by simp [relation.rule.NORM]) (by omega) as ⟨e0, g0⟩
  step with kscale hw g0 h4 as ⟨nm, hnm⟩
  rw [four] at hnm
  generalize hT : (List.ofFn fun t => ∑ i : Fin 257, (List.ofFn kc ++ [u[260]!])[i.val]! * (A.rot i t : Fp)) = T at htu
  have lT : T.length = 257 := by rw [← hT, List.length_ofFn]
  refine spec_bind (place_loop _ (fun i => (u[i]!, (4 : K) * γ[0]! * of _ u[i]! + γ[6]! * of _ T[i]!)) _ _ 257 (by simp [DI]) hc (by simp) ?_ ?_) fun c1 q1 => ?_
  · intro i it it' c Q _ hi en lQ q
    simp only [relation.squares_loop1.body, en, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step with slice_get hx i _ rfl (by omega) as ⟨f0, g0⟩
    step with slice_get hx i _ rfl (by omega) as ⟨f1, g1⟩
    step with kscale hw hnm g1 as ⟨e, ge⟩
    step with slice_get hb relation.rule.SPLIT 6 (by simp [relation.rule.SPLIT]) (by omega) as ⟨e1, ge1⟩
    step with vec_get htu i _ rfl (by omega) as ⟨f2, g2⟩
    step with kscale hw ge1 g2 as ⟨e2, ge2⟩
    step with kadd hw ge ge2 as ⟨e3, ge3⟩
    step with push_spec hw q g0 ge3 (by omega) as ⟨c', q'⟩
    exact ⟨_, rfl, q'⟩
  · intro it it' c en; simp only [relation.squares_loop1.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
  step with slice_get hb relation.rule.PAD_LONG 4 (by simp [relation.rule.PAD_LONG]) (by omega) as ⟨e4, g4⟩
  step with slice_get hb relation.rule.PAD_SHORT 5 (by simp [relation.rule.PAD_SHORT]) (by omega) as ⟨e5, g5⟩
  step with kadd hw g4 g5 as ⟨e6, g6⟩
  step with kscale hw g6 h4 as ⟨pads, hp⟩
  rw [four] at hp
  generalize hF : (List.ofFn (Relation.spin (Relation.adjoint A.c) kc)).take pingo.params.KAPPA.val = Fo at hform
  have lF : Fo.length = 128 := by rw [← hF, List.length_take, List.length_ofFn, KA]; rfl
  refine spec_bind (place_loop _ (fun i => (k[i]!, (4 : K) * (γ[4]! + γ[5]!) * of _ ((if i = 0 then 1 else 2) * Fo[i]!))) _ _ 128 (by simp [KA]) q1
    (by rw [List.length_append, List.length_map, List.length_range']; simp) ?_ ?_) fun c2 q2 => ?_
  · intro i it it' c Q _ hi en lQ q
    simp only [relation.squares_loop2.body, en, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step with slice_get hk i _ rfl (by omega) as ⟨f0, g0⟩
    split
    · rename_i z
      step with vec_get hform i _ rfl (by omega) as ⟨f1, g1⟩
      step with kscale hw hp g1 as ⟨e, ge⟩
      step with push_spec hw q g0 ge (by omega) as ⟨c', q'⟩
      exact ⟨_, rfl, q'.eq (by rw [if_pos (by simp [z]), one_mul]) rfl⟩
    · rename_i z
      step with vec_get hform i _ rfl (by omega) as ⟨f1, g1⟩
      step with vec_get hform i _ rfl (by omega) as ⟨f2, g2⟩
      step with fadd hw g1 g2 as ⟨f3, g3⟩
      step with kscale hw hp g3 as ⟨e, ge⟩
      step with push_spec hw q g0 ge (by omega) as ⟨c', q'⟩
      exact ⟨_, rfl, q'.eq (by rw [if_neg (fun h => z (by scalar_tac)), two_mul]) rfl⟩
  · intro it it' c en; simp only [relation.squares_loop2.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
  step with slice_get hx relation.at.PAD 260 (by simp [relation.at.PAD]) (by omega) as ⟨p2, hp2⟩
  step with slice_get hx relation.at.PAD 260 (by simp [relation.at.PAD]) (by omega) as ⟨p3, hp3⟩
  step with kscale hw hp hp3 as ⟨e7, g7⟩
  refine spec_bind (push_spec hw q2 hp2 g7 (by simp only [List.length_append, List.length_map, List.length_range', List.length_nil]; norm_num)) fun c3 q3 => ?_
  rw [List.nil_append, show (0#usize).val = 0 from rfl, ← ofFn_range (n := 257) (fun i : Fin 257 => (u[i.val]!, (4 : K) * γ[0]! * of _ u[i.val]! +
        γ[6]! * of _ (∑ j : Fin 257, (if h : j.val < 256 then kc ⟨j, h⟩ else u[260]!) * A.rot j i))) _ fun i => ?_,
    ← ofFn_range (n := 128) (fun t : Fin 128 => (k[t.val]!, (4 : K) * (γ[4]! + γ[5]!) * of _ ((if t = 0 then 1 else 2) *
      Relation.spin (Relation.adjoint A.c) kc (t.castLE (by omega))))) _ fun i => ?_] at q3
  rotate_left
  · rw [← hF, List.getElem!_take_of_lt _ _ _ (by rw [KA]; exact i.isLt), ofFn_get _ _ (by omega)]
    simp only [Fin.ext_iff, Fin.val_zero]; rfl
  · rw [← hT, ofFn_get _ _ i.isLt, turned kc]
  exact roots_spec hw hb hx lb lx q3 (by rw [List.length_append, List.length_append, List.length_ofFn, List.length_ofFn, List.length_singleton])
theorem shells_spec (hb : AreK b.val γ) (hx : AreFp x.val u) (lb : 29 ≤ γ.length) (lx : 309 ≤ u.length) {P0} (hc : Has c P0 0) (lP : P0.length < 2 ^ 20)
    (e : ℕ → Fp) (he : ∀ l, e l = if l = 0 then 1 - ∑ j ∈ Finset.range 15, u[293 + j]! else u[292 + l]!) {first} (hfirst : IsFp first (e 0)) :
    let P := (List.range 16).map fun l => (e l, γ[10 + l]! * of _ (e l))
    relation.bits_loop1 ⟨0#usize, pingo.params.SHELLS⟩ b x c first ⟨Std.Array.repeat 3#usize fp.Fp.ZERO⟩ ⦃ s => Has s.1 (P0 ++ P) (P.map (·.2)).sum ∧
      AreFp s.2.val.val [∑ l ∈ Finset.range 16, e l * (limit 0 l - 1 : ℤ), ∑ l ∈ Finset.range 16, e l * (limit 1 l - 1 : ℤ),
        ∑ l ∈ Finset.range 16, e l * (Scores.ends l : ℤ)] ⦄ := by
  have := @usize_big
  have SH : pingo.params.SHELLS.val = 16 := by simp [pingo.params.SHELLS]
  have S : relation.at.SHELL.val = 293 := by simp [relation.at.SHELL]
  have B : relation.rule.BIT.val = 10 := by simp [relation.rule.BIT]
  let P (n : ℕ) := (List.range n).map fun l => (e l, γ[10 + l]! * of _ (e l))
  let I (n : ℕ) (s : fold.Claim × zeroize.Zeroizing (Std.Array fp.Fp 3#usize)) := Has s.1 (P0 ++ P n) ((P n).map (·.2)).sum ∧ AreFp s.2.val.val
    [∑ l ∈ Finset.range n, e l * (limit 0 l - 1 : ℤ), ∑ l ∈ Finset.range n, e l * (limit 1 l - 1 : ℤ), ∑ l ∈ Finset.range n, e l * (Scores.ends l : ℤ)]
  unfold relation.bits_loop1
  refine index_loop _ I _ _ _ _ (by simp) ⟨by simpa [P] using hc, .cons fzero (.cons fzero (.cons fzero .nil))⟩ ?_ ?_
  · rintro l it it' ⟨c, m⟩ hl en ⟨q, hm⟩
    rw [SH] at hl
    dsimp only at q hm
    have pos : ∀ (t : Fin 2), ∀ l < 16, 1 ≤ limit t l := by decide
    have big : ∀ l < 16, Scores.ends l < 2 ^ 32 := by decide
    simp only [relation.bits_loop1.body, en, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift]
    refine spec_bind (Pₘ := fun r => IsFp r (e l.val)) ?_ fun y hy => ?_
    · split
      · rename_i z; exact (spec_ok _).2 (by rw [z]; exact hfirst)
      · rename_i z
        have z : l.val ≠ 0 := fun h => z (by scalar_tac)
        step as ⟨i, ei⟩
        step as ⟨i1, e1⟩
        exact spec_mono (slice_get hx i1 (292 + l.val) (by omega) (by omega)) fun _ h => IsFp.eq h (by rw [he, if_neg z])
    step as ⟨i, ei⟩
    step with slice_get hb i (10 + l.val) (by omega) (by omega) as ⟨w, gw⟩
    step with bit_spec hw q gw hy (by simp [P]; omega) as ⟨c1, q1⟩
    step with farr_get hm 0#usize (by simp) as ⟨f, ef⟩
    step with limits_spec as ⟨a1, ha1⟩
    step with arr_get a1 0#usize (by simp) as ⟨a2, ha2⟩
    step with arr_get a2 l (by simpa using hl) as ⟨n1, hn1⟩
    have v1 : ((UScalar.cast .U64 n1).val : ℤ) = limit 0 l.val := by rw [← ha1 0 _ hl, hn1, ha2]; simp
    have := pos 0 _ hl
    step as ⟨n2, hn2⟩
    step with fsmall hw n2 (limit 0 l.val - 1) (by omega) as ⟨f1, g1⟩
    step with fmul hw g1 hy as ⟨f2, g2⟩
    step with fadd hw ef g2 as ⟨f3, g3⟩
    step with farr_set hm 0#usize (by simp) g3 as ⟨a4, e4⟩
    step with farr_get e4 1#usize (by simp) as ⟨f4, ef4⟩
    step with limits_spec as ⟨a6, ha6⟩
    step with arr_get a6 1#usize (by simp) as ⟨a7, ha7⟩
    step with arr_get a7 l (by simpa using hl) as ⟨n4, hn4⟩
    have v4 : ((UScalar.cast .U64 n4).val : ℤ) = limit 1 l.val := by rw [← ha6 1 _ hl, hn4, ha7]; simp
    have := pos 1 _ hl
    step as ⟨n5, hn5⟩
    step with fsmall hw n5 (limit 1 l.val - 1) (by omega) as ⟨f5, g5⟩
    step with fmul hw g5 hy as ⟨f6, g6⟩
    step with fadd hw ef4 g6 as ⟨f7, g7⟩
    step with farr_set e4 1#usize (by simp) g7 as ⟨a9, e9⟩
    step with farr_get e9 2#usize (by simp) as ⟨f8, ef8⟩
    step with arr_get pingo.params.ENDS l (by simpa using hl) as ⟨n7, hn7⟩
    have v7 : n7.val = Scores.ends l.val := by rw [hn7, Refine.Pingo.ends_val _ hl]
    have := big _ hl
    step with fsmall hw (IScalar.hcast .U64 n7) (Scores.ends l.val) (by rw [uc _ (by omega) (by omega) (by decide), v7]) as ⟨f9, g9⟩
    step with fmul hw g9 hy as ⟨f10, g10⟩
    step with fadd hw ef8 g10 as ⟨f11, g11⟩
    step with farr_set e9 2#usize (by simp) g11 as ⟨a12, e12⟩
    refine ⟨_, rfl, q1.eq (by simp [P, List.range_succ]) (by simp [P, List.range_succ]), ?_⟩
    simp only [Finset.sum_range_succ, mul_comm (e l.val)]
    exact e12
  · rintro it it' ⟨c, m⟩ en h
    simp only [relation.bits_loop1.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, SH ▸ h⟩
theorem bits_spec' (hb : AreK b.val γ) (hx : AreFp x.val u) (lb : 29 ≤ γ.length) (lx : 309 ≤ u.length) {P0} (hc : Has c P0 0) (lP : P0.length < 2 ^ 20)
    (e : ℕ → Fp) (he : ∀ l, e l = if l = 0 then 1 - ∑ j ∈ Finset.range 15, u[293 + j]! else u[292 + l]!) :
    let bits := bitPlaces (γ.drop 10) ((List.range 16).map e ++ [u[291]!, u[292]!, u[308]!])
    relation.bits b x c ⦃ most r => Has r (P0 ++ bits) (bits.map (·.2)).sum ∧ bits.length = 19 ∧ AreFp most.val.val
      [∑ l ∈ Finset.range 16, e l * (limit 0 l - 1 : ℤ), ∑ l ∈ Finset.range 16, e l * (limit 1 l - 1 : ℤ), ∑ l ∈ Finset.range 16, e l * (Scores.ends l : ℤ)] ⦄ := by
  intro bits
  have := @usize_big
  have SH : pingo.params.SHELLS.val = 16 := by simp [pingo.params.SHELLS]
  have S : relation.at.SHELL.val = 293 := by simp [relation.at.SHELL]
  have B : relation.rule.BIT.val = 10 := by simp [relation.rule.BIT]
  have W : relation.at.WRAP.val = 291 := by simp [relation.at.WRAP]
  let P (n : ℕ) := (List.range n).map fun l => (e l, γ[10 + l]! * of _ (e l))
  have eb : bits = P 16 ++ [(u[291]!, γ[26]! * of _ u[291]!)] ++ [(u[292]!, γ[27]! * of _ u[292]!)] ++ [(u[308]!, γ[28]! * of _ u[308]!)] := by
    simp only [bits, P]
    rw [bit_places _ _ (by simp; omega)]
    simp [List.range_succ]
  unfold relation.bits
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => IsFp r (e 0)) ?_ fun first hfirst => ?_
  · unfold relation.bits_loop0
    refine index_loop _ (fun j r => 1 ≤ j ∧ IsFp r (1 - ∑ i ∈ Finset.range (j - 1), u[293 + i]!)) _ _ _ _ (by simp [SH]) ⟨le_rfl, by simpa using fone⟩ ?_ ?_
    · rintro l it it' r hl en ⟨h1, hr⟩
      simp only [relation.bits_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
      step as ⟨i, ei⟩
      step as ⟨i1, e1⟩
      step with slice_get hx i1 (293 + (l.val - 1)) (by omega) (by omega) as ⟨f, hf⟩
      step with fsub hw hr hf as ⟨r', h'⟩
      exact ⟨_, rfl, by omega, IsFp.eq h' (by rw [show l.val + 1 - 1 = l.val - 1 + 1 by omega, Finset.sum_range_succ]; ring)⟩
    · rintro it it' r en ⟨-, hr⟩
      simp only [relation.bits_loop0.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by rw [he, if_pos rfl]; rwa [SH] at hr⟩
  refine spec_bind (shells_spec hw hb hx lb lx hc lP e he hfirst) ?_
  rintro ⟨c1, most⟩ ⟨q, hm⟩
  dsimp only at q hm
  simp only [uncurry_apply_pair]
  step as ⟨i, ei⟩
  step with slice_get hb i 26 (by omega) (by omega) as ⟨w1, g1⟩
  step with slice_get hx relation.at.WRAP 291 W (by omega) as ⟨f1, h1⟩
  step with bit_spec hw q g1 h1 (by simp; omega) as ⟨c2, q2⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step with slice_get hb i2 27 (by omega) (by omega) as ⟨w2, g2⟩
  step as ⟨i3, e3⟩
  step with slice_get hx i3 292 (by omega) (by omega) as ⟨f2, h2⟩
  step with bit_spec hw q2 g2 h2 (by simp; omega) as ⟨c3, q3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step with slice_get hb i5 28 (by omega) (by omega) as ⟨w3, g3⟩
  step with slice_get hx relation.at.CARRY 308 (by simp [relation.at.CARRY]) (by omega) as ⟨f3, h3⟩
  step with bit_spec hw q3 g3 h3 (by simp; omega) as ⟨c4, q4⟩
  exact ⟨q4.eq (by simp only [eb, P, List.append_assoc]) (by simp [eb, P, add_assoc]), by simp [eb, P], hm⟩
theorem known_spec {n A a st} (hn : IsNumbers n a) (hA : IsPublic A st) (hx : AreFp x.val u) (ht : AreFp tw.val t) (lx : 309 ≤ u.length) (lt : t.length = 13) :
    relation.known a st x tw ⦃ r => IsFp r (2 ^ 25 * (A.sent + ∑ l ∈ Finset.range 13, 2 ^ l * (if A.chi.testBit l then 1 - t[l]! else t[l]!) -
      2 ^ 13 * u[308]! - 2 ^ 12) + n.half) ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, e1, e2⟩ := hA
  obtain ⟨-, n2, -, -, -, b2, -⟩ := hn
  have SB : pingo.params.SCORE_BITS.val = 13 := by simp [pingo.params.SCORE_BITS]
  have G : relation.GAP.val = 25 := by simp [relation.GAP]
  have bs : st.sent.val < 2 ^ 16 := by scalar_tac
  unfold relation.known relation.LIFT
  simp only [lift, bind_tc_ok]
  step as ⟨i1, h1⟩
  have v1 : (IScalar.cast .I128 i1).val = 2 ^ 12 := by rw [show (IScalar.cast .I128 i1).val = i1.val by simp, h1]; simp [I64.size, I64.numBits]; decide
  have v0 := hc128 st.sent (by omega)
  step as ⟨i3, h3⟩
  step with fsigned hw i3 (A.sent - 2 ^ 12) (by omega) (by rw [abs_lt]; omega) as ⟨f, hf⟩
  step as ⟨i4, h4⟩
  step with fsmall hw i4 (2 ^ 13) (by rw [h4, SB]; simp [U64.size, U64.numBits, Nat.shiftLeft_eq]) as ⟨f1, g1⟩
  step with slice_get hx relation.at.CARRY 308 (by simp [relation.at.CARRY]) (by omega) as ⟨f2, g2⟩
  step with fmul hw g1 g2 as ⟨f3, g3⟩
  step with fsub hw hf g3 as ⟨s0, g4⟩
  generalize hz : ((A.sent - 2 ^ 12 : ℤ) : Fp) - ((2 ^ 13 : ℤ) : Fp) * u[308]! = z at g4
  refine spec_bind (Pₘ := fun r => IsFp r (z + ∑ l ∈ Finset.range 13, 2 ^ l * (if A.chi.testBit l then 1 - t[l]! else t[l]!))) ?_ fun s1 g5 => ?_
  · unfold relation.known_loop
    refine index_loop _ (fun k r => IsFp r (z + ∑ l ∈ Finset.range k, 2 ^ l * (if A.chi.testBit l then 1 - t[l]! else t[l]!))) _ _ _ _ (by simp)
      (by simpa using g4) ?_ ?_
    · intro l it it' r hl en hr
      rw [SB] at hl
      simp only [relation.known_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift]
      step as ⟨j1, k1⟩
      have bit : (j1 &&& 1#u16 = 1#u16) ↔ A.chi.testBit l.val := by
        have a : (j1 &&& 1#u16).val = j1.val % 2 ^ 1 := Scalar.and_low (by simp)
        rw [Nat.shiftRight_eq_div_pow, e2] at k1
        simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← k1]
        exact ⟨fun h => by rw [h] at a; simpa using a.symm, fun h => UScalar.eq_of_val_eq (by rw [a]; simpa using h)⟩
      refine spec_bind (Pₘ := fun r => IsFp r (if A.chi.testBit l.val then 1 - t[l.val]! else t[l.val]!)) ?_ fun β hβ => ?_
      · split
        · rename_i c
          step with slice_get ht l _ rfl (by omega) as ⟨y, hy⟩
          rw [if_pos (bit.1 c)]; exact fsub hw fone hy
        · rename_i c
          rw [if_neg (mt bit.2 c)]; exact slice_get ht l _ rfl (by omega)
      step as ⟨j3, k3⟩
      have : 2 ^ l.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
      step with fsmall hw j3 (2 ^ l.val) (by rw [k3, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using this)]; simp) as ⟨y, hy⟩
      step with fmul hw hy hβ as ⟨y1, h1⟩
      step with fadd hw hr h1 as ⟨y2, h2⟩
      exact ⟨_, rfl, IsFp.eq h2 (by rw [Finset.sum_range_succ]; push_cast; ring)⟩
    · intro it it' r en hr
      simp only [relation.known_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, SB ▸ hr⟩
  step as ⟨i5, h5⟩
  step with fsmall hw i5 (2 ^ 25) (by rw [h5, G]; simp [U64.size, U64.numBits, Nat.shiftLeft_eq]) as ⟨f4, g6⟩
  step with fmul hw g6 g5 as ⟨f5, g7⟩
  step with fsigned hw (IScalar.cast .I128 a.half) n.half (by simpa using n2) (by omega) as ⟨f6, g8⟩
  exact spec_mono (fadd hw g7 g8) fun _ h => IsFp.eq h (by rw [← hz]; push_cast; ring)
end Pt

end Refine.PingoHelped.Dealt
