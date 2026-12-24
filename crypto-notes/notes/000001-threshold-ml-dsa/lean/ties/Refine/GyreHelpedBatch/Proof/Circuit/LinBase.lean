import Refine.GyreHelpedBatch.Proof.Circuit.Sums
/-! # More on sums as shows -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
variable {κ : ℕ} {t : Fq} {s : shows.Show} {L L' : Lin κ Fq} {n : ℕ}
theorem lin_ext {a b : Lin κ Fq} (h1 : a.terms = b.terms) (h2 : a.held = b.held) (h3 : a.cst = b.cst) : a = b := by
  cases a; cases b; simp_all
theorem tritLin_neg (x y : Fq) (z : Fin κ → Fq) (w : Fq) :
    tritLin x y z (fun _ => -w) = (-1 : Fq) • tritLin x y z fun _ => w := by
  show _ = Lin.mk _ _ _
  simp only [tritLin, List.map_cons, List.map_nil, smul_zero]
  congr 2
  · congr 1; funext s; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
  · congr 2; funext s; simp only [Pi.mul_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
theorem IsLin.mono (h : IsLin t s L n) {m : ℕ} (hm : n ≤ m) : IsLin t s L m := ⟨h.1, h.2.trans hm⟩
theorem IsLin.small (h : IsLin t s L n) (hn : n < 2 ^ 31) : Small (L.toShow (At κ t)).pairs := by
  have := h.2
  simp only [GyreHelped.Small, Lin.toShow, List.length_map]; omega
theorem lin_plus_pub (h : IsLin t s L n) {a : U32} {w : Fin κ → Fq} (ha : Is a (At κ t w)) :
    s.plus a ⦃ r => IsLin t r (L + Lin.ofPub w) n ∧ r.kind = s.kind ⦄ :=
  spec_mono (lin_plus h ha) fun _ e => ⟨e.1.to (by simp) (by simp) le_rfl, e.2⟩
/-- One more pair, whose second value is the point of the weight `w`. -/
theorem lin_pair [Wide] (h : IsLin t s L n) (hn : n < 2 ^ 31) {a b : U32} {u : Fq} {w : Fin κ → Fq} (ha : Is a u)
    (hb : Is b (At κ t w)) : s.pair a b ⦃ r => IsLin t r (L + ⟨[(u, w)], 0, 0⟩) (n + 1) ∧ r.kind = s.kind ⦄ :=
  spec_mono (show_pair h.1 (h.small hn) ha hb) fun _ e => ⟨⟨by
    have : (L + ⟨[(u, w)], 0, 0⟩).toShow (At κ t) = ⟨(L.toShow (At κ t)).pairs ++ [(u, At κ t w)], (L.toShow (At κ t)).lin⟩ := by
      unfold Lin.toShow; congr 1
      · simp
      · exact (low_add (t := t)).trans (by simp [lowOf])
    exact this ▸ e.1, by have := h.2; simp; omega⟩, e.2⟩
theorem low_mk (l : List (Fq × (Fin κ → Fq))) (c : Fin κ → Fq) : lowOf t (⟨l, 0, c⟩ : Lin κ Fq) = At κ t c := zero_add _
/-- A loop over the list `l` that adds one sum of at most `w` pairs in each turn. -/
theorem sum_loop {X β : Type} (body : Span × shows.Show → Result (ControlFlow (Span × shows.Show) β)) (out : shows.Show → β)
    (l : List X) (f : X → ℕ) (T : X → Lin κ Fq) (w : ℕ) (a b : Usize) (hab : a.val ≤ b.val)
    (hl : l.map f = List.range' a.val (b.val - a.val)) (h : IsLin t s L n)
    (turn : ∀ (i : Usize) it it' s' L' m x, x ∈ l → i.val = f x → nextOf it = ok (some i, it') → IsLin t s' L' m →
      m ≤ n + w * l.length → body (it, s') ⦃ r => ∃ s'', r = .cont (it', s'') ∧ IsLin t s'' (L' + T x) (m + w) ∧ s''.kind = s'.kind ⦄)
    (stop : ∀ it it' s', nextOf it = ok (none, it') → body (it, s') ⦃ r => r = .done (out s') ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => ∃ s', r = out s' ∧ IsLin t s' (L + Lin.total (l.map T)) (n + w * l.length) ∧ s'.kind = s.kind ⦄ := by
  refine list_loop body l f a b hab hl (fun pre s' => IsLin t s' (L + Lin.total (pre.map T)) (n + w * pre.length) ∧ s'.kind = s.kind)
    _ s ⟨h.to (by simp) (by simp) (by simp), rfl⟩ ?_ ?_
  · rintro i it it' s' pre x hp hi e ⟨h2, h3⟩
    have := hp.length_le
    rw [List.length_append, List.length_singleton] at this
    refine spec_mono (turn i it it' s' _ _ x (hp.subset (by simp)) hi e h2
      (by have := Nat.mul_le_mul_left w (show pre.length ≤ l.length by omega); omega)) ?_
    rintro _ ⟨s'', rfl, h4, h5⟩
    exact ⟨_, rfl, h4.snoc.mono (by simp [Nat.mul_succ, Nat.add_assoc]), h5.trans h3⟩
  · rintro it it' s' e ⟨h2, h3⟩
    exact spec_mono (stop it it' s' e) fun _ q => ⟨_, q, s', rfl, h2, h3⟩
theorem fin_range (N : ℕ) {b : Usize} (hb : b.val = N) :
    (List.finRange N).map Fin.val = List.range' (0#usize).val (b.val - (0#usize).val) := range0 (val_fin N) hb
theorem half_is : Is field.HALF (2 : Fq)⁻¹ := by
  have : (2 : Fq)⁻¹ = ((4190209 : ℕ) : Fq) := inv_eq_of_mul_eq_one_right (by decide)
  rw [this]; exact is_lit (by simp [field.HALF]) (by decide)
theorem at_scale (c : Fq) (w : Fin κ → Fq) : At κ t ((fun _ => c) * w) = c * At κ t w := by
  show At κ t (c • w) = _
  rw [map_smul, smul_eq_mul]
theorem put_u {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i ⦃ x back => x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  rw [← alloc.vec.Vec.index_mut_slice_index]; exact put_spec v i h
/-- A loop on 0..n that writes cell i in turn i. -/
theorem fill_vec {T : Type} [Inhabited T] (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (P : ℕ → T → Prop) (b : Usize) (v : alloc.vec.Vec T) (hv : v.val.length = b.val)
    (turn : ∀ (i : Usize) it it' (x : alloc.vec.Vec T), i.val < b.val → nextOf it = ok (some i, it') → x.val.length = b.val →
      body (it, x) ⦃ r => ∃ y x', P i.val y ∧ x'.val = x.val.set i.val y ∧ r = .cont (it', x') ⦄)
    (stop : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, b⟩, v) ⦃ r => r.val.length = b.val ∧ ∀ j < b.val, P j r.val[j]! ⦄ := by
  refine index_loop body (fun k x => x.val.length = b.val ∧ ∀ j < k, P j x.val[j]!) _ _ b v (by simp) ⟨hv, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨hl, h⟩
    refine spec_mono (turn i it it' x hi e hl) ?_
    rintro _ ⟨y, x', hy, hx, rfl⟩
    refine ⟨x', rfl, by simp [hx, hl], fun j hj => ?_⟩
    rw [hx, get_set (by omega)]
    split_ifs with c
    · exact c ▸ hy
    · exact h j (by omega)
  · rintro it it' x e h
    exact spec_mono (stop it it' x e) fun _ q => ⟨x, q, h⟩
end Refine.GyreHelpedBatch.Attempt
