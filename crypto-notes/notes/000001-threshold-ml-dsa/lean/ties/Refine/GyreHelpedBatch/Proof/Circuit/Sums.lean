import Refine.GyreHelpedBatch.Proof.Circuit.Acc
/-! # Loops over lists, and sums up to the order of their constants -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
/-- A loop on a range whose numbers are those of the list `L`. -/
theorem list_loop {X σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (L : List X) (f : X → ℕ) (a b : Usize)
    (hab : a.val ≤ b.val) (hL : L.map f = List.range' a.val (b.val - a.val)) (J : List X → σ → Prop) (post : β → Prop) (s : σ)
    (h0 : J [] s)
    (hs : ∀ (i : Usize) it it' s pre x, pre ++ [x] <+: L → i.val = f x → nextOf it = ok (some i, it') → J pre s →
      body (it, s) ⦃ r => ∃ s', r = .cont (it', s') ∧ J (pre ++ [x]) s' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → J L s → body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  have hl : L.length = b.val - a.val := by simpa using congrArg List.length hL
  refine index_loop body (fun k s => a.val ≤ k ∧ J (L.take (k - a.val)) s) post a b s hab ⟨le_rfl, by simpa using h0⟩ ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    have hj : i.val - a.val < L.length := by omega
    have ht : L.take (i.val - a.val) ++ [L[i.val - a.val]] = L.take (i.val + 1 - a.val) := by
      rw [show i.val + 1 - a.val = i.val - a.val + 1 by omega, List.take_add_one, List.getElem?_eq_getElem hj]; rfl
    have hf : f L[i.val - a.val] = i.val := by
      have := List.getElem_map f (l := L) (i := i.val - a.val) (h := by simpa using hj)
      simp only [hL, List.getElem_range'] at this; omega
    refine spec_mono (hs i it it' s _ _ (ht ▸ List.take_prefix ..) hf.symm e h2) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨s', rfl, by omega, ht ▸ h⟩
  · rintro it it' s e ⟨-, h⟩
    exact hd it it' s e (by rwa [← hl, List.take_length] at h)
theorem range0 {X : Type} {L : List X} {f : X → ℕ} {n : ℕ} (h : L.map f = List.range n) {b : Usize} (hb : b.val = n) :
    L.map f = List.range' (0#usize).val (b.val - (0#usize).val) := by rw [h, hb, List.range_eq_range']; rfl
theorem pre_flat {X Y : Type} {p L : List X} (h : p <+: L) (g : X → List Y) (a b : List Y) : a ++ p.flatMap g <+: a ++ L.flatMap g ++ b := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨q.flatMap g ++ b, by simp⟩
theorem pre_map {X Y : Type} {p L : List X} (h : p <+: L) (g : X → Y) (a b : List Y) : a ++ p.map g <+: a ++ L.map g ++ b := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨q.map g ++ b, by simp⟩

variable {κ : ℕ} {t : Fq} {s : shows.Show} {L L' : Lin κ Fq} {n n' : ℕ}
/-- The part of low degree of a sum, at the point. -/
def lowOf (t : Fq) (L : Lin κ Fq) : Fq := L.held + At κ t L.cst
theorem IsLin.to (h : IsLin t s L n) (ht : L.terms = L'.terms) (hl : lowOf t L = lowOf t L') (hn : n ≤ n') : IsLin t s L' n' :=
  ⟨by have := h.1; unfold Lin.toShow at this ⊢; rw [← ht]; exact (show L.held + _ = L'.held + _ from hl) ▸ this, ht ▸ h.2.trans hn⟩
@[simp] theorem terms_add : (L + L').terms = L.terms ++ L'.terms := rfl
@[simp] theorem terms_zero : (0 : Lin κ Fq).terms = [] := rfl
@[simp] theorem terms_smul (c : Fq) : (c • L).terms = L.terms.map fun x => (x.1, c • x.2) := rfl
@[simp] theorem terms_sub : (L - L').terms = L.terms ++ L'.terms.map fun x => (x.1, (-1 : Fq) • x.2) := rfl
@[simp] theorem terms_pub (c : Fin κ → Fq) : (Lin.ofPub c : Lin κ Fq).terms = [] := rfl
@[simp] theorem terms_held (c : Fq) : (Lin.ofHeld c : Lin κ Fq).terms = [] := rfl
@[simp] theorem terms_total (l : List (Lin κ Fq)) : (Lin.total l).terms = l.flatMap (·.terms) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ← ih]; rfl
@[simp] theorem low_add : lowOf t (L + L') = lowOf t L + lowOf t L' := by
  show L.held + L'.held + At κ t (L.cst + L'.cst) = _; rw [map_add, lowOf, lowOf]; ring
@[simp] theorem low_zero : lowOf t (0 : Lin κ Fq) = 0 := by show (0 : Fq) + At κ t 0 = 0; simp
@[simp] theorem low_smul (c : Fq) : lowOf t (c • L) = c * lowOf t L := by
  show c • L.held + At κ t (c • L.cst) = _; rw [map_smul, lowOf]; simp only [smul_eq_mul]; ring
@[simp] theorem low_sub : lowOf t (L - L') = lowOf t L - lowOf t L' := by
  show lowOf t (L + (-1 : Fq) • L') = _; rw [low_add, low_smul]; ring
@[simp] theorem low_pub (c : Fin κ → Fq) : lowOf t (Lin.ofPub c : Lin κ Fq) = At κ t c := zero_add _
@[simp] theorem low_held (c : Fq) : lowOf t (Lin.ofHeld c : Lin κ Fq) = c := by show c + At κ t 0 = c; simp
@[simp] theorem low_total (l : List (Lin κ Fq)) : lowOf t (Lin.total l) = (l.map (lowOf t)).sum := by
  induction l with
  | nil => exact low_zero
  | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih, ← low_add]; rfl
theorem IsLin.snoc {X : Type} {T : X → Lin κ Fq} {pre : List X} {x : X} (h : IsLin t s (L + Lin.total (pre.map T) + T x) n) :
    IsLin t s (L + Lin.total ((pre ++ [x]).map T)) n := h.to (by simp) (by simp [add_assoc]) le_rfl
theorem lin_new (k : shows.Kind) : shows.Show.new k ⦃ s => IsLin t s (0 : Lin κ Fq) 0 ∧ s.kind = k ⦄ :=
  spec_mono (show_new k) fun s h => ⟨⟨by
    have : (0 : Lin κ Fq).toShow (At κ t) = ⟨[], 0⟩ := congrArg (Show.mk []) (low_zero (t := t))
    exact this ▸ h.1, le_rfl⟩, h.2⟩
theorem lin_plus (h : IsLin t s L n) {a : U32} {u : Fq} (ha : Is a u) :
    s.plus a ⦃ s' => IsLin t s' (L + Lin.ofHeld u) n ∧ s'.kind = s.kind ⦄ :=
  spec_mono (show_plus h.1 ha) fun s' h' => ⟨⟨by
    have : (L + Lin.ofHeld u).toShow (At κ t) = ⟨(L.toShow (At κ t)).pairs, (L.toShow (At κ t)).lin + u⟩ := by
      unfold Lin.toShow; congr 1
      · simp
      · exact low_add.trans (by rw [low_held]; rfl)
    exact this ▸ h'.1, by simpa using h.2⟩, h'.2⟩
theorem bitLin_neg (a : Fq) (δ : Fin κ → Fq) (w : Fq) : bitLin a δ (fun _ => -w) = (-1 : Fq) • bitLin a δ fun _ => w := by
  show _ = Lin.mk _ _ _
  simp only [bitLin, List.map_cons, List.map_nil, smul_zero]
  congr 1
  · congr 2; funext s; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
  · funext s; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
end Refine.GyreHelpedBatch.Attempt
