import Aggregate.Inner.Proof.BoolHalf.Aff
import Aggregate.Unregistered.Statement.Inner.BoolDefs

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ
open Aggregate.Iop.Front Aggregate.Iop.Inner.Sum
open Aggregate.Iop.Inner.BoolProof (Seg drop_drop aff_pulled)
open scoped Classical

namespace Aggregate.Iop.Inner.Any.BoolK

namespace Aff

variable {E : Type} [Field E]

theorem seg_top : Seg 8 12 fun p : ℕ → E => top p := Seg.prodIco 8 (fun k => Seg.coord k) 12 (by norm_num)

theorem seg_eq1 (a : E) (k : ℕ) : Seg k (k + 1) fun p : ℕ → E => 1 + a + p k := (Seg.const _ _ _).add (Seg.coord k)

theorem seg_eh (r : ℕ → E) : Seg 7 12 (eh r) := Seg.prodIco 7 (fun k => seg_eq1 (r k) k) 12 (by norm_num)

theorem seg_bs (r : ℕ → E) : Seg 7 12 (bs r) :=
  (seg_eh r).add ((seg_top.cmul (top r)).mul' (seg_eq1 (r 7) 7) (by norm_num) (by norm_num))

def off (tl : ℕ) : Set ℕ := {k | k < 23 ∧ (k < tl ∨ 12 ≤ k)}

theorem aff_own (tl : ℕ) (h : tl ≤ 12) (T : ℕ → E) : AffOn (off tl) (ownExt tl T) := by
  let σ : ℕ → ℕ := fun k => if k < 6 then 17 + k else if k < 6 + tl then k - 6 else 12 + (k - (6 + tl))
  have e : ∀ p : ℕ → E, own tl p = fun k => p (σ k) := fun p => by
    funext k; simp only [own, σ]; split_ifs <;> rfl
  have := affOn_comp (aff_ext1 (tl + 11) T) σ (off tl)
    (fun k hk => by simp only [σ, off, Set.mem_setOf_eq]; split_ifs <;> omega)
    (fun k hk k' hk' => by simp only [σ]; split_ifs <;> omega)
  have e2 : ownExt tl T = fun p => ∑ u ∈ range (2 ^ (tl + 11)), eqv (tl + 11) (fun k => p (σ k)) u * T u := by
    funext p; rw [ownExt, e]
  rw [e2]; exact this

theorem mul_off {tl : ℕ} {f g : (ℕ → E) → E} (hf : Seg tl 12 f) (hg : AffOn (off tl) g) :
    AffOn (Set.Iio 23) fun p => f p * g p :=
  aff_mul hf hg (fun k h h' => by have := h.1; have := h.2; have := h'.2; omega)
    (fun k h => by have := h.2; show k < 23; omega) fun k h => h.1

variable (D : Drawn E) {K : Type} [Field K] [Algebra K E] (B : Bool8 K E)

theorem aff_mat : AffOn (Set.Iio 23) (mat B D) :=
  AffOn.sum _ fun ρ _ => AffOn.sum _ fun x _ =>
    ((mul_off (seg_bs _) (aff_own 7 (by norm_num) _)).const_mul _).add
      ((mul_off seg_top (aff_own 8 (by norm_num) _)).const_mul _)

theorem aff_rr : AffOn (Set.Iio 23) (rr B D) := by
  have hp : ∀ wt, Seg 12 23 fun p => Bool8.pulled D wt (drop 17 p) (eqv 5 (drop 12 p)) := fun wt =>
    aff_pulled D wt (s := Set.Ico 17 23) (t := Set.Ico 12 17) (fun b => Seg.eqvAt 17 6 b)
      (fun i => Seg.eqvAt 12 5 i) (fun k h h' => by have := h.1; have := h'.2; omega)
      (fun k h => ⟨by have := h.1; omega, h.2⟩) fun k h => ⟨h.1, by have := h.2; omega⟩
  have hsh : ∀ (q : ℕ → E) (J : Finset ℕ) (τ : ℕ → ℕ → ℕ), Seg 0 7 fun p : ℕ → E =>
      ∑ u ∈ range 5, ∑ j ∈ J, eqv 7 q (24 * u + j) * eqv 7 p (τ u j) := fun q J τ =>
    Seg.sum _ fun u _ => Seg.sum _ fun j _ => (Seg.eqv0 7 _).cmul _
  have ho : Seg 12 23 fun p : ℕ → E => (∑ l ∈ range 25, eqv 5 (drop 12 p) l * B.wo l) *
      Bool8.cr D (drop 17 p) 0 :=
    Seg.mul (b := 17) (Seg.sum _ fun l _ => (Seg.eqvAt 12 5 l).mulc _)
      (Seg.sum _ fun b _ => (Seg.eqvAt 17 6 b).mulc _) (by norm_num) (by norm_num)
  have m : ∀ {f g : (ℕ → E) → E}, Seg 12 23 f → Seg 0 7 g → AffOn (off 7) fun p => f p * g p := fun hf hg =>
    aff_mul hf hg (fun k h h' => by have := h.1; have := h'.2; omega) (fun k h => ⟨h.2, Or.inr h.1⟩)
      fun k h => ⟨by have := h.2; omega, Or.inl h.2⟩
  exact (mul_off (seg_eh _) (((m (hp _) (hsh D.rt (Ico 1 24) fun u j => 24 * u + j - 1)).add
    (m ho (hsh D.rt (range 24) fun u j => 24 * u + j))).const_mul _)).add
    (mul_off (seg_eh _) (m (hp _) (hsh D.zt (Ico 1 24) fun u j => 24 * u + j - 1)))

theorem aff_wrow (tl U : ℕ) (t0 : ℕ → ℕ) (x : Fin 2) : AffOn (Set.Iio 20) (wrow B D tl U t0 x) := by
  have sel : ∀ e, Seg 7 10 fun p : ℕ → E => eqv 3 (drop 7 p) e := fun e => Seg.eqvAt 7 3 e
  have yb : ∀ F : ℕ → E, Seg 10 14 fun p : ℕ → E =>
      ∑ y ∈ range 16, eqv 4 (drop 3 (drop 7 p)) y * F y := fun F => by
    simp only [drop_drop]; exact Seg.sum _ fun y _ => (Seg.eqvAt 10 4 y).mulc _
  have Q : ∀ F : ℕ → E, Seg 14 20 fun p : ℕ → E =>
      ∑ y ∈ range 64, eqv 6 (drop 7 (drop 7 p)) y * F y := fun F => by
    simp only [drop_drop]; exact Seg.sum _ fun y _ => (Seg.eqvAt 14 6 y).mulc _
  have hU : ∀ F : ℕ → E, Seg 12 20 fun p : ℕ → E =>
      ∑ y ∈ range U, eqv 8 (drop 5 (drop 7 p)) y * F y := fun F => by
    simp only [drop_drop]; exact Seg.sum _ fun y _ => (Seg.eqvAt 12 8 y).mulc _
  have cr0 : Seg 0 6 fun p : ℕ → E => Bool8.cr D p 0 := Seg.sum _ fun b _ => (Seg.eqv0 6 b).mulc _
  have g1 := ((((sel 2).add ((sel 5).cmul (B.g 1))).cmul (D.al 4)).mul (yb fun y => B.zk (16 + y))
    (by norm_num) (by norm_num)).mul (Q (eqv tl D.rt)) (by norm_num) (by norm_num)
  have g2 := (((((((sel 0).cmul (D.al 0)).add ((sel 1).cmul (D.al 1))).add
    ((sel 3).cmul (B.g 1 * D.al 2))).add ((sel 4).cmul (D.al 3))).mul (yb fun y => eqv 5 D.zy (16 + y))
    (by norm_num) (by norm_num)).mul (Q (eqv tl D.zt)) (by norm_num) (by norm_num))
  let s : Set ℕ := {k | k < 20 ∧ k ≠ 6}
  have gen : ∀ {g : (ℕ → E) → E}, Seg 7 20 g → AffOn s fun p => Bool8.cr D p 0 * g p := fun hg =>
    aff_mul (u := s) cr0 hg (fun k h h' => by have := h.2; have := h'.1; omega)
      (fun k h => ⟨by have := h.2; omega, by have := h.2; omega⟩)
      fun k h => ⟨h.2, by have := h.1; omega⟩
  let s' : Set ℕ := {k | k < 12 ∧ k ≠ 6}
  have hp : ∀ wt, AffOn s' fun p => Bool8.pulled D wt p (eqv 5 (drop 7 p)) := fun wt =>
    aff_pulled D wt (s := Set.Ico 0 6) (t := Set.Ico 7 12) (A := fun p => p) (fun b => Seg.eqv0 6 b)
      (fun i => Seg.eqvAt 7 5 i) (fun k h h' => by have := h.2; have := h'.1; omega)
      (fun k h => ⟨by have := h.2; omega, by have := h.2; omega⟩)
      fun k h => ⟨h.2, by have := h.1; omega⟩
  have un : ∀ {f : (ℕ → E) → E}, AffOn s' f → ∀ F : ℕ → E, AffOn s fun p => f p *
      ∑ y ∈ range U, eqv 8 (drop 5 (drop 7 p)) y * F y := fun hf F =>
    aff_mul hf (hU F) (fun k h h' => by have := h.1; have := h'.1; omega)
      (fun k h => ⟨by have := h.1; omega, h.2⟩) fun k h => ⟨h.2, by have := h.1; omega⟩
  have six : ∀ {f g : (ℕ → E) → E}, AffOn {6} f → AffOn s g → AffOn (Set.Iio 20) fun p => f p * g p :=
    fun hf hg => aff_mul hf hg (fun k h h' => h'.2 h) (fun k h => by rw [h]; exact (by norm_num : 6 < 20))
      fun k h => h.1
  have one := (AffOn.const ({6} : Set ℕ) (1 : E)).add (AffOn.coord 6)
  by_cases hx : x = 0
  · have e := (six one (gen g1)).add
      (six (AffOn.coord 6) (un ((hp B.wb0).const_mul (D.al 4)) fun u => eqv tl D.rt (t0 u)))
    convert e using 1
    funext p; simp only [wrow, if_pos hx]
  · have e := (six one (gen g2)).add (six (AffOn.coord 6) (un (hp (B.wb1 D)) fun u => eqv tl D.zt (t0 u)))
    convert e using 1
    funext p; simp only [wrow, if_neg hx]

theorem len_le : ∀ q : Fin 4, linkLen q ≤ 17 := by decide

theorem aff_link (q : Fin 4) (l : Link E) : AffOn (Set.Iio 23) (linkWeight q l) := by
  have h := len_le q
  have h1 : Seg (linkLen q) 17 fun p : ℕ → E =>
      ∏ k ∈ Ico (linkLen q) 17, if (linkBase q).testBit k then p k else 1 + p k :=
    Seg.prodIco (linkLen q) (fun k => by
      split_ifs
      exacts [Seg.coord k, (Seg.const _ _ 1).add (Seg.coord k)]) 17 h
  let s : Set ℕ := {k | k < 23 ∧ (k < linkLen q ∨ 17 ≤ k)}
  have h2 : AffOn s fun p : ℕ → E => ∑ b ∈ range 64, ∑ j ∈ range (2 ^ linkLen q),
      eqv 6 (drop 17 p) b * eqv (linkLen q) p j * l.wt b j :=
    AffOn.sum _ fun b _ => AffOn.sum _ fun j _ =>
      (aff_mul (u := s) (Seg.eqvAt 17 6 b) (Seg.eqv0 (linkLen q) j)
        (fun k a a' => by have := a.1; have := a'.2; omega) (fun k a => ⟨a.2, Or.inr a.1⟩)
        fun k a => ⟨by have := a.2; omega, Or.inl a.2⟩).mul_const _
  exact aff_mul h2 h1 (fun k a a' => by have := a.2; have := a'.1; have := a'.2; omega)
    (fun k a => a.1) fun k a => by have := a.2; show k < 23; omega

theorem aff_sample (p1w : ℕ → E) : AffOn (Set.Iio 23) (sampleWeight B p1w) := by
  have h1 : Seg 17 23 fun p : ℕ → E =>
      ∏ k ∈ range 6, (1 + drop 17 p k * (1 + algebraMap K E B.x ^ 2 ^ k)) :=
    (AffOn.prod_range 6 (F := fun k (q : ℕ → E) => 1 + q k * (1 + algebraMap K E B.x ^ 2 ^ k))
      fun k => (AffOn.const _ 1).add ((AffOn.coord k).mul_const _)).drop 17
  have h2 : Seg 0 17 fun p : ℕ → E => eqPt 17 p1w p :=
    (AffOn.eqPt_right 17 p1w).mono fun _ h => ⟨Nat.zero_le _, h⟩
  exact Seg.iio (h1.mul' h2 (by norm_num) (by norm_num))

end Aff

theorem bool_aff : AffStmt := fun _ _ _ _ _ B D =>
  ⟨Aff.aff_rr D B, Aff.aff_mat D B, Aff.aff_wrow D B 7 5 _, Aff.aff_wrow D B 8 10 _, Aff.aff_link, Aff.aff_sample B⟩

end Aggregate.Iop.Inner.Any.BoolK
