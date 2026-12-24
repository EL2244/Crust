import Aggregate.Inner.Proof.BoolHalf.Defs
import Aggregate.Inner.Proof.Verifier.Sum

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ
open Aggregate.Iop.Front Aggregate.Iop.Inner.Sum
open scoped Classical

namespace Aggregate.Iop.Inner.BoolProof

variable {E : Type} [Field E]

def Seg (a b : ℕ) (f : (ℕ → E) → E) : Prop := AffOn (Set.Ico a b) f

namespace Seg
variable {a b c : ℕ} {f g : (ℕ → E) → E}

theorem eqvAt (a n j : ℕ) : Seg a (a + n) fun p : ℕ → E => eqv n (drop a p) j := (AffOn.eqv n j).drop a
theorem eqv0 (n j : ℕ) : Seg 0 n fun p : ℕ → E => eqv n p j :=
  (AffOn.eqv n j).mono fun _ h => ⟨Nat.zero_le _, h⟩
theorem const (a b : ℕ) (x : E) : Seg a b fun _ => x := AffOn.const _ x
theorem coord (k : ℕ) : Seg k (k + 1) fun p : ℕ → E => p k :=
  (AffOn.coord k).mono fun _ h => by rw [h]; exact ⟨le_rfl, Nat.lt_succ_self k⟩
theorem add (hf : Seg a b f) (hg : Seg a b g) : Seg a b fun p => f p + g p := AffOn.add hf hg
theorem cmul (x : E) (hf : Seg a b f) : Seg a b fun p => x * f p := AffOn.const_mul hf x
theorem mulc (x : E) (hf : Seg a b f) : Seg a b fun p => f p * x := AffOn.mul_const hf x
theorem sum {ι : Type} (I : Finset ι) {F : ι → (ℕ → E) → E} (h : ∀ i ∈ I, Seg a b (F i)) :
    Seg a b fun p => ∑ i ∈ I, F i p := AffOn.sum I h
theorem mul (hf : Seg a b f) (hg : Seg b c g) (hab : a ≤ b) (hbc : b ≤ c) :
    Seg a c fun p => f p * g p :=
  aff_mul hf hg (fun _ h h' => absurd h.2 (not_lt.2 h'.1)) (fun _ h => ⟨h.1, h.2.trans_le hbc⟩)
    fun _ h => ⟨hab.trans h.1, h.2⟩
theorem mul' (hg : Seg b c g) (hf : Seg a b f) (hab : a ≤ b) (hbc : b ≤ c) :
    Seg a c fun p => g p * f p := by
  simpa only [mul_comm] using hf.mul hg hab hbc
theorem iio (hf : Seg 0 b f) : AffOn (Set.Iio b) f := AffOn.mono hf fun _ h => h.2
theorem prodIco (a : ℕ) {F : ℕ → (ℕ → E) → E} (h : ∀ k, Seg k (k + 1) (F k)) :
    ∀ b, a ≤ b → Seg a b fun p => ∏ k ∈ Ico a b, F k p := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => simpa using const a a (1 : E)
  | succ b hb ih =>
    simp only [prod_Ico_succ_top hb]
    exact ih.mul (h b) hb (Nat.le_succ b)

end Seg

omit [Field E] in
theorem drop_drop (a b : ℕ) (p : ℕ → E) : drop a (drop b p) = drop (b + a) p := by
  funext k; simp only [drop, add_assoc]

variable (D : Drawn E)

theorem aff_pulled (wt : ℕ → E) {s t u : Set ℕ} {A W : (ℕ → E) → ℕ → E}
    (hA : ∀ b, AffOn s fun p => eqv 6 (A p) b) (hW : ∀ i, AffOn t fun p => W p i)
    (hd : ∀ k ∈ s, k ∉ t) (hs : ∀ k ∈ s, k ∈ u) (ht : ∀ k ∈ t, k ∈ u) :
    AffOn u fun p => Bool8.pulled D wt (A p) (W p) := by
  have hc : ∀ d, AffOn s fun p => Bool8.cr D (A p) d := fun d =>
    AffOn.sum _ fun b _ => (hA b).mul_const _
  have hcs : ∀ x, AffOn t fun p => ∑ y ∈ range 5, W p (x + 5 * y) := fun x => AffOn.sum _ fun y _ => hW _
  exact AffOn.sum _ fun i _ => ((aff_mul (hc _) ((hW i).add (hcs _)) hd hs ht).add
    (aff_mul (hc _) (hcs _) hd hs ht)).mul_const _

variable {K : Type} [Field K] [Algebra K E] (B : Bool8 K E)

theorem aff_rr : AffOn (Set.Iio 19) (B.rr D) := by
  have hp : ∀ wt, Seg 8 19 fun p => Bool8.pulled D wt (drop 13 p) (eqv 5 (drop 8 p)) := fun wt =>
    aff_pulled D wt (s := Set.Ico 13 19) (t := Set.Ico 8 13) (fun b => Seg.eqvAt 13 6 b)
      (fun i => Seg.eqvAt 8 5 i) (fun k h h' => by have := h.1; have := h'.2; omega)
      (fun k h => ⟨by have := h.1; omega, h.2⟩) fun k h => ⟨h.1, by have := h.2; omega⟩
  have hsh : ∀ (q : ℕ → E) (J : Finset ℕ) (τ : ℕ → ℕ → ℕ), Seg 0 8 fun p : ℕ → E =>
      ∑ u ∈ range 10, ∑ j ∈ J, eqv 8 q (24 * u + j) * eqv 8 p (τ u j) := fun q J τ =>
    Seg.sum _ fun u _ => Seg.sum _ fun j _ => (Seg.eqv0 8 _).cmul _
  have ho : Seg 8 19 fun p : ℕ → E => (∑ l ∈ range 25, eqv 5 (drop 8 p) l * B.wo l) *
      Bool8.cr D (drop 13 p) 0 :=
    Seg.mul (b := 13) (Seg.sum _ fun l _ => (Seg.eqvAt 8 5 l).mulc _)
      (Seg.sum _ fun b _ => (Seg.eqvAt 13 6 b).mulc _) (by norm_num) (by norm_num)
  exact Seg.iio (((((hp _).mul' (hsh D.rt (Ico 1 24) fun u j => 24 * u + j - 1) (by norm_num) (by norm_num)).add
    (ho.mul' (hsh D.rt (range 24) fun u j => 24 * u + j) (by norm_num) (by norm_num))).cmul _).add
    ((hp _).mul' (hsh D.zt (Ico 1 24) fun u j => 24 * u + j - 1) (by norm_num) (by norm_num)))

theorem aff_wrow : AffOn (Set.Iio 20) (B.wrow D) := by
  have sel : ∀ e, Seg 7 10 fun p : ℕ → E => eqv 3 (drop 7 p) e := fun e => Seg.eqvAt 7 3 e
  have yb : ∀ F : ℕ → E, Seg 10 14 fun p : ℕ → E =>
      ∑ y ∈ range 16, eqv 4 (drop 3 (drop 7 p)) y * F y := fun F => by
    simp only [drop_drop]; exact Seg.sum _ fun y _ => (Seg.eqvAt 10 4 y).mulc _
  have Q : ∀ F : ℕ → E, Seg 14 20 fun p : ℕ → E =>
      ∑ y ∈ range 64, eqv 6 (drop 7 (drop 7 p)) y * F y := fun F => by
    simp only [drop_drop]; exact Seg.sum _ fun y _ => (Seg.eqvAt 14 6 y).mulc _
  have U : ∀ F : ℕ → E, Seg 12 20 fun p : ℕ → E =>
      ∑ y ∈ range 10, eqv 8 (drop 5 (drop 7 p)) y * F y := fun F => by
    simp only [drop_drop]; exact Seg.sum _ fun y _ => (Seg.eqvAt 12 8 y).mulc _
  have cr0 : Seg 0 6 fun p : ℕ → E => Bool8.cr D p 0 := Seg.sum _ fun b _ => (Seg.eqv0 6 b).mulc _
  have g1 := ((((sel 2).add ((sel 5).cmul (B.g 1))).cmul (D.al 4)).mul (yb fun y => B.zk (16 + y))
    (by norm_num) (by norm_num)).mul (Q (eqv 8 D.rt)) (by norm_num) (by norm_num)
  have g2 := (((((((sel 0).cmul (D.al 0)).add ((sel 1).cmul (D.al 1))).add
    ((sel 3).cmul (B.g 1 * D.al 2))).add ((sel 4).cmul (D.al 3))).mul (yb fun y => eqv 5 D.zy (16 + y))
    (by norm_num) (by norm_num)).mul (Q (eqv 8 D.zt)) (by norm_num) (by norm_num))
  let s : Set ℕ := {k | k < 20 ∧ k ≠ 6}
  have gen := aff_mul (u := s) cr0 (g1.add g2) (fun k h h' => by have := h.2; have := h'.1; omega)
    (fun k h => ⟨by have := h.2; omega, by have := h.2; omega⟩)
    fun k h => ⟨h.2, by have := h.1; omega⟩
  let s' : Set ℕ := {k | k < 12 ∧ k ≠ 6}
  have hp : ∀ wt, AffOn s' fun p => Bool8.pulled D wt p (eqv 5 (drop 7 p)) := fun wt =>
    aff_pulled D wt (s := Set.Ico 0 6) (t := Set.Ico 7 12) (A := fun p => p) (fun b => Seg.eqv0 6 b)
      (fun i => Seg.eqvAt 7 5 i) (fun k h h' => by have := h.2; have := h'.1; omega)
      (fun k h => ⟨by have := h.2; omega, by have := h.2; omega⟩)
      fun k h => ⟨h.2, by have := h.1; omega⟩
  have un : ∀ {f : (ℕ → E) → E}, AffOn s' f → ∀ F : ℕ → E, AffOn s fun p => f p *
      ∑ y ∈ range 10, eqv 8 (drop 5 (drop 7 p)) y * F y := fun hf F =>
    aff_mul hf (U F) (fun k h h' => by have := h.1; have := h'.1; omega)
      (fun k h => ⟨by have := h.1; omega, h.2⟩) fun k h => ⟨h.2, by have := h.1; omega⟩
  have six : ∀ {f g : (ℕ → E) → E}, AffOn {6} f → AffOn s g → AffOn (Set.Iio 20) fun p => f p * g p :=
    fun hf hg => aff_mul hf hg (fun k h h' => h'.2 h) (fun k h => by rw [h]; exact (by norm_num : 6 < 20))
      fun k h => h.1
  exact (six ((AffOn.const _ 1).add (AffOn.coord 6)) gen).add (six (AffOn.coord 6)
    ((un ((hp B.wb0).const_mul (D.al 4)) fun u => eqv 8 D.rt (24 * u)).add
      (un (hp (B.wb1 D)) fun u => eqv 8 D.zt (24 * u))))

theorem aff_link {logLen : ℕ} (h : logLen ≤ 13) (l : Link E) :
    AffOn (Set.Iio 19) (Bool8.linkWeight logLen l) := by
  have h1 : Seg logLen 13 fun p : ℕ → E =>
      ∏ k ∈ Ico logLen 13, if (7168 : ℕ).testBit k then p k else 1 + p k :=
    Seg.prodIco logLen (fun k => by
      split_ifs
      exacts [Seg.coord k, (Seg.const _ _ 1).add (Seg.coord k)]) 13 h
  let s : Set ℕ := {k | k < 19 ∧ (k < logLen ∨ 13 ≤ k)}
  have h2 : AffOn s fun p : ℕ → E => ∑ b ∈ range 64, ∑ j ∈ range (2 ^ logLen),
      eqv 6 (drop 13 p) b * eqv logLen p j * l.wt b j :=
    AffOn.sum _ fun b _ => AffOn.sum _ fun j _ => (aff_mul (u := s) (Seg.eqvAt 13 6 b) (Seg.eqv0 logLen j)
      (fun k a a' => by have := a.1; have := a'.2; omega) (fun k a => ⟨a.2, Or.inr a.1⟩)
      fun k a => ⟨by have := a.2; omega, Or.inl a.2⟩).mul_const _
  exact aff_mul h2 h1 (fun k a a' => by have := a.2; have := a'.1; have := a'.2; omega)
    (fun k a => a.1) fun k a => by have := a.2; show k < 19; omega

theorem aff_sample (p1w : ℕ → E) : AffOn (Set.Iio 19) (B.sampleWeight p1w) := by
  have h1 : Seg 13 19 fun p : ℕ → E =>
      ∏ k ∈ range 6, (1 + drop 13 p k * (1 + algebraMap K E B.x ^ 2 ^ k)) :=
    (AffOn.prod_range 6 (F := fun k (q : ℕ → E) => 1 + q k * (1 + algebraMap K E B.x ^ 2 ^ k))
      fun k => (AffOn.const _ 1).add ((AffOn.coord k).mul_const _)).drop 13
  have h2 : Seg 0 13 fun p : ℕ → E => eqPt 13 p1w p :=
    (AffOn.eqPt_right 13 p1w).mono fun _ h => ⟨Nat.zero_le _, h⟩
  exact Seg.iio (h1.mul' h2 (by norm_num) (by norm_num))

theorem aff_msg (w : ℕ → W) : AffOn (Set.Iio 20) (msgAt (E := E) w) := by
  refine AffOn.sum _ fun i _ => ?_
  have h1 : Seg 0 6 fun p : ℕ → E => ∑ b ∈ range 64, if (w i).getLsbD b then eqv 6 p b else 0 :=
    Seg.sum _ fun b _ => by
      split_ifs
      exacts [Seg.eqv0 6 b, Seg.const _ _ 0]
  have h3 : AffOn {6} fun p : ℕ → E => if i < 26 then p 6 else 1 + p 6 := by
    split_ifs
    exacts [AffOn.coord 6, (AffOn.const _ 1).add (AffOn.coord 6)]
  refine aff_mul (aff_mul (u := {k | k < 20 ∧ k ≠ 6}) h1 (Seg.eqvAt 7 13 _)
    (fun k h h' => by have := h.2; have := h'.1; omega)
    (fun k h => ⟨by have := h.2; omega, by have := h.2; omega⟩)
    fun k h => ⟨h.2, by have := h.1; omega⟩) h3 (fun k h h' => h.2 h') (fun k h => h.1)
    fun k h => by rw [h]; exact (by norm_num : 6 < 20)

theorem bool_aff : AffStmt := fun _ _ _ _ _ B D =>
  ⟨aff_rr D B, aff_wrow D B, fun _ h l => aff_link h l, aff_sample B, aff_msg⟩

end Aggregate.Iop.Inner.BoolProof
