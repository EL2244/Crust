import Aggregate.Circuit.Proof.Fidelity.OpenTape
import Aggregate.Trees.Proof.CoreKec
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Opening Aggregate.Iop.Keccak

/-! # The linear check in a circuit: the rows force the listing -/

open Finset hiding val
namespace Aggregate.Tree.Core
open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths
open Aggregate.Iop.Fidelity.Walk hiding rounds
open Aggregate.Iop.Fidelity.Top (Tied)
open Aggregate.Iop.Fields (K E4)
open Aggregate.More

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K} {lb : R → ℕ → R}

theorem spec_sparse (r : List (Lc R)) : Spec X σ (sparse X.O r) fun t =>
    ∀ i < 7, vals φ σ t i = eqv 6 (vals φ σ r) (2 ^ i - 1) := by
  refine (spec_turns _ (fun d (x : List (Lc R) × List (Lc R)) =>
    TabV φ σ x.1 (d.length + 1) (fun i => ∏ j ∈ range (i + 1), vals φ σ r j) ∧
    TabV φ σ x.2 (d.length + 1) fun i => ∏ j ∈ range (i + 1), (1 + vals φ σ r (5 - j))) _ (fun d k rest x e =>
      (V.mul φ _ _).bind fun p => (spec_notMul φ _ _).bind fun q => .pure fun _ hq hp h => ?_) _ [] _ rfl).bind
    fun x => (spec_seq _ (fun t c => val φ σ c = if t = 5 then (1 + vals φ σ r 5) * vals φ σ x.1 4
      else vals φ σ x.1 (t - 1) * vals φ σ x.2 (5 - t)) _ fun t _ => ?_).bind fun mid => .pure fun h1 hm hx i hi => ?_
  · have : k = d.length + 1 := by
      have e : List.range 6 = (0 :: d) ++ k :: rest := congrArg (0 :: ·) e
      exact (range_split e).1
    subst this
    rw [List.length_append]
    exact ⟨TabV.snoc φ h.1 (by rw [hp, vals_last, h.1.1, h.1.eq (d.length + 1 - 1), prod_range_succ _ (d.length + 1)]; rfl),
      TabV.snoc φ h.2 (by rw [hq, vals_last, h.2.1, h.2.eq (d.length + 1 - 1), prod_range_succ _ (d.length + 1), mul_comm]; rfl)⟩
  · split_ifs
    · exact spec_notMul φ _ _
    · exact V.mul φ _ _
  obtain ⟨a, b⟩ := hx ⟨⟨rfl, fun i (hi : i < 1) => by interval_cases i; simp⟩,
    ⟨rfl, fun i (hi : i < 1) => by interval_cases i; simp [V.val_compl φ h1]⟩⟩
  rcases hm with _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨m5, _ | _⟩⟩⟩⟩⟩
  have a : ∀ i < 6, _ := a.2
  have b : ∀ i < 6, _ := b.2
  interval_cases i <;> simp [m1, m2, m3, m4, m5, a, b, eqv, prod_range_succ, Nat.testBit] <;> ring

theorem rc_eq : ∀ j < 2, ∀ o < 6, rc.getD (6 * j + o) 0 = Keccak.rc j o ∧
    ∀ z < 64, (Keccak.rc j o).testBit z → z ∈ (range 7).image fun t => 2 ^ t - 1 := by decide +kernel

theorem sum_bits (f : ℕ → E4) {w : ℕ} (h : ∀ z < 64, w.testBit z → z ∈ (range 7).image fun t => 2 ^ t - 1) :
    (((List.range 7).filter fun t => w.testBit (2 ^ t - 1)).map fun t => f (2 ^ t - 1)).sum =
      ∑ z : Fin 64, f z * bitOf w z := by
  rw [← List.sum_toFinset _ (List.nodup_range.filter _), List.toFinset_filter, List.toFinset_range, sum_filter,
    ← sum_image (s := range 7) (g := fun t => 2 ^ t - 1) (f := fun z => if w.testBit z then f z else 0) (by decide),
    sum_subset (s₂ := range 64) (by decide) fun z hz hn => if_neg fun e => hn (h z (mem_range.1 hz) e),
    ← Fin.sum_univ_eq_sum_range (fun z => if w.testBit z then f z else 0) 64]
  exact sum_congr rfl fun z _ => by unfold bitOf; split_ifs <;> simp

theorem sum_words (cc ands : ℕ → E4) (g : Carried E4 → E4) : ((colWords cc ands).map g).sum =
    ∑ l ∈ range 25, (g (0, .inl (24 + l), cc l) + g (1, .inl (24 + l), cc l)) +
    ∑ l ∈ range 7, (g (4, .inl (49 + l), cc l) + g (5, .inl (49 + l), cc l)) +
    ∑ l ∈ range 8, g (5, .inl (56 + l), cc (17 + l)) + ∑ i ∈ range 24, g (2, .inl i, ands i) := by
  simp [colWords, lane, List.finRange_succ, List.range_succ, sum_range_succ]
  abel

variable {k : Kind} {ly : Layout}
theorem Laid.onJ (L : Laid k ly) (r : List (Lc R)) : val φ σ (Core.onJ k r) = Keccak.onJ ly (vals φ σ r) := by rw [L.eq]; rfl
theorem Laid.onB (L : Laid k ly) (r : List (Lc R)) (i : ℕ) : val φ σ (Core.onB k r i) = Keccak.onB ly (vals φ σ r) i := by
  rw [L.eq]; rfl
theorem Laid.banks (L : Laid k ly) : Keccak.banks ly 0 = ∅ ∧ Keccak.banks ly 1 = range k.nb ∧
    Keccak.banks ly 2 = Ico k.nb (k.nb + k.na) := by rw [L.eq, range_eq_Ico]; exact ⟨rfl, rfl, rfl⟩

theorem spec_constants (L : Laid k ly) (b : Bottom R) : Spec X σ (constants X.O k b) fun c =>
    ∀ f, b.Is φ σ f → val φ σ c = f.claim + known ly f := by
  have two := V.two φ X
  have full (b : ℕ → E4) (i : ℕ) : ∏ j ∈ range i, (1 + b j + b j) = 1 :=
    prod_eq_one fun j _ => by linear_combination b j * two
  refine (spec_sparse (φ := φ) _).bind fun lam => spec_scope ((spec_seq _ _ _ fun _ _ => V.mul φ _ _).bind fun kap =>
    (spec_byBits (fun i => val φ σ (onB k b.last.r i)) (fun i => 1 + val φ σ (onB k b.last.r i)) (fun a => 1 + val φ σ a)
      k.nb k.lf (fun _ i _ => by rw [full, mul_one]) (fun i _ p => (V.mul φ _ _).mono fun _ _ e => by
        rw [e, full]; linear_combination -val φ σ (onB k b.last.r i) * two) fun i _ p => (V.mulAdd φ _ _ _).mono
        fun _ _ e => by rw [e, V.val_add]; ring).bind fun ge => (V.mul φ _ _).bind fun p =>
    (spec_seq _ _ _ fun _ _ => V.dot φ _ _).bind fun d => (spec_dotAdd φ _ _ _).mono
      fun c h1 hc hd hp hg hk hl f ⟨hf, _, hcar⟩ => ?_)
  have s : val φ σ ((ge.map (Fidelity.compl X.O)).getD []) = ∑ x ∈ range k.nb, eqv ly.lf (Keccak.onB ly f.r) x := by
    rw [Nat.mod_eq_of_lt (by have := L.nb; omega)] at hg
    simp only [L.onB, hf.2.2.2] at hg
    rw [L.lf]; cases ge
    · exact (V.val_nil φ).trans hg
    · exact (V.val_compl φ h1 _).trans hg
  have bits (j) (hj : j < 2) (o) (ho : o < 6) : val φ σ (sum X.O (((List.range 7).filter fun t =>
      (rc.getD (6 * j + o) 0).testBit (2 ^ t - 1)).map (nth lam))) = ∑ z : Fin 64, eqv 6 f.r z * bitOf (Keccak.rc j o) z := by
    rw [V.val_sum, (rc_eq j hj o ho).1, ← sum_bits _ (rc_eq j hj o ho).2, List.map_map, ← hf.2.2.2]
    exact congrArg _ (List.map_congr_left fun t ht => hl t (List.mem_range.1 (List.mem_filter.1 ht).1))
  rcases hd with _ | ⟨⟨-, d0⟩, _ | ⟨⟨-, d1⟩, _ | _⟩⟩
  rcases hk with _ | ⟨k5, _ | ⟨k4, _ | ⟨k3, _ | ⟨k2, _ | ⟨k1, _ | ⟨k0, _ | _⟩⟩⟩⟩⟩⟩
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, sum_range_succ, range_zero, sum_empty,
    V.vals_cons_zero, V.vals_cons_succ, bits 0 (by omega), bits 1 (by omega), k0, k1, k2, k3, k4, k5, val_nth,
    Nat.ofNat_pos, Nat.one_lt_ofNat, Nat.lt_add_one, Nat.reduceLT, V.val_add, s, L.onJ, hf.2.2.2] at d0 d1 hc hp
  rw [hc, d0, d1, hp, hf.1, known, hcar, bottomWords, List.map_append, List.sum_append, sum_words]
  simp [Keccak.constants, jf, L.banks.1, L.banks.2.1]
  ring

theorem spec_bankTable (k : Kind) (r c : List (Lc R)) : Spec X σ (bankTable X.O k r c) fun t =>
    let u i := val φ σ (onB k r i) * vals φ σ c (6 + i); let w i := (1 + val φ σ (onB k r i)) * (1 + vals φ σ c (6 + i))
    t.1.length = k.lf ∧ ∀ i < k.lf, 1 + vals φ σ (t.1.getD i []) 0 = w i ∧ vals φ σ (t.1.getD i []) 1 = u i ∧
      vals φ σ (t.1.getD i []) 2 = w i * ∏ j ∈ range i, (w j + u j) := by
  have two := V.two φ X
  refine (spec_turns _ (fun d (t : List (List (Lc R)) × Lc R) =>
    let u i := val φ σ (onB k r i) * vals φ σ c (6 + i); let w i := (1 + val φ σ (onB k r i)) * (1 + vals φ σ c (6 + i))
    (t.1.length = d.length ∧ ∀ i < d.length, 1 + vals φ σ (t.1.getD i []) 0 = w i ∧ vals φ σ (t.1.getD i []) 1 = u i ∧
      vals φ σ (t.1.getD i []) 2 = w i * ∏ j ∈ range i, (w j + u j)) ∧ val φ σ t.2 = ∏ j ∈ range d.length, (w j + u j))
    _ (fun d i rest s e => ?_) _ [] _ rfl).mono fun t h1 h => by simpa using (h (by simp [V.val_one φ h1])).1
  obtain ⟨rfl, -⟩ := range_split (n := k.lf) e
  have step (a : Lc R) : Spec X σ (if d.length = 0 then pure (Fidelity.compl X.O a) else notMul X.O a s.2) fun x =>
      (d.length = 0 → val φ σ s.2 = 1) → val φ σ x = (1 + val φ σ a) * val φ σ s.2 := by
    split_ifs with h
    · exact .pure fun e h' => by rw [V.val_compl φ e, h' h, mul_one]
    · exact (spec_notMul φ _ _).mono fun _ _ h _ => h
  refine (V.mul φ _ _).bind fun t => (step _).bind fun g => (step _).bind fun full => .pure fun _ h3 h2 h1 ⟨⟨a, b⟩, h⟩ => ?_
  have z : d.length = 0 → val φ σ s.2 = 1 := fun e => by rw [h, e]; simp
  simp only [V.val_add, val_nth, h1, h] at h2 h3 z
  simp only [List.length_append, List.length_singleton, a, prod_range_succ, true_and]
  refine ⟨fun i hi => ?_, by rw [h3 z]; ring_nf; simp [two]⟩
  rcases (Nat.lt_succ_iff_lt_or_eq.1 hi) with hi | rfl
  · rw [List.getD_append _ _ _ _ (a ▸ hi)]; exact b i hi
  · rw [List.getD_append_right _ _ _ _ a.le, a, Nat.sub_self]
    simp [h1, h2 z]
    exact ⟨by ring, by left; ring⟩

theorem spec_banksBelow (t : List (List (Lc R))) (n : ℕ) (u w : ℕ → E4) : Spec X σ (banksBelow X.O t n) fun c =>
    (∀ i < t.length, 1 + vals φ σ (t.getD i []) 0 = w i ∧ vals φ σ (t.getD i []) 1 = u i ∧
      vals φ σ (t.getD i []) 2 = w i * ∏ j ∈ range i, (w j + u j)) → n < 2 ^ t.length → val φ σ c = under u w t.length n := by
  by_cases h : ∀ i < t.length, 1 + vals φ σ (t.getD i []) 0 = w i ∧ vals φ σ (t.getD i []) 1 = u i ∧
      vals φ σ (t.getD i []) 2 = w i * ∏ j ∈ range i, (w j + u j)
  · refine (spec_byBits u w (val φ σ) n _ (fun _ i hi => (h i hi).2.2) (fun i hi p => (V.mulAdd φ _ _ _).mono fun _ _ e => by
      rw [e, val_nth, val_nth, (h i hi).2.1, (h i hi).2.2, add_comm]) fun i hi p => (spec_notMul φ _ _).mono fun _ _ e => by
      rw [e, val_nth, (h i hi).1]).bind fun v => .pure fun _ e _ hn => ?_
    rw [Nat.mod_eq_of_lt hn] at e
    cases v
    · exact (V.val_nil φ).trans e
    · exact e
  · exact (spec_byBits (E := E4) 0 0 0 n _ (fun _ _ _ => by simp) (fun _ _ _ => (V.mulAdd φ _ _ _).mono fun _ _ _ => by simp)
      fun _ _ _ => (spec_notMul φ _ _).mono fun _ _ _ => by simp).bind fun _ => .pure fun _ _ h' => absurd h' h

theorem spec_laneSums (gam c : List (Lc R)) : Spec X σ (laneSums X.O order gam c) fun wt =>
    ∀ (f : Form E4) (s : ℕ → E4), TabV φ σ gam 25 (fun l => f.η ^ (l % 5 + 1) * pl f.r (l / 5)) →
      TabV φ σ c 64 (fun d => ∑ z ∈ range 64, eqv 6 f.r ((z + d) % 64) * s z) → ∀ x y : Fin 5, let S (z : Fin 64) := s z
      vals φ σ wt (lane x y) = Ga f S x y + ∑ y', (Ga f S (x + 1) y' + Gb f S (x + 4) y') := by
  refine (spec_each _ _ _ fun _ _ => V.mul φ _ _).bind fun p => (V.seqTab φ 5 _ _ fun _ _ => V.fix φ _).bind fun cx =>
    (V.seqTab φ 25 _ _ fun _ _ => V.fix φ _).mono fun wt _ hw hc hp f s hg hs x y => ?_
  intro S
  have g (x y : Fin 5) (d : Fin 2) : vals φ σ p (order.idxOf (2 * (x.1 + 5 * y.1) + d.1)) =
      if d = 0 then Ga f S x y else Gb f S x y := by
    have := d.2
    obtain ⟨r1, r2, r3, r4, r5, -⟩ := rho_eq x y
    have := getD_idxOf hp (i := 2 * (x + 5 * y) + d) (by revert x y d; decide +kernel) []
    rw [show (2 * (x + 5 * y) + d : ℕ) / 2 = x + 5 * y by omega, show (2 * (x + 5 * y) + d : ℕ) % 2 = d by omega, val_nth,
      val_nth, hg.eq _ r5, r3, r4, hs.eq _ (Nat.mod_lt _ (by omega))] at this
    refine this.trans ?_
    fin_cases d
    · simp only [Fin.zero_eta, if_true, Ga, S, shifted_eq, gamPi, add_zero, r1, Nat.mod_eq_of_lt (RHO x y).2]
    · simp only [Fin.mk_one, one_ne_zero, if_false, Gb, S, shifted_eq, gamPi, r2]
  have := x.2; have := y.2
  rw [hw.eq _ (by unfold lane; omega), V.val_add, val_nth, val_nth, show lane x y % 5 = x by unfold lane; omega,
    hc.eq x, V.val_sum, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, ← Fin.sum_univ_eq_sum_range _ 5]
  congr 1
  · exact g x y 0
  · refine sum_congr rfl fun y' _ => ?_
    have a := g (x + 1) y' 0; have b := g (x + 4) y' 1
    simp only [Fin.val_add, Fin.val_zero, add_zero, if_true, Fin.val_one, one_ne_zero, if_false] at a b
    simp only [Function.comp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, val_nth]
    exact congrArg₂ _ a b

theorem sum_lanes (q : ℕ → E4) (q0 : q 0 = 0) (q4 : q 4 = 0) {e e' : ℕ → E4} (he : ∀ i < 64, e' i = e i) (W : ℕ → E4)
    (F : Fin 5 → Fin 5 → E4) (hF : ∀ x y, W (lane x y) = F x y) :
    ∑ x, ∑ y, (([0, 1, 4, 5].map fun k => (laneColumn k (lane x y)).elim 0 fun c => q k * e' c).sum * F x y) =
      q 1 * (((List.range 16).map (fun l => (l, l)) ++ [(23, 22)]).map fun x : ℕ × ℕ => e x.2 * W x.1).sum +
      q 5 * (((List.range 25).map fun l => (l, 24 + l)).map fun x : ℕ × ℕ => e x.2 * W x.1).sum +
      q 1 * (([17, 18, 19, 20, 21, 22, 24].map fun l => (l, l - 1)).map fun x : ℕ × ℕ => e x.2 * W x.1).sum := by
  simp [← hF, Fin.sum_univ_five, laneColumn, lane, List.range_succ, q0, q4, he]
  ring

theorem sum_carried (q : ℕ → E4) (q0 : q 0 = 0) (q4 : q 4 = 0) {e e' : ℕ → E4} (he : ∀ i < 64, e' i = e i)
    (cc ands own sc : ℕ → E4) :
    ((bottomWords cc ands own sc).map fun x => x.2.1.elim (fun c => q x.1 * x.2.2 * e' c) fun _ => 0).sum =
      sc 5 * (q 1 * (((List.range 25).map fun l => (l, 24 + l)).map fun x : ℕ × ℕ => cc x.1 * e x.2).sum +
      q 5 * (((List.range 7).map fun l => (l, 49 + l)).map fun x : ℕ × ℕ => cc x.1 * e x.2).sum +
      q 5 * (((List.range' 17 8).map fun l => (l, 39 + l)).map fun x : ℕ × ℕ => cc x.1 * e x.2).sum +
      q 2 * (((List.range 24).map fun l => (l, l)).map fun x : ℕ × ℕ => ands x.1 * e x.2).sum) := by
  rw [bottomWords, List.map_append, List.sum_append, sum_words]
  simp [Keccak.constants, List.range_succ, List.range'_succ, sum_range_succ, q0, q4, he]
  ring

theorem spec_pairs {ι : Type} (f g : ι → Lc R) (l : List ι) : Spec X σ (dot X.O (l.map f) (l.map g)) fun c =>
    val φ σ c = (l.map fun x => val φ σ (f x) * val φ σ (g x)).sum :=
  (V.dot φ _ _).mono fun _ _ h => by
    rw [h.2, List.length_map]
    clear h
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.length_cons, sum_range_succ', List.map_cons (f := fun x => _ * _), List.sum_cons, ← ih, add_comm]; rfl

theorem spec_lastTest (L : Laid k ly) (b : Bottom R) (a : Lc R) (c s : List (Lc R)) :
    Spec X σ (lastTest X.O k b a c s) fun _ => ∀ f, b.Is φ σ f → 6 ≤ c.length →
      lastSum ly f (vals φ σ c) (fun z => vals φ σ s z) = val φ σ a := by
  have two := V.two φ X
  let u i := val φ σ (onB k b.last.r i) * vals φ σ c (6 + i)
  let w i := (1 + val φ σ (onB k b.last.r i)) * (1 + vals φ σ c (6 + i))
  refine (V.eqWires φ _).bind fun col => (spec_bankTable (φ := φ) _ _ _).bind fun t => (V.correlate φ _ _).bind fun r =>
    (spec_laneSums (φ := φ) _ _).bind fun wt => (spec_banksBelow (φ := φ) _ _ u w).bind fun s1 => (V.mul φ _ _).bind fun p =>
    (spec_pairs (φ := φ) _ _ _).bind fun b0 => (spec_pairs (φ := φ) _ _ _).bind fun b1 => (V.mul φ _ _).bind fun p' =>
    (spec_pairs (φ := φ) _ _ _).bind fun b2 => (spec_pairs (φ := φ) _ _ _).bind fun k0 =>
    (spec_pairs (φ := φ) _ _ _).bind fun k1 => (spec_pairs (φ := φ) _ _ _).bind fun k2 =>
    (spec_banksBelow (φ := φ) _ _ u w).bind fun s2 => (V.mul φ _ _).bind fun q => (spec_pairs (φ := φ) _ _ _).bind fun k3 =>
    (V.mul φ _ _).bind fun a' => (V.dot φ _ _).bind fun b' => (V.assertDot φ _ _ _).bind fun _ => spec_flush.mono
      fun _ _ _ ⟨_, h⟩ ⟨_, hb'⟩ ha' hk3 hq hs2 hk2 hk1 hk0 hb2 hp' hb1 hb0 hp hs1 hwt hr ⟨tl, ht⟩ hcol f ⟨hf, hg, hcar⟩ hc => ?_
  have nb := L.nb
  have hs1 := hs1 (tl ▸ ht) (by rw [tl]; omega)
  have hs2 := hs2 (tl ▸ ht) (by rw [tl]; omega)
  rw [hf.2.2.2] at hr
  have hwt := hwt f _ hg hr
  have col' (i) (hi : i < 64) : eqv 6 (vals φ σ c) i = vals φ σ col i := by
    rw [List.length_take, min_eq_left hc] at hcol
    exact ((hcol.eq i hi).trans (V.eqv_congr (fun j hj => by rw [V.vals_take, if_pos hj]) i)).symm
  have e (n) : under u w t.1.length n = ∑ x ∈ range n, ∏ i ∈ range ly.lf, if x.testBit i then
      Keccak.onB ly f.r i * vals φ σ c (6 + i) else (1 + Keccak.onB ly f.r i) * (1 + vals φ σ c (6 + i)) := by
    simp only [under, u, w, L.onB, hf.2.2.2, tl, L.lf]
  have q0 (j) (h : j % 4 = 0) : qb ly f (vals φ σ c) j = 0 := by rw [qb, h, L.banks.1, sum_empty, mul_zero]
  have q1 : qb ly f (vals φ σ c) 1 = val φ σ s1 + val φ σ p := by
    rw [hp, hs1, e, L.onJ, hf.2.2.2, qb, L.banks.2.1, jf, if_neg (by omega)]; ring
  have q5 : qb ly f (vals φ σ c) 5 = val φ σ p := by
    rw [hp, hs1, e, L.onJ, hf.2.2.2, qb, L.banks.2.1, jf, if_pos (by omega)]
  have q2 : qb ly f (vals φ σ c) 2 = val φ σ s1 + val φ σ s2 + val φ σ q := by
    rw [hq, V.val_add, hs1, hs2, e, e, L.onJ, hf.2.2.2, qb, L.banks.2.2, jf, if_neg (by omega),
      ← sum_range_add_sum_Ico _ (Nat.le_add_right k.nb k.na)]
    grind
  rw [lastSum, sum_lanes _ (q0 0 rfl) (q0 4 rfl) col' _ _ hwt, shifted_eq, hcar,
    sum_carried _ (q0 0 rfl) (q0 4 rfl) col', ← h, q1, q2, q5]
  simp only [val_nth] at hb0 hb1 hb2 hk0 hk1 hk2 hk3 ha'
  rw [← hb0, ← hb1, ← hb2, ← hk0, ← hk1, ← hk2, ← hk3, Fin.val_zero, ← hr.eq 0]
  simp [sum_range_succ, hb', ha', show val φ σ p' = val φ σ p by rw [hp, hp']]
  ring

theorem Plays.list (H : Tied X φ lb) {α S : Type} {P : Prop} {n} {k : (Fin n → E4) → Prot S} {f : List (Lc R) → T R α}
    {ss out} (hf : ∀ l, Plays X σ (f l) (k (vec n (vals φ σ l))) ss (fun _ => P ∧ l.length = n) out) :
    Plays X σ (readList X.O n >>= f) (.send _ k) (listed n (vec n) :: ss) (fun _ => P) out :=
  Plays.step (ι := Unit) (t_readList H Transcript.steps n) (fun l _ => hf l) fun _ _ l _ h ⟨hl, ws, hw, e, hv⟩ =>
    ⟨(), ⟨h, hl⟩, fun _ _ r => .msg ws (by simp [lens, Op.len, hw]) (by
      rwa [show (vec n fun i => Ran.e4 fun l => ws.getD (n * l + i) 0) = vec n (vals φ σ l) from
        funext fun z => hv z z.2, ← e])⟩

theorem plays_lincheck (H : Tied X φ lb) (L : Laid k ly) (b : Bottom R) (f : Form E4) :
    Plays X σ (lincheck X.O k b) (Bare.lincheck ly f)
      (((List.range (6 + ly.lf)).flatMap fun _ => turn X φ 2 pair) ++ [listed 64 (vec 64)]) (fun _ => b.Is φ σ f)
      fun o v _ => vals φ σ o.1 = v.1 ∧ o.1.length = k.lu + (6 + k.lf) ∧ o.2.length = 64 ∧ v.2 = vec 64 (vals φ σ o.2) := by
  rw [Bare.lincheck, L.lf]
  refine .lift (spec_constants (φ := φ) L b) fun a => .bind ((plays_rounds (P := b.Is φ σ f) (fun _ _ a c =>
    (plays_column a c).mono (fun _ _ h => h.2) fun _ _ _ _ _ _ h => h) _ _).mono (fun _ _ h => ⟨h.1, h.2 f h.1⟩)
    fun _ _ _ _ _ _ h => h) fun o v => Plays.list H fun s =>
      .check_late (.lift (spec_lastTest (φ := φ) L b o.1 o.2 s) fun _ => .ret ?_)
  rintro - - ⟨⟨⟨hb, h1, h2, h3⟩, hs⟩, h⟩
  refine ⟨⟨funext fun i => ?_, by simp [h3], hs, rfl⟩, by rw [← h2, ← h1]; exact h f hb (by omega)⟩
  have : ly.lu = k.lu := by rw [L.eq]
  rw [V.vals_append, List.length_map, List.length_range, V.vals_map_range, this, h2, ← hb.1.2.2.2]
  dsimp only
  split_ifs with h4 h5
  · rw [Keccak.onU, L.lf, this]; rfl
  · rfl
  · rw [← h2, V.vals_past φ (by omega)]

theorem plays_front_layers (H : Tied X φ lb) (L : Laid k ly) {α S : Type} {g : List (Lc R) × List (Lc R) → T R α}
    {t : (ℕ → E4) × (Fin 64 → E4) → Prot S} {ss out} {P : Prop}
    (h : ∀ o v, Plays X σ (g o) (t v) ss (fun _ => P ∧ vals φ σ o.1 = v.1 ∧ o.1.length = k.lu + (6 + k.lf) ∧
      o.2.length = 64 ∧ v.2 = vec 64 (vals φ σ o.2)) out) :
    Plays X σ (layers X.O k >>= fun b => lincheck X.O k b >>= g) ((Bare.layers ly).bind t) (layerSteps X φ ly ++ ss)
      (fun _ => P) out := by
  have : Nonempty (Form E4) := ⟨⟨0, 0, 0, []⟩⟩
  rw [Bare.layers, bind_bind, layerSteps, List.append_assoc]
  exact .bind (mid := fun b f _ => P ∧ b.Is φ σ f) ((plays_layers L).mono (fun _ _ _ => trivial) fun _ _ _ _ _ h h' => ⟨h, h'⟩)
    fun b f => .bind ((plays_lincheck H L b f).mono (fun _ _ h => h.2) fun _ _ _ _ _ h h' => ⟨h.1, h'⟩) h

end Aggregate.Tree.Core
