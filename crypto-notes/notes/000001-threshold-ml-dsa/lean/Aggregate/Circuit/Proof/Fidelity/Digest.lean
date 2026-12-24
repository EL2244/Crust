import Aggregate.Circuit.Proof.Fidelity.Elems
import Aggregate.Circuit.Proof.Fidelity.PathRound
import Aggregate.Circuit.Proof.Fidelity.Transcript
import Aggregate.Circuit.Proof.Fidelity.WalkLaws
import Aggregate.Circuit.Statement.Fidelity.LinkMeaning
import Aggregate.Circuit.Statement.Fidelity.Value
import Aggregate.Inner.Proof.RingCheckBase.Link
open Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.Inner.FrontProof

open Finset Aggregate.Circuit.Rounds
open scoped Classical

namespace Aggregate.Iop.Fidelity.Link

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Inner

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K}

theorem at'_eq (l : List (Lc R)) : at' φ σ l = vals φ σ l := rfl

theorem eqv_congr {n : ℕ} {p q : ℕ → E} (h : ∀ b < n, p b = q b) (j : ℕ) : eqv n p j = eqv n q j := by
  unfold eqv; exact prod_congr rfl fun b hb => by rw [h b (mem_range.1 hb)]

theorem vals_cut (l : List (Lc R)) (a n i : ℕ) :
    vals φ σ (cut l a n) i = if i < n then vals φ σ l (a + i) else 0 := by
  rw [cut, V.vals_take, V.vals_drop]

theorem length_cut {α : Type} (l : List α) (a n : ℕ) (h : a + n ≤ l.length) : (cut l a n).length = n := by
  simp [cut]; omega

theorem vals_toList (n : ℕ) (p : Pt R) (k : ℕ) :
    vals φ σ (Tree.toList n p) k = if k < n then Walk.val φ σ (p k) else 0 := by
  rw [Tree.toList, V.vals_map_range]

theorem prod_range_list (n : ℕ) (f : ℕ → E) :
    ((List.range n).map f).prod = ∏ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, prod_range_succ]; simp

theorem spec_squares : ∀ (n : ℕ) (u : Lc R), Spec X σ (squares X.O n u) fun c =>
    c.length = n + 1 ∧ ∀ k ≤ n, vals φ σ c k = Walk.val φ σ u ^ 2 ^ k
  | 0, u => Spec.pure fun _ => ⟨rfl, fun k hk => by
      obtain rfl : k = 0 := by omega
      simp [vals]⟩
  | n + 1, u => (V.sq φ u).bind fun x => (spec_squares n x).bind fun l => Spec.pure fun _ hl hx =>
      ⟨by simp [hl.1], fun k hk => by
        cases k with
        | zero => simp [vals]
        | succ k =>
          have := hl.2 k (by omega)
          simp only [vals, List.getD_cons_succ] at this ⊢
          rw [this, hx, ← pow_mul, ← pow_succ']⟩

theorem spec_point (u : Lc R) (n : ℕ) :
    Spec X σ (point X.O u n) fun p => PointAt φ σ n (Walk.val φ σ u) p := by
  refine (spec_squares (φ := φ) 12 u).bind fun c => (V.eqFirst φ (c.take 4) 16).bind fun lo =>
    (V.eqFirst φ ((c.take 9).drop 4) 25).bind fun blk => Spec.pure fun _ hb hl hc => ?_
  have hc4 : (c.take 4).length = 4 := by simp [hc.1]
  have hc5 : ((c.take 9).drop 4).length = 5 := by simp [hc.1]
  refine ⟨⟨by simp [Tree.toList], fun k hk => ?_⟩, ⟨by simp [hc.1], fun k hk => ?_⟩,
    ⟨hl.2.1, fun k hk => ?_⟩, ⟨hb.2.1, fun k hk => ?_⟩⟩
  · rw [at'_eq, vals_toList, if_pos hk]
    change _ = vals φ σ (c.drop 9) k
    rw [V.vals_drop]
    beta_reduce
    split_ifs with h4
    · rw [hc.2 _ (by omega)]
    · exact (V.vals_past φ (by rw [hc.1]; omega)).symm
  · rw [at'_eq, V.vals_take, if_pos hk, hc.2 _ (by omega)]
  · rw [at'_eq, hl.2.2 k hk, hc4]
    exact eqv_congr (fun b hb => by rw [V.vals_take, if_pos hb, hc.2 _ (by omega)]) k
  · rw [at'_eq, hb.2.2 k hk, hc5]
    exact eqv_congr (fun b hb => by
      rw [V.vals_drop, V.vals_take, if_pos (by omega), hc.2 _ (by omega)]) k

variable (φ σ) in
def dotV (a b : List (Lc R)) : E := ∑ i ∈ range a.length, vals φ σ a i * vals φ σ b i

theorem eachDot (n : ℕ) (A B : ℕ → List (Lc R)) :
    Spec X σ (each X.O (List.range n) fun b => dot X.O (A b) (B b)) fun t =>
      TabV φ σ t n fun b => dotV φ σ (A b) (B b) :=
  V.eachTab φ n _ _ fun _ _ => (V.dot φ _ _).mono fun _ _ h => h.2

theorem dotV_append {x y z w : List (Lc R)} (h : x.length = z.length) :
    dotV φ σ (x ++ y) (z ++ w) = dotV φ σ x z + dotV φ σ y w := by
  unfold dotV
  rw [List.length_append, sum_range_add]
  congr 1
  · exact sum_congr rfl fun i hi => by
      have := mem_range.1 hi
      rw [V.vals_append, V.vals_append, if_pos this, if_pos (h ▸ this)]
  · exact sum_congr rfl fun i _ => by
      rw [V.vals_append, V.vals_append, if_neg (by omega), if_neg (by omega), ← h,
        Nat.add_sub_cancel_left]

theorem dotV_left {l : List (Lc R)} {a n : ℕ} (h : a + n ≤ l.length) (w : List (Lc R)) :
    dotV φ σ (cut l a n) w = ∑ j ∈ range n, vals φ σ l (a + j) * vals φ σ w j := by
  unfold dotV
  rw [length_cut _ _ _ h]
  exact sum_congr rfl fun j hj => by rw [vals_cut, if_pos (mem_range.1 hj)]

theorem dotV_cut {l : List (Lc R)} {a n : ℕ} (h : a + n ≤ l.length) (w : List (Lc R)) (b : ℕ) :
    dotV φ σ (cut l a n) (cut w b n) = ∑ j ∈ range n, vals φ σ l (a + j) * vals φ σ w (b + j) := by
  rw [dotV_left h]
  exact sum_congr rfl fun j hj => by rw [vals_cut, if_pos (mem_range.1 hj)]

theorem sum_clear (F : ℕ → E) : ∑ h ∈ Icc 7 14 ∪ Icc 20 24, F h =
    ∑ j ∈ range 8, F (7 + j) + ∑ j ∈ range 5, F (20 + j) := by
  rw [sum_union (by decide), show Icc 7 14 = Ico 7 15 by decide, show Icc 20 24 = Ico 20 25 by decide,
    sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]

theorem sum_words (p : ℕ → E) (G : ℕ → E) :
    ∑ x ∈ range 512, eqv 9 p x * (if IsClear x then G x else 0) =
      ∑ h ∈ Icc 7 14 ∪ Icc 20 24, (∑ i ∈ range 16, G (16 * h + i) * eqv 4 p i) *
        eqv 5 (fun k => p (4 + k)) h := by
  have e4 : Icc 7 14 ∪ Icc 20 24 ⊆ range 32 := by decide
  rw [show (512 : ℕ) = 16 * 32 from rfl, Front.sum_mul_range,
    ← sum_subset e4 fun h _ hh => sum_eq_zero fun i hi => by
      have := mem_range.1 hi
      rw [if_neg (by unfold IsClear; rwa [show (16 * h + i) / 16 = h by omega]), mul_zero]]
  refine sum_congr rfl fun h hh => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  have s1 : eqv 9 p (16 * h + i) = _ := eqv_split 4 5 p h (show i < 2 ^ 4 from hi')
  rw [if_pos (by unfold IsClear; rwa [show (16 * h + i) / 16 = h by omega]), s1]
  ring

variable [Algebra (ZMod 2) K] {β : Module.Basis (Fin 64) (ZMod 2) K}

theorem spec_value (g : List (Lc R)) (p : Point R) : Spec X σ (value X.O g p) fun v =>
    ∀ n u (Z : Decode.InnerStmt), 4 ≤ n → PointAt φ σ n u p → Shows φ σ β Z g →
      (linkAt β Z u).val = Walk.val φ σ v := by
  refine (spec_need _).bind fun _ =>
    (eachDot (φ := φ) 183 (fun b => cut g (16 * b) 16) fun _ => p.lo).bind fun d =>
    (eachDot (φ := φ) 11 (fun k => cut d (8 * k) 8 ++ cut d (128 + 5 * k) 5) fun _ => pick p.blk).bind fun s =>
    (eachDot (φ := φ) 5 (fun k => cut d (8 * (11 + k)) 8) fun _ => cut p.blk 7 8).bind fun t =>
    (spec_foldList _ _).mono fun v _ hv ht hs hd hg n u Z hn hp hZ => ?_
  obtain ⟨hpl, -, hlo, hblk⟩ := hp
  have hg' : g.length = 2928 := by simpa using hg
  have h4 : (p.pl.take 4).length = 4 := by simp [hpl.1, hn]
  have hd2 : ∀ b < 183, vals φ σ d b = dotV φ σ (cut g (16 * b) 16) p.lo := hd.2
  have hs2 : ∀ k < 11, vals φ σ s k =
      dotV φ σ (cut d (8 * k) 8 ++ cut d (128 + 5 * k) 5) (pick p.blk) := hs.2
  have ht2 : ∀ k < 5, vals φ σ t k = dotV φ σ (cut d (8 * (11 + k)) 8) (cut p.blk 7 8) := ht.2
  have hpl2 : ∀ k < n, (if k < 4 then u ^ 2 ^ (9 + k) else 0) = vals φ σ p.pl k := hpl.2
  have hD : ∀ b < 183, vals φ σ d b =
      ∑ i ∈ range 16, vals φ σ g (16 * b + i) * eqv 4 (fun k => u ^ 2 ^ k) i := fun b hb => by
    rw [hd2 b hb, dotV_left (by omega)]
    exact sum_congr rfl fun i hi => by rw [hlo.2 i (mem_range.1 hi)]; rfl
  have hB : ∀ b < 25, vals φ σ p.blk b = eqv 5 (fun k => u ^ 2 ^ (4 + k)) b := fun b hb =>
    (hblk.2 b hb).symm
  rw [Walk.val, hv.2, h4, map_sum]
  change ∑ k ∈ range 16, eqv 4 (fun k => u ^ 2 ^ (9 + k)) k * ∑ x ∈ range 512,
    eqv 9 (fun k => u ^ 2 ^ k) x *
      (if IsClear x then algebraMap K E (wordOf β (Z.clear k x).toNat) else 0) = ∑ k ∈ range 16, _
  refine sum_congr rfl fun k hk => ?_
  have hk' : k < 16 := mem_range.1 hk
  rw [map_mul, V.map_eqv_evs, V.map_evs, sum_words, sum_clear]
  congr 1
  · exact eqv_congr (fun b hb => by
      rw [V.vals_take, if_pos hb, ← hpl2 b (by omega), if_pos hb]) k
  have one : ∑ j ∈ range 8, (∑ i ∈ range 16, algebraMap K E (wordOf β (Z.clear k (16 * (7 + j) + i)).toNat) *
      eqv 4 (fun k => u ^ 2 ^ k) i) * eqv 5 (fun k => u ^ 2 ^ (4 + k)) (7 + j) =
      ∑ j ∈ range 8, vals φ σ d (8 * k + j) * vals φ σ p.blk (7 + j) :=
    sum_congr rfl fun j hj => by
      have := mem_range.1 hj
      rw [hD _ (by omega), hB _ (by omega)]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      have e : (16 * (7 + j) + i) / 16 = 7 + j := by omega
      rw [hZ k hk' _ (by omega) (by unfold IsClear; rw [e]; simp; omega), e, if_pos (by omega),
        show (16 * (7 + j) + i) % 16 = i by omega, Nat.add_sub_cancel_left, at'_eq]
  have two : ∑ j ∈ range 5, (∑ i ∈ range 16, algebraMap K E (wordOf β (Z.clear k (16 * (20 + j) + i)).toNat) *
      eqv 4 (fun k => u ^ 2 ^ k) i) * eqv 5 (fun k => u ^ 2 ^ (4 + k)) (20 + j) =
      if k < 11 then ∑ j ∈ range 5, vals φ σ d (128 + 5 * k + j) * vals φ σ p.blk (20 + j) else 0 := by
    have key : ∀ j < 5, ∀ i < 16, algebraMap K E (wordOf β (Z.clear k (16 * (20 + j) + i)).toNat) =
        if k < 11 then vals φ σ g (16 * (128 + 5 * k + j) + i) else 0 := fun j hj i hi => by
      have e : (16 * (20 + j) + i) / 16 = 20 + j := by omega
      rw [hZ k hk' _ (by omega) (by unfold IsClear; rw [e]; simp; omega), e, if_neg (by omega),
        show (16 * (20 + j) + i) % 16 = i by omega, Nat.add_sub_cancel_left, at'_eq]
    split_ifs with h11
    · refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      rw [hD _ (by omega), hB _ (by omega)]
      congr 1
      exact sum_congr rfl fun i hi => by rw [key j this i (mem_range.1 hi), if_pos h11]
    · refine sum_eq_zero fun j hj => ?_
      rw [sum_eq_zero fun i hi => by
        rw [key j (mem_range.1 hj) i (mem_range.1 hi), if_neg h11, zero_mul], zero_mul]
  rw [one, two, V.vals_append, hs.1]
  split_ifs with h11
  · rw [hs2 k h11, pick, dotV_append (by
      rw [length_cut _ _ _ (by rw [hd.1]; omega), length_cut _ _ _ (by rw [hblk.1]; omega)]),
      dotV_cut (by rw [hd.1]; omega), dotV_cut (by rw [hd.1]; omega)]
  · rw [ht2 _ (by omega), dotV_cut (by rw [hd.1]; omega), add_zero,
      show 11 + (k - 11) = k by omega]

theorem link1 [Fintype E] (n : ℕ) (l : Top.BitClaim R) (words : List (Lc R))
    (hn : 4 ≤ n) : SpecT X σ (pushLinks X.O n l words) fun m o m' =>
    ∀ Z : Decode.InnerStmt, Shows φ σ β Z words → ∃ u v,
      Runs X (Inner.link1 β Z) [drawE X φ 1 first] m (linkAt β Z u) m' ∧ PointAt φ σ n u o.1 ∧
      (linkAt β Z u).val = Walk.val φ σ v ∧ o.2 = [⟨l.row, 7168, 10, l.value⟩, ⟨o.1.pl, 7168, 9, v⟩] := by
  refine monoT (bindT (t_chal steps) fun u => bindT (liftT (spec_point (φ := φ) u n)) fun p =>
    bindT (liftT (spec_value (φ := φ) (β := β) words p)) fun v => pureT _) ?_
  rintro - m _ _ ⟨u, m₁, hu, p, _, ⟨hp, rfl⟩, v, _, ⟨hv, rfl⟩, rfl, rfl⟩ Z hZ
  exact ⟨Walk.val φ σ u, v, hu.runs (φ := φ) rfl (runs_ret rfl), hp, hv n _ Z hn hp hZ, rfl⟩

omit [Algebra (ZMod 2) K] in
theorem evalZero (p : Point R) (bit word ps pj : List (Lc R)) (hj : pj.length = 10) :
    Spec X σ (linkEval X.O p (bit ++ word) ps pj) fun c => bit.length = 6 → ps.length = 6 →
      Walk.val φ σ c = extension 10
        (fun b w => eqv 6 (at' φ σ bit) b * eqv 10 (at' φ σ word) w) (at' φ σ ps) (at' φ σ pj) := by
  have := V.charP φ X
  rw [linkEval, if_pos hj]
  refine (V.eqEval φ _ _).mono fun c _ h hb hs => ?_
  have hl : (bit ++ word).length = 6 + 10 := by rw [h.1, List.length_append, hs, hj]
  have e : extension 10 (fun b w => eqv 6 (at' φ σ bit) b * eqv 10 (at' φ σ word) w) (at' φ σ ps)
      (at' φ σ pj) = (∑ b ∈ range (2 ^ 6), eqv 6 (at' φ σ bit) b * eqv 6 (at' φ σ ps) b) *
        ∑ j ∈ range (2 ^ 10), eqv 10 (at' φ σ word) j * eqv 10 (at' φ σ pj) j := by
    rw [sum_mul_sum]
    exact sum_congr rfl fun b _ => sum_congr rfl fun j _ => by ring
  rw [e, sum_eqv_eqv, sum_eqv_eqv, h.2, hl, eqPt, prod_range_add]
  congr 1
  · exact prod_congr rfl fun k hk => by
      have := mem_range.1 hk
      rw [V.vals_append, V.vals_append, if_pos (by omega), if_pos (by omega)]; rfl
  · exact prod_congr rfl fun k _ => by
      rw [V.vals_append, V.vals_append, if_neg (by omega), if_neg (by omega), hb, hs,
        Nat.add_sub_cancel_left]; rfl

omit [Algebra (ZMod 2) K] in
theorem wd_pow (hS : Shifts X) : ∀ b < 64, X.wd (2 ^ b) = X.wd 2 ^ b
  | 0, _ => by simp [X.one]
  | b + 1, h => by rw [← hS b 1 h, wd_pow hS b (by omega), pow_one, pow_succ]

theorem evalOne {lb : R → ℕ → R} (L : Laws X lb) (hS : Shifts X)
    (hβ : ∀ b : Fin 64, β b = X.wd (2 ^ (b : ℕ))) (p : Point R) (here ps pj : List (Lc R))
    (hj : pj.length = 9) : Spec X σ (linkEval X.O p here ps pj) fun c =>
    ∀ n u (Z : Decode.InnerStmt), PointAt φ σ n u p →
      Walk.val φ σ c = extension 9 (linkAt β Z u).wt (at' φ σ ps) (at' φ σ pj) := by
  have := V.charP φ X
  rw [linkEval, if_neg (by omega)]
  refine (spec_need _).bind fun _ => (V.eqFirst φ (pj.drop 4) 25).bind fun w =>
    (V.eqEval φ (p.cw.take 4) (pj.take 4)).bind fun a => (V.dot φ (pick p.blk) (pick w)).bind fun b =>
    (V.prodList φ _).mono fun c h1 hc hb ha hw _ n u Z hp => ?_
  obtain ⟨-, hcw, -, hblk⟩ := hp
  have e := link_weight K E β (X.wd 2) Z u (at' φ σ ps) (at' φ σ pj) fun b => by
    rw [hβ, wd_pow hS b b.2]
  have hcw2 : ∀ k < 9, u ^ 2 ^ k = vals φ σ p.cw k := hcw.2
  have h5 : (pj.drop 4).length = 5 := by simp [hj]
  have h4 : (p.cw.take 4).length = 4 := by simp [hcw.1]
  rw [extension, show (2 : ℕ) ^ 9 = 512 from rfl, e, hc, List.map_append, List.prod_append,
    List.map_map, prod_range_list, mul_assoc]
  congr 1
  · refine prod_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    have hlt : 2 ^ k < 64 := by interval_cases k <;> norm_num
    rw [Function.comp, V.val_add, V.val_one φ h1, V.val_scale_ck,
      L.wdXor 1 (by norm_num) _ (Nat.pow_lt_pow_right (by norm_num) hlt), X.one, wd_pow hS _ hlt,
      map_add, map_one, map_pow]
    rfl
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  congr 1
  · rw [ha.2, h4, eqPt]
    exact prod_congr rfl fun k hk => by
      have := mem_range.1 hk
      rw [V.vals_take, V.vals_take, if_pos this, if_pos this, hcw2 k (by omega)]; rfl
  · have hb2 : Walk.val φ σ b = dotV φ σ (pick p.blk) (pick w) := hb.2
    have hW : ∀ x < 25, vals φ σ w x = eqv 5 (fun k => at' φ σ pj (4 + k)) x := fun x hx => by
      rw [hw.2.2 x hx, h5]
      exact eqv_congr (fun b _ => by rw [V.vals_drop]; rfl) x
    rw [hb2, sum_clear, pick, pick, dotV_append (by
      rw [length_cut _ _ _ (by rw [hblk.1]; omega), length_cut _ _ _ (by rw [hw.2.1]; omega)]),
      dotV_cut (by rw [hblk.1]; omega), dotV_cut (by rw [hblk.1])]
    have hB : ∀ b < 25, vals φ σ p.blk b = eqv 5 (fun k => u ^ 2 ^ (4 + k)) b := fun b hb =>
      (hblk.2 b hb).symm
    refine congrArg₂ (· + ·) (sum_congr rfl fun j hj => ?_) (sum_congr rfl fun j hj => ?_) <;>
      have := mem_range.1 hj <;> rw [hW _ (by omega), hB _ (by omega)]

theorem follows_link1 [Fintype K] [Nonempty K] [Fintype E]
    (h : Function.Bijective fun v : Fin 4 → K => φ (elem X (List.ofFn v))) (Z : Decode.InnerStmt) :
    Follows (Inner.link1 (E := E) β Z) [drawE X φ 1 first] :=
  .draw _ _ _ ((((LawU.of_bijective (dec := fun ws => φ (elem X ws)) h).pi 1).map
    (Equiv.funUnique (Fin 1) E)).law rfl) fun _ => .ret _

end Aggregate.Iop.Fidelity.Link
