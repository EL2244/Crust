import Aggregate.Circuit.Proof.Fidelity.OpenEnd
import Aggregate.Circuit.Proof.Fidelity.PathAll
import Aggregate.Trees.Proof.CoreRows
open Aggregate.Iop.Fidelity.Opening Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fields Aggregate.Iop.Inner.Open

/-! # The opening of a middle proof in a circuit: the rows force the listing -/

open Finset hiding val
namespace Aggregate.Tree.Core
open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Inner Aggregate.Iop.Inner.Open
open Aggregate.Iop.Fidelity.Walk hiding rounds val
open Aggregate.Iop.Fidelity.Top (Tied)
open Aggregate.Iop.Fidelity.Opening hiding Tape tape querySet sample closing Climbed Out steps
open Aggregate.Iop.Fields (K E4 cm)
open Aggregate.More (Pinned Linear powers)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K} {lb : R → ℕ → R}
local notation "val" => Walk.val

/-- The numbers and tables of a kind are those of the pinned system. -/
structure Suits (X : Model K R) (k : Kind) (y : Pinned) : Prop where
  laid : Laid k y.ly
  c₀ : Has y.plan.c₀ (k.mu - k.a.k) k.a.rate k.a.queries ∧ SetFits (k.mu - k.a.k) k.a.rate k.a.queries
  c₁ : Has y.plan.c₁ (k.mu - k.a.k - k.b.k) k.b.rate k.b.queries ∧ SetFits (k.mu - k.a.k - k.b.k) k.b.rate k.b.queries
  plan : y.plan.k₀ = k.a.k ∧ y.plan.k₁ = k.b.k ∧ y.plan.g₀ = k.a.grind ∧ y.plan.g₁ = k.b.grind
  nums : 4 ≤ k.a.k ∧ 4 ≤ k.b.k ∧ k.a.k + k.b.k + 4 ≤ k.mu ∧ 0 < k.a.grind ∧ 0 < k.b.grind ∧ k.a.cap = 7 ∧ k.b.cap = 7 ∧
    k.mu = k.lu + (6 + k.lf) ∧ 4 ≤ k.sl ∧ 32 ≤ k.len
  cols : y.cols = (2 ^ k.mu - k.cut) / 2 ^ (k.mu - k.a.k) ∧ y.cols ≤ 2 ^ k.a.k
  stack : y.MU = 20 ∧ y.M = 19 ∧ k.MU = 20 ∧ k.M = 19 ∧ k.mu = 20 ∧ k.mi = 14
  basis : ∀ x < 2 ^ 32, omega X k.basis x = cm x
  unfrob : ∀ i < 64, (k.unfrob i).length = 64 ∧ ∀ z : Fin 64, X.wd ((k.unfrob i).getD z 0) ^ 2 ^ i = β z

theorem played_bind {m ms m'} (h : Played X φ m ms m') (low : ℕ) (c : E4) (pt : ℕ → E4) :
    Runs X (Flat3.bind low ms.length c pt) (plainSteps X φ ms.length) m (after ms c, bindPt low (ms.map (·.2.2)) pt) m' := by
  induction h generalizing c pt with
  | nil => exact .ret _ _
  | @cons m m₁ m' ms a b y ha hb hy hs _ ih =>
    refine .msg (a ++ b) (by simp [ha, hb, Op.len, lens]) ?_
    have e : absorbs X [Op.e 2] m (a ++ b) = (m.element X a).element X b := by
      rw [absorbs_one (by simp [ha, hb, Op.len])]
      simp only [Op.run, List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons,
        List.foldl_nil, Nat.mul_zero, List.drop_zero, Nat.mul_one]
      rw [List.take_left' ha, List.drop_left' ha, List.take_of_length_le hb.le]
    simp only [Bool.false_eq_true, if_false, e, elems_two ha, List.take_of_length_le hb.le]
    refine .draw (squeezes_one hs) ?_
    simpa [after, bindPt, first, elems, ahead, squeezes, List.take_of_length_le hy.le] using ih _ _

theorem spec_sample' (z g : Lc R) (p : List (Lc R)) {n : ℕ} (hn : 0 < n) : Spec X σ (sample X.O z g p n) fun c =>
    val φ σ c = val φ σ g * eqPt n (fun b => val φ σ z ^ 2 ^ (n - 1 - b)) (vals φ σ p) := by
  refine (spec_squares φ z _).bind fun zs => (spec_turns _ (fun d e => val φ σ e = val φ σ g *
    ∏ i ∈ range d.length, (1 + vals φ σ zs i + vals φ σ p (n - 1 - i))) _ (fun d i _ e h => (V.mul φ _ _).mono
      fun _ h1 a b => ?_) _ [] _ rfl).mono fun c _ h hz => ?_
  · obtain ⟨rfl, -⟩ := range_split (n := n) h
    rw [a, b, V.val_eq1 φ h1, List.length_append, List.length_singleton, prod_range_succ, mul_assoc]; rfl
  · rw [h (by simp), eqPt, ← prod_range_reflect]
    simp only [List.nil_append, List.length_range]
    refine congrArg _ (prod_congr rfl fun i hi => ?_)
    have := mem_range.1 hi
    rw [hz.eq (n - 1 - i), show n - 1 - (n - 1 - i) = i by omega]; rfl

theorem logical_eq {k : Kind} {ly : Layout} (L : Laid k ly) {p : List (Lc R)} (h : k.lu + 6 ≤ p.length) :
    vals φ σ (logical k p) = logicalPt ly (vals φ σ p) ∧ (logical k p).length = p.length := by
  refine ⟨funext fun b => ?_, by simp [logical]; omega⟩
  rw [logical, V.vals_append, V.vals_append, V.vals_take, V.vals_take, V.vals_drop, V.vals_drop, logicalPt, L.eq]
  simp only [List.length_append, List.length_take, List.length_drop, min_eq_left (show 6 ≤ p.length - k.lu by omega),
    min_eq_left (show k.lu ≤ p.length by omega)]
  split_ifs <;> first | rfl | omega | exact congrArg _ (by omega)

theorem spec_weight (H : Tied X φ lb) {k : Kind} (S : More.System K E4) (L : Laid k S.ly) (hY : S.Y = Y)
    (hs : 4 ≤ k.sl) (hm : k.mu = k.lu + (6 + k.lf)) (f : Front R) (p : List (Lc R)) (v : Lc R) (t : E4) :
    Spec X σ (weight X.O k f p v) fun w => p.length = k.mu → f.rho.length = k.mu → TabV φ σ f.tau (k.sl - 1) (powers t) →
      val φ σ w = Open.ringWeight k.mu (vals φ σ f.ch 0, vals φ σ f.ch 1) (vals φ σ f.rho) (vals φ σ p) +
        vals φ σ f.m 0 * val φ σ v + vals φ σ f.m 1 * More.stWeight S t (logicalPt S.ly (vals φ σ p)) :=
  (spec_ringWeight (φ := φ) _ _ _).bind fun _ => (spec_stmtWeight H S L hY hs _ _ t).bind fun _ => (V.mul φ _ _).bind fun _ =>
    (V.mul φ _ _).bind fun _ => .pure fun _ h4 h3 h2 h1 hp hr ht => by
      obtain ⟨a, b⟩ := logical_eq (φ := φ) (σ := σ) L (p := p) (by omega)
      simp [h4, h3, h2 (by omega) ht, h1 k.mu (by omega) hr hp, a, add_assoc]

theorem summed_eq (c : Open.Code) (fld : ℕ → ℕ) (g gv ig : E4) (P q y : ℕ → E4) (s : ℕ) (hg : ig * gv = 1)
    (hq : ∀ b < c.n, P b * q b = 1 + P b) : ∃ A, gv * summed c 0 fld g 0 q (fun j => ig * y j) * g ^ (s + 1) =
      ∑ i : Fin c.queries, g ^ (c.queries + s - i) * y i + gv * A ∧ A * ∏ b ∈ range c.n, P b =
      (More.queried cm c.n c.queries s (fun i => c.pos i (fld i)) 0 g).2 P := by
  refine ⟨∑ i : Fin c.queries, g ^ (c.queries + s - i) *
    ∏ b ∈ range c.n, (q b + algebraMap K E4 (cm (c.pos i (fld i) >>> b))), ?_, ?_⟩
  · rw [summed, horner_sum, mul_zero, zero_add, ← Fin.sum_univ_eq_sum_range _ c.queries, mul_sum, mul_sum, sum_mul,
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show c.queries + s - i = c.queries - 1 - i + (s + 1) by omega, pow_add, zero_add]
    linear_combination g ^ (c.queries - 1 - i) * g ^ (s + 1) * y i * hg
  · rw [sum_mul]
    exact sum_congr rfl fun i _ => by rw [prod_split _ P q _ hq]; ring

theorem spec_queried (H : Tied X φ lb) (Sh : Shifts X) (salt) {basis} (hb : ∀ x < 2 ^ 32, omega X basis x = cm x)
    (s : QuerySet R) (c : Open.Code) (hc : Coded s c) (r lo q : List (Lc R)) (gv ig : Lc R) (d : Opening.Drawn R) :
    Spec X σ (queried X.O salt basis s r lo q gv ig d) fun o => ∃ hi, HighOk φ σ false ig r hi ∧
      Opening.Done X σ salt s c 0 (fldOf X σ d.words c.queries) o.2 ∧ val φ σ o.1 = val φ σ gv * summed c 0
        (fldOf X σ d.words c.queries) (val φ σ d.gamma) 0 (vals φ σ q) (added X φ σ s lo hi o.2) := by
  obtain ⟨-, HP, HI, HQ⟩ := path_sound K R X lb σ H.laws Sh
  exact (spec_oneSet (φ := φ) H.laws HP HI HQ salt _ hb s c hc false ig r lo q d).bind fun u => (V.mul φ _ _).bind fun _ =>
    .pure fun _ h ⟨hi, a, b, e⟩ => ⟨hi, a, b, by rw [h, e]⟩

theorem word_row {i : Lc R} {r lo hi : List (Lc R)} (h1 : LowOk φ σ r lo) (h2 : HighOk φ σ false i r hi) {n : ℕ}
    (hn : n ≤ 2 ^ r.length) (cap) (row : List K) : φ (rowSum X σ true ⟨n, cap, 0, none⟩ lo hi row) = val φ σ i *
      Open.ext r.length (fun j => if j < n then algebraMap K E4 (row.getD j 0) else 0) (vals φ σ r) := by
  simp only [rowSum, if_true, map_sum, map_mul, V.map_evs, zero_add, AlgHom.commutes]
  rw [Open.ext, ← sum_subset (range_subset_range.2 hn) fun j _ hj => by rw [if_neg (mem_range.not.1 hj), mul_zero], mul_sum]
  exact sum_congr rfl fun j hj => by rw [hi_lo h1 h2 ((mem_range.1 hj).trans_le hn), if_pos (mem_range.1 hj)]; ring

variable (φ σ) in
/-- The coins of a list of rounds, in the order drawn. -/
noncomputable def coins (ms : List (Lc R × Lc R × Lc R)) : List E4 := (ms.map (tv φ σ)).map (·.2.2)

theorem point_parts (t : Tape R) {a b n : ℕ} (ha : t.ms.length = a) (hb : t.d0.ms.length = b) (hn : t.d1.ms.length = n) :
    let P := vals φ σ t.point
    t.point.length = n + b + a ∧ (∀ i < n, bindPt 0 (coins φ σ t.d1.ms) 0 i = P i) ∧
    (∀ i, n ≤ i → bindPt n (coins φ σ t.d0.ms) 0 i = if i < n + b then P i else 0) ∧
    (∀ i, n + b ≤ i → bindPt (n + b) (coins φ σ t.ms) 0 i = P i) ∧ (coins φ σ t.d1.ms).prod = ∏ i ∈ range n, P i ∧
    (coins φ σ t.d0.ms).prod * (coins φ σ t.d1.ms).prod = ∏ i ∈ range (n + b), P i := by
  let l (ms : List (Lc R × Lc R × Lc R)) := (ms.map (·.2.2)).reverse
  have e (ms) : (coins φ σ ms).reverse = (l ms).map (val φ σ) := by simp [coins, l, tv, Function.comp_def]
  have p : t.point = l t.d1.ms ++ l t.d0.ms ++ l t.ms := by simp [Tape.point, l]
  have la : (l t.ms).length = a := by simp [l, ha]
  have lb : (l t.d0.ms).length = b := by simp [l, hb]
  have ln : (l t.d1.ms).length = n := by simp [l, hn]
  have pr (ms) : (coins φ σ ms).prod = ((l ms).map (val φ σ)).prod := by rw [← e, List.prod_reverse]
  simp only [bound_shift (e _), shift, p, pr]
  refine ⟨by simp [la, lb, ln, add_assoc], fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · simp [V.vals_append, ln, hi]
  · rw [if_pos hi, V.vals_append, V.vals_append, List.length_append, ln, lb, if_neg (not_lt.2 hi)]
    split_ifs
    · rfl
    · exact V.vals_past φ (by omega)
  · rw [if_pos hi, V.vals_append, List.length_append, ln, lb, if_neg (not_lt.2 hi)]
  · rw [List.append_assoc, ← ln, prod_prefix]
  · rw [← ln, ← lb, ← List.length_append, prod_prefix, List.map_append, List.prod_append, mul_comm]

theorem spec_closing (H : Tied X φ lb) (Sh : Shifts X) {k : Kind} {y : Pinned} (F : Suits X k y) (salt) (tag : Lc R)
    (cap : List (Lc R)) (f : Front R) (t : Tape R) (S : More.System K E4) (hS : S.ly = y.ly) (hY : S.Y = Y) (τ : E4) :
    let c₀ := y.plan.c₀; let c₁ := y.plan.c₁
    let fld := fldOf X σ t.d0.words c₀.queries; let fld' := fldOf X σ t.d1.words c₁.queries
    Spec X σ (closing X.O salt k tag cap f t) fun qs =>
      Opening.Done X σ salt (querySet tag k.a c₀.n y.cols true cap) c₀ 0 fld qs.1 ∧
      Opening.Done X σ salt (querySet tag k.b c₁.n (4 * 2 ^ y.plan.k₁) false t.cap) c₁ 0 fld' qs.2 ∧
      (t.ms.length = k.a.k → t.d0.ms.length = k.b.k → t.d1.ms.length = c₁.n → f.rho.length = k.mu →
        TabV φ σ f.tau (k.sl - 1) (powers τ) →
        let P := vals φ σ t.point; let γ := val φ σ t.d0.gamma; let γ' := val φ σ t.d1.gamma
        (Open.ringWeight k.mu (vals φ σ f.ch 0, vals φ σ f.ch 1) (vals φ σ f.rho) P + vals φ σ f.m 0 * val φ σ t.value +
          vals φ σ f.m 1 * More.stWeight S τ (logicalPt S.ly P) +
          (More.queried cm c₀.n _ 1 (fun i : Fin c₀.queries => c₀.pos i (fld i)) 0 γ).2 P +
          γ * eqPt c₀.n (fun b => val φ σ t.z ^ 2 ^ (c₀.n - 1 - b)) P +
          (More.queried cm c₁.n _ 0 (fun i : Fin c₁.queries => c₁.pos i (fld' i)) 0 γ').2 P) *
          Open.ext c₁.n (vals φ σ t.fin) P = after (t.d1.ms.map (tv φ σ)) (after (t.d0.ms.map (tv φ σ))
          (after (t.ms.map (tv φ σ)) (val φ σ f.claim) + γ * val φ σ t.v + ∑ i : Fin c₀.queries, γ ^ (c₀.queries + 1 - i) *
            Open.ext k.a.k (fun j => if j < y.cols then algebraMap K E4 ((rowAt σ qs.1 0 i).getD j 0) else 0) (drop c₀.n P)) +
          ∑ i : Fin c₁.queries, γ' ^ (c₁.queries + 0 - i) * rowExt k.b.k (rowAt σ qs.2 0 i) (drop c₁.n P))) := by
  intro c₀ c₁ fld fld'
  obtain ⟨n1, n2, n3, -, -, -, -, n4, n5, -⟩ := F.nums
  have e0 : k.mu - k.a.k = c₀.n := F.c₀.1.1.symm
  have e1 : c₀.n - k.b.k = c₁.n := by rw [← e0]; exact F.c₁.1.1.symm
  have two := V.two φ X
  have code {l : Level} {n wd w cap} {c : Open.Code} (h : Has c n l.rate l.queries ∧ SetFits n l.rate l.queries) :
      Coded (querySet tag l c.n wd w cap) c := by
    obtain ⟨⟨rfl, a, b⟩, h⟩ := h
    exact ⟨rfl, by rw [a]; rfl, by rw [b]; exact h.1, by rw [a]; exact h.2⟩
  unfold closing
  simp only [e0, e1, show (2 ^ k.mu - k.cut) / 2 ^ c₀.n = y.cols by rw [F.cols.1, e0], F.plan.2.1]
  refine (spec_weight H S (hS ▸ F.laid) hY n5 n4 f _ _ τ).bind fun w => (spec_each _ _ _ fun n _ => V.eqFirst φ _ _).bind
    fun los => (spec_scope (spec_fold φ (path_sound K R X lb σ H.laws Sh).1 _ _ _)).bind fun gv => (V.inv φ _).bind fun ig =>
    (V.eachAt _ (fun p c => val φ σ p * val φ σ c = 1 + val φ σ p) _ fun p _ => (V.inv φ p).bind fun i =>
      .pure fun h1 h => by rw [V.val_compl φ h1, h.2, mul_add, mul_inv_cancel₀ h.1]; ring).bind fun q =>
    (spec_queried H Sh salt F.basis _ c₀ (code F.c₀) _ _ _ _ _ _).bind fun u0 => (V.mul φ _ _).bind fun x =>
    (spec_sample' (φ := φ) _ _ _ (show 0 < c₀.n by omega)).bind fun e => (V.mul φ _ _).bind fun a0 =>
    (spec_queried H Sh salt F.basis _ c₁ (code F.c₁) _ _ _ _ _ _).bind fun u1 => (V.mul φ _ _).bind fun a1 =>
    (spec_claims (φ := φ) _ _ _).bind fun h0 => (spec_claims (φ := φ) _ _ _).bind fun h1 =>
    (spec_claims (φ := φ) _ _ _).bind fun h2 => (V.assertMul φ _ _ _).bind fun _ => .pure
      fun _ hf hh2 hh1 hh0 ha1 ⟨hi1, H1, D1, U1⟩ ha0 he hx ⟨hi0, H0, D0, U0⟩ hq hig hgv hl hw =>
        ⟨D0, D1, fun l0 l1 l2 hr ht => ?_⟩
  let P := vals φ σ t.point; let γ := val φ σ t.d0.gamma; let γ' := val φ σ t.d1.gamma
  obtain ⟨pl, -, -, -, p2, p1⟩ := point_parts (φ := φ) (σ := σ) t l0 l1 l2
  rw [show c₁.n + k.b.k = c₀.n by omega] at pl p1
  rcases hl with _ | ⟨⟨-, o0⟩, _ | ⟨⟨-, o1⟩, _ | ⟨⟨-, o2⟩, _ | _⟩⟩⟩
  have low {n lo r} (h : TabV φ σ lo 16 (eqv ((t.point.drop n).take 4).length (vals φ σ ((t.point.drop n).take 4))))
      (hn : n + 4 ≤ t.point.length) (hr : 4 ≤ r.length) (e : ∀ i < 4, vals φ σ r i = P (n + i)) : LowOk φ σ r lo := by
    rw [LowOk, min_eq_right hr]
    rw [List.length_take, List.length_drop, min_eq_left (by omega)] at h
    exact h.congr fun j _ => V.eqv_congr (fun i hi => by rw [V.vals_take, if_pos hi, V.vals_drop, e i hi]) j
  have r0 : (t.point.drop c₀.n).length = k.a.k := by simp [pl]
  have r1 : ((t.point.take c₀.n).drop c₁.n).length = k.b.k := by simp [pl]; omega
  have r2 : (t.point.take c₁.n).length = c₁.n := by simp [pl]; omega
  have v1 i (hi : i < k.b.k) : vals φ σ ((t.point.take c₀.n).drop c₁.n) i = P (c₁.n + i) := by
    rw [V.vals_drop, V.vals_take, if_pos (by omega)]
  have v2 i (hi : i < c₁.n) : vals φ σ (t.point.take c₁.n) i = P i := by rw [V.vals_take, if_pos hi]
  have L0 := low o0 (by omega) (r0 ▸ n1) fun i _ => V.vals_drop φ _ _ i
  have L1 := low o1 (by omega) (r1 ▸ n2) fun i hi => v1 i (by omega)
  have G := hgv.2 (low o2 (by omega) (by omega) fun i hi => by rw [v2 i (by omega), zero_add])
  have ext' {n} {T p p' : ℕ → E4} (h : ∀ i < n, p i = p' i) : Open.ext n T p = Open.ext n T p' :=
    sum_congr rfl fun j _ => by rw [V.eqv_congr h]
  rw [r2, ext' v2] at G
  have Q b (hb : b < c₀.n) : P b * vals φ σ q b = 1 + P b := by
    have l : b < (t.point.take c₀.n).length := by simp [pl]; omega
    have := hq.2 b l (hq.1 ▸ l)
    rwa [← V.vals_getElem φ, ← V.vals_getElem φ, V.vals_take, if_pos hb] at this
  have ig' : val φ σ ig * val φ σ gv = 1 := by rw [hig.2, inv_mul_cancel₀ hig.1]
  rw [summed_congr fun j _ => (added_one rfl _ _ _ j).trans (word_row L0 H0 (r0 ▸ F.cols.2) _ _), r0, V.vals_drop'] at U0
  rw [summed_congr fun j _ => (added_one rfl _ _ _ j).trans (r1 ▸ level_row H L1 H1 _ _)] at U1
  simp only [ext' (p' := drop c₁.n P) v1] at U1
  obtain ⟨A0, s0, t0⟩ := summed_eq c₀ fld γ _ _ P _ _ 1 ig' Q
  obtain ⟨A1, s1, t1⟩ := summed_eq c₁ fld' γ' _ _ P _ _ 0 ig' fun b hb => Q b (by omega)
  rw [← U0] at s0
  rw [← U1] at s1
  have last (h x e x' e' : E4) (a b) : after (b.map (tv φ σ)) (after (a.map (tv φ σ)) (h + (x + e)) + (x' + e')) =
      after (b.map (tv φ σ)) (after (a.map (tv φ σ)) (h + x) + x') + (e * (coins φ σ a).prod + e') * (coins φ σ b).prod := by
    rw [coins, coins, ← add_assoc h, after_add (a.map _), ← after_add (b.map _)]
    congr 1; ring
  have v0 : val φ σ a0 = γ * val φ σ t.v + val φ σ u0.1 * γ ^ (1 + 1) := by rw [ha0, V.val_add, hx]; ring
  rw [zero_add, pow_one, ← ha1] at s1
  rw [s0, ← add_assoc] at v0
  rw [V.val_add, hw (by omega) hr ht, he, hh2, hh1, hh0, V.val_nil, add_zero, v0, s1, last, ← add_assoc] at hf
  simp only [P, γ, γ'] at t0 t1 G
  rw [← t0, ← t1, ← G, ← p1, ← p2]
  simp only [rowExt, P, γ, γ'] at hf ⊢
  linear_combination (exp := 1) hf + (val φ σ gv * (A0 * (coins φ σ t.d0.ms).prod + A1) * (coins φ σ t.d1.ms).prod) * two

variable (X φ σ) in
/-- What the transcript of the opening forces. -/
def Taped (k : Kind) (m : Mach K) (t : Tape R) (m' : Mach K) : Prop :=
  let n := k.mu - k.a.k - k.b.k
  t.ms.length = k.a.k ∧ t.cap.length = 7 * 2 ^ k.b.cap ∧ ∃ m₁ m₂ m₃ m₄ m₅ m₆, Played X φ m (t.ms.map (tv φ σ)) m₁ ∧
    Draws X σ (m₁.digests X (2 ^ k.b.cap) (t.cap.map (vk σ))) [t.z] m₂ ∧ Reads X σ m₂ [t.v] m₃ ∧
    DrawnOk X φ σ k.a.grind k.a.queries k.b.k m₃ t.d0 m₄ ∧ Listed X φ σ m₄ (2 ^ n) t.fin m₅ ∧
    DrawnOk X φ σ k.b.grind k.b.queries n m₅ t.d1 m₆ ∧ Reads X σ m₆ [t.value] m'

theorem t_tape (H : Tied X φ lb) {k : Kind} (ha : 0 < k.a.grind) (hb : 0 < k.b.grind) :
    SpecT X σ (tape X.O k) (Taped X φ σ k) := by
  refine monoT (bindT (joins.eachT _ _ _ fun _ _ => t_readRound (φ := φ) Transcript.steps) fun _ => bindT (Transcript.steps.readDigests _)
    fun _ => bindT (t_chal Transcript.steps) fun _ => bindT (t_readE Transcript.steps) fun _ =>
    bindT (t_drawn (φ := φ) H.laws Transcript.steps joins _ _ _ ha) fun _ => bindT (t_readList H Transcript.steps _) fun _ =>
    bindT (t_drawn (φ := φ) H.laws Transcript.steps joins _ _ _ hb) fun _ => bindT (t_readE Transcript.steps) fun _ => pureT _) ?_
  rintro - m _ _ ⟨ms, _, h0, cap, _, ⟨cl, -, rfl⟩, z, _, h1, v, _, h2, d0, _, h3, fin, _, h4, d1, _, h5, u, _, h6, rfl, rfl⟩
  obtain ⟨l, p⟩ := played_of_thread h0
  exact ⟨by simpa using l, cl, _, _, _, _, _, _, p, h1, h2, h3, h4, h5, h6⟩

theorem done_climbs {y : Pinned} {salt tag} {l : Level} {w cap qs fld} (i : ℕ) (hi : i ≤ 1) (hl : l.cap = 7)
    (hr : l.rate = (if i = 0 then y.plan.c₀ else y.plan.c₁).rate)
    (h : Opening.Done X σ salt (querySet tag l (if i = 0 then y.plan.c₀ else y.plan.c₁).n
      (if i = 0 then y.cols else 4 * 2 ^ y.plan.k₁) w cap) (if i = 0 then y.plan.c₀ else y.plan.c₁) 0 fld qs) :
    ∀ v ∈ qs, Climbed X y (fun l => vk σ (salt l)) (vk σ tag) (cap.map (vk σ)) ((v.opn 0 i).read σ) := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  obtain ⟨a, b, d⟩ := h.2 j (h.1 ▸ hj)
  obtain ⟨d1, d2⟩ := d ⟨0, Nat.one_pos⟩
  simp only [rowAt, List.getD_eq_getElem _ _ hj, querySet, hl, hr] at a b d1 d2
  have e := capOf_map (vk σ) 64 7 cap
  simp only [Climbed, Opn.read, Qv.opn, b]
  exact ⟨hi, d1, a, (show _ = capOrder (digestsOf 128 (cap.map (vk σ))) from e) ▸ d2⟩

theorem runs_opening {k : Kind} {y : Pinned} (F : Suits X k y) {Row : Type} {wd : Row → ℕ → K} {e : Trees K Row}
    {t : Tape R} {m m'} (h : Taped X φ σ k m t m') {qs : List (Qv R) × List (Qv R)} (c : Linear E4)
    (l0 : Lie σ y.plan.c₀ 0 (fldOf X σ t.d0.words y.plan.c₀.queries) qs.1)
    (l1 : Lie σ y.plan.c₁ 0 (fldOf X σ t.d1.words y.plan.c₁.queries) qs.2) (hc : e.cap 1 = t.cap.map (vk σ))
    (hs : ∀ o ∈ (qs.1.map (·.opn 0 0) ++ qs.2.map (·.opn 0 1)).map (Opn.read σ),
      e.seen o.tree o.x ∧ ∀ i, wd (e.row o.tree o.x) i = o.row.getD i 0) :
    let c₀ := y.plan.c₀; let c₁ := y.plan.c₁
    let fld := fldOf X σ t.d0.words c₀.queries; let fld' := fldOf X σ t.d1.words c₁.queries
    let P := vals φ σ t.point; let γ := val φ σ t.d0.gamma; let γ' := val φ σ t.d1.gamma
    (c.2 P + (More.queried cm c₀.n _ 1 (fun i : Fin c₀.queries => c₀.pos i (fld i)) 0 γ).2 P +
      γ * eqPt c₀.n (fun b => val φ σ t.z ^ 2 ^ (c₀.n - 1 - b)) P +
      (More.queried cm c₁.n _ 0 (fun i : Fin c₁.queries => c₁.pos i (fld' i)) 0 γ').2 P) *
      Open.ext c₁.n (vals φ σ t.fin) P = after (t.d1.ms.map (tv φ σ)) (after (t.d0.ms.map (tv φ σ))
      (after (t.ms.map (tv φ σ)) c.1 + γ * val φ σ t.v + ∑ i : Fin c₀.queries, γ ^ (c₀.queries + 1 - i) *
        Open.ext k.a.k (fun j => if j < y.cols then algebraMap K E4 ((rowAt σ qs.1 0 i).getD j 0) else 0) (drop c₀.n P)) +
      ∑ i : Fin c₁.queries, γ' ^ (c₁.queries + 0 - i) * rowExt k.b.k (rowAt σ qs.2 0 i) (drop c₁.n P)) →
    RunsQ X e (openingQ wd y c) (plainSteps X φ y.plan.k₀ ++ .cap 1 128 :: ([drawE X φ 1 first, msgE X φ 1 false first] ++
      (askSteps X φ c₀.queries ++ (plainSteps X φ y.plan.k₁ ++ listed (2 ^ c₁.n) (vec (2 ^ c₁.n)) ::
      (askSteps X φ c₁.queries ++ (plainSteps X φ c₁.n ++ [msgE X φ 1 false first])))))) m () m' := by
  intro c₀ c₁ fld fld' P γ γ' hf
  obtain ⟨n1, n2, n3, -, -, -, n4, -⟩ := F.nums
  obtain ⟨a0, a1, m₁, m₂, m₃, m₄, m₅, m₆, p0, hz, hv, ⟨b0, -, _, p1, g0⟩, ⟨fl, ws, wl, rfl, hw⟩, ⟨b1, -, _, p2, g1⟩, hu⟩ := h
  have e0 : k.mu - k.a.k = c₀.n := F.c₀.1.1.symm
  have e1 : k.mu - k.a.k - k.b.k = c₁.n := F.c₁.1.1.symm
  rw [n4] at a1 hz
  rw [← F.c₀.1.2.2, ← F.plan.2.2.1] at g0
  rw [e1] at fl wl hw b1 g1
  rw [← F.c₁.1.2.2, ← F.plan.2.2.2] at g1
  obtain ⟨-, x2, x1, x0, -⟩ := point_parts (φ := φ) (σ := σ) t a0 b0 b1
  rw [show c₁.n + k.b.k = c₀.n by omega] at x0 x1
  have r0 := played_bind p0 c₀.n c.1 0
  have r1 := fun h => played_bind p1 c₁.n h 0
  have r2 := fun h => played_bind p2 0 h 0
  simp only [List.length_map, a0, b0, b1, ← F.plan.1, ← F.plan.2.1] at r0 r1 r2
  have row {c : Open.Code} {fld} {qs' : List (Qv R)} (l : Lie σ c 0 fld qs') (n) (hq : ∀ v ∈ qs', (v.opn 0 n).read σ ∈
      (qs.1.map (·.opn 0 0) ++ qs.2.map (·.opn 0 1)).map (Opn.read σ)) (i : Fin c.queries) :
      e.seen n (c.pos i (fld i)) ∧ wd (e.row n (c.pos i (fld i))) = fun j => (rowAt σ qs' 0 i).getD j 0 := by
    have hi : i.1 < qs'.length := by rw [l.1]; exact i.2
    have := hs _ (hq _ (List.getElem_mem hi))
    have s := l.2 i i.2
    rw [List.getD_eq_getElem _ _ hi, zero_add] at s
    simp only [Opn.read, Qv.opn, s] at this
    exact ⟨this.1, funext fun j => by rw [this.2, rowAt, List.getD_eq_getElem _ _ hi]⟩
  have w0 := row l0 0 fun v hv => List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem hv))
  have w1 := row l1 1 fun v hv => List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem hv))
  have zv : Runs X (draw E4 fun z => send E4 fun v => ret (z, v)) [drawE X φ 1 first, msgE X φ 1 false first]
      (m₁.digests X 128 (e.cap 1)) (val φ σ t.z, val φ σ t.v) m₃ := by
    rw [hc]; exact hz.runs rfl (Reads.runs (k := fun v => ret (_, v)) hv rfl (runs_ret rfl))
  refine r0.after (.cap (by rw [hc, List.length_map, a1]; norm_num) (zv.after
    (g0.after (.read (fun i => (w0 i).1) ((r1 _).after (.msg ws (by simp [lens, Op.len, wl]) (g1.after
      (.read (fun i => (w1 i).1) ?_))))))))
  rw [← List.append_nil (plainSteps X φ c₁.n ++ _)]
  refine Runs.after (Runs.bind (r2 _) (Reads.runs (k := fun _ => check _ _) hu rfl (runs_check ?_ (Runs.ret _ _)))) (RunsQ.ret _ _)
  have ext' {n} {T p p' : ℕ → E4} (h : ∀ i < n, p i = p' i) : Open.ext n T p = Open.ext n T p' :=
    sum_congr rfl fun j _ => by rw [V.eqv_congr h]
  have y1 b (hb : b < c₀.n) : Open.mix c₁.n (bindPt 0 (coins φ σ t.d1.ms) 0) (bindPt c₁.n (coins φ σ t.d0.ms) 0) b = P b := by
    unfold Open.mix; split_ifs with h
    · exact x2 b h
    · rw [x1 b (by omega), if_pos hb]
  have y0 : Open.mix c₀.n (Open.mix c₁.n (bindPt 0 (coins φ σ t.d1.ms) 0) (bindPt c₁.n (coins φ σ t.d0.ms) 0))
      (bindPt c₀.n (coins φ σ t.ms) 0) = P := funext fun b => by
    rw [Open.mix]; split_ifs with h
    · exact y1 b h
    · exact x0 b (by omega)
  have qd {n s g} {t : ℕ} {xs : Fin t → ℕ} {p p' : ℕ → E4} (h : ∀ b < n, p b = p' b) :
      (More.queried cm n t s xs 0 g).2 p = (More.queried cm n t s xs 0 g).2 p' := by
    simp only [More.queried]
    exact sum_congr rfl fun i _ => congrArg _ (prod_congr rfl fun b hb => by rw [h b (mem_range.1 hb)])
  have fin : pt0 (vec (2 ^ c₁.n) fun i => Ran.e4 fun l => ws.getD (2 ^ c₁.n * l + i) 0) = vals φ σ t.fin := by
    rw [← pt0_vec fl]; exact congrArg _ (funext fun z => hw z z.2)
  have z0 T := ext' (n := k.a.k) (T := T) (p := drop c₀.n _) (p' := drop c₀.n P) fun i _ => x0 _ (Nat.le_add_right _ _)
  have z1 T := ext' (n := k.b.k) (T := T) (p := drop c₁.n _) (p' := drop c₁.n P) fun i hi =>
    (x1 _ (Nat.le_add_right _ _)).trans (if_pos (by omega))
  simp only [coins, c₀, c₁] at y0 y1 x2 z0 z1
  simp only [c₀, c₁, (w0 _).2, (w1 _).2, y0, qd y1, qd x2, ext' x2, V.eqPt_congr (fun _ _ => rfl) y1, F.plan.1,
    F.plan.2.1, z0, z1]
  rw [fin]
  exact hf

end Aggregate.Tree.Core
