import MoulinMajority.Proof.AlgShift
import MoulinMajority.Proof.Findings.LawUniform
import MoulinMajority.Proof.LinkFindPlan
import MoulinMajority.Proof.LinkStepReply
import MoulinMajority.Proof.Packed.AlgAll
import MoulinMajority.Proof.Packed.FindRare
import MoulinMajority.Proof.Programs.All
open Common.Hop Moulin MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.ByteBlame.Finding.Total
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.ByteBlame.Road
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {t : Task G} {l : Link G} {T : Table G}

abbrev Named (G : Setup) := Party G → Option (PairStreams × PairStreams)
def refill (l : Link G) (T : Table G) (old : Named G) : Named G := fun j =>
  if j ∈ others l ∧ Linking.Placed l j then some (mask l j l.party j (T l.party j), mask l j j l.party (T j l.party)) else old j
theorem refill_refill (T' : Table G) (old) : refill l T' (refill l T old) = refill l T' old := by
  funext j; unfold refill; split_ifs <;> rfl
def crew (t : Task G) (nm : Party G → Named G) (hd : Party G → Bool → Party G → Vals) (d : ℕ → Pair) : SessionView G :=
  ⟨t, t.plan, fun i => (⟨fun j => if j ∈ G.corrupt then nm i j else none, hd i, ∅⟩, d)⟩
theorem crew_keyed {nm hd d} (s s' : Finset (Party G)) : (crew t nm hd d).Keyed s s' := fun i hi j hj _ => by
  simp [crew, (mem_sdiff.1 hi).2, (mem_sdiff.1 hj).2]
theorem alike_crew {nm hd d} (ap : l.apart = []) (dflt : Party G → PairStreams × PairStreams) (h0 : ∀ j ∈ G.corrupt, dflt j = 0) :
    Step.Alike l.task l.party ⟨fun j => (refill l T (nm l.party) j).getD (dflt j), hd l.party, d⟩ ((crew l.task nm hd d).holds T l.party) := by
  refine ⟨fun j m => ?_, rfl, fun _ _ => rfl⟩
  by_cases c : j ∈ G.corrupt
  · simp only [refill, Linking.Placed, c, not_true, false_and, and_false, if_false, SessionView.holds, crew, if_true, h0 j c]
    exact ⟨Step.Same.rfl, Step.Same.rfl⟩
  · have : j ∈ others l ∧ Linking.Placed l j := ⟨m, c, by simp [ap]⟩
    simp only [refill, if_pos this, SessionView.holds, crew, if_neg c, Option.getD_some, Option.getD_none]
    exact ⟨Step.same_mask .., Step.same_mask ..⟩
abbrev Pts := Fin (2 ^ 22) → Fp
def eps : ℝ≥0∞ := .ofReal (2125260 / Moulin.P + 3881 / (Moulin.P : ℝ) ^ 8)
structure Moving (t : Task G) (D : Pts → Table G) : Prop where
  blind : ∀ x, Find.Blind t (D x)
  rare : ∀ S : SessionView G, S.Keyed t.parties t.parties → ∀ T,
    avg (unif Pts) (fun x => flag (Find.Few t ∧ Find.BadOf t (Find.totalsOf t (S.holds (T + D x))))) ≤ eps
theorem flag_le {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  unfold flag; split_ifs with a b
  exacts [le_rfl, (b (h a)).elim, zero_le, le_rfl]
theorem flag_any {ι : Type} (s : Finset ι) (P : ι → Prop) : flag (∃ i ∈ s, P i) ≤ ∑ i ∈ s, flag (P i) := by
  unfold flag; split_ifs with a
  · obtain ⟨i, m, u⟩ := a
    exact (if_pos u).ge.trans (single_le_sum (f := fun i => if P i then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) m)
  · exact zero_le
theorem avg_any {ι : Type} (s : Finset ι) (P : ι → Pts → Prop) {c : ℝ≥0∞} (h : ∀ i ∈ s, avg (unif Pts) (fun x => flag (P i x)) ≤ c) :
    avg (unif Pts) (fun x => flag (∃ i ∈ s, P i x)) ≤ #s * c := by
  refine (Key.avg_mono _ fun x => flag_any s (P · x)).trans ?_
  unfold avg
  simp only [mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ h
theorem avg_or (P Q : Pts → Prop) : avg (unif Pts) (fun x => flag (P x ∨ Q x)) ≤
    avg (unif Pts) (fun x => flag (P x)) + avg (unif Pts) fun x => flag (Q x) := by
  rw [← Shared.Gauss.Tool.Hyb.avg_add]
  refine Key.avg_mono _ fun x => ?_
  unfold flag; by_cases P x <;> by_cases Q x <;> simp [*]
theorem fix_rare {n : ℕ} (I : Finset (Fin n)) (v : Fin n → Fp) : avg (unif (Fin n → Fp)) (fun x => flag (∀ i ∈ I, x i = v i)) ≤ (Moulin.P : ℝ≥0∞)⁻¹ ^ #I :=
  by rw [← Find.mean_fix _ I v]; unfold avg mean flag; exact le_of_eq (tsum_congr fun x => by dsimp only; congr)
theorem one_rare {n : ℕ} (h : n < 2 ^ 22) (a : Fp) : avg (unif Pts) (fun x => flag (a + nth x n = 0)) ≤ ((1 : ℕ) : ℝ≥0∞) / Fintype.card Fp := by
  rw [ZMod.card, Nat.cast_one, one_div]
  refine le_trans ?_ ((fix_rare {Find.at22 n} fun _ => -a).trans_eq (by rw [card_singleton, pow_one]))
  refine Key.avg_mono _ fun x => flag_le fun u i m => ?_
  rw [mem_singleton.1 m, ← Find.nth_at (x := x) h]; exact eq_neg_of_add_eq_zero_right u
theorem four_rare {p : ℕ} (h : p + 8 ≤ 2 ^ 22) (a : Fin 8 → Fp) (Y : Finset (Fin 8 → Fp)) :
    avg (unif Pts) (fun x => flag (a + (fun c : Fin 8 => nth x (p + c)) ∈ Y)) ≤ (#Y : ℝ≥0∞) / Fintype.card (Fin 8 → Fp) := by
  refine (Key.avg_mono _ fun x => flag_le (Q := ∃ y ∈ Y, a + (fun c : Fin 8 => nth x (p + c)) = y) fun u => ⟨_, u, rfl⟩).trans
    ((avg_any Y _ (c := (Moulin.P : ℝ≥0∞)⁻¹ ^ 8) fun y _ => ?_).trans_eq (by rw [Find.card_vals4, div_eq_mul_inv, Nat.cast_pow, ENNReal.inv_pow]))
  refine le_trans ?_ ((fix_rare (Find.coinPlaces p) fun i => (y - a) ⟨(i.val - p) % 8, Nat.mod_lt _ (by norm_num)⟩).trans_eq
    (by rw [Find.coinPlaces_card h]))
  refine Key.avg_mono _ fun x => flag_le fun u i m => ?_
  obtain ⟨c, -, rfl⟩ := mem_image.1 m
  have hv : (Find.at22 (p + c)).val = p + c := Find.at22_val (by omega)
  have hc : (⟨((Find.at22 (p + c)).val - p) % 8, Nat.mod_lt _ (by norm_num)⟩ : Fin 8) = c := Fin.ext (by simp only [hv]; omega)
  rw [hc, ← u, ← Find.nth_at (x := x) (by omega)]; simp
theorem moving_plain (hG : G.Ok) (b : Batch t) (hk : t.slots = 0) : ∃ D, Moving t D := by
  obtain ⟨sh, spec⟩ := Find.plain_shift shifts hG (planned G hG) b.1 b.old.new hk
  refine ⟨fun x => sh (ofP (nth x)), fun x => (spec _).1, fun S hS T => ?_⟩
  have k2 : t.plan.k2 ≤ 3183 := by have := (planned G hG _ b.1 hk).sized.2.2.2; omega
  have u := Find.uniform G t (Find.totalsOf t (S.holds T)) b.1 (Nat.pos_of_ne_zero b.old.tries)
  have c : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    obtain ⟨S, key, K, rfl⟩ := b.form; simp only [Plan.count, Bool.false_eq_true, if_false]; omega
  have h (x : Pts) (n) (lt : n < t.plan.signs + t.plan.masks + 24) :
      Find.totalsOf t (S.holds (T + sh (ofP (nth x)))) false n = Find.totalsOf t (S.holds T) false n + nth x n := by
    rw [(spec _).2 S hS T n]; simp only [cut, if_pos (lt.trans_le c)]; rfl
  refine (Key.avg_mono _ fun x => flag_le fun v => ?_).trans (u.trans ?_)
  · replace v := v.2
    rw [Find.BadOf, if_pos hk] at v
    refine v.imp (fun ⟨n, lt, e⟩ => ⟨n, lt, ?_⟩) fun ⟨e, m, w⟩ => ⟨e, m, ?_⟩
    · rw [h x n (by omega)] at e; exact e
    · rw [show (fun c : Fin 8 => Find.totalsOf t _ false _) = _ from funext fun c => h x _ (by omega)] at w; exact w
  · have := Find.rare_sum ((Find.signs_le b.1).trans (by norm_num : _ ≤ 2125260)) (k2.trans (by norm_num : _ ≤ 3881))
    rwa [Nat.cast_one, mul_one_div, ZMod.card, Find.card_vals4, Nat.cast_pow] at this
theorem moving_packed (ok : Ok t) : ∃ D, Moving t D := by
  obtain ⟨sh, spec⟩ := Find.packed_shift (Packed.shifts sizes) ok
  have sz := sized ok
  have hk := ok.packed
  let δ (x : Pts) (b : Bool) (n : ℕ) : Twin := if b then (if Packed.top t true ≤ n then (nth x (2125260 + (n - Packed.top t true)), 0) else 0)
    else if t.slots * Packed.rest t false ≤ n then (nth x (n - t.slots * Packed.rest t false), 0) else 0
  have top : Packed.rest t true ≤ Packed.top t true := by simp only [Packed.top, if_true]; omega
  have un (x) : Find.Untied t (δ x) := ⟨fun n h => if_neg h.not_ge, fun n h => if_neg (c := Packed.top t true ≤ n) (by omega)⟩
  refine ⟨fun x => sh (δ x), fun x => (spec _ (un x)).1, fun S hS T => ?_⟩
  by_cases few : t.slots * roots t ≤ 2125260
  swap; · exact (Key.avg_mono _ fun x => (if_neg fun u => few (u.1 ok.task sz.sizes.2.2.1)).le).trans ((Key.avg_const ..).le.trans zero_le)
  let V := Find.totalsOf t (S.holds T)
  have coin (x : Pts) (n : ℕ) (hn : n ≤ 24) : Check.coords (ch t (Find.totalsOf t (S.holds (T + sh (δ x)))) true n) =
      Check.coords (ch t V true n) + fun c : Fin 8 => nth x (2125260 + n + c) := by
    have inv : ∀ w : Fin 8 → Fp, Check.coords (ofCoords w) = w := Check.coords.apply_symm_apply
    unfold ch; rw [inv, inv]; funext c
    rw [(spec _ (un x)).2 S hS T true _ (by have := c.2; show Packed.top t true + n + c.val < _; rw [count_true]; omega)]
    simp only [δ, if_true, Pi.add_apply, if_pos (show Packed.top t true ≤ Packed.top t true + n + c by omega)]
    rw [show 2125260 + (Packed.top t true + n + c - Packed.top t true) = 2125260 + n + c by omega]
  let Y : Finset (Fin 8 → Fp) := (Icc 1 (plan t).k2).image fun e : ℕ => Check.coords (e : Kp)
  have hY : #Y ≤ 3880 := card_image_le.trans (by rw [Nat.card_Icc]; have := sz.check.2.2.2; omega)
  refine (Key.avg_mono _ fun x => flag_le (Q := (∃ y ∈ range (roots t) ×ˢ range t.slots,
    V false (t.slots * (Packed.rest t false + y.1) + y.2) + nth x (t.slots * y.1 + y.2) = 0) ∨
    (Check.coords (ch t V true 8) + fun c : Fin 8 => nth x (2125260 + 8 + c)) ∈ ({0} : Finset (Fin 8 → Fp)) ∨
    (Check.coords (ch t V true 24) + fun c : Fin 8 => nth x (2125260 + 24 + c)) ∈ Y) fun v => ?_).trans ((avg_or ..).trans
    ((add_le_add (avg_any _ _ fun y m => one_rare ?_ _) ((avg_or ..).trans (add_le_add (four_rare (by norm_num) ..) (four_rare (by norm_num) ..)))).trans ?_))
  · replace v := v.2
    rw [Find.BadOf, if_neg hk] at v
    rcases v with ⟨g, hg, s, hs, e⟩ | e | ⟨e, he, h⟩
    · refine .inl ⟨(g, s), mem_product.2 ⟨mem_range.2 hg, mem_range.2 hs⟩, ?_⟩
      rw [(spec _ (un x)).2 S hS T false _ (by
        have := Find.start_le t
        simp only [Bool.false_eq_true, if_false, Packed.count]
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs]; omega)] at e
      simp only [δ, Bool.false_eq_true, if_false, Nat.mul_add, if_pos (show t.slots * Packed.rest t false ≤ t.slots * Packed.rest t false + t.slots * g + s by omega)] at e
      rw [show t.slots * Packed.rest t false + t.slots * g + s - t.slots * Packed.rest t false = t.slots * g + s by omega] at e
      simpa only [Nat.mul_add] using e
    · exact .inr (.inl (by rw [← coin x 8 (by omega), e, map_zero]; exact mem_singleton_self _))
    · exact .inr (.inr (by rw [← coin x 24 le_rfl]; exact mem_image.2 ⟨e, he, by rw [h]⟩))
  · obtain ⟨h1, h2⟩ := mem_product.1 m
    have := split_lt (mem_range.1 h2) (mem_range.1 h1)
    omega
  · rw [card_product, card_range, card_range, ← ENNReal.add_div, ← Nat.cast_add, card_singleton]
    exact Find.rare_sum (by rw [Nat.mul_comm]; exact few) (by omega)
theorem moving (hG : G.Ok) (b : Batch t) : ∃ D, Moving t D := by
  by_cases hk : t.slots = 0
  exacts [moving_plain hG b hk, moving_packed ⟨hG, b.1, hk⟩]
end MoulinMajority.ByteBlame.Finding.Total
