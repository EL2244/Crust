import Refine.Freshet.Witness.Blame.CaughtChancesBlocks
import Refine.Freshet.Proof.Bridge.Passes
import Refine.RangeKeys.Proof.Game.Decodes
/-! # The chances that false values pass, and the control with true values -/
noncomputable section
namespace Refine.Freshet.Prepare.Caught
open Common Rust Spec Classical Polynomial Finset Blame
open scoped ENNReal
open Refine.RangeKeys (range_map_get cut_get cut_length take_get! drop_get! append_get!)
open Refine.RangeKeys.Spec (Vals cut inner robust pick)
open Sharing
variable {O : Oracles} {g : Group} {sh : Shape} {sid header : Bytes} {i : ℕ} {H : List ℕ} {v z : ℕ → Vals}

theorem chance_le {n : ℕ} {E : Oracles → Prop} {E' : (Fin n → Fq) → Prop} {b : ℝ≥0∞}
    (h : ∀ W, E { O with values := fun _ _ _ k => (List.ofFn W)[k]! } → E' W) (le : mean (unif (Fin n → Fq)) (fun W => ind (E' W)) ≤ b) :
    chance O n E ≤ b := by
  rw [chance, ← mean_ind]
  exact (mean_ind_mono _ fun W _ => h W).trans le
theorem combo_fst (w : ℕ → Fq) (K len : ℕ) (P : ℕ → (ℕ → Fq) × (ℕ → Fq)) (u : ℕ) :
    (combo w K len P).1 u = combo w K len fun a => (P a).1 u := by
  simp only [combo, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply]
theorem combo_snd (w : ℕ → Fq) (K len : ℕ) (P : ℕ → (ℕ → Fq) × (ℕ → Fq)) (l : ℕ) :
    (combo w K len P).2 l = combo w K len fun a => (P a).2 l := by
  simp only [combo, Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply]
theorem combo_same {w : ℕ → Fq} {K len : ℕ} {u u' : ℕ → Fq} (h : ∀ a < len, u a = u' a) : combo w K len u = combo w K len u' :=
  sum_congr rfl fun a _ => sum_congr rfl fun k hk => by rw [h _ (by have := mem_range.1 hk; omega)]
theorem width_pos (hs : g.s.Ok) : 0 < g.s.width := by have := hs.sizes; unfold Setting.width; omega

/-! ## Scores -/

/-- The values at place a of the rows of all parties, with nothing at the slots. -/
def column (v : ℕ → Vals) (a : ℕ) : (ℕ → Fq) × (ℕ → Fq) := (0, fun l => (v l)[a]!)
/-- Masked scores of rows that start at place o lie on a polynomial exactly if the masked sum of their columns does. -/
theorem masked_iff {d o len R K r : ℕ} {row s : ℕ → Vals} {at' : ℕ} {w : Vals} {w' : ℕ → Fq} (hr : r < R)
    (hl : ∀ l ∈ H, (row l).length = len + R ∧ ∀ a < len + R, (row l)[a]! = (v l)[o + a]!)
    (hs : ∀ l ∈ H, (s l)[at']! = (maskedScores (row l) K R w)[r]!)
    (hw : ∀ k < weightCount len K, (w.drop (weightCount len K * r))[k]! = w' k) :
    OnCurve d 0 H 0 (fun l => (s l)[at']!) ↔ column v (o + (len + r)) + combo w' K len (fun a => column v (o + a)) ∈ curves d 0 H := by
  have e : ∀ l ∈ H, (s l)[at']! = (column v (o + (len + r)) + combo w' K len fun a => column v (o + a)).2 l := fun l m => by
    rw [hs l m, maskedScores_get (hl l m).1 _ _ hr, (hl l m).2 _ (by omega), Prod.snd_add, Pi.add_apply, combo_snd, ← combo_near hw]
    exact congrArg _ (combo_same (u := fun a => (row l)[a]!) fun a ha => (hl l m).2 a (by omega))
  exact ⟨fun h => h.same nofun e, fun h => OnCurve.same h nofun fun l m => (e l m).symm⟩
section
variable (hv : ∀ l ∈ H, (v l).length = sh.low g + sh.high g)
include hv
theorem low_iff {r : ℕ} (hr : r < 16) {w' : ℕ → Fq} (hw : ∀ k < weightCount (sh.low g - 16) 128,
    ((testWeights O g sh sid i (header.take g.scoresAt)).1.drop (weightCount (sh.low g - 16) 128 * r))[k]! = w' k) :
    OnCurve g.s.f 0 H 0 (fun l => (scores O g sh sid i header (v l))[r]!) ↔
      column v (0 + (sh.low g - 16 + r)) + combo w' 128 (sh.low g - 16) (fun a => column v (0 + a)) ∈ curves g.s.f 0 H := by
  have e : sh.low g - 16 + 16 = sh.low g := by unfold Shape.low; omega
  exact masked_iff (row := fun l => (v l).take (sh.low g)) hr (fun l m => ⟨by rw [List.length_take, hv l m]; omega, fun a ha => by
    rw [take_get! _ _ _ (by omega), Nat.zero_add]⟩) (fun l _ => by rw [scores, append_get!, if_pos (by rwa [maskedScores_length])]) hw
theorem high_iff {r : ℕ} (hr : r < 10) {w' : ℕ → Fq} (hw : ∀ k < weightCount (sh.high g - 10) g.s.width,
    ((testWeights O g sh sid i (header.take g.scoresAt)).2.drop (weightCount (sh.high g - 10) g.s.width * r))[k]! = w' k) :
    OnCurve g.s.degree 0 H 0 (fun l => (scores O g sh sid i header (v l))[16 + r]!) ↔ column v (sh.low g + (sh.high g - 10 + r)) +
      combo w' g.s.width (sh.high g - 10) (fun a => column v (sh.low g + a)) ∈ curves g.s.degree 0 H := by
  have e : sh.high g - 10 + 10 = sh.high g := by unfold Shape.high; omega
  exact masked_iff (row := fun l => (v l).drop (sh.low g)) hr (fun l m => ⟨by rw [List.length_drop, hv l m]; omega, fun a _ =>
    drop_get! ..⟩) (fun l _ => by
      rw [scores, append_get!, if_neg (by rw [maskedScores_length]; omega), maskedScores_length, Nat.add_sub_cancel_left]) hw
end
/-- A place of a row is a place of its values or one of its masks. -/
theorem split_place {S : Submodule Fq ((ℕ → Fq) × (ℕ → Fq))} {o len R : ℕ} (h : ∃ a < len + R, column v (o + a) ∉ S) :
    (∃ a < len, column v (o + a) ∉ S) ∨ ∃ r < R, column v (o + (len + r)) ∉ S := by
  obtain ⟨a, ha, out⟩ := h
  by_cases c : a < len
  exacts [.inl ⟨a, c, out⟩, .inr ⟨a - len, by omega, by rwa [Nat.add_sub_cancel' (Nat.le_of_not_lt c)]⟩]
theorem scoresMiss (hs : g.s.Ok) : ScoresMiss O g := by
  intro sh sid i header H v hv n
  have e1 : sh.low g - 16 + 16 = sh.low g := by unfold Shape.low; omega
  have e2 : sh.high g - 10 + 10 = sh.high g := by unfold Shape.high; omega
  have room {c R r k : ℕ} (hr : r < R) (hk : k < c) : c * r + k < R * c := by
    have := Nat.mul_le_mul_left c (Nat.succ_le_of_lt hr); rw [Nat.mul_succ, Nat.mul_comm c R] at this; omega
  refine ⟨fun h => chance_le (fun W fit r hr => (low_iff hv hr fun k hk => ?_).1 (fit r hr))
      (miss (curves g.s.f 0 H) (fun a => column v (0 + a)) (fun r => column v (0 + (sh.low g - 16 + r))) (o := 0) (by decide) (by omega)
        (split_place (by rw [e1]; exact h.imp fun a c => ⟨c.1, by rw [Nat.zero_add]; exact c.2⟩))),
    fun h => chance_le (fun W fit r hr => (high_iff hv hr fun k hk => ?_).1 (fit r hr))
      (miss (curves g.s.degree 0 H) (fun a => column v (sh.low g + a)) (fun r => column v (sh.low g + (sh.high g - 10 + r)))
        (o := 16 * weightCount (sh.low g - 16) 128) (width_pos hs) (by omega) (split_place (by rw [e2]; exact h)))⟩
  · have := room hr hk
    show ((((List.range n).map fun k => (List.ofFn W)[k]!).take _).drop _)[k]! = _
    rw [drop_get!, take_get! _ _ _ this, range_map_get _ (by omega), Nat.zero_add]
  · have := room hr hk
    show ((((List.range n).map fun k => (List.ofFn W)[k]!).drop _).drop _)[k]! = _
    rw [drop_get!, drop_get!, range_map_get _ (by omega), Nat.add_assoc]

/-! ## Sums -/

theorem score_combo {x : Vals} {n : ℕ} (h : x.length = n) (K : ℕ) (w : Vals) : score x K w = combo (w[·]!) K n (x[·]!) := by
  rw [score, h, combo]
  refine sum_congr rfl fun a _ => ?_
  rw [Refine.RangeKeys.Spec.inner, cut_length, h, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [cut_get _ _ _ _ (by have := mem_range.1 hk; omega), smul_eq_mul]
  ring
/-- The two sums read one list of weights, and lie on a polynomial exactly if the sums of the columns do. -/
theorem sums_iff (g : Group) (sh : Shape) (deal : Bytes) (i : ℕ) : ∃ lab : String, ∀ (O : Oracles) {H : List ℕ} {z v : ℕ → Vals} {n r : ℕ}
    {w' : ℕ → Fq}, (∀ u < g.s.slots, (z u).length = n) → (∀ l ∈ H, (v l).length = n) → r < 2 →
      (∀ k < weightCount n g.s.width, ((valsG O lab (deal ++ le 1 i) 0 (2 * weightCount (g.s.width * sh.spares) g.s.width)).drop
        (weightCount n g.s.width * r))[k]! = w' k) →
      (OnCurve g.s.degree g.s.slots H (fun u => (spotSums O g sh deal i (z u))[r]!) (fun l => (spotSums O g sh deal i (v l))[r]!) ↔
        0 + combo w' g.s.width n (fun a => (fun u => (z u)[a]!, fun l => (v l)[a]!)) ∈ curves g.s.degree g.s.slots H) := by
  obtain ⟨lab, hw⟩ : ∃ lab : String, ∀ O x, spotSums O g sh deal i x = (List.range 2).map fun r => score x g.s.width
      ((valsG O lab (deal ++ le 1 i) 0 (2 * weightCount (g.s.width * sh.spares) g.s.width)).drop (weightCount x.length g.s.width * r)) :=
    ⟨_, fun _ _ => by unfold spotSums; rfl⟩
  refine ⟨lab, fun O H z v n r w' hz hv hr near => ?_⟩
  have one {x : Vals} (h : x.length = n) : (spotSums O g sh deal i x)[r]! = combo w' g.s.width n (x[·]!) := by
    rw [hw, range_map_get _ hr, score_combo h, h, combo_near near]
  let P (a : ℕ) : (ℕ → Fq) × (ℕ → Fq) := (fun u => (z u)[a]!, fun l => (v l)[a]!)
  have a : ∀ u < g.s.slots, (spotSums O g sh deal i (z u))[r]! = (combo w' g.s.width n P).1 u := fun u hu => by rw [combo_fst, one (hz u hu)]
  have b : ∀ l ∈ H, (spotSums O g sh deal i (v l))[r]! = (combo w' g.s.width n P).2 l := fun l m => by rw [combo_snd, one (hv l m)]
  rw [zero_add]
  exact ⟨fun h => h.same a b, fun h => OnCurve.same h (fun u hu => (a u hu).symm) fun l m => (b l m).symm⟩
theorem sumsMiss (hs : g.s.Ok) : SumsMiss O g := by
  intro sh deal i H z v n hz hv h
  refine chance_le (fun W fit r hr => ?_) (miss (curves g.s.degree g.s.slots H) (fun a => (fun u => (z u)[a]!, fun l => (v l)[a]!))
    (fun _ => 0) (o := 0) (width_pos hs) (by omega) (.inl h))
  obtain ⟨lab, iff⟩ := sums_iff g sh deal i
  refine (iff _ hz hv hr fun k hk => ?_).1 (fit r hr)
  have := Nat.mul_le_mul_left (weightCount n g.s.width) (Nat.succ_le_of_lt hr)
  rw [valsG, drop_get!, range_map_get _ (by rw [Nat.mul_succ] at this; show _ < 2 * weightCount n _; omega), Nat.zero_add]
theorem trueFit : TrueFit := fun O g _ sh H v i => by
  have e1 : sh.low g - 16 + 16 = sh.low g := by unfold Shape.low; omega
  have e2 : sh.high g - 10 + 10 = sh.high g := by unfold Shape.high; omega
  refine ⟨fun sid header hv => ⟨fun h r hr => (low_iff hv hr fun _ _ => rfl).2 (add_mem ?_ (combo_mem (fun a ha => ?_) _)),
    fun h r hr => (high_iff hv hr fun _ _ => rfl).2 (add_mem (h _ (by omega)) (combo_mem (fun a ha => h a (by omega)) _))⟩,
    fun deal z n hz hv h r hr => ?_⟩
  · rw [Nat.zero_add]; exact h _ (by omega)
  · rw [Nat.zero_add]; exact h a (by omega)
  obtain ⟨lab, iff⟩ := sums_iff g sh deal i
  exact (iff O hz hv hr fun _ _ => rfl).2 (add_mem (zero_mem _) (combo_mem h _))

/-! ## The decoder -/

theorem foldsMiss : FoldsMiss O := by
  intro seed a b len ne n
  obtain ⟨k₀, hk, d⟩ : ∃ k < n, a[k]! ≠ b[k]! := by
    by_contra c
    exact ne (Refine.RangeKeys.list_ext! len fun k hk => not_not.1 fun e => c ⟨k, hk, e⟩)
  let P (_ : ℕ) (w : ℕ → Fq) := ∑ k ∈ range n, w k * (a[k]! - b[k]!) = 0
  refine chance_le (fun W h r hr => ?_) (blocks_le (o := 0) (c := n) (R := 2) (by omega) P
    (fun _ w w' e h => (sum_congr rfl fun k hk => by rw [e k (mem_range.1 hk)]).trans h) fun _ => ?_)
  · have one {w : Vals} (e : inner a w = inner b w) (at' : ∀ k < n, w[k]! = (List.ofFn W)[0 + n * r + k]!) :
        P r fun k => (List.ofFn W)[0 + n * r + k]! := by
      rw [Refine.RangeKeys.Spec.inner, Refine.RangeKeys.Spec.inner, ← len, ← sub_eq_zero, ← sum_sub_distrib] at e
      exact (sum_congr rfl fun k hk => by rw [at' k (mem_range.1 hk)]; ring).trans e
    have ew : coins { O with values := fun _ _ _ k => (List.ofFn W)[k]! } seed (2 * n) =
      (List.range (2 * n)).map fun k => (List.ofFn W)[k]! := rfl
    rw [ew] at h
    interval_cases r
    · exact one h.1 fun k hk => by rw [take_get! _ _ _ hk, range_map_get _ (by omega), Nat.mul_zero, Nat.zero_add]
    · exact one h.2 fun k hk => by rw [drop_get!, range_map_get _ (by omega), Nat.mul_one, Nat.zero_add]
  · refine le_trans (le_of_eq ?_) (_root_.RangeKeys.Progress.linear_le (fun k : Fin n => a[k.val]! - b[k.val]!) (i₀ := ⟨k₀, hk⟩)
      (sub_ne_zero.2 d) 0)
    convert rfl using 3 with V
    rw [zero_add]
    refine congrArg (fun y => ind (y = 0)) (Eq.symm ?_)
    rw [Finset.sum_range]
    exact sum_congr rfl fun k _ => congrArg (· * _) (ofFn_at V k.isLt)
theorem sifts (hs : g.s.Ok) : Sifts O g := by
  intro seed x row n p rise len deg wrong few many
  let right (l : ℕ) : Vals := (List.range n).map fun k => (p k).eval (l : Fq)
  let bad (j : ℕ) := decide (row x[j]! ≠ right x[j]!)
  let T := ((List.range x.length).filter fun j => !bad j).toFinset
  have inT {j : ℕ} : j ∈ T ↔ j < x.length ∧ row x[j]! = right x[j]! := by simp [T, bad]
  have all : x = (List.range x.length).map (x[·]!) :=
    Refine.RangeKeys.list_ext! (by simp) fun m hm => (range_map_get (x[·]!) hm).symm
  have ew : wrong = pick x ((List.range x.length).filter bad) := by
    unfold wrong pick
    conv_lhs => rw [all, List.filter_map]
    rfl
  have card : T.card + wrong.length = x.length := by
    have := List.length_eq_length_filter_add (l := List.range x.length) (f := bad)
    rw [List.toFinset_card_of_nodup (List.nodup_range.filter _), ew, pick, List.length_map]
    rw [List.length_range] at this; omega
  have nd : wrong.Nodup := (rise.1.imp ne_of_lt).filter _
  have mem {j : ℕ} (h : j < x.length) : x[j]! ∈ x := by rw [getElem!_pos x j h]; exact List.getElem_mem h
  have at' {j : ℕ} (h : j < x.length) : (x.map row)[j]! = row x[j]! := by
    rw [getElem!_pos _ j (by simpa using h), List.getElem_map, getElem!_pos x j h]
  let E (l : ℕ) (O : Oracles) := let w := coins O seed (2 * n)
    inner (row l) (w.take n) = inner (right l) (w.take n) ∧ inner (row l) (w.drop n) = inner (right l) (w.drop n)
  refine chance_le (E' := fun W => ∃ l ∈ wrong.toFinset, E l { O with values := fun _ _ _ k => (List.ofFn W)[k]! }) (fun W h => ?_) ?_
  · by_contra c
    obtain ⟨u, liars, e, -, last⟩ := Refine.RangeKeys.Bridge.decodes x (x.map row) g.s.f n
      (coins { O with values := fun _ _ _ k => (List.ofFn W)[k]! } seed (2 * n)) p T
      ⟨rise.1, fun l m => ⟨(rise.2 l m).1, (rise.2 l m).2.trans hs.2⟩⟩ (List.length_map _)
      (fun r m => by obtain ⟨l, hl, rfl⟩ := List.mem_map.1 m; exact len l hl) (valsG_length ..) deg (fun _ m => (inT.1 m).1)
      (by omega) (by omega) fun j m => (at' (inT.1 m).1).trans (inT.1 m).2
    obtain ⟨rfl, rfl⟩ := last fun j hj out => by
      rw [at' hj, ← not_and_or]
      exact fun both => c ⟨x[j]!, List.mem_toFinset.2 (List.mem_filter.2 ⟨mem hj, decide_eq_true fun e => out (inT.2 ⟨hj, e⟩)⟩), both⟩
    refine h (e.trans (congrArg (fun L => some (_, L)) (ew.trans (congrArg _ (List.filter_congr fun j hj => ?_))).symm))
    exact decide_eq_decide.2 (not_congr (inT.trans (and_iff_right (List.mem_range.1 hj))).symm)
  · refine (mean_ind_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ ((1 / q : ℝ≥0∞) ^ 2) fun l m => ?_).trans_eq ?_)
    · obtain ⟨a, b⟩ := List.mem_filter.1 (List.mem_toFinset.1 m)
      have := foldsMiss (O := O) seed (row l) (right l) (by rw [len l a, List.length_map, List.length_range]) (of_decide_eq_true b)
      rw [mean_ind]
      simp only [len l a] at this
      exact this
    · rw [List.toFinset_card_of_nodup nd, nsmul_eq_mul]

theorem chances : Chances := fun _ _ hs => ⟨scoresMiss hs, sumsMiss hs, foldsMiss, sifts hs⟩

end Refine.Freshet.Prepare.Caught
