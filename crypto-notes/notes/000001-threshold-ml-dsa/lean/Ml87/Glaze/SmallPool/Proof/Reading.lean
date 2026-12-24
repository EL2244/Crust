import Ml87.Glaze.SmallPool.Proof.Place
import Ml87.Glaze.SmallPool.Proof.Values
import Ml87.Glaze.Joined.Proof.Engine.Fits
-- At the constants of ML-DSA-87.
/-! # What the formulas of a coin read -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Function
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Var Cell)
variable {M M' : Type} [AddCommGroup M] [Module Fp M] [One M] [AddCommGroup M'] [Module Fp M'] [One M'] {r : Request} {x : Shape}

theorem served_succ (n w x s) : served n w x (s + 1) = served n w x s + (gates n w x (s + 1)).length := sum_range_succ ..
theorem served_mono {n w x s s'} (h : s ≤ s') : served n w x s ≤ served n w x s' := sum_le_sum_of_subset (range_mono h)
theorem served_inj {n w x s j s' j'} (hj : j < (gates n w x (s + 1)).length) (hj' : j' < (gates n w x (s' + 1)).length) (e : served n w x s + j = served n w x s' + j') : s = s' ∧ j = j' := by
  have a := served_succ n w x s; have b := served_succ n w x s'
  rcases lt_trichotomy s s' with h | rfl | h
  · have := served_mono (n := n) (w := w) (x := x) (Nat.succ_le_of_lt h); simp only [Nat.succ_eq_add_one] at this; omega
  · omega
  · have := served_mono (n := n) (w := w) (x := x) (Nat.succ_le_of_lt h); simp only [Nat.succ_eq_add_one] at this; omega
theorem exists_round {n w x} : ∀ {R m}, m < served n w x R → ∃ s < R, ∃ j < (gates n w x (s + 1)).length, m = served n w x s + j
  | 0, _, h => nomatch h
  | R + 1, m, h => by
    by_cases c : m < served n w x R
    · obtain ⟨s, hs, q⟩ := exists_round c; exact ⟨s, by omega, q⟩
    · rw [served_succ] at h; exact ⟨R, by omega, m - served n w x R, by omega, by omega⟩
omit [One M] in
theorem form_mem (N : Submodule Fp M) {c : Wire → M} (h : ∀ u, c u ∈ N) (I e) : form r c I e ∈ N := N.sum_mem fun _ _ => N.smul_mem _ (h _)
omit [One M] in
theorem sum_mem (N : Submodule Fp M) {c : Wire → M} (h : ∀ u, c u ∈ N) (g : Gate) (e) : g.sum r c e ∈ N := by
  cases g
  exacts [N.add_mem (h _) (h _), N.add_mem (h _) (N.sum_mem fun _ _ => N.smul_mem _ (h _)), N.add_mem (h _) (form_mem N h ..)]
/-- The module holds the constant, the sources, the products under Cross, and the masks under `m` with their squares. -/
structure Holds (r : Request) (x : Shape) (v : Atoms M) (N : Submodule Fp M) (m : ℕ) : Prop where
  (one : 1 ∈ N) (source : ∀ i < sources r.n r.w, v.x (source i) ∈ N) (cross : ∀ u i j, (u, [i, j]) ∈ born r.n r.w x → v.xx (.source i) (.source j) ∈ N)
  (mask : ∀ j < m, v.x (mask j) ∈ N ∧ v.xx (.mask j) (.mask j) ∈ N)
theorem wires_mem (ok : x.Accepted r) {v : Atoms M} {N} : ∀ s, Holds r x v N (served r.n r.w x s) → ∀ u, v.wires r x s u ∈ N
  | 0, h, u => by
    have b := (wired r.w ok.2.1 ok.2.2.1 ok.2.2.2.1).1
    have sg {l i} (e : (born r.n r.w x).lookup u = some l) (hi : i ∈ l) : v.sign i ∈ N := N.smul_mem _ (h.source i (b _ (mem_of_lookup e) i hi))
    unfold Atoms.wires
    split <;> rename_i e
    · exact h.one
    · exact N.smul_mem _ (N.add_mem h.one (sg e (by simp)))
    · exact N.smul_mem _ (N.add_mem (N.add_mem (N.add_mem h.one (sg e (by simp))) (sg e (by simp))) (N.smul_mem _ (h.cross _ _ _ (mem_of_lookup e))))
    · exact N.zero_mem
  | s + 1, h, u => by
    have ih := wires_mem ok s ⟨h.one, h.source, h.cross, fun j hj => h.mask j (hj.trans_le (served_mono s.le_succ))⟩
    unfold Atoms.wires
    split <;> rename_i e
    · have := h.mask _ ((Nat.add_lt_add_left (mem_zipIdx (List.mem_of_find?_eq_some e)).1 _).trans_eq (served_succ ..).symm)
      exact N.smul_mem _ (N.sub_mem (N.add_mem (N.add_mem (N.smul_mem _ h.one) (N.smul_mem _ this.1)) this.2) (sum_mem N ih ..))
    · exact ih u
theorem E_mem (ok : x.Accepted r) {v : Atoms M} {N} (h : Holds r x v N (masks r.n r.w x)) : v.E r x ∈ N :=
  have w := wires_mem ok _ h
  N.add_mem (N.add_mem (N.add_mem (N.smul_mem _ (N.sum_mem fun _ _ => w _)) (w _)) (form_mem N w ..)) (N.sum_mem fun _ _ => w _)
theorem opens_getElem? (v : Atoms M) (s j) : (v.opens r x s)[j]? = (gates r.n r.w x (s + 1))[j]?.map fun g => g.sum r (v.wires r x s) 1 - v.x (mask (served r.n r.w x s + j)) := by
  simp only [Atoms.opens, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, zero_add]; rfl
theorem length_opens (v : Atoms M) (s) : (v.opens r x s).length = (gates r.n r.w x (s + 1)).length := by simp [Atoms.opens]
/-- The wires read the opened values of earlier rounds alone. -/
theorem wires_congr (v : Atoms M) (t : ℕ → ℕ → Fp) : ∀ s, (∀ i < s, t i = v.t i) → ({ v with t } : Atoms M).wires r x s = v.wires r x s
  | 0, _ => rfl
  | s + 1, h => funext fun u => by simp only [Atoms.wires, wires_congr v t s fun i hi => h i (by omega), h s (by omega)]
def Atoms.map (v : Atoms M) (φ : M →ₗ[Fp] M') : Atoms M' := ⟨fun a => φ (v.x a), fun a b => φ (v.xx a b), v.inv, v.t⟩
omit [One M] [One M'] in
theorem map_form (φ : M →ₗ[Fp] M') (c : Wire → M) (I e) : φ (form r c I e) = form r (φ ∘ c) I e := by simp only [form, map_sum, map_smul, comp]
omit [One M] [One M'] in
theorem map_gate (φ : M →ₗ[Fp] M') (c : Wire → M) (g : Gate) (e) : φ (g.sum r c e) = g.sum r (φ ∘ c) e := by
  cases g <;> simp only [Gate.sum, map_add, map_form, upper, map_sum, map_smul, comp]
theorem map_wires (v : Atoms M) {φ : M →ₗ[Fp] M'} (h : φ 1 = 1) : ∀ s, φ ∘ v.wires r x s = (v.map φ).wires r x s
  | 0 => funext fun u => by
    simp only [comp, Atoms.wires]; split <;> simp only [Atoms.sign, Atoms.map, map_smul, map_add, map_zero, h]
  | s + 1 => funext fun u => by
    simp only [comp, Atoms.wires, ← map_wires v h s]; split <;> simp only [Atoms.map, map_smul, map_add, map_sub, map_gate, h, comp]
theorem map_opens (v : Atoms M) {φ : M →ₗ[Fp] M'} (h : φ 1 = 1) (s) : (v.opens r x s).map φ = (v.map φ).opens r x s := by
  simp only [Atoms.opens, List.map_map, comp_def, map_sub, map_gate, ← map_wires v h s]; rfl
theorem map_E (v : Atoms M) {φ : M →ₗ[Fp] M'} (h : φ 1 = 1) : φ (v.E r x) = (v.map φ).E r x := by
  simp only [Atoms.E, map_add, map_smul, map_sum, map_form, ← map_wires v h, comp]

/-! ## The claims on formulas -/
theorem holds_before (cells h k) {m} (hm : m ≤ masks r.n r.w x) : Holds r x (x.atoms r cells h k) (reads (Before r x k m)) m :=
  ⟨fun _ _ => rfl, fun i hi => one_reads (.inl ⟨i, hi, rfl⟩), fun u i j e => one_reads (.inr (.inr ⟨_, _, .inr ⟨u, i, j, e, rfl, rfl⟩, nofun, rfl⟩)),
    fun j hj => ⟨one_reads (.inr (.inl ⟨j, hj, rfl⟩)), one_reads (.inr (.inr ⟨_, _, .inl ⟨j, hj.trans_le hm, rfl, rfl⟩, fun _ e => Value.mask.inj e ▸ hj, rfl⟩))⟩⟩
theorem back {P : Var → Prop} {f : Form} (hf : f ∈ reads P) (v) (hv : f.1 v ≠ 0) : P v := by_contra fun no => hv (hf v no)
theorem Reads.ne (ok : x.Accepted r) {a b i} (h : Reads r.n r.w x a b) : ¬ (a = source i ∧ b = source i) ∧ a ≠ plain := by
  obtain ⟨m, -, rfl, -⟩ | ⟨u, i, j, h, rfl, rfl⟩ := h
  · exact ⟨fun q => (nomatch q.1), nofun⟩
  · have := (born_cross ok.2.1 h 0).1
    exact ⟨fun ⟨a, b⟩ => by cases a; cases b; omega, nofun⟩
theorem before_apart (ok : x.Accepted r) {k v} (hk : k < r.A) (h : Before r x k (masks r.n r.w x) v) :
    (∀ y, (onSquares r x).shown y → v ≠ .inr y) ∧ ∀ k' < r.A, v ≠ .inl (x.spot r k' plain) ∧ v ≠ .inr (x.product r k' plain plain) := by
  obtain ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨a, b, rd, -, rfl⟩ := h
  · exact ⟨fun _ _ => nofun, fun k' hk' => ⟨fun e => (nomatch (spot_inj ok hk hk' (a := source i) (b := plain) hi trivial (Sum.inl.inj e)).2), nofun⟩⟩
  · exact ⟨fun _ _ => nofun, fun k' hk' => ⟨fun e => (nomatch (spot_inj ok hk hk' (a := mask j) (b := plain) hj trivial (Sum.inl.inj e)).2), nofun⟩⟩
  · refine ⟨fun _ ⟨k', hk', i, hi, e⟩ q => ?_, fun k' hk' => ⟨nofun, fun q => ?_⟩⟩
    · exact (rd.ne ok).1 (product_inj ok hk hk' rd.paired (c := source i) hi ((Sum.inr.inj q).trans e)).2
    · exact (rd.ne (i := 0) ok).2 (product_inj ok hk hk' rd.paired (c := plain) trivial (Sum.inr.inj q)).2.1
theorem sum_before (ok : x.Accepted r) (cells h k) {s} (hs : s ≤ depth r.n x) (g : Gate) (e) : g.sum r ((x.atoms r cells h k).wires r x s) e ∈ reads (Before r x k (served r.n r.w x s)) :=
  sum_mem _ (wires_mem ok s (holds_before cells h k (served_mono hs))) g e
theorem reading : Reading := fun r x ok cells h k hk => by
  refine ⟨fun s hs j f hf => back ?_, back (E_mem ok (holds_before cells h k le_rfl)), fun v => before_apart ok hk⟩
  rw [opens_getElem?] at hf
  obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.1 hf
  rw [sub_add_cancel]; exact sum_before ok cells h k hs.le g 1
theorem oneMask : OneMask := fun r x ok cells h k hk s hs j hj => by
  have has : Has r.n r.w x (mask (served r.n r.w x s + j)) := served_lt hs hj
  refine ⟨has, fun k' hk' s' le j' f hf => ?_⟩
  rw [opens_getElem?] at hf
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hf
  have hj' := (List.getElem?_eq_some_iff.1 hg).1
  have rd := sum_before ok cells h k' (le.trans hs.le) g 1
  have mono : served r.n r.w x s' ≤ served r.n r.w x s := served_mono le
  have top : served r.n r.w x s' ≤ masks r.n r.w x := served_mono (le.trans hs.le)
  have sub (f g : Form) (v) : (f - g).1 v = f.1 v - g.1 v := rfl
  rw [sub, sub, rd _ ?_, rd _ ?_]
  · refine ⟨?_, sub_self _⟩
    show 0 - (Pi.single (.inl (x.spot r k' (mask _))) 1 : Var → Fp) _ = _
    split_ifs with c
    · cases c; rw [Pi.single_eq_same, zero_sub]
    · rw [Pi.single_eq_of_ne fun e => c ?_, sub_zero]
      obtain ⟨rfl, e'⟩ := spot_inj ok hk hk' has (b := mask _) (served_lt (le.trans_lt hs) hj') (Sum.inl.inj e)
      obtain ⟨rfl, rfl⟩ := served_inj hj hj' (Value.mask.inj e'); rfl
  · rintro (⟨_, _, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩ | ⟨a, b, q, lt, e⟩)
    have := lt _ (product_inj ok hk' hk q.paired has (Sum.inr.inj e).symm).2.1; omega
  · rintro (⟨i, hi, e⟩ | ⟨m, hm, e⟩ | ⟨_, _, _, _, ⟨⟩⟩)
    · cases (spot_inj ok hk hk' has (b := source i) hi (Sum.inl.inj e)).2
    · have := Value.mask.inj (spot_inj ok hk hk' has (b := mask m) (hm.trans_le top) (Sum.inl.inj e)).2; omega
theorem linkMask : LinkMask := fun r x ok cells h lam k hk k' f hf => by
  rw [Pool.links, List.getElem?_map] at hf
  obtain ⟨_, e, rfl⟩ := Option.map_eq_some_iff.1 hf
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
  rw [List.length_range] at lt; rw [List.getElem_range]
  have rd : ∑ p ∈ range 4, lam.getD (4 * p + k' % 4) 0 • (onSquares r x).E cells h (k' / 4 * 4 + p) ∈ reads fun v => v ≠ .inl (x.spot r k plain) ∧ v ≠ .inr (x.product r k plain plain) :=
    (reads _).sum_mem fun p hp => (reads _).smul_mem _ fun v hv => E_mem ok (holds_before cells h _ le_rfl) v fun q =>
      hv ((before_apart ok (by have := mem_range.1 hp; unfold Request.A; omega) q).2 k hk)
  have sub (f g : Form) (v) : (f - g).1 v = f.1 v - g.1 v := rfl
  rw [sub, sub, rd _ fun q => q.1 rfl, rd _ fun q => q.2 rfl]
  refine ⟨?_, sub_self _⟩
  show 0 - (Pi.single (.inl (x.spot r k' plain)) 1 : Var → Fp) _ = _
  split_ifs with c
  · rw [c, Pi.single_eq_same, zero_sub]
  · rw [Pi.single_eq_of_ne fun e => c (spot_inj ok hk lt (a := plain) (b := plain) trivial trivial (Sum.inl.inj e)).1.symm, sub_zero]

/-! ## The premises of Lemma S1 -/
theorem opened_exists (v : Atoms Fp) : ∀ R, ∃ t, ∀ s < R, ({ v with t } : Atoms Fp).opens r x s = (List.range (gates r.n r.w x (s + 1)).length).map (t s)
  | 0 => ⟨0, nofun⟩
  | R + 1 => by
    obtain ⟨t, h⟩ := opened_exists v R
    let u := update t R fun j => (({ v with t } : Atoms Fp).opens r x R).getD j 0
    have same {s} (hs : s ≤ R) : ({ v with t := u } : Atoms Fp).opens r x s = ({ v with t } : Atoms Fp).opens r x s := by
      simp only [Atoms.opens, wires_congr { v with t } u s fun i hi => update_of_ne (by omega) ..]
    refine ⟨u, fun s hs => (same (by omega)).trans ?_⟩
    by_cases e : s = R
    · subst e
      refine List.ext_getElem (by simp [length_opens]) fun i a b => ?_
      simp only [u, update_self, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a, Option.getD_some]
    · rw [h s (by omega), show u s = t s from update_of_ne e ..]
theorem valuesMet : ValuesMet := fun r x z => by
  let a : Value → Fp := fun | source i => if z i then 1 else -1 | _ => 0
  obtain ⟨t, h⟩ := opened_exists (r := r) (x := x) ⟨a, fun b c => a b * a c, 1, 0⟩ (depth r.n x)
  exact ⟨⟨a, fun b c => a b * a c, 1, t⟩, fun _ _ _ => rfl, fun i _ => one_smul .., h⟩
theorem wires_xx (v : Atoms M) (xx : Value → Value → M) (h₀ : ∀ i j, xx (source i) (source j) = v.xx (source i) (source j)) :
    ∀ s, (∀ j < served r.n r.w x s, xx (mask j) (mask j) = v.xx (mask j) (mask j)) → ({ v with xx } : Atoms M).wires r x s = v.wires r x s
  | 0, _ => funext fun u => by simp only [Atoms.wires, Atoms.sign, h₀]
  | s + 1, h => funext fun u => by
    simp only [Atoms.wires, wires_xx v xx h₀ s fun j hj => h j (hj.trans_le (served_mono s.le_succ))]
    split <;> rename_i e
    · rw [h _ ((Nat.add_lt_add_left (mem_zipIdx (List.mem_of_find?_eq_some e)).1 _).trans_eq (served_succ ..).symm)]
    · rfl
deriving instance DecidableEq for Gate
attribute [local irreducible] Atoms.E Atoms.wires gates depth served coin in
theorem valuesNeed : ValuesNeed := fun far => by
  intro r x
  obtain ⟨v, ex, sg, op⟩ := valuesMet r x fun _ => false
  have tr := values r x v _ (show 4 ≤ 14 by decide) (show 14 ≤ 23 by decide) (by decide) ex sg op
  have last : gates r.n r.w x 7 = [.join] := (by decide +kernel : gates 14 true (flags false false false false) 7 = [.join])
  have R : depth r.n x = 7 := (by decide +kernel : depth 14 (flags false false false false) = 7)
  let m := mask (served r.n r.w x 6)
  have E (v v' : Atoms Fp) (h : v'.wires r x 6 = v.wires r x 6) : v'.E r x - v.E r x =
      2⁻¹ * (v'.t 6 0 ^ 2 + 2 * v'.t 6 0 * v'.x m + v'.xx m m - (v.t 6 0 ^ 2 + 2 * v.t 6 0 * v.x m + v.xx m m)) := by
    have other (v : Atoms Fp) (u) (hu : u ≠ .join) : v.wires r x 7 u = v.wires r x 6 u := wires_stay v (s := 6) 1 fun i hi g hg => by
      obtain rfl : i = 0 := by omega
      rw [last, List.mem_singleton] at hg; subst hg; exact hu.symm
    have join (v : Atoms Fp) : v.wires r x 7 .join = 2⁻¹ * (v.t 6 0 ^ 2 + 2 * v.t 6 0 * v.x m + v.xx m m - Gate.join.sum r (v.wires r x 6) 2) := by
      rw [Atoms.wires, last]; simp [Gate.out, m]
    simp only [Atoms.E, R, form, join, fun v i => other v (entry i) nofun, fun v i => other v (high i) nofun,
      fun v i => other v (.term i) nofun, h]
    ring
  have half : (2⁻¹ : Fp) ≠ 0 := inv_ne_zero (by decide)
  refine ⟨?_, { v with xx a b := v.xx a b + if a = m then 1 else 0 }, _, sg, fun s hs => ?_, fun e => half ?_⟩
  · have two (δ : Fp) : ({ v with t := update v.t 6 fun _ => v.t 6 0 + δ } : Atoms Fp).E r x - coin r (fun _ => false) = 2⁻¹ * (δ * (δ + 2 * (v.t 6 0 + v.x m))) := by
      rw [← tr, E _ _ (wires_congr v _ 6 fun i hi => update_of_ne hi.ne ..)]; simp only [update_self]; ring
    by_cases c : (1 : Fp) + 2 * (v.t 6 0 + v.x m) = 0
    · refine ⟨{ v with t := update v.t 6 fun _ => v.t 6 0 + 2 }, _, ex, sg, sub_ne_zero.1 ((two 2).trans_ne (mul_ne_zero half (mul_ne_zero (by decide) fun q => ?_)))⟩
      exact one_ne_zero (α := Fp) (by linear_combination q - c)
    · exact ⟨{ v with t := update v.t 6 fun _ => v.t 6 0 + 1 }, _, ex, sg, sub_ne_zero.1 ((two 1).trans_ne (mul_ne_zero half (mul_ne_zero one_ne_zero c)))⟩
  · refine Eq.trans ?_ (op s hs)
    have : s ≤ 6 := Nat.le_of_lt_succ (hs.trans_eq R)
    rw [Atoms.opens, wires_xx v _ (fun _ _ => by simp [m]) s fun j hj => by rw [if_neg fun q => (hj.trans_le (served_mono this)).ne (Value.mask.inj q), add_zero]]; rfl
  · have := E v _ (wires_xx v (fun a b => v.xx a b + if a = m then 1 else 0) (fun _ _ => by simp [m]) 6 fun j hj => by rw [if_neg fun q => hj.ne (Value.mask.inj q), add_zero])
    rw [e, tr, sub_self] at this
    simpa using this.symm

end Glaze.Game.Joined.OnEngine.Squares
