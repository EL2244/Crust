import Refine.Serac.Statement.Terms.Second
import Refine.Serac.Proof.Terms.Lanes
/-! # Draws in turn, and the groups of the low part -/
noncomputable section
namespace Refine.Serac.Terms.Proof
open Aeneas.Std Rust serac Refine.SeedEngine Classical Finset
open Refine.NunatakCores (block deg slotE slotOf bar)
open Refine.SeedEngine.Batch (listed)
open Refine.Serac.Terms.Second
open Common (Bytes Vec scale)
open Refine.Mldsa (read)
open _root_.SeedEngine (signed)
open _root_.MoulinCores (Name View Place)
open _root_.MoulinCores.Wire (Table Setting Last Tested Label Rings)
open _root_.MoulinCores.Run (ownSend ownTerm)
variable {α β γ ι ι' : Type}

theorem bind_at (x : Draws α) (f : α → Draws β) (i : ℕ) : (x >>= f) i = (x i).bind fun a => f a.1 a.2 := rfl
theorem pure_at (a : α) (i : ℕ) : (pure a : Draws α) i = some (a, i) := rfl
theorem map_at (g : α → β) (x : Draws α) (i : ℕ) : (g <$> x) i = (x i).map fun a => (g a.1, a.2) := by
  change (x i).bind _ = _
  cases x i <;> rfl
theorem run_at (x : Draws α) (i : ℕ) : x.run' i = (x i).map (·.1) := rfl
theorem run_some {x : Draws α} {i : ℕ} {a : α} (h : x.run' i = some a) : ∃ i', x i = some (a, i') := by
  obtain ⟨⟨b, i'⟩, e, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨i', e⟩

/-- Draws that follow others step by step give their values under h. -/
theorem mapM_follow {A : ι → Draws α} {B : ι' → Draws β} (h : ι' → α → β) {l : List ι} {l' : List ι'}
    (hl : List.Forall₂ (fun a b => ∀ i v i', A a i = some (v, i') → B b i = some (h b v, i')) l l') {i i' : ℕ} {vs : List α}
    (e : l.mapM A i = some (vs, i')) : l'.mapM B i = some (List.zipWith h l' vs, i') := by
  induction hl generalizing i vs with
  | nil => cases e; rfl
  | cons hd _ ih =>
    rw [List.mapM_cons, bind_at] at e ⊢
    obtain ⟨⟨v, m⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
    rw [bind_at] at e
    obtain ⟨⟨ws, m'⟩, e2, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    rw [hd _ _ _ e1, Option.bind_some, bind_at, ih e2]
    rfl
/-- A sum of products with values drawn in turn. -/
theorem foldlM_dot {Λ : Type} [CommRing Λ] (n : Draws Λ) (l : List Λ) (l' : List ι) (hl : l'.length = l.length) (s : Λ) {i i' : ℕ} {vs : List Λ}
    (e : l'.mapM (fun _ => n) i = some (vs, i')) : l.foldlM (fun sum x => (sum + x * ·) <$> n) s i = some (s + dot l vs, i') := by
  induction l generalizing l' s i vs with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.1 hl
    cases e
    simp [dot, pure_at]
  | cons a l ih =>
    obtain ⟨b, l', rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    rw [List.mapM_cons, bind_at] at e
    obtain ⟨⟨v, m⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
    rw [bind_at] at e
    obtain ⟨⟨ws, m'⟩, e2, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    rw [List.foldlM_cons, bind_at, map_at, e1, Option.map_some, Option.bind_some, ih l' (by simpa using hl) _ e2]
    simp [dot, add_assoc]
/-- A fold on the forms e of values, which adds a term for each item. -/
theorem foldlM_via [AddCommMonoid β] (e : β → γ) (l : List ι) (step : γ → ι → Option γ) (g : ι → β)
    (h : ∀ i ∈ l, ∀ x, step (e x) i = some (e (x + g i))) (x : β) : l.foldlM step (e x) = some (e (x + (l.map g).sum)) := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => simp [List.foldlM_cons, h a (by simp), ih (fun i hi => h i (by simp [hi])), add_assoc]

theorem padFour_follow (t : Tape) (σ : ℤ) (x : Four) (i : ℕ) (v : Four) (i' : ℕ) (e : padFour t 1 0 i = some (v, i')) :
    padFour t σ x i = some (x + σ • v, i') := by
  simp only [padFour, bind_at, pure_at, Option.bind_eq_some_iff, one_smul, zero_add] at e ⊢
  obtain ⟨a, ha, b, hb, c, hc, d, hd, e⟩ := e
  cases e
  exact ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩
theorem pads_four (t : Tape) (σ : ℤ) (x : List Four) {y : List Four} (e : ((List.range x.length).mapM fun _ => padFour t 1 0).run' 0 = some y) :
    (x.mapM (padFour t σ)).run' 0 = some (List.zipWith (fun a b => a + σ • b) x y) := by
  obtain ⟨i', e⟩ := run_some e
  rw [run_at, mapM_follow (fun a b => a + σ • b) (List.forall₂_iff_get.2 ⟨by simp, fun _ _ _ => padFour_follow t σ _⟩) e]
  rfl
theorem pads_q (t : Tape) (σ : ℤ) (x : List Fq) {y : List Fq} (e : (padQ t 1 (.replicate x.length 0)).run' 0 = some y) :
    (padQ t σ x).run' 0 = some (List.zipWith (fun a b => a + σ • b) x y) := by
  obtain ⟨i', e⟩ := run_some e
  rw [run_at, padQ_eq, e]
  rfl

/-- The two wires under the weights χ. -/
theorem weighed_eq {π : Model} {sh : key.Share} {M : Tools sh.group.profile π} {d : Bytes} {χ : (R sh M).Weights} (h : Weights sh M d χ)
    (k : Shown) (a : attempts.Attempt) (rest : List Fq) : weighed sh d k a rest = some ((List.range (slots sh.group.profile)).map fun s =>
      dot (topGroups sh k a s) ((List.range (((lanes sh.group.profile s).length + 255) / 256)).map (entry₂ χ.1 s)),
      dot (lowGroups k rest) (List.ofFn χ.2)) := by
  unfold Weights at h
  generalize List.ofFn χ.2 = last at h ⊢
  obtain ⟨i', e⟩ := run_some h
  rw [bind_at] at e
  obtain ⟨⟨top, m⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
  rw [bind_at] at e
  obtain ⟨⟨low, m'⟩, e2, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  rw [weighed, run_at, bind_at, mapM_follow (fun s v => 0 + dot (topGroups sh k a s) v) (List.forall₂_same.2 fun s _ i v i' e =>
    foldlM_dot _ _ _ (by simp [topGroups, bar, lanes]) 0 e) e1, Option.bind_some, bind_at,
    foldlM_dot _ _ _ (by simp [lowGroups]) 0 e2]
  simp only [Option.bind_some, pure_at, Option.map_some, List.zipWith_map_right, List.zipWith_self, zero_add]

theorem ofFn_entry {n : ℕ} [Zero β] (v : Fin n → β) : List.ofFn v = (List.range n).map (entry v) :=
  List.ext_getElem (by simp) fun i h _ => by simp [entry_of_lt v (show i < n by simpa using h)]
theorem fOf_range (l : List ℕ) (h : l.length ≤ 11) : fOf l = ∑ i ∈ range 11, (l.getD i 0 : F) * genF ^ i := by
  rw [Refine.SeedEngine.Proof.Rings.fOf_eq]
  exact sum_subset (range_subset_range.2 h) fun i _ hi => by rw [List.getD_eq_default _ _ (by simpa using hi), Nat.cast_zero, zero_mul]
/-- The weights on the low part, eleven residues to an element. -/
theorem sum_elevens (χ : Fin 140 → F) (δ : List Fq) (hδ : δ.length = 1536) :
    ∑ i : Place, (∑ g, χ g * elevens g i) * inF δ[i.val]! =
      dot ((List.range 140).map fun g => fOf (((δ.drop (11 * g)).take 11).map ZMod.val)) (List.ofFn χ) := by
  have e1 : ∀ i : Place, (∑ g, χ g * elevens g i) * inF δ[i.val]! = entry χ (i.val / 11) * genF ^ (i.val % 11) * inF (δ.getD i.val 0) := fun i => by
    have lt : i.val / 11 < 140 := by have := i.2; omega
    rw [sum_eq_single ⟨i.val / 11, lt⟩ (fun g _ ne => by rw [elevens, if_neg fun x => ne (Fin.ext x.symm), mul_zero]) (by simp),
      elevens, if_pos rfl, entry_of_lt _ lt, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rfl
  rw [sum_congr rfl fun i _ => e1 i, ofFn_entry, dot_range,
    ← sum_range (n := 6 * 256) fun i => entry χ (i / 11) * genF ^ (i % 11) * inF (δ.getD i 0),
    sum_subset (range_subset_range.2 (show 6 * 256 ≤ 11 * 140 by norm_num)) fun i _ hi => by
      rw [List.getD_eq_default _ _ (by simpa [hδ] using hi), show inF 0 = 0 from map_zero _, mul_zero], sum_blocks]
  refine sum_congr rfl fun g _ => ?_
  rw [fOf_range _ (by simp), sum_mul]
  refine sum_congr rfl fun b hb => ?_
  have := mem_range.1 hb
  have e3 : (((((δ.drop (11 * g)).take 11).map ZMod.val).getD b 0 : ℕ) : F) = inF (δ.getD (11 * g + b) 0) := by
    rw [show (0 : ℕ) = ZMod.val (0 : Fq) from ZMod.val_zero.symm, List.getD_map, ← map_natCast (AdjoinRoot.of _), ZMod.natCast_zmod_val]
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, this, inF]
  rw [e3, show (11 * g + b) / 11 = g by omega, show (11 * g + b) % 11 = b by omega]
  ring

end Refine.Serac.Terms.Proof
