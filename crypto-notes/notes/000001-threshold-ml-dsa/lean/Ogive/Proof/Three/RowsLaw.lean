import Ogive.Proof.Three.RowsScore
import Ogive.Proof.Three.RowsBayes
/-! # Given the tables of the other places, the tables of a place are uniform, or uniform subject to the word -/
noncomputable section
namespace Ogive.Three.Proof.RowsStep
open Classical Function Common Common.Hop Three.Front
open Finset hiding image
variable {Γ : Setting} {s : ℕ}

theorem zero_of_ne_one : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
theorem firstBit_some {bit : Fin 64 → ZMod 2} {f : ℕ} (h : firstBit s bit = some f) : (∀ m : Fin 64, f = m.val → bit m = 1) ∧ ∀ k : Fin 64, k.val < f → k.val < s → bit k = 0 := by
  obtain ⟨lt, a, b⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  refine ⟨fun m e => ?_, fun k hk hs => zero_of_ne_one _ fun c => ?_⟩
  · subst e; simp only [List.getElem_finRange, decide_eq_true_eq] at a; exact a.2
  · have := b k.val hk; simp only [List.getElem_finRange, decide_eq_true_eq] at this; exact this ⟨hs, c⟩
/-- Up to the first pass the bits are zero, and the bit of the first pass is one. -/
theorem firstBit_upTo {bit : Fin 64 → ZMod 2} {e : Fin 64} (he : e.val < s) (le : ∀ m ∈ firstBit s bit, e.val ≤ m) :
    (∀ k < e, bit k = 0) ∧ bit e = if firstBit s bit = some e.val then 1 else 0 := by
  cases h : firstBit s bit with
  | none =>
    have z (k : Fin 64) (hk : k.val < s) : bit k = 0 := zero_of_ne_one _ fun c => by
      simpa [hk, c] using List.findIdx?_eq_none_iff.1 h k (List.mem_finRange k)
    exact ⟨fun k hk => z k (lt_trans hk he), by simp [z e he]⟩
  | some f =>
    have := le f h
    refine ⟨fun k hk => (firstBit_some h).2 k (lt_of_lt_of_le hk this) (lt_trans hk he), ?_⟩
    split_ifs with c
    exacts [(firstBit_some h).1 e (Option.some.inj c), (firstBit_some h).2 e (lt_of_le_of_ne this fun k => c (congrArg some k.symm)) he]
variable {p : Fin 3} {o : Fin 3 → Counts Γ} {first : Option ℕ}
theorem share_add (T h : Tables Γ) : share p o (T + h) = share p o T + share p o h := by
  simp only [share, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; abel
theorem share_sub (T h : Tables Γ) : share p o (T - h) = share p o T - share p o h := by rw [eq_sub_iff_add_eq, ← share_add, sub_add_cancel]
theorem isCut_mend {T : Tables Γ} (c : IsCut s T) (W : Word) : IsCut s (mend s first W T) := fun m e he => ⟨(c m e he).1, by
  by_cases hm : m.val < s
  · simp only [mend, below_lt _ hm, (c m e he).2, zero_add]; exact if_neg fun k : e = m ∧ _ => he ⟨k.1.ge, k.1 ▸ hm⟩
  · simp [mend, below, hm]⟩
theorem share_mend {T : Tables Γ} (c : IsCut s T) (W : Word) {e : Fin 64} (he : e.val < s) (le : ∀ m ∈ first, e.val ≤ m) :
    share p o (mend s first W T) e = share p o T e + (W e + if first = some e.val then 1 else 0) := by
  have one (k : Fin 64) : (mend s first W T).2 k e = T.2 k e + if k = e then W e + if first = some e.val then 1 else 0 else 0 := by
    by_cases hk : k.val < s
    · simp only [mend, below_lt _ hk]
      by_cases ke : k = e
      · subst ke; rw [if_pos ⟨rfl, le⟩, if_pos rfl]
      · rw [if_neg fun a => ke a.1.symm, if_neg ke]
    · rw [(c k e fun a => hk (lt_of_in a)).2, if_neg fun a : k = e => hk (a ▸ he)]; simp [mend, below, hk]
  simp only [share, Finset.sum_apply, Pi.add_apply, one, ← add_assoc, sum_add_distrib, sum_ite_eq', mem_univ, if_true]; rfl
/-- Tables that add nothing to the word up to the first pass. -/
def Still (s : ℕ) (p : Fin 3) (o : Fin 3 → Counts Γ) (first : Option ℕ) (h : Tables Γ) : Prop :=
  IsCut s h ∧ ∀ e : Fin 64, e.val < s → (∀ m ∈ first, e.val ≤ m) → share p o h e = 0
theorem mend_add {T h : Tables Γ} (st : Still s p o first h) (W : Word) : mend s first (W + share p o (T + h)) (T + h) = mend s first (W + share p o T) T + h := by
  refine Prod.ext rfl (funext fun k => funext fun e => ?_)
  by_cases hk : k.val < s
  · simp only [mend, below_lt _ hk, Prod.snd_add, Pi.add_apply, share_add]
    split_ifs with a b
    exacts [by rw [st.2 k hk a.2]; ring, by rw [st.2 k hk a.2]; ring, by ring]
  · simp [mend, below, hk, (st.1 k e fun a => hk (lt_of_in a)).2]

variable {S : Seats Γ} (seated : Seated .three S) (b : Fin 3 → Fin 64 → Γ.ρ.Circle → ZMod 2) (kn : Fin 3 → Masks Γ)
/-- The streams of the three groups, from the cell of a digest and the known streams. -/
def merge (S : Seats Γ) (kn : Fin 3 → Masks Γ) (x : Bundle Γ) : Fin 3 → Masks Γ := fun c => if Hidden S c then x (S.group c) else kn c
include seated
theorem group_inj {c γ : Fin 3} (h : S.group c = S.group γ) : c = γ := by
  have inj : Injective S := StrictMono.injective seated
  by_contra ne
  have : S (γ + 2) ∈ S.group γ := h ▸ (mem_group ..).2 (((by decide : ∀ c γ : Fin 3, c ≠ γ → c = γ + 2 ∨ c + 1 = γ + 2) c γ ne).imp (congrArg S) (congrArg S))
  rcases (mem_group ..).1 this with e | e
  exacts [(fin3 γ).2.1 (inj e).symm, (fin3 γ).2.2.1 (inj e).symm]
theorem merge_add {γ : Fin 3} (hγ : Hidden S γ) (κ : Masks Γ) (x : Bundle Γ) :
    merge S kn (x + update (0 : Bundle Γ) (S.group γ) κ) = merge S kn x + update (0 : Fin 3 → Masks Γ) γ κ := by
  funext c
  by_cases e : c = γ
  · subst e; simp [merge, hγ]
  · simp [merge, update_of_ne e, update_of_ne fun k => e (group_inj seated k)]
theorem tables_shift {γ : Fin 3} (hγ : Hidden S γ) (κ : Masks Γ) (q : Fin 3) (x : Bundle Γ) :
    tables s q o b (merge S kn (x + update (0 : Bundle Γ) (S.group γ) κ)) = tables s q o b (merge S kn x) + lin s q o b (update 0 γ κ) := by
  rw [merge_add seated kn hγ, tables_add]
variable {b kn} {μ : PMF (Bundle Γ)} {R : Fin 3 → Prop} (hp : S p ≠ Γ.u) (hR : ∀ q, R q → q ≠ p ∧ S q ≠ Γ.u)
  (hK : Steady (fun k => ∀ q, R q → ∀ x, tables s q o b (merge S kn (x + k)) = tables s q o b (merge S kn x)) μ)
include hp hR hK
/-- While another honest place has not sent, the tables are uniform. -/
theorem law_early {l : Fin 3} (lp : l ≠ p) (hl : S l ≠ Γ.u) (free : ¬ R l) :
    (μ.map fun x => tables s p o b (merge S kn x)) = (unif (Tables Γ)).map (cut s) := by
  obtain ⟨γ, hγ, own, other⟩ : ∃ γ, Hidden S γ ∧ γ ≠ p + 1 ∧ ∀ q, q ≠ p → q ≠ l → γ = q + 1 := by
    obtain rfl | rfl := (by decide : ∀ l p : Fin 3, l ≠ p → l = p + 1 ∨ l = p + 2) l p lp
    · exact ⟨p, (hidden_iff ..).2 ⟨hp, hl⟩, (fin3 p).1.symm, (by decide : ∀ p q : Fin 3, q ≠ p → q ≠ p + 1 → p = q + 1) p⟩
    · exact ⟨p + 2, (hidden_iff ..).2 ⟨hl, by rw [(fin3 p).2.2.2.2.2.2]; exact hp⟩, (fin3 p).2.2.1, (by decide : ∀ p q : Fin 3, q ≠ p → q ≠ p + 2 → p + 2 = q + 1) p⟩
  refine Steady.unique (H := IsCut s) (hK.map _ fun h c => ?_) ((steady_unif fun _ => True).map _ fun h c => ⟨h, trivial, cut_add c⟩) fun y hy y' hy' => ?_
  · obtain ⟨κ, e⟩ := lin_free p o b own c
    refine ⟨update 0 (S.group γ) κ, fun q r x => ?_, fun x => by rw [tables_shift seated b kn hγ, e]⟩
    rw [tables_shift seated b kn hγ, other q (hR q r).1 fun k => free (k ▸ r), lin_lacks, add_zero]
  · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; obtain ⟨x', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy'
    exact ⟨(isCut_tables _ _ _ _ _).sub (isCut_cut _ _), (isCut_cut _ _).sub (isCut_tables _ _ _ _ _)⟩
/-- At a closing the tables are uniform subject to the word, where U holds the tables of the other places. -/
theorem law_last (hs : s ≤ 64) (U : Fin 3 → Tables Γ) (hU : ∀ x ∈ μ.support, ∀ q, q ≠ p → tables s q o b (merge S kn x) = U q) :
    (μ.map fun x => tables s p o b (merge S kn x)) = (unif (Tables Γ)).map fun x =>
      mend s (firstBit s fun m => ∑ g, b g m (∑ g, o g m + Γ.ρ.lo)) (∑ q, share q o (if q = p then cut s x else U q)) (cut s x) := by
  set first := firstBit s fun m => ∑ g, b g m (∑ g, o g m + Γ.ρ.lo) with hfirst
  have hf (m : Fin 64) (e : first = some m.val) : ∑ g, b g m (∑ g, o g m + Γ.ρ.lo) = 1 := (firstBit_some e).1 m rfl
  have split (T : Tables Γ) : ∑ q, share q o (if q = p then T else U q) = ∑ q ∈ univ.erase p, share q o (U q) + share p o T := by
    rw [← sum_erase_add _ _ (mem_univ p), if_pos rfl, sum_congr rfl fun q hq => by rw [if_neg (mem_erase.1 hq).1]]
  simp only [split]
  refine Steady.unique (H := Still s p o first) (hK.map _ fun h c => ?_) ((steady_unif fun _ => True).map _ fun h c => ⟨h, trivial, fun x => by
    rw [cut_add c.1, mend_add c]⟩) fun y hy y' hy' => ?_
  · by_cases a : S (p + 1) = Γ.u
    · have hγ : Hidden S (p + 2) := by have := hidden_lacked seated a; rwa [(fin3 p).2.2.2.2.2.1] at this
      obtain ⟨κ, e, e'⟩ := lin_holder p o b hf c.1 c.2
      refine ⟨update 0 (S.group (p + 2)) κ, fun q r x => ?_, fun x => by rw [tables_shift seated b kn hγ, e]⟩
      obtain rfl : q = p + 2 := (by decide : ∀ p q : Fin 3, q ≠ p → q ≠ p + 1 → q = p + 2) p q (hR q r).1 fun k => (hR q r).2 (k ▸ a)
      rw [tables_shift seated b kn hγ, e', add_zero]
    · have hγ : Hidden S p := (hidden_iff ..).2 ⟨hp, a⟩
      obtain ⟨κ, e, e'⟩ := lin_leader p o b hf c.1 c.2
      refine ⟨update 0 (S.group p) κ, fun q r x => ?_, fun x => by rw [tables_shift seated b kn hγ, e]⟩
      rw [tables_shift seated b kn hγ]
      obtain rfl | rfl := (by decide : ∀ l p : Fin 3, l ≠ p → l = p + 1 ∨ l = p + 2) q p (hR q r).1
      · rw [e', add_zero]
      · have := lin_lacks (s := s) (p + 2) o b κ
        rw [(fin3 p).2.2.2.2.2.2] at this; rw [this, add_zero]
  · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; obtain ⟨x', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy'
    have c := isCut_tables s p o b (merge S kn x); have c' := isCut_mend (first := first) (isCut_cut s x') (∑ q ∈ univ.erase p, share q o (U q) + share p o (cut s x'))
    have same (e : Fin 64) (he : e.val < s) (le : ∀ m ∈ first, e.val ≤ m) : share p o (tables s p o b (merge S kn x)) e =
        share p o (mend s first (∑ q ∈ univ.erase p, share q o (U q) + share p o (cut s x')) (cut s x')) e := by
      have w := (words Γ s o b (merge S kn x) hs).2 e he (firstBit_upTo he le).1
      rw [show (∑ q, share q o (tables s q o b (merge S kn x))) = _ from (sum_congr rfl fun q _ => congrArg (share q o)
        (show _ = if q = p then tables s p o b (merge S kn x) else U q by split_ifs with k; exacts [k ▸ rfl, hU x hx q k])).trans (split _)] at w
      rw [share_mend (isCut_cut _ _) _ he le, ← (firstBit_upTo he le).2]
      simp only [Pi.add_apply] at w ⊢
      linear_combination w + (-(∑ q ∈ univ.erase p, share q o (U q)) e - share p o (cut s x') e) * two
    exact ⟨⟨c.sub c', fun e he le => by rw [share_sub, Pi.sub_apply, same e he le, sub_self]⟩,
      c'.sub c, fun e he le => by rw [share_sub, Pi.sub_apply, same e he le, sub_self]⟩
end Ogive.Three.Proof.RowsStep
