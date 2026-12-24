import Refine.PingoHelped.Proof.Ahead.Defs
import Refine.Pingo.Proof.Claim.Loops
/-! # Helpers ahead: lists place by place -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead ControlFlow
variable {Γ : Family}

section
variable {α β : Type} {R : α → β → Prop} {l : List α} {n : ℕ} {g : ℕ → β}
/-- The n places of l hold the values g. -/
def Each (R : α → β → Prop) (l : List α) (n : ℕ) (g : ℕ → β) : Prop := l.length = n ∧ ∀ i (h : i < l.length), R l[i] (g i)
theorem Each.congr (h : Each R l n g) {g'} (e : ∀ i < n, g i = g' i) : Each R l n g' := ⟨h.1, fun i hi => e i (h.1 ▸ hi) ▸ h.2 i hi⟩
theorem Each.set (h : Each R l n g) (k : ℕ) {w u} (hw : R w u) : Each R (l.set k w) n (Function.update g k u) := by
  refine ⟨by simpa using h.1, fun i hi => ?_⟩
  rw [List.getElem_set]
  split_ifs with e
  · subst e; simpa using hw
  · rw [Function.update_of_ne (Ne.symm e)]; exact h.2 i _
theorem Each.snoc (h : Each R l n g) {w} (hw : R w (g n)) : Each R (l ++ [w]) (n + 1) g := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  by_cases c : i < l.length
  · rw [List.getElem_append_left c]; exact h.2 i c
  · have e : i = n := by have := h.1; simp at hi; omega
    subst e
    rw [List.getElem_append_right (by omega)]; simpa using hw
theorem Each.nil : Each R [] 0 g := ⟨rfl, fun i h => by simp at h⟩
theorem Each.holds {l : List field.Fe} {g : ℕ → F} (h : Each Is l n g) : Holds l ((range n).map g) :=
  ⟨fun x hx => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact (h.2 i hi).1,
    List.ext_getElem (by simp [h.1]) fun i h1 h2 => by simpa using (h.2 i (by simpa using h1)).2⟩
theorem each_of {l : List field.Fe} {v} (h : Holds l v) : Each Is l v.length (v[·]!) := ⟨h.length, h.get⟩
/-- An element of the code holds an element of the second field. -/
def IsL (τ : Tower) (x : binary.Big) (v : τ.E) : Prop := bigVal τ x = v
theorem Each.holdsL {τ : Tower} {l : List binary.Big} {g : ℕ → τ.E} (h : Each (IsL τ) l n g) : HoldsL τ l ((range n).map g) :=
  List.ext_getElem (by simp [h.1]) fun i h1 h2 => by simpa [IsL] using h.2 i (by simpa using h1)
theorem HoldsL.length {τ : Tower} {l v} (h : HoldsL τ l v) : l.length = v.length := by rw [← h, List.length_map]
theorem eachL_of {τ : Tower} {l v} (h : HoldsL τ l v) : Each (IsL τ) l v.length (v.getD · 0) :=
  ⟨h.length, fun i hi => by rw [← h]; simp [IsL, hi]⟩
theorem HoldsL.append {τ : Tower} {a b u v} (h : HoldsL τ a u) (k : HoldsL τ b v) : HoldsL τ (a ++ b) (u ++ v) := by
  rw [HoldsL, List.map_append, h, k]
theorem holds_append {a b u v} (h : Holds a u) (k : Holds b v) : Holds (a ++ b) (u ++ v) :=
  ⟨fun x hx => (List.mem_append.1 hx).elim (h.1 x) (k.1 x), by rw [List.map_append, h.2, k.2]⟩
theorem mapIdx_bang [Inhabited β] (v : List β) (f : ℕ → β → α) : v.mapIdx f = (range v.length).map fun e => f e v[e]! :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp at h1; simp [h1]
theorem mapIdx_getD (v : List β) (d : β) (f : ℕ → β → α) : v.mapIdx f = (range v.length).map fun e => f e (v.getD e d) :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp at h1; simp [h1]

/-- A loop that adds the value c i of a stream at each place i. -/
theorem add_loop [Add β] (body : Span × Slice α × mldsa.keccak.Stream → Result (ControlFlow (Span × Slice α × mldsa.keccak.Stream) (Slice α)))
    (x : Slice α) (h : Each R x.val n g) (c : ℕ → β) {s f} (hs : Gives s f 0)
    (hb : ∀ (i : Usize) it it' (y : Slice α) s u (hi : i.val < y.val.length), nextOf it = ok (some i, it') → Gives s f (32 * i.val) → R y.val[i.val] u →
      body (it, y, s) ⦃ r => ∃ y' w s', r = cont (it', y', s') ∧ y'.val = y.val.set i.val w ∧ R w (u + c i.val) ∧ Gives s' f (32 * i.val + 32) ⦄)
    (hd : ∀ it it' y s, nextOf it = ok (none, it') → body (it, y, s) = ok (done y)) :
    loop body (⟨0#usize, x.len⟩, x, s) ⦃ r => Each R r.val n fun i => g i + c i ⦄ := by
  have ln : x.len.val = n := by simpa using h.1
  refine index_loop _ (fun k (y : Slice α × mldsa.keccak.Stream) => Gives y.2 f (32 * k) ∧ Each R y.1.val n fun i => if i < k then g i + c i else g i)
    _ _ _ _ (by simp) ⟨hs, by simpa using h⟩ ?_ ?_
  · rintro i it it' ⟨y, s⟩ hi e ⟨h1, h2⟩
    have hi' : i.val < y.val.length := by rw [h2.1]; omega
    refine spec_mono (hb i it it' y s (g i.val) hi' e h1 (by simpa using h2.2 _ hi')) ?_
    rintro _ ⟨y', w, s', rfl, e1, e2, e3⟩
    refine ⟨_, rfl, e3, ?_⟩
    dsimp only
    rw [e1]
    refine (h2.set i.val e2).congr fun j _ => ?_
    by_cases q : j = i.val
    · subst q; simp
    · rw [Function.update_of_ne q]; split_ifs <;> first | rfl | omega
  · rintro it it' ⟨y, s⟩ e ⟨-, h2⟩
    rw [hd it it' y s e]
    exact (spec_ok _).2 ⟨_, rfl, h2.congr fun i hi => by rw [if_pos (by omega)]⟩
/-- A loop that adds the values c q for each q from a to b. -/
theorem sum_loop [AddCommMonoid β] (body : Span × Slice α → Result (ControlFlow (Span × Slice α) (Slice α))) (a b : Usize) (hab : a.val ≤ b.val)
    (x : Slice α) (h : Each R x.val n g) (c : ℕ → ℕ → β)
    (hb : ∀ (q : Usize) it it' (y : Slice α) u, a.val ≤ q.val → q.val < b.val → nextOf it = ok (some q, it') → Each R y.val n u →
      body (it, y) ⦃ r => ∃ y', r = cont (it', y') ∧ Each R y'.val n fun e => u e + c q.val e ⦄)
    (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) = ok (done y)) :
    loop body (⟨a, b⟩, x) ⦃ r => Each R r.val n fun e => g e + ∑ q ∈ Finset.Ico a.val b.val, c q e ⦄ := by
  refine index_loop _ (fun k (y : Slice α) => a.val ≤ k ∧ Each R y.val n fun e => g e + ∑ q ∈ Finset.Ico a.val k, c q e)
    _ _ _ _ hab ⟨le_rfl, by simpa using h⟩ ?_ ?_
  · rintro q it it' y hq e ⟨h1, h2⟩
    refine spec_mono (hb q it it' y _ h1 hq e h2) ?_
    rintro _ ⟨y', rfl, h3⟩
    exact ⟨_, rfl, by omega, h3.congr fun e _ => by rw [Finset.sum_Ico_succ_top h1, add_assoc]⟩
  · rintro it it' y e ⟨-, h2⟩
    rw [hd it it' y e]
    exact (spec_ok _).2 ⟨_, rfl, h2⟩
theorem sum_places [AddCommMonoid β] {T : ℕ} (a b : ℕ) (hb : b ≤ T) (φ : Fin T → β) (p : Fin T → Prop) (c : ℕ → β)
    (hc : ∀ q : Fin T, a ≤ q.val → q.val < b → c q.val = if p q then φ q else 0) (hp : ∀ q, p q → a ≤ q.val ∧ q.val < b) :
    ∑ q ∈ Finset.Ico a b, c q = ∑ q with p q, φ q := by
  rw [Finset.sum_filter, ← Finset.sum_subset (s₁ := Finset.univ.filter fun q : Fin T => a ≤ q.val ∧ q.val < b) (Finset.subset_univ _)
    fun q _ hq => if_neg fun k => hq (by simpa using hp q k)]
  refine Finset.sum_bij' (fun q hq => ⟨q, (Finset.mem_Ico.1 hq).2.trans_le hb⟩) (fun q _ => q.val) (fun q hq => by simpa using hq)
    (fun q hq => by simpa using hq) (fun _ _ => rfl) (fun _ _ => rfl) fun q hq => hc ⟨q, _⟩ (Finset.mem_Ico.1 hq).1 (Finset.mem_Ico.1 hq).2
end

variable {R : Rig Γ} {p : engine.Parts} {Z : Form} {z : Sizes} (c : Rigged R p Z z)
include c
theorem Rigged.laws : Laws := Pingo.laws c.words
theorem Rigged.facts : Γ.row.f + 1 ≤ Γ.row.active ∧ Γ.row.active ≤ Γ.row.T ∧ 5 ≤ Γ.row.T ∧ Γ.row.T ≤ 17 ∧ Γ.row.N ≤ 25 := by
  obtain ⟨_, ⟨d, h, -⟩, -⟩ := c.parts; exact row_facts h
theorem Rigged.seeds : IsSeeds Γ.places p.seeds R.K.j (fun U => word (Seeds.group R.K.S U)) R.K.seed := by obtain ⟨_, h⟩ := c.parts; exact h.seeds
theorem Rigged.place : p.place.val = R.K.j := by obtain ⟨_, h⟩ := c.parts; exact h.place
theorem Rigged.set : p.set.val.length = Γ.row.T ∧ ∀ (q : Place Γ) (hq : q.val < p.set.val.length), p.set.val[q.val].val = R.K.party q := by
  obtain ⟨_, h⟩ := c.parts; exact get_of_map h.set
theorem Rigged.signers : z.signers.val = Γ.row.active := c.sizes.2.2.2.2.2.1
theorem Rigged.set_spec (q : Place Γ) (x : Usize) (h : x.val = q) : Slice.index_usize p.set x ⦃ y => y.val = R.K.party q ⦄ := by
  have := c.set.1; have := q.2
  step as ⟨y, hy⟩
  rw [hy, ← c.set.2 q (by omega)]; simp [h]
theorem Rigged.pairs_spec (q : Place Γ) (x : Usize) (h : x.val = q) : Slice.index_usize p.pairs x ⦃ y => bytes y.val = R.K.pair q ⦄ := by
  obtain ⟨_, k⟩ := c.parts
  obtain ⟨l, g⟩ := get_of_map k.pairs
  have := q.2
  step as ⟨y, hy⟩
  rw [hy, ← g q (by omega)]; simp [h]
omit c in
theorem labelled (l : String) (h : l ∈ ["pingo/helped-hand-p", "pingo/helped-hand-l", "pingo/helped-blind-p", "pingo/helped-blind-l",
    "pingo/helped-first-coin", "pingo/helped-screen-p", "pingo/helped-screen-l", "pingo/helped-factor-p", "pingo/helped-factor-l",
    "pingo/helped-series", "pingo/bit"]) : Named (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩

end Refine.PingoHelped.Ahead
