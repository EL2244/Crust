import Ml87.Glaze.Centred.Game.Proof.Engine.Defs
-- A copy of `Glaze.Centred.Game.Proof.Engine.Run` at the constants of ML-DSA-87.
/-! # A run of the pool's program that gives outputs -/
noncomputable section
namespace Glaze.Game.OnEngine
open Common hiding Vec
open Function Classical
open Moulin (Fp)
open Moulin.Engine (Cell Results Setup Heard)
variable (r : Request) {G : Setup} (cells : Fin 192 → Cell → Fp)

/-- The formula that opens under the mask `y.1` of attempt `y.2`. -/
def Request.opened (t : Fresh × ℕ → Fp) (y : Fresh × ℕ) : Form :=
  (r.wires cells t y.2).carried r.n r.far y.1 - (r.wires cells t y.2).x y.1
def Request.round (s : ℕ) : List (Fresh × ℕ) := opens r.n s ×ˢ List.range r.A
theorem zip_iff {ι α β : Type} [BEq ι] [LawfulBEq ι] [Zero β] {l : List ι} (hl : l.Nodup) (f : ι → α) {v : List β} (hv : l.length ≤ v.length) (e : α → β) :
    (∀ y ∈ (l.map f).zip v, y.2 = e y.1) ↔ ∀ y ∈ l, v.getD (l.idxOf y) 0 = e (f y) := by
  induction l generalizing v with
  | nil => simp
  | cons a l ih =>
    obtain _ | ⟨b, v⟩ := v
    · simp at hv
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
    simp only [List.map_cons, List.zip_cons_cons, List.forall_mem_cons, List.idxOf_cons_self, List.getD_cons_zero,
      ih h2 (v := v) (by simpa using hv)]
    refine and_congr_right fun _ => forall₂_congr fun y hy => ?_
    rw [List.idxOf_cons_ne _ (fun q : a = y => h1 (q ▸ hy)), List.getD_cons_succ]
theorem ran (hM : Masking) (hR : Reading) (hn : 3 ≤ r.n) (m : ℕ) : ∀ (s₀ : ℕ) (t₀ : Fresh × ℕ → Fp) (h₀ last : Heard G) seen out,
    s₀ + m = max (r.n - 1) 6 → (r.rounds cells ((List.range' s₀ m).map r.round) t₀).Ran h₀ seen (some out) last →
    ∃ t, out = ⟨[], (List.range (23 * r.A)).map fun i => (r.wires cells t (i / 23)).output r.n r.far (i % 23)⟩ ∧
      (∀ y, (∀ s, s₀ ≤ s → ¬ Masks r.n s y.1) → t y = t₀ y) ∧
      ∀ e : Form → Fp, (∀ y ∈ seen, y.2 = e y.1) ↔ ∀ k < r.A, ∀ s, s₀ ≤ s → ∀ a, Masks r.n s a → t (a, k) = e (r.opened cells t (a, k)) := by
  obtain ⟨nodup, once, -⟩ := hM r.n hn
  induction m with
  | zero =>
    rintro s₀ t₀ h₀ last seen out hs ⟨rfl, e, -⟩
    refine ⟨t₀, Option.some.inj e, fun _ _ => rfl, fun e => iff_of_true (by simp) fun k _ s h a ha => absurd ha.1 (by omega)⟩
  | succ m ih =>
    rintro s₀ t₀ h₀ last seen out hs ⟨g, y, vals, rest, len, rfl, h⟩
    obtain ⟨t, h1, h2, h3⟩ := ih (s₀ + 1) _ _ last rest out (by omega) h
    have mem {a k} : (a, k) ∈ r.round s₀ ↔ Masks r.n s₀ a ∧ k < r.A := by
      simp only [Request.round, List.mem_product, List.mem_range, Masks]
      exact and_congr_left' (iff_and_self.2 fun _ => by omega)
    have now {a k} (ha : Masks r.n s₀ a) (hk : k < r.A) : t (a, k) = vals.getD ((r.round s₀).idxOf (a, k)) 0 :=
      (h2 (a, k) fun s hs q => by have := once _ _ _ ha q; omega).trans (if_pos (mem.2 ⟨ha, hk⟩))
    have old (y : Fresh × ℕ) (hy : ∀ s, s₀ ≤ s → ¬ Masks r.n s y.1) : t y = t₀ y :=
      (h2 y fun s hs => hy s (by omega)).trans (if_neg fun q => hy s₀ le_rfl (mem.1 q).1)
    have same {a k} (ha : Masks r.n s₀ a) : r.opened cells t (a, k) = r.opened cells t₀ (a, k) := by
      have := (hR r.n r.far (r.wires cells t₀ k) s₀ a hn ha).2 (fun b => t (b, k)) fun s' hs' b hb =>
        old (b, k) fun s hs q => by have := once _ _ _ hb q; omega
      exact congrArg (· - _) this
    refine ⟨t, h1, old, fun e => ?_⟩
    rw [List.forall_mem_append, h3 e, show (List.map (fun y : Fresh × ℕ => let w := r.wires cells t₀ y.2; w.carried r.n r.far y.1 - w.x y.1)
      (r.round s₀)) = (r.round s₀).map (r.opened cells t₀) from rfl,
      zip_iff (l := r.round s₀) ((nodup s₀).product List.nodup_range) _ (by simpa using len)]
    constructor
    · rintro ⟨a, b⟩ k hk s hs x hx
      rcases hs.eq_or_lt with rfl | hs
      · rw [now hx hk, same hx]; exact a _ (mem.2 ⟨hx, hk⟩)
      · exact b k hk s hs x hx
    · refine fun a => ⟨fun ⟨x, k⟩ hy => ?_, fun k hk s hs => a k hk s (by omega)⟩
      obtain ⟨hx, hk⟩ := mem.1 hy
      rw [← now hx hk, ← same hx]; exact a k hk s₀ le_rfl x hx
theorem running (hM : Masking) (hR : Reading) : Running := fun r G cells h₀ last seen out hn h => by
  unfold Request.program at h
  split_ifs at h with c
  · obtain ⟨t, h1, -, h3⟩ := ran r cells hM hR hn _ 0 0 h₀ last seen out (Nat.zero_add _) (by rwa [← List.range_eq_range'])
    exact ⟨c, t, h1, fun e => (h3 e).trans (by simp only [Nat.zero_le, forall_true_left]; rfl)⟩
  · exact nomatch h.2.1

end Glaze.Game.OnEngine
