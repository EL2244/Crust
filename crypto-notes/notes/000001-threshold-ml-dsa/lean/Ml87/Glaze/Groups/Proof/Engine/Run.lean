import Ml87.Glaze.Groups.Proof.Engine.Masks
-- A copy of `Ml87.Glaze.Joined.Proof.Engine.Run` for keys on small groups.
/-! # A run of the pool's program that gives outputs -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Function Classical
open Moulin (Fp)
open Moulin.Engine (Cell Results Setup Heard)
variable (r : Request) {G : Setup} (cells : Fin 192 → Cell → Fp)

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
theorem ran (hn : 3 ≤ r.n) (m : ℕ) : ∀ (s₀ : ℕ) (t₀ : Fresh × ℕ → Fp) (h₀ last : Heard G) seen out,
    s₀ + m = r.R → (r.rounds cells ((List.range' s₀ m).map r.round) t₀).Ran h₀ seen (some out) last →
    ∃ t lam vals seen₀, r.A ≤ vals.length ∧ out = ⟨vals.drop r.A, r.held cells t⟩ ∧ seen = seen₀ ++ (r.links cells t lam).zip vals ∧
      (∀ y, (∀ s, s₀ ≤ s → ¬ Masks r.n r.w s y.1) → t y = t₀ y) ∧
      ∀ e : Form → Fp, (∀ y ∈ seen₀, y.2 = e y.1) ↔ ∀ k < r.A, ∀ s, s₀ ≤ s → ∀ a, Masks r.n r.w s a → t (a, k) = e (r.opened cells t (a, k)) := by
  induction m with
  | zero =>
    rintro s₀ t₀ h₀ last seen out hs ⟨_, _, _, _, -, rfl, _, _, lam, _, -, rfl, _, _, vals, _, len, rfl, rfl, e, -⟩
    refine ⟨t₀, lam, vals, [], by simpa [Request.links] using len, Option.some.inj e, by simp, fun _ _ => rfl,
      fun e => iff_of_true (by simp) fun k _ s h a ha => absurd ha.1 (by unfold Request.R at hs; omega)⟩
  | succ m ih =>
    rintro s₀ t₀ h₀ last seen out hs ⟨g, y, vals, rest, len, rfl, h⟩
    obtain ⟨t, lam, vs, seen₀, h0, h1, rfl, h2, h3⟩ := ih (s₀ + 1) _ _ last rest out (by omega) h
    have mem {a k} : (a, k) ∈ r.round s₀ ↔ Masks r.n r.w s₀ a ∧ k < r.A := by
      simp only [Request.round, List.mem_product, List.mem_range, Masks]
      exact and_congr_left' (iff_and_self.2 fun _ => by unfold Request.R at hs; omega)
    have now {a k} (ha : Masks r.n r.w s₀ a) (hk : k < r.A) : t (a, k) = vals.getD ((r.round s₀).idxOf (a, k)) 0 :=
      (h2 (a, k) fun s hs q => by have := ha.round q; omega).trans (if_pos (mem.2 ⟨ha, hk⟩))
    have old (y : Fresh × ℕ) (hy : ∀ s, s₀ ≤ s → ¬ Masks r.n r.w s y.1) : t y = t₀ y :=
      (h2 y fun s hs => hy s (by omega)).trans (if_neg fun q => hy s₀ le_rfl (mem.1 q).1)
    have same {a k} (ha : Masks r.n r.w s₀ a) : r.opened cells t (a, k) = r.opened cells t₀ (a, k) := by
      have := (reading r.far (r.wires cells t₀ k) hn ha).2 (fun b => t (b, k)) fun s' hs' b hb =>
        old (b, k) fun s hs q => by have := hb.round q; omega
      exact congrArg (· - _) this
    refine ⟨t, lam, vs, _ ++ seen₀, h0, h1, (List.append_assoc ..).symm, old, fun e => ?_⟩
    rw [List.forall_mem_append, h3 e, show (List.map (fun y : Fresh × ℕ => let v := r.wires cells t₀ y.2; v.carried r.n r.far r.w y.1 - v.x y.1)
      (r.round s₀)) = (r.round s₀).map (r.opened cells t₀) from rfl,
      zip_iff (l := r.round s₀) (opens_nodup.product List.nodup_range) _ (by simpa using len)]
    constructor
    · rintro ⟨a, b⟩ k hk s hs x hx
      rcases hs.eq_or_lt with rfl | hs
      · rw [now hx hk, same hx]; exact a _ (mem.2 ⟨hx, hk⟩)
      · exact b k hk s hs x hx
    · refine fun a => ⟨fun ⟨x, k⟩ hy => ?_, fun k hk s hs => a k hk s (by omega)⟩
      obtain ⟨hx, hk⟩ := mem.1 hy
      rw [← now hx hk, ← same hx]; exact a k hk s₀ le_rfl x hx
/-- **A run** that gives outputs: the squares have roots, the links come last, and the earlier opened values are true just if each is its value less its twin. -/
theorem running (hn : 3 ≤ r.n) {h₀ last : Heard G} {seen out} (h : (r.program cells).Ran h₀ seen (some out) last) :
    (∀ k < r.A, ∀ s ∈ signs r.n r.w, root (uncurry cells (r.square k s)) ≠ 0) ∧
    ∃ t lam vals seen₀, r.A ≤ vals.length ∧ out = ⟨vals.drop r.A, r.held cells t⟩ ∧ seen = seen₀ ++ (r.links cells t lam).zip vals ∧
      ∀ e : Form → Fp, (∀ y ∈ seen₀, y.2 = e y.1) ↔ ∀ k < r.A, ∀ s m, Masks r.n r.w s m → t (m, k) = e (r.opened cells t (m, k)) := by
  unfold Request.program at h
  split_ifs at h with c
  · obtain ⟨t, lam, vals, seen₀, h0, h1, h2, -, h3⟩ := ran r cells hn _ 0 0 h₀ last seen out (Nat.zero_add _) (by rwa [← List.range_eq_range'])
    exact ⟨c, t, lam, vals, seen₀, h0, h1, h2, fun e => (h3 e).trans (by simp only [Nat.zero_le, forall_true_left])⟩
  · exact nomatch h.2.1

end Glaze.Game.Joined.OnEngine
