import Refine.Serac.Statement.Tables
import Refine.NunatakCores.Proof.Circuit.Total
/-! # The scripts of a kit return on steady gates -/
noncomputable section
namespace Refine.Serac.Proof.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (Script item Gate.xor Gate.and Gate.flip Gate.keep Gate.add)
open Refine.NunatakCores.Proof
variable {C B P : Type} {T : tables.Sums C B P} {St Ext Has Pub M} (S : Steady (Draw.gates T) St Ext Has Pub M) {c : C} {n : ℕ}
include S

theorem cells_total {K : ℕ} (prod : ∀ (bits : List B) c n, bits.length = 6 → St c n → n + K < 2 ^ 31 → (∀ w ∈ bits, Has c w) →
      Draw.products (Draw.gates T) bits c ⦃ out c' => St c' (n + K) ∧ Ext c c' ∧ out.length = 64 ∧ ∀ w ∈ out, Has c' w ⦄)
    (e : List P) (β E : List B) (h : St c n) (hn : n + (600 * (M + 1) + K) < 2 ^ 31) (le : e.length = 41) (lβ : β.length = 41) (lE : E.length = 41)
    (he : ∀ u ∈ e, Pub c u) (hβ : ∀ w ∈ β, Has c w) (hE : ∀ w ∈ E, Has c w) :
    Draw.cells T e β E c ⦃ out c' => St c' (n + (600 * (M + 1) + K)) ∧ Ext c c' ∧ out.length = 64 ∧ ∀ w ∈ out, Has c' w ⦄ := by
  have ge (i) (hi : i < e.length) := he _ (List.getElem_mem hi)
  have gβ (i) (hi : i < β.length) := hβ _ (List.getElem_mem hi)
  have gE (i) (hi : i < E.length) := hE _ (List.getElem_mem hi)
  unfold Draw.cells
  refine item_then (by omega) (item_then (by omega) ?_)
  refine seq (S.flip h (by omega) (gβ 0 (by omega)) (ge 0 (by omega))) fun f c1 ⟨s1, x1, g1⟩ => ?_
  refine item_then (by omega) (item_then (by omega) (item_then (by omega) ?_))
  refine seq (S.and s1 (by omega) (S.has x1 (gβ 0 (by omega))) (S.pub x1 (ge 0 (by omega)))) fun a c2 ⟨s2, x2, g2⟩ => ?_
  have y2 := S.trans x1 x2
  refine seq (foldlM_spec _ _ (fun pre (r : List (List B) × B) d => St d (n + 2 + pre.length * (4 * M + 3)) ∧ Ext c d ∧
    r.1.length = pre.length + 1 ∧ (∀ l ∈ r.1, l.length = 2 ∧ ∀ w ∈ l, Has d w) ∧ Has d r.2) _ c2
    ⟨by simpa using s2, y2, rfl, by simp [S.has x2 g1, S.has y2 (gE 0 _)], g2⟩ ?_) ?_
  · rintro pre i post ⟨l, z⟩ d e' ⟨s, x, hl, gl, gz⟩
    have hi : i < 41 := by have : i ∈ List.range' 1 40 := by simp [e']
                           simp at this; omega
    have hp : pre.length + 1 ≤ 40 := by have := congrArg List.length e'; simp at this; omega
    have big : (pre.length + 1) * (4 * M + 3) ≤ 40 * (4 * M + 3) := Nat.mul_le_mul_right _ hp
    rw [List.length_append, List.length_singleton]
    rw [Nat.add_mul] at big ⊢
    refine item_then (by omega) ?_
    refine seq (S.xor s (by omega) (S.has x (gβ i (by omega))) gz) fun b d1 ⟨t1, u1, v1⟩ => ?_
    refine item_then (by omega) ?_
    refine seq (S.flip t1 (by omega) v1 (S.pub (S.trans x u1) (ge i (by omega)))) fun f d2 ⟨t2, u2, v2⟩ => ?_
    have w2 := S.trans u1 u2
    refine item_then (by omega) ?_
    refine seq (R := fun w d' => St d' (n + 2 + (pre.length * (4 * M + 3) + 1 * (4 * M + 3))) ∧ Ext d2 d' ∧ Has d' w) ?_ fun k d3 ⟨t3, u3, v3⟩ => ?_
    · split
      · refine item_then (by omega) (item_then (by omega) ?_)
        refine seq (S.and t2 (by omega) (S.has u2 v1) (S.pub (S.trans x w2) (ge i (by omega)))) fun g d3 ⟨t3, u3, v3⟩ => ?_
        have w3 := S.trans w2 u3
        refine spec_mono (S.keep (l := [(β[i], z)]) (e := some g) t3 (by simp; omega) (by simp)
          (by simp [S.has (S.trans x w3) (gβ i _), S.has w3 gz]) (by simp [v3])) fun ⟨w, d4⟩ ⟨t4, u4, v4⟩ => ⟨S.mono t4 (by simp; omega), S.trans u3 u4, v4⟩
      · exact .ret ⟨S.mono t2 (by omega), S.refl _, S.has w2 gz⟩
    have w3 := S.trans w2 u3
    refine .ret ⟨t3, S.trans x w3, by simp [hl], fun y hy => ?_, v3⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact ⟨(gl y hy).1, fun w hw => S.has w3 ((gl y hy).2 w hw)⟩
    · obtain rfl := List.mem_singleton.1 hy
      simp [S.has u3 v2, S.has (S.trans x w3) (gE i _)]
  rintro ⟨l, z⟩ d ⟨s, x, hl, gl, -⟩
  simp only [List.length_range'] at s hl
  have wl : NunatakCores.weight l = 82 := by rw [weight_const (k := 2) fun y hy => (gl y hy).1, hl]
  refine seq (add_total S l s (by rw [wl]; omega) (by omega) fun y hy => ⟨by have := (gl y hy).1; rintro rfl; simp at this, (gl y hy).2⟩)
    fun out d1 ⟨t1, u1, o1, v1⟩ => ?_
  rw [wl] at t1
  refine spec_mono (prod _ d1 _ (by simp [o1, hl]) t1 (by omega) fun w hw => v1 w (List.mem_of_mem_drop hw)) fun ⟨r, d2⟩ ⟨t2, u2, o2, v2⟩ =>
    ⟨S.mono t2 (by omega), S.trans x (S.trans u1 u2), o2, v2⟩

theorem coin_total {K k : ℕ} (draw : ∀ g < 10, ∀ (bits : List B) c n, bits.length = 51 → St c n → n + K < 2 ^ 31 → (∀ w ∈ bits, Has c w) →
      Draw.draw T (digitCells k g) 4 bits [] c ⦃ out c' => St c' (n + K) ∧ Ext c c' ∧ out.length = 4 ∧
        ∀ x ∈ out, Has c' x.1 ∧ Has c' x.2.1 ∧ ∀ a ∈ x.2.2, Has c' a ⦄)
    (below : ∀ (bits : List B) c n, bits.length = 47 → St c n → n + K < 2 ^ 31 → (∀ w ∈ bits, Has c w) →
      Draw.below T [(topCell k, 0)] [] bits c ⦃ w c' => St c' (n + K) ∧ Ext c c' ∧ Has c' w ⦄)
    (fair : List B) (h : St c n) (hn : n + (11 * K + 204 * M) < 2 ^ 31) (lf : fair.length = 557) (hf : ∀ w ∈ fair, Has c w) :
    Draw.coin T k fair c ⦃ out c' => St c' (n + (11 * K + 204 * M)) ∧ Ext c c' ∧ out.length = 41 ∧ ∀ w ∈ out, Has c' w ⦄ := by
  unfold Draw.coin
  refine seq (S.toCounted.mapM (List.range 10) _ (fun _ (l : List B) d => l.length = 4 ∧ ∀ w ∈ l, Has d w) (K + 16 * M) h (by simp; omega)
    (fun _ _ _ _ x a => ⟨a.1, fun w hw => S.has x (a.2 w hw)⟩) fun g hg d m x s hm => ?_) fun digits d ⟨s, x, gd⟩ => ?_
  · have hg := List.mem_range.1 hg
    refine seq (draw g hg _ d m (by simp; omega) s (by omega) fun w hw => S.has x (hf w (List.mem_of_mem_drop (List.mem_of_mem_take hw))))
      fun forms d1 ⟨s1, x1, l1, g1⟩ => ?_
    refine spec_mono (S.toCounted.mapM forms _ (fun _ w d => Has d w) (4 * M) s1 (by rw [l1]; omega) (fun _ _ _ _ x a => S.has x a)
      fun y hy d2 m2 x2 s2 h2 => S.keep (l := [(y.1, y.2.1)]) (e := y.2.2) s2 (by simpa using h2) (by simp)
        (by simp [S.has x2 (g1 y hy).1, S.has x2 (g1 y hy).2.1]) fun a ha => S.has x2 ((g1 y hy).2.2 a ha)) fun ⟨out, d3⟩ ⟨s3, x3, g3⟩ =>
      ⟨S.mono s3 (by rw [l1]; omega), S.trans x1 x3, g3.length_eq ▸ l1, forall₂_out g3 fun _ _ a => a⟩
  have all := forall₂_out gd fun _ _ a => a
  have ld : digits.flatten.length = 40 := by
    have := weight_const (k := 4) fun y hy => (all y hy).1
    rw [← gd.length_eq] at this; simpa [NunatakCores.weight, List.length_flatten] using this
  have gw : ∀ w ∈ digits.flatten, Has d w := fun w hw => let ⟨y, hy, hw⟩ := List.mem_flatten.1 hw; (all y hy).2 w hw
  simp only [List.length_range] at s
  refine seq (below _ d _ (by simp [lf]) s (by omega) fun w hw => S.has x (hf w (List.mem_of_mem_drop hw))) fun top d1 ⟨s1, x1, g1⟩ => ?_
  have lh : (digits.flatten.drop 29).length = 11 := by simp only [List.length_drop, ld]
  refine seq (S.toCounted.mapM _ _ (fun _ w d => Has d w) (4 * M) s1 (by rw [lh]; omega) (fun _ _ _ _ x a => S.has x a)
    fun y hy d2 m2 x2 s2 h2 => ?_) fun high d2 ⟨s2, x2, g2⟩ => ?_
  · have := S.has (S.trans x1 x2) (gw y (List.mem_of_mem_drop hy))
    exact S.keep (l := [(y, top)]) (e := some y) s2 (by simpa using h2) (by simp) (by simp [this, S.has x2 g1]) (by simp [this])
  refine .ret ⟨S.mono s2 (by rw [lh]; omega), S.trans x (S.trans x1 x2), by simp [← g2.length_eq, ld], fun w hw => ?_⟩
  simp only [List.mem_append, List.mem_singleton] at hw
  rcases hw with (hw | hw) | rfl
  exacts [S.has (S.trans x1 x2) (gw w (List.mem_of_mem_take hw)), forall₂_out g2 (fun _ _ a => a) w hw, S.has x2 g1]

end Refine.Serac.Proof.Joined
