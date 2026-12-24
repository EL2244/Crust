import Refine.LargeEngine.Proof.Unwedged.Column
import Refine.LargeEngine.Proof.Wedged.Shapes
/-! The values at further points of the polynomials through the first holders. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Wedge
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open large_engine.text (Text)
open seed_engine (Abort)
open Calls Supply
open Gr (aget)
open Roots (set_same set_other sget vget vget' vmut vmut' bne_val eq_val)
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring}

theorem addRows_succ (g : Grid) (r a k n : ℕ) (f : ℕ → ℕ → ℤ) (c i : ℕ) : (g.addRows r a ⟨k + 1, n, f⟩).val c i =
    (g.addRows r a ⟨k, n, f⟩).val c i + if c = r + k then if a ≤ i ∧ i < a + n then f k (i - a) else 0 else 0 := by
  simp only [Grid.addRows]
  split_ifs <;> first | omega | (rw [show c - r = k by omega]; omega)

variable [L : Laws B ρ]
include L
theorem point_spec {x point : Planes Self (UScalar ty)} {g y : Grid} (hx : Holds ρ x g) (hy : Holds ρ point y) (w a len p : Usize)
    (hw : y.planes = w.val) (hl : y.count = len.val) (hp : p.val * w.val + w.val ≤ g.planes) (ha : a.val + len.val ≤ g.count) :
    wedge.extend_loop0_loop0 B ⟨0#usize, w⟩ x w a len p point ⦃ r => Holds ρ r (g.addRows (p.val * w.val) a.val y) ⦄ := by
  have caps := hx.caps
  have big := Calls.wide
  unfold wedge.extend_loop0_loop0
  refine index_loop _ (fun k s => Holds ρ s (g.addRows (p.val * w.val) a.val ⟨k, len.val, y.val⟩)) _ _ _ _ (by simp)
    (hx.congr_int rfl rfl fun c _ i _ => by simp [Grid.addRows]; omega) ?_ ?_
  · rintro c it it' s hc nx q
    simp only [wedge.extend_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    refine spec_bind (Calls.Planes.plane_mut_spec B s _ q i1 (show _ < g.planes by omega)) fun ⟨pl, back⟩ ⟨h1, h2⟩ =>
      spec_bind (Calls.Planes.plane_spec B point _ hy c (by omega)) fun z hz =>
      spec_bind (add_lanes_plane B pl z a 0#usize len h1 hz ha (by simp [hl]) (show g.count < _ by omega) (by omega)) fun u hu =>
      (spec_ok _).2 ⟨_, rfl, (back_add h2 hu).congr_int rfl rfl fun r _ l _ => ?_⟩
    rw [addRows_succ, e1, e0]; simp [Grid.addRows]
  · rintro it it' s nx q
    simp only [wedge.extend_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, q.congr_int rfl rfl fun _ _ _ _ => by simp only [Grid.addRows, hw, hl]⟩
variable (ne : ρ ≠ .Huge)
include ne
theorem extend_spec {x : Planes Self (UScalar ty)} {g : Grid} (hx : Holds ρ x g) {weights : Slice Element} {y : List (Pt ρ)}
    (hy : AreElems ρ weights.val y) (nodes : Usize) (h1 : 1 ≤ nodes.val) (h2 : nodes.val ≤ 512) {k : ℕ} (hk : y.length = k * nodes.val)
    (k1 : 1 ≤ k) (k2 : k ≤ 4096) (hp : (nodes.val + 1) * coords ρ ≤ g.planes) {spans : Slice (Usize × Usize × Usize)} {l : List (ℕ × ℕ × ℕ)}
    (hs : spans.val.map (fun z => (z.1.val, z.2.1.val, z.2.2.val)) = l) (hl : ∀ z ∈ l, z.1 + z.2.1 ≤ g.count) :
    wedge.extend B x weights nodes spans ⦃ a b => Holds ρ a (extend ρ g y nodes.val l).1 ∧ Holds ρ b (extend ρ g y nodes.val l).2 ⦄ := by
  have caps := hx.caps
  have big := Calls.wide
  have ly := elems_length hy
  have le := Nat.le_mul_of_pos_left nodes.val k1
  rw [Nat.succ_mul] at hp
  unfold wedge.extend
  simp only [L.ring, bind_tc_ok]
  step as ⟨w, hw⟩
  refine spec_bind (Usize.mul_spec (by rw [hw]; omega)) fun i e0 => ?_
  rw [hw] at e0
  refine spec_bind (Calls.Planes.rows_spec B x _ hx i w (by omega)) fun gap hg => ?_
  step as ⟨s, s1, s2⟩
  have es : AreElems ρ s.val (y.take nodes.val) := by rw [s1]; simpa [List.slice, AreElems] using List.forall₂_take nodes.val hy
  have lt : (y.take nodes.val).length = nodes.val := by simp; omega
  refine spec_bind (Calls.points.expand_spec B ne s nodes _ es h1 h2 (by rw [lt]) (by rw [lt, Nat.div_self h1]; omega)) fun m ⟨hm, _⟩ => ?_
  refine spec_bind (Usize.mul_spec (by rw [hw]; omega)) fun i1 e1 => ?_
  rw [hw] at e1
  refine spec_bind (Calls.Planes.rows_spec B x _ hx 0#usize i1 (by simp; omega)) fun p hp' => spec_bind (Calls.Matrix.times_spec B m _ hm p _ hp' e1)
    fun p1 hp1 => spec_bind L.minus fun i2 hi => spec_bind (Calls.Planes.add_scaled_spec B gap _ hg p1 _ hp1 i2 _ hi rfl
      (by simp [lt, Nat.div_self h1, hw])) fun gap1 hg1 => ?_
  rw [e0, hw, e1] at hg1
  set G := ((g.rows (nodes.val * coords ρ) (coords ρ)).addScaled ((expand ρ (y.take nodes.val) nodes.val).times
    (g.rows (0#usize : Usize).val (nodes.val * coords ρ))) (-1))
  let f (x : Grid) (z : ℕ × ℕ × ℕ) : Grid := if z.2.2 < nodes.val then
    x.addRows (z.2.2 * coords ρ) z.1 ((expand ρ [Ring.inverse (y.getD z.2.2 0)] 1).times (G.part z.1 z.2.1)) else x
  have shape (l : List (ℕ × ℕ × ℕ)) := fold_shape l f (fun g z => by unfold f; split <;> exact ⟨rfl, rfl⟩) g
  have ll : l.length = spans.val.length := by rw [← hs, List.length_map]
  refine spec_bind (Pₘ := fun r => Holds ρ r (l.foldl f g)) ?_ fun x1 h1' => ?_
  · unfold wedge.extend_loop0
    refine index_loop _ (fun k s => Holds ρ s ((l.take k).foldl f g)) _ _ _ _ (by simp) hx ?_ ?_
    · rintro j it it' s hj nx q
      have hj : j.val < spans.val.length := by simpa using hj
      have ej : l[j.val] = (spans.val[j.val]!.1.val, spans.val[j.val]!.2.1.val, spans.val[j.val]!.2.2.val) := by simp [← hs, bang hj]
      have room := hl _ (List.getElem_mem (ll ▸ hj))
      simp only [wedge.extend_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget spans j hj, Frames.unc]
      rw [List.take_succ_eq_append_getElem (ll ▸ hj), List.foldl_concat]
      rw [ej] at room ⊢
      generalize spans.val[j.val]! = z at *
      obtain ⟨a, len, p⟩ := z
      dsimp only [f] at room ⊢
      split
      · rename_i c
        have c : p.val < nodes.val := by scalar_tac
        have := succ_mul_le (n := coords ρ) c
        simp only [sget weights p (by omega), bind_tc_ok, if_pos c, lift]
        refine spec_bind (Calls.points.inverse_spec B ne _ _ (elems_at hy (by omega))) fun a1 ha1 =>
          spec_bind (Calls.points.expand_spec B ne _ 1#usize [Ring.inverse (y.getD p.val 0)] (by simpa [Array.make, AreElems] using ha1) (by simp) (by simp)
            (by simp) (by simp)) fun m1 ⟨hm1, _⟩ => spec_bind (Calls.Planes.part_spec B gap1 _ hg1 a len room) fun p2 hp2 =>
          spec_bind (Calls.Matrix.times_spec B m1 _ hm1 p2 _ hp2 (by simp [G])) fun pt hpt =>
          spec_bind (point_spec B q hpt w a len p (by simp [hw]) rfl (by rw [(shape _).1, hw]; omega) (by rwa [(shape _).2])) fun s' hs' =>
          (spec_ok _).2 ⟨_, rfl, by rwa [hw] at hs'⟩
      · rename_i c
        exact (spec_ok _).2 ⟨_, rfl, by rwa [if_neg (by scalar_tac)]⟩
    · rintro it it' s nx q
      simp only [wedge.extend_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ll])] at q⟩
  refine spec_bind (Calls.points.expand_spec B ne weights nodes _ hy h1 h2 (hk ▸ Nat.dvd_mul_left ..) (by rwa [hk, Nat.mul_div_cancel _ h1]))
    fun m1 ⟨hm1, _⟩ => spec_bind (Usize.mul_spec (by rw [hw]; omega)) fun i4 e4 => ?_
  rw [hw] at e4
  refine spec_bind (Calls.Planes.rows_spec B x1 _ h1' 0#usize i4 (by rw [(shape _).1]; simp; omega)) fun p2 hp2 =>
    spec_bind (Calls.Matrix.times_spec B m1 _ hm1 p2 _ hp2 e4) fun p3 hp3 => (spec_ok _).2 ⟨?_, h1'⟩
  rwa [e4] at hp3

end Refine.LargeEngine.Proof.Wedge
