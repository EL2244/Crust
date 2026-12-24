import Refine.Pingo.Proof.Engine.TakeLoops
import Refine.PingoHelped.Proof.Low.EngineView
import Refine.PingoHelped.Statement.Engine
/-! # The loops of take -/
noncomputable section
namespace Refine.PingoHelped.Eng
open Refine.Pingo Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
open Refine.Pingo.Rig (sentIn maskedPlaces width shown batch)
open ControlFlow
variable {Γ : Family} {R : Rig Γ} {L : R.G.Lay} {p : Parts} {n : ℕ}

theorem fill_spec (c : Ctx R L p n) (v : R.G.View) (x : Slice U8) (m : Usize) (hm : m.val = n) (k) (waiting) (lines) (pre)
    (hk : Filled (wide n) n (pointsOf R L (after L v (bytes x.val))) k (v.len + 1) 0)
    (hw : List.Forall₂ (fun a q => IsOutput (wide n) n (pointsOf R L (after L v (bytes x.val))) a.1 q ∧ IsWire R.τ (wide n) n a.2 fun k =>
      (Rig.circuit Γ).mask ((pointsOf R L v).μ k) q) waiting.val (sentIn Γ (v.len + 1)))
    (hl : List.Forall₂ (IsLine R.τ (wide n) n) lines.val (pre.map (rowOf R (pointsOf R L (after L v (bytes x.val))))))
    (hp : pre.length + (sentIn Γ (v.len + 1)).length ≤ 2 ^ 10) (hx : (sentIn Γ (v.len + 1)).length * n ≤ 8 * x.length) (l o d i r g u s) :
    Engine.take_loop0 waiting l o d i r g u s x m k lines 0#usize ⦃ k' lines' =>
      Filled (wide n) n (pointsOf R L (after L v (bytes x.val))) k' (v.len + 1) (sentIn Γ (v.len + 1)).length ∧
      List.Forall₂ (IsLine R.τ (wide n) n) lines'.val ((pre ++ sentIn Γ (v.len + 1)).map (rowOf R (pointsOf R L (after L v (bytes x.val))))) ⦄ := by
  have big := @usize_big
  have most := c.most
  generalize hI : pointsOf R L (after L v (bytes x.val)) = I at *
  have hμ : (pointsOf R L v).μ = I.μ := hI ▸ rfl
  unfold Engine.take_loop0
  refine items_loop _ (fun j (y : circuit.Circuit × alloc.vec.Vec check.Line × Usize) => Filled (wide n) n I y.1 (v.len + 1) j ∧
    List.Forall₂ (IsLine R.τ (wide n) n) y.2.1.val ((pre ++ (sentIn Γ (v.len + 1)).take j).map (rowOf R I)) ∧ y.2.2.val = j * n) _ _ _
    ⟨hk, by simpa using hl, by simp⟩ ?_ ?_
  · rintro j ⟨out, mk⟩ it it' ⟨k, lines, b⟩ hj e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    obtain ⟨j1, e1⟩ := List.getElem?_eq_some_iff.1 hj
    have j2 : j < (sentIn Γ (v.len + 1)).length := hw.length_eq ▸ j1
    have hq := List.getElem?_eq_getElem j2
    have g := hw.get j1 j2
    simp only [List.get_eq_getElem, e1] at g
    obtain ⟨⟨o1, o2, o3⟩, o4⟩ := g
    generalize (sentIn Γ (v.len + 1))[j] = q at hq o1 o2 o3 o4
    have up1 : (j + 1) * n ≤ (sentIn Γ (v.len + 1)).length * n := Nat.mul_le_mul_right _ j2
    have up2 : (sentIn Γ (v.len + 1)).length * n ≤ 2 ^ 10 * 2 ^ 16 := Nat.mul_le_mul (by omega) most
    rw [Nat.succ_mul] at up1
    have ll : lines.val.length < 2 ^ 11 := by rw [h2.length_eq]; simp; omega
    simp only [Engine.take_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step with take_bits_spec x b m (by omega) (by omega) as ⟨w, hw1⟩
    have hb : IsBits (wide n) n w.val fun k => I.e k q := by
      rw [hm] at hw1
      exact ⟨hw1.1, fun k hk => (hw1.2 k hk).trans (by rw [h3, ← hI]; exact (c.new v _ hq hk).symm)⟩
    step as ⟨b1, hb1⟩
    step with add_bits_spec R.τ (le_wide n) o4 w.deref (by simpa using hb) as ⟨sh, hsh⟩
    step with plus_spec R.τ (le_wide n) o2 hsh as ⟨rest, hrest⟩
    have line (y : alloc.vec.Vec check.Line) (hy : y.val = lines.val ++ [⟨out.products, rest⟩]) : List.Forall₂ (IsLine R.τ (wide n) n) y.val
        ((pre ++ (sentIn Γ (v.len + 1)).take (j + 1)).map (rowOf R I)) := by
      rw [hy, List.take_add_one, hq, ← List.append_assoc, List.map_append]
      exact List.rel_append h2 (.cons ⟨o1, hrest.mono fun k _ => by simp only [rowOf, Pi.add_apply, hμ, add_assoc]⟩ .nil)
    rcases ho : out.out with _ | wn
    · rw [ho] at o3
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false, Engine.holds, bind_tc_ok, if_true]
      step as ⟨y, hy⟩
      step with push_spec h1 hq o3.symm w hb as ⟨z, hz⟩
      exact ⟨_, rfl, hz, line y hy, by rw [hb1, h3, hm]; ring⟩
    · rw [ho] at o3
      have no : ¬ (Rig.circuit Γ).Open q := fun h => by rw [(wireNo_none q).2 h] at o3; cases o3
      simp only [core.option.Option.is_some, Option.isSome_some, if_true]
      step as ⟨y, hy⟩
      step with set_spec h1 hq wn o3.symm sh (hsh.mono fun k _ => by simp only [Engine.Circuit.mask, if_neg no, hμ]) as ⟨z, hz⟩
      exact ⟨_, rfl, hz, line y hy, by rw [hb1, h3, hm]; ring⟩
  · rintro it it' ⟨k, lines, b⟩ e ⟨h1, h2, -⟩
    simp only [Engine.take_loop0.body, e, bind_tc_ok]
    rw [hw.length_eq] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, by simpa using h2⟩

theorem Ctx.offset_le (c : Ctx R L p n) : ∀ i ≤ Engine.levels (batch Γ n), offset Γ n i ≤ 14 * i
  | 0, _ => by simp [offset]
  | i + 1, h => by
    have := c.offset_le i (by omega); have := ((c.plan.2.2.2 i (by omega)).1).2
    rw [offset, Finset.sum_range_succ, ← offset, Rig.shown]; omega
theorem Ctx.words_lt (c : Ctx R L p n) : drawnWords Γ n < 2 ^ 30 := by
  have h1 := c.offset_le _ le_rfl; have h2 := c.plan.2.1; have h3 := counts c.parts.row; have h4 := c.most
  have h5 : Γ.row.nE ≤ 21 := (by decide : ∀ r ∈ PingoHelped.rows, r.nE ≤ 21) _ c.parts.row.2
  have h6 : rowsBelow Γ 26 ≤ 2 ^ 11 := by
    have := List.length_filter_le (fun q => decide ((Rig.circuit Γ).round q < 26)) (maskedPlaces Γ); rw [rowsBelow]; omega
  have h7 : rowsBelow Γ 26 * wide n ≤ 2 ^ 11 * 2 ^ 10 := Nat.mul_le_mul h6 (by unfold wide; omega)
  rw [drawnWords]; omega
theorem last_loop (c : Ctx R L p n) (P : alloc.vec.Vec Usize) (h : nats P.val = (List.range (Engine.levels (batch Γ n))).map fun i =>
    Engine.blocks (batch Γ n) (i + 1)) (a : Usize) (ha : a.val < 2 ^ 30) :
    Engine.take_loop1 ⟨0#usize, P.len⟩ P a ⦃ y => y.val = a.val + 4 * offset Γ n (Engine.levels (batch Γ n)) ⦄ := by
  have big := @usize_big
  obtain ⟨l, g⟩ := plan_get h
  have pl := c.plan
  unfold Engine.take_loop1
  refine index_loop _ (fun k (y : Usize) => y.val = a.val + 4 * offset Γ n k) _ _ _ _ (by simp) (by simp [offset]) ?_ ?_
  · intro i it it' y hi e hy
    have hi : i.val < P.val.length := by simpa using hi
    have := c.offset_le i.val (by omega); have := (pl.2.2.2 i.val (by omega)).1
    simp only [Engine.take_loop1.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    rw [← g i.val hi, ← hb] at this
    step as ⟨b1, h1⟩; step as ⟨b2, h2⟩; step as ⟨b3, h3⟩; step as ⟨b4, h4⟩
    refine ⟨_, rfl, ?_⟩
    rw [offset, Finset.sum_range_succ, ← offset, Rig.shown, ← g i.val hi, ← hb]; omega
  · intro it it' y e hy
    simp only [Engine.take_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [l] using hy⟩

end Refine.PingoHelped.Eng
