import Refine.Ogive.Proof.Making.Early
import Refine.Ogive.Proof.Making.Prover
import Refine.Ogive.Proof.Making.Verifiers
/-! # The layers and Prove -/
noncomputable section
namespace Refine.Ogive.Pooling
set_option linter.unusedSectionVars false
attribute [local irreducible] Row.program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
variable [X : ogive.Ext] {φ : Fns} {x : making.Making} {m : Making} {y : signer.Signer} {s : Signer} {u : making.Run} {r : Run}

theorem _root_.Refine.Ogive.IsRun.layers {ρ J n} (k : IsRun ρ J n u r) : r.wires.program.layers = ρ.program.layers ∧
    u.wires.program.layers.val = ρ.program.layers ∧ ρ.program.layers ≤ 2048 :=
  have e := k.wires.1.row.2.2
  have g := congrArg Program.layers e
  ⟨g, k.wires.1.program.2.1.trans g, g.ge.trans k.wires.1.sound.sizes.2.2.2.2.2.2.2.2⟩
omit X in
theorem pure_eq {α : Type} (a : α) : (Except.pure a : Step α) = .ok a := rfl
omit X in
theorem set_both {α : Type} {l : List α} (h : l.length = 2) (a b : α) : (l.set 0 a).set 1 b = [a, b] := by
  obtain ⟨c, d, rfl⟩ := two_cases h; rfl
theorem _root_.Refine.Ogive.IsRun.two {ρ J n} (k : IsRun ρ J n u r) : r.last.length = 2 := by rw [← k.last]; simp [owned]

variable (hX : Computes φ) (h : IsHead x m) (f : m.τ.form = .three) (hd : m.digests.length = 384)
include hX h f hd
/-- Both closed messages leave, and the run goes on with all layers settled. -/
theorem sends_spec {a b : Bytes} (k : IsRun m.τ.row m.order.kits (m.τ.row.program.layers + 1) u { r with last := [a, b] })
    (hl : a.length + b.length ≤ 2 ^ 30) (hr : m.τ.row.program.layers + 2 ≤ m.round ∧ m.round ≤ m.τ.row.program.layers + 3)
    (hp : m.round = m.τ.row.program.layers + 3 → ∀ c ∈ r.pairs, c.length = 96) :
    (making.Run.both u >>= making.Making.next x (some u)) ⦃ v => Gave (IsMade IsMaking m.τ) v (.ok (m.sends r a b)) ⦄ := by
  have top := k.layers.2.2
  refine spec_bind (both_spec k.last hl) fun v hv => next_spec h (by omega) hd _ _ v hv fun q eq hq => ⟨hq, ?_⟩
  rw [eq]
  refine ⟨f, by show 3 ≤ m.round + 1; omega, by show m.round + 1 ≤ m.τ.row.program.layers + 5; omega, ?_,
    fun g => hp (by have : m.round + 1 = m.τ.row.program.layers + 4 := g; omega)⟩
  show IsRun m.τ.row m.order.kits (min (m.round + 1 - 2) (m.τ.row.program.layers + 1)) _ _
  rwa [min_eq_right (by omega)]
theorem prove_spec (hE : PointsEnd φ r.pid m.i (proveTo φ r.pid m.i r.wires.shape r.links[1]! r.links[0]! (r.wires.factors 1 0)
    (r.wires.factors 0 1) (r.wires.sent 0) 5).2 4) (k : IsRun m.τ.row m.order.kits m.τ.row.program.layers u r) (hr : m.round = m.τ.row.program.layers + 2) :
    making.Making.prove x u ⦃ v => Gave (IsMade IsMaking m.τ) v (.ok (m.prove φ r)) ⦄ := by
  have := usize_big; have er := h.round.1
  obtain ⟨l1, l2, l3⟩ := k.layers
  unfold making.Making.prove
  refine spec_bind (settle_spec k.wires.1 _ l2) fun w hw => spec_bind (prover_spec hX hw (by omega) _ _ _
    (by rw [deref_val]; exact k.links.1) k.links.2.1 (by rwa [k.pid, h.i])) ?_
  rintro _ ⟨a, b, rfl, e⟩
  rw [k.pid, h.i] at e
  have len := proveTo_lengths (φ := φ) r.pid m.i r.wires.shape r.links[1]! r.links[0]! (r.wires.factors 1 0) (r.wires.factors 0 1) (r.wires.sent 0) 5
  have cap := levelsTo_le hw.capped.2.1 5
  unfold Making.prove
  dsimp only
  rw [← e] at len ⊢
  simp only [bytes_length] at len
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut, cheat_eq]
  have k1 : IsRun m.τ.row m.order.kits (m.τ.row.program.layers + 1) { u with wires := w } r := { k with wires := ⟨hw, k.wires.2⟩ }
  step as ⟨_, _⟩
  step as ⟨_, _⟩
  step as ⟨i, ei⟩
  refine spec_bind (close_spec hX k1 _ i _ (by decide) (by omega) _ _ (by rw [Slice.length, deref_val]; exact len.1.trans_le (by omega))) fun u1 k2 => ?_
  step as ⟨j, ej⟩
  refine spec_bind (close_spec hX k2 _ j _ (by decide) (by omega) _ _ (by rw [Slice.length, deref_val]; exact len.2.trans_le (by omega))) fun u2 k3 => ?_
  rw [show i.val = m.round + 1 by omega, show j.val = m.round + 1 by omega, h.i, empty_bytes, deref_val, deref_val] at k3
  refine sends_spec hX h f hd (r := r) (by rw [← set_both k.two]; exact k3) ?_ (by omega) (by omega)
  simp only [closed_length, bytes_length]; omega
theorem layer_spec (k : IsRun m.τ.row m.order.kits (m.round - 2) u r) (hr : 3 ≤ m.round ∧ m.round ≤ m.τ.row.program.layers + 2)
    (b : Slice U8) (hE : m.round = m.τ.row.program.layers + 2 →
      let W := r.wires.keep m.τ.row.program.layers 1 (r.hide φ 1 m.round (m.party 1) (bytes b.val))
      PointsEnd φ r.pid m.i (proveTo φ r.pid m.i W.shape r.links[1]! r.links[0]! (W.factors 1 0) (W.factors 0 1) (W.sent 0) 5).2 4) :
    making.Making.layer x u b ⦃ v => Gave (IsMade IsMaking m.τ) v (m.layer φ r (bytes b.val)) ⦄ := by
  have := usize_big; have er := h.round.1
  obtain ⟨l1, l2, l3⟩ := k.layers
  unfold making.Making.layer Making.layer
  step as ⟨n, en⟩
  replace en : n.val = m.round - 2 := by omega
  refine spec_bind (wires_len_spec k.wires.1 n) fun i ei => ?_
  rw [← en] at k ⊢
  split
  · rw [need_neg (by rw [bytes_length]; scalar_tac)]; exact (spec_ok _).2 rfl
  have l : b.length = r.wires.len n.val := by scalar_tac
  rw [need_pos (by rw [bytes_length]; exact l), step_ok, pure_eq]
  refine spec_bind (party_spec h _ (by decide)) fun j ej => spec_bind (padded_spec hX k _ _ j (by decide) (by omega) b) fun p ep =>
    spec_bind (wires_keep_spec k.wires.1 n _ le_rfl (by decide) _ (by rw [Slice.length, deref_val, ep.2, l])) fun w hw => ?_
  rw [deref_val, ep.1, ej, er] at hw
  have k1 : IsRun m.τ.row m.order.kits n.val { u with wires := w }
    { r with wires := r.wires.keep n.val 1 (r.hide φ 1 m.round (m.party 1) (bytes b.val)) } := { k with wires := ⟨hw, k.wires.2⟩ }
  simp only [lift, bind_tc_ok]
  refine spec_bind (making_fold_spec hX h k1 _ b) fun u1 k2 => ?_
  rw [empty_bytes] at k2
  obtain ⟨g1, g2, -⟩ := k2.layers
  rw [g1]
  split
  · rename_i c
    have c : n.val < m.τ.row.program.layers := by scalar_tac
    rw [if_pos c]
    step as ⟨t, et⟩
    rw [← et]
    exact send_spec hX h f hd t (by omega) (by omega) (by rwa [et]) rfl
  · rename_i c
    have c : ¬ n.val < m.τ.row.program.layers := by scalar_tac
    rw [if_neg c]
    exact prove_spec hX h f hd (by have := hE (by omega); rwa [show m.τ.row.program.layers = n.val by omega] at this) (by rwa [show m.τ.row.program.layers = n.val by omega]) (by omega)
end Refine.Ogive.Pooling
