import Refine.Pingo.Proof.Engine.Circuit
import Refine.PingoHelped.Proof.Low.EngineCircuitRows
import Refine.PingoHelped.Statement.Engine
/-! # The circuit -/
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
open Refine.Pingo.Rig (sentIn fairAt)
variable {Γ : Family} (τ : Tower)

variable {τ}
open Refine.Pingo.Eng.Cc hiding fine
open Refine.PingoHelped.Eng.Cc
variable {W n : ℕ} {I I' : Points Γ τ} {c : circuit.Circuit} {r j : ℕ}

variable {d : params.Derived} (hd : OnRow d Γ.row)
include hd
theorem IsOutput.congr {o p} (h : IsOutput W n I o p) (hx : I'.x = I.x) (hμ : I'.μ = I.μ)
    (he : ∀ k q, (Rig.circuit Γ).round q < (Rig.circuit Γ).round p → I'.e k q = I.e k q) : IsOutput W n I' o p := by
  have R := (Engine.Proof.Wires.coin_reads (T' := Γ.row.active) (far := Γ.row.far) (fine hd).2.1.2.2.2.2.2.1).2.2.2.2 p
  have w (u) (hu : ∀ q, .shown q ∈ u → (Rig.circuit Γ).Uses p q) : I'.wire u = I.wire u :=
    funext fun k => points_congr hx hμ u k fun q hq => he k q (R q (hu q hq))
  refine ⟨?_, wire_to h.2.1 fun k _ => ?_, h.2.2⟩
  · rw [List.map_congr_left (g := fun t => (I.wire t.1, I.wire t.2)) fun t ht =>
      congrArg₂ Prod.mk (w t.1 fun q hq => .inl ⟨t, ht, .inl hq⟩) (w t.2 fun q hq => .inl ⟨t, ht, .inr hq⟩)]
    exact h.1
  · have e1 := congrFun (w ((Rig.circuit Γ).lin p) fun q hq => .inr (.inl hq)) k
    simp only [Engine.Circuit.linear]
    refine congrArg₂ _ e1.symm (congrArg _ (List.map_congr_left fun s hs => ?_))
    rw [he k s.1 (R _ (.inr (.inr ⟨s, hs, .inl rfl⟩)))]
    exact congrArg _ (congrFun (w s.2 fun q hq => .inr (.inr ⟨s, hs, .inr hq⟩)) k).symm
theorem fair_spec : circuit.fair d.row ⦃ x => x.val = 94 + Γ.row.nE ⦄ := by
  have := (fine hd).2.1.2.2.2.2.2.1; have := hd.1.nE
  unfold circuit.fair; step*
theorem outputs_spec (r : Usize) (h : 1 ≤ r.val ∧ r.val ≤ 25) : circuit.outputs d.row r ⦃ x => x.val = (sentIn Γ r.val).length ⦄ :=
  spec_mono (outputs_val d.row (hd.1.active ▸ (fine hd).2.1.2.2.2.1) r h.2) fun _ e => by
    rw [e, hd.1.active, hd.1.nE]; exact (fine hd).2.2.2.1 _ (by omega) h.1
theorem products_spec : circuit.products d.row ⦃ x => x.val = (Rig.circuit Γ).products.length ⦄ :=
  spec_mono (products_val d.row (hd.1.active ▸ (fine hd).2.1.2.2.2.1) (hd.1.nE ▸ (fine hd).2.1.2.2.2.2.2.1)) fun _ e => by
    rw [e, hd.1.active, hd.1.nE]; exact (fine hd).2.2.2.2.1.symm
theorem counts : 64 < (Rig.circuit Γ).products.length ∧ (Rig.circuit Γ).products.length ≤ 2 ^ 10 ∧ (Rig.circuit Γ).order.length ≤ 2 ^ 10 ∧
    (Rig.maskedPlaces Γ).length + 13 = (Rig.circuit Γ).order.length := by
  obtain ⟨-, ⟨-, -, -, a, -, m, -⟩, -, -, h1, h2, h3⟩ := fine hd
  have := below_small a (le_refl 13)
  refine ⟨by rw [h1]; omega, by rw [h1]; omega, h2, ?_⟩
  rw [← h3, Rig.maskedPlaces]
  congr 2
  refine List.filter_congr fun p _ => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← wireNo_none, wireNo, Option.isSome_iff_ne_none]
theorem new_spec (far w : Usize) (hf : far.val = Γ.row.far / 256) (hw : w.val = W) (hW : W ≤ 2 ^ 10) (hn : n ≤ 64 * W) (fair masks : alloc.vec.Vec small.Wire)
    (h1 : fair.length = 94 + Γ.row.nE ∧ ∀ i, ∀ u ∈ fair.val[fairAt i]?, IsWire τ W n u fun k => I.x k (.inl i))
    (h2 : masks.length = 13 * Γ.row.active ∧ ∀ (a : Fin Γ.row.active) (l : Fin 13), ∀ u ∈ masks.val[13 * a.val + l.val]?,
      IsWire τ W n u fun k => I.x k (.inr (a, l))) : circuit.Circuit.new d.row far w fair masks ⦃ c => Ready W n I c 1 ⦄ := by
  have F := fine hd
  obtain ⟨-, -, -, a2, n1, n2, -⟩ := F.2.1
  have l1 : fair.val.length = 94 + Γ.row.nE := h1.1
  have l2 : masks.val.length = 13 * Γ.row.active := h2.1
  have onto (j) (hj : j < 94 + Γ.row.nE) : ∃ i : (Rig.circuit Γ).Fair, fairAt i = j := by
    by_cases q : j < 94
    · have : ∀ j < 94, ∃ x : Fin 2 × (Fin 4 ⊕ Fin 43), fairAt' 0 (.inl x) = j := by decide +kernel
      obtain ⟨⟨t, b | s⟩, e⟩ := this j q
      exacts [⟨.inl (t, .inl b), e⟩, ⟨.inl (t, .inr s), e⟩]
    · exact ⟨.inr ⟨j - 94, by omega⟩, by show 94 + (j - 94) = j; omega⟩
  have f8 : ∀ u ∈ fair.val, u.val.length = 8 * W := fun u hu => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨i, rfl⟩ := onto j (l1 ▸ hj)
    exact (h1.2 i _ (List.getElem?_eq_getElem hj)).1
  have mk (j) (hj : j < masks.val.length) : IsWire τ W n masks.val[j] fun k => I.x k (.inr (⟨j / 13, by omega⟩, .ofNat _ j)) :=
    h2.2 _ _ _ (by rw [Option.mem_def, ← List.getElem?_eq_getElem hj]; congr 1; simp; omega)
  refine spec_mono (new_wires (τ := τ) (m := n) f8 h1.1 d.row (hd.1.active ▸ a2) ⟨hd.1.nE, n1, n2⟩ far w hw hW hn masks (hd.1.active ▸ h2.1)) ?_
  rintro c ⟨c1, c2, c3, c4, ws, l, c5, ⟨u1, u2⟩, c6, c7⟩
  rw [hd.1.active] at c6
  have len : c.wires.val.length = total Γ.row.active Γ.row.nE := by rw [c5, total, carryAt]; simp [u1, l2, c6, add_assoc]
  refine ⟨F, ⟨c3 ▸ hw, hW, hn, by show 252 ≤ c.wires.val.length; rw [len, total, carryAt, maskAt]; omega, fun u hu => ?_⟩,
    ⟨c1 ▸ hd.1.active, c1 ▸ hd.1.nE, c2 ▸ hf⟩, len, fun i hi q k hk => ?_, by simp [c4]⟩
  · rw [c5, List.mem_append, List.mem_append] at hu
    rcases hu with (hu | hu) | hu
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu; exact (u2 j hj).1
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu; exact (mk j hj).1
    · exact (c7 u hu).1
  · rw [getElem!_pos c.wires.val i (len ▸ hi)]
    simp only [c5]
    have st := F.2.2.1 i hi q
    by_cases q1 : i < maskAt Γ.row.nE
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega), ((u2 i (by omega)).2 (.inr trivial)).2 k hk, init]
      have st := st (.inl q1)
      split at st
      · rename_i e1 e2; rw [e1, e2]; rfl
      · rename_i e1 e2; rw [e1, e2, wv_one]; rfl
      · rename_i j x e1 e2
        have ej : fairAt (Γ := Γ) x = j := by rw [← st]; rcases x with ⟨t, b | s⟩ | s <;> rfl
        have hj : j < fair.val.length := by
          rw [l1, ← ej]; rcases x with ⟨t, b | s⟩ | s <;> simp only [fairAt] <;> omega
        have := (h1.2 x _ (by rw [ej]; exact List.getElem?_eq_getElem hj)).2 k hk
        rw [e1, e2, wv_one]
        simp only [Cc.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [getElem!_pos fair.val j hj]; exact this
      · exact st.elim
    · by_cases q2 : i < carryAt Γ.row.active Γ.row.nE
      · rw [carryAt] at q2
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega), (mk _ _).2 k hk, meaning]
        rw [maskAt] at q1 q2
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by rw [maskAt]; omega), dif_pos (by rw [maskAt]; omega)]
        simp only [u1, wv_one]; rfl
      · have st := st (.inr (by omega))
        rw [carryAt] at q2
        rw [List.getElem_append_right (by simp; omega), (c7 _ (List.getElem_mem _)).2 k hk]
        have f0 : first Γ.row.nE i = none := by
          rw [maskAt] at q1; rw [first, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        split at st
        · rename_i e1 e2; rw [e2]; rfl
        · rename_i e1 e2; rw [f0] at e1; cases e1
        · rename_i e1 e2; rw [f0] at e1; cases e1
        · exact st.elim
theorem round_spec (q : Usize) (hq : 1 ≤ q.val ∧ q.val ≤ 25) (h : Ready W n I c q.val) :
    circuit.Circuit.round c q ⦃ o c' => List.Forall₂ (IsOutput W n I) o.val (sentIn Γ q.val) ∧ Filled W n I c' q.val 0 ⦄ := by
  have pl := plan_of h hq
  obtain ⟨sm, -, a1, a2, n1, n2, -⟩ := h.fine.2.1
  obtain ⟨r1, r2, r3⟩ := h.row
  have tot := h.count; have big := @usize_big
  have room : 252 + Γ.row.nE + Γ.row.nE < c.wires.val.length := by rw [tot, total, carryAt, maskAt]; omega
  have small := pl.2.2.1
  simp only [plan, List.length_append] at small
  have z : (if 13 ≤ q.val ∧ 0 = (sentIn Γ q.val).length then q.val - 12 else q.val - 13) = q.val - 13 :=
    if_neg fun e => pl.2.2.2.1.ne e.2
  unfold circuit.Circuit.round
  simp only [chain_eq, score_bits, bind_tc_ok]
  step with table_spec (τ := τ) h.shape 0#usize q (by simp) hq (alloc.vec.Vec.new _) [] .nil (by simp) as ⟨o1, g1⟩
  step with table_spec (τ := τ) h.shape 1#usize q (by simp) hq o1 _ g1 (by simp; omega) as ⟨o2, g2⟩
  have ll := g2.length_eq
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec circuit.Output => List.Forall₂ (IsOut τ W n c.wires.val) v.val (table 0 q.val ++ table 1 q.val ++
      if q.val < Γ.row.nE then [one (252 + Γ.row.nE + q.val) (252 + q.val) (252 + Γ.row.nE + q.val + 1)] else [])) (by
    split
    · have lt : q.val < c.row.chain.val := by scalar_tac
      step as ⟨i0, e0⟩; step as ⟨i1, e1⟩; step as ⟨i3, e3⟩; step as ⟨i4, e4⟩; step as ⟨i5, e5⟩
      step with product_spec (τ := τ) h.shape i1 i3 i5 (by show _ < c.wires.val.length; omega) (by show _ < c.wires.val.length; omega) as ⟨o, ho⟩
      have : o2.val.length ≤ 90 := by simp at ll; omega
      step as ⟨v, hv⟩
      rw [hv, if_pos (by scalar_tac)]
      exact forall₂_snoc g2 (by rwa [e1, e3, e5, e4, e0, r2] at ho)
    · rw [if_neg (by scalar_tac), List.append_nil]; exact (spec_ok _).2 g2) fun o3 g3 => ?_
  refine spec_bind (Pₘ := fun x : circuit.Circuit × alloc.vec.Vec circuit.Output => List.Forall₂ (IsOut τ W n c.wires.val) x.2.val (plan Γ.row.active Γ.row.nE q.val) ∧
      Good W n I x.1 (fun i => since Γ.row.active Γ.row.nE Γ.row.far i ≤ q.val ∨ (q.val ≤ 13 ∧ i + 1 = 239 + q.val)) (q.val - 13)) (by
    split
    · step as ⟨l, el⟩
      have l13 : l.val < 13 := by scalar_tac
      obtain ⟨s1, s2, -⟩ := sm _ l13
      refine spec_mono (column_spec h.shape ⟨r1, a1, a2⟩ ⟨r2, n2⟩ l l13 (fun i hi => (s2 i hi).1.trans_eq tot.symm) o3 _ g3 (by simp only [List.length_append]; omega)) ?_
      rintro ⟨c', v⟩ ⟨k1, u, y, rfl, k2, k3⟩
      refine ⟨by rw [plan, if_pos (show q.val ≤ 13 by omega), ← el]; exact k1,
        Good.put h _ u (s1 ▸ wire_to k3 (h.val _ fun i hi => ⟨(s2 i hi).1, by have := (s2 i hi).2; omega⟩)) y k2 fun x k => by omega⟩
    · refine (spec_ok _).2 ⟨by rw [plan, if_neg (show ¬ q.val ≤ 13 by scalar_tac), List.append_nil]; exact g3, h.mono fun i _ k => ?_⟩
      have : ¬ q.val ≤ 13 := by scalar_tac
      exact k.resolve_right fun e => this e.1) ?_
  rintro ⟨c1, o4⟩ ⟨g4, k4⟩
  have mo := masked_outs hq h g4
  have sp : sentIn Γ q.val = List.append ((sentIn Γ q.val).take (plan Γ.row.active Γ.row.nE q.val).length) (Cc.opened Γ.row.active Γ.row.nE q.val) := by
    rw [← pl.2.1]; exact (List.take_append_drop _ _).symm
  have fo : circuit.FIRST_OPEN.val = 13 := by simp [circuit.FIRST_OPEN]
  dsimp only at g4 k4 mo ⊢
  split
  · rename_i ge
    have ge : 13 ≤ q.val := fo ▸ (show circuit.FIRST_OPEN.val ≤ q.val from ge)
    step with Usize.sub_spec (x := q) (y := circuit.FIRST_OPEN) (by omega) as ⟨l, el, _⟩
    have e13 : q.val = l.val + 13 := by omega
    step with open_spec l (by omega) (c := c1) (I := I) (by
      rw [show l.val = q.val - 13 by omega]; exact k4.mono fun i _ k => by omega) as ⟨o, c2, b1, b2⟩
    have := g4.length_eq; have := pl.2.2.1
    step as ⟨v, hv⟩
    refine ⟨by rw [sp, hv, Cc.opened, if_pos (by omega), show q.val - 13 = l.val by omega]; exact forall₂_snoc mo b1, hq, ?_⟩
    rw [z, show q.val - 13 = l.val by omega]
    exact b2.mono fun i _ k => by rw [← e13]; simpa using k
  · rename_i ge
    have lt : q.val < 13 := fo ▸ Nat.lt_of_not_le (show ¬ circuit.FIRST_OPEN.val ≤ q.val from ge)
    refine (spec_ok _).2 ⟨by rw [sp, Cc.opened, if_neg (by omega)]; exact List.rel_append mo .nil |> fun x => (List.append_nil o4.val) ▸ x, hq, ?_⟩
    rw [z]
    exact k4.mono fun i _ k => by
      simp only [List.take_zero, List.map_nil, List.not_mem_nil, or_false, made] at k; omega

end Refine.PingoHelped.Eng
