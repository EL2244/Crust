import Refine.MoulinMajorityFull.Proof.ProgramNodeMake
import Refine.MoulinMajorityFull.Proof.ProgramNodeMap
import Refine.MoulinMajorityFull.Proof.ProgramNodeWait
open moulin_majority_full.program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Node
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull
open moulin_majority_full.program (Program Wire)
variable {c : program.Program} {m : Prog}

theorem map_spec (h : Is c m) {x : program.Wires} {v : Wv} (hx : IsW c x v) (p : program.Mapping) (pre : m.PreMap v) :
    c.map x p ⦃ r => Is r.2 (m.map v (mapOf p)).2 ∧ IsW r.2 r.1 (m.map v (mapOf p)).1 ∧ Ext c r.2 ⦄ := by
  unfold program.Program.map
  step with waits_spec h hx pre.2 as ⟨wt, ewt⟩
  simp only [program.By.ONE, program.By.number, bind_tc_ok]
  have hw := h.wide
  have umax : Usize.max = 2 ^ 64 - 1 := by have := Usize.max_succ_eq_pow; simp [hw] at this; omega
  have hsz := h.sizes
  have hroom := h.room.1
  have hw2 := h.wires
  have hil : c.inputs.val.length < Usize.max := by
    have := hsz.2.2.2.2; have : c.nodes.val.length ≤ m.wires := hsz.2.1
    have : m.wires < 2 ^ 32 - 1 := hroom.1
    have : 2 ^ 32 * c.nodes.val.length ≤ 2 ^ 32 * (2 ^ 32 - 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hml : c.maps.val.length < Usize.max := by have := hsz.2.2.1; have := hsz.2.1; have := hroom.1; omega
  step as ⟨I1, eI1⟩
  step as ⟨M1, eM1⟩
  step as ⟨len, elen⟩
  obtain ⟨rfl, hxv⟩ := hx
  subst ewt
  have hlen : len.val = (wv x).len := by rw [elen]; rfl
  have hmade := pre.2
  have hsame : ∀ c' : program.Program, c'.lists = c.lists → c'.bounds = c.bounds → IsW c' x (wv x) := fun c' e1 e2 => by
    refine ⟨rfl, fun a b => ?_⟩
    have := hxv a b
    simp only [top, e1, e2] at this ⊢
    exact this
  have hone := h.wires.2
  have hwait : decide (m.Waits (wv x)) = true → 0 < len.val ∧ ∀ nd, NodeAt m M1 len program.MAP c.inputs.len 1#usize nd →
      ∀ c' : program.Program, c'.terms = c.terms → c'.inputs = I1 → c'.maps = M1 → c'.lists = c.lists → c'.bounds = c.bounds →
      c'.kept = c.kept → c'.values = c.values →
      NodeIs c' (m.node len.val (fun ys => (mapOf p).apply (wv x).len fun i => m.val ys ((wv x).get m.lists i))
        (decide (m.Waits (wv x)))).2 nd := by
    intro hW
    have hpos : 0 < len.val := by
      rw [hlen]; obtain ⟨i, hi, _⟩ := of_decide_eq_true hW; omega
    refine ⟨hpos, fun nd hnd c' e1 e2 e3 e4 e5 e6 e7 => ?_⟩
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hnd
    have hI : c'.inputs.val[nd.first.val]? = some (x, { scale := field.Fp.ONE, first := program.NONE }) := by
      rw [e2, eI1, o4, alloc.vec.Vec.len_val, List.getElem?_append_right (le_refl _)]; simp
    have hM : c'.maps.val[nd.map.val]? = some p := by
      rw [e3, o6, eM1]; simp
    refine ⟨by omega, ?_, ?_, .inr (.inr ⟨?_, ?_, _, p, wv x, hI, hM, hsame c' e4 e5, by rw [o2, hlen], fun i hi => ?_, fun ys i hi => ?_⟩)⟩
    · rw [o1]; simpa [Prog.node, Prog.one] using hone
    · simp [Prog.node, o1, o2]
    · rw [o3]; unfold program.MAP; rfl
    · rw [o5]; rfl
    · have := hmade i (by rw [← hlen, ← o2]; exact hi)
      simpa [Prog.node, o1] using this
    · have hi' : i < len.val := by rw [← o2]; exact hi
      simp only [Prog.node, o1, o2, show m.wires ≤ m.wires + i ∧ m.wires + i < m.wires + len.val from ⟨by omega, by omega⟩,
        and_self, if_true, Nat.add_sub_cancel_left]
      rw [← hlen]
      refine Prog.apply_congr (mapOf p) (fun j hj => ?_) hi'
      have hj' := hmade j (by rw [← hlen]; exact hj)
      simp [show ¬ (m.wires ≤ Wv.get m.lists (wv x) j ∧ Wv.get m.lists (wv x) j < m.wires + len.val) by omega]
  have hns := node_spec h c.terms I1 M1 List.prefix_rfl ⟨_, eI1.symm⟩ ⟨_, eM1.symm⟩ len program.MAP c.inputs.len 1#usize
    (decide (m.Waits (wv x))) (fun ys => (mapOf p).apply (wv x).len fun i => m.val ys ((wv x).get m.lists i))
    (by rw [hlen]; exact pre.1) ⟨?_, ?_, ?_⟩ hwait ?_
  · refine spec_mono hns fun r hr => ?_
    rw [hlen] at hr
    exact hr
  · have := hsz.2.2.2.1; norm_num at this ⊢; omega
  · rw [eI1, List.length_append, List.length_singleton]; have := hsz.2.2.2.2; norm_num at this ⊢; omega
  · rw [eM1, List.length_append, List.length_singleton]; have := hsz.2.2.1; omega
  · intro hW
    have hMT : program.MAP ≠ program.TERMS := fun e => by
      have := congrArg UScalar.val e; unfold program.MAP program.TERMS at this; simp at this
    refine ⟨.inr ⟨hMT, by simp, rfl, fun _ => by rw [eM1]; simp, fun e => absurd rfl e⟩, fun nd hnd P₁ W₁ hW₁ hd hfo => ?_⟩
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hnd
    have hfol := h.follows
    by_cases hf : m.follows = true
    · have hf1 : c.follows.val = 1 := by rw [hfol, if_pos hf]
      refine spec_mono (evaluate_follower _ nd hf1) fun c₃ e => ⟨P₁, e, fun e' => by simp [e'] at hf, fun _ => rfl⟩
    · have hf0 : m.follows = false := by simpa using hf
      have hpts := h.points hf0
      have hP₁ := hd hf0
      have hnw : ∀ j < len.val, m.wait ((wv x).get m.lists j) = false := fun j hj => by
        by_contra ne
        have : m.Waits (wv x) := ⟨j, by rw [← hlen]; exact hj, by simpa using ne⟩
        simp [this] at hW
      have hpl : (pts c).length = m.wires := hpts.1
      have hP1len : (P₁ : alloc.vec.Vec field.Fp).val.length = m.wires + len.val := by
        rw [hP₁, List.length_append, List.length_replicate, hpl]
      have hval : ∀ w < m.wires, (P₁ : alloc.vec.Vec field.Fp).val[w]? = (pts c)[w]? := fun w hw => by
        rw [hP₁, List.getElem?_append_left (by rw [hpl]; exact hw)]
      have hgetD : ∀ w < m.wires, (pts c)[w]? = some ((pts c).getD w 0#u64) := fun w hw => by
        rw [List.getD_eq_getElem _ _ (by rw [hpl]; exact hw)]; exact List.getElem?_eq_getElem _
      have hl' : c.lists.val.map (·.val) = m.lists := h.lists
      refine spec_mono (evaluate_map_spec { c with terms := c.terms, inputs := I1, maps := M1, points := P₁, wires := W₁ } nd
        (fun w => fpOf ((pts c).getD w 0#u64)) (x, { scale := field.Fp.ONE, first := program.NONE }) p (wv x)
        (by show c.follows.val = 0; rw [hfol, if_neg hf]) (by rw [o3]; unfold program.MAP; rfl)
        (by show I1.val[nd.first.val]? = _; rw [eI1, o4, alloc.vec.Vec.len_val, List.getElem?_append_right (le_refl _)]; simp)
        (by show M1.val[nd.map.val]? = _; rw [o6, eM1]; simp) (hsame _ rfl rfl) (by rw [o2, hlen])
        (by show nd.out.val + nd.len.val ≤ (P₁ : alloc.vec.Vec field.Fp).val.length; rw [hP1len, o1, o2])
        (fun i hi => ?_)) fun c₃ hF => ?_
      · show (wv x).get (c.lists.val.map (·.val)) i < nd.out.val ∧ _
        rw [hl']
        have hw := hmade i (by rw [← hlen, ← o2]; exact hi)
        refine ⟨by rw [o1]; exact hw, (pts c).getD ((wv x).get m.lists i) 0#u64, ?_, (hpts.2 _ hw).1, rfl⟩
        show (P₁ : alloc.vec.Vec field.Fp).val[(wv x).get m.lists i]? = _
        rw [hval _ hw, hgetD _ hw]
      · obtain ⟨P₃, hc₃, hL3, hoff, hin⟩ := hF
        refine ⟨P₃, hc₃, fun _ => ⟨by rw [hL3]; exact hP1len, fun w hw => ?_, fun i hi => ?_⟩, fun e => by simp [e] at hf⟩
        · rw [hoff w (.inl (by rw [o1]; exact hw))]; exact hval w hw
        · obtain ⟨y, hy, hy1, hy2⟩ := hin i (by rw [o2]; exact hi)
          have hy' : (P₃ : alloc.vec.Vec field.Fp).val.getD (m.wires + i) 0#u64 = y := by
            have : (P₃ : alloc.vec.Vec field.Fp).val[m.wires + i]? = some y := by rw [← o1]; subst hc₃; exact hy
            rw [List.getD_eq_getElem?_getD, this]; rfl
          refine ⟨by rw [hy']; exact hy1, fun v => ?_⟩
          rw [hy', hy2, o2, ← hlen, hl']
          refine Prog.apply_congr (mapOf p) (fun j hj => ?_) hi
          have hw := hmade j (by rw [← hlen]; exact hj)
          exact (hpts.2 _ hw).2.1 (hnw j hj) v
end Refine.MoulinMajorityFull.Prog.Node
