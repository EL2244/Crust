import Refine.MoulinUnaided.Proof.Program.Lists
import Refine.MoulinUnaided.Proof.Program.Waits
import Refine.MoulinUnaided.Proof.Program.Evaluate
/-! # src/program.rs: adding a node -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
variable [X : Ext] {R : Run} {p : program.Program}

/-- The node that a call of node makes. -/
def mkNode (p : program.Program) (len : Usize) (kind : program.Kind) (first count : Usize) : program.Node :=
  ⟨UScalar.cast .U32 p.wires, UScalar.cast .U32 len, kind, UScalar.cast .U32 first, UScalar.cast .U32 count⟩
/-- What the call gives. -/
structure Made (R : Run) (p : program.Program) (nd : program.Node) (waits : Bool) (len : ℕ) (ws : program.Wires)
    (p' : program.Program) : Prop where
  quiet : Quiet R p p' (len + 1)
  has : Has R p' ws len (output R p (den R p) nd)
  run : ws.listed.val = 0 ∧ ws.step.val = 1 ∧ ws.at.val = p.wires.val ∧ p'.wires.val = p.wires.val + len
  rdy : waits = false → Rdys p' ws
  added : Added p nd waits p'

theorem zeros_spec (s : alloc.vec.Vec U64) (len : Usize) (h : s.val.length + len.val < 2 ^ 31) :
    program.Program.node_loop ⟨0#usize, len⟩ s ⦃ t => t.val = s.val ++ List.replicate len.val moulin_core.field.Fp.ZERO ⦄ := by
  unfold program.Program.node_loop
  refine index_loop _ (fun k (t : alloc.vec.Vec U64) => t.val = s.val ++ List.replicate k moulin_core.field.Fp.ZERO) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' t hi e ht
    simp only [program.Program.node_loop.body, e, bind_tc_ok]
    refine spec_bind (secret_push _ t _ (by rw [ht]; simp; scalar_tac)) fun t' h' => spec.ret ⟨t', rfl, ?_⟩
    rw [h', ht, List.replicate_succ', List.append_assoc]
  · intro it it' t e ht
    simp only [program.Program.node_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨t, rfl, ht⟩

theorem node_spec (g : Good R p) {len first count : Usize} {kind} {waits : Bool} (ok : NodeOk p (mkNode p len kind first count))
    (room : Room p (len.val + 1)) (hw : waits → 0 < len.val)
    (hr : waits = false → Known p (mkNode p len kind first count) ∧ ∀ w, Feeds p (mkNode p len kind first count) w → Rdy p w) :
    p.node len kind first count waits ⦃ r => Made R p (mkNode p len kind first count) waits len.val r.1 r.2 ⦄ := by
  have big : p.wires.val + p.nodes.val.length + len.val + 1 < 2 ^ 31 := by unfold Room size at room; omega
  have eo := cast32 (x := p.wires) (by omega)
  have el := cast32 (x := len) (by omega)
  generalize hn : mkNode p len kind first count = nd at ok hr
  have no : nd.out.val = p.wires.val := hn ▸ eo
  have nl : nd.len.val = len.val := hn ▸ el
  have finish (p') (e : Added p nd waits p') (sh : p.holds_shares → p'.shares.val.length = p'.wires.val ∧
      (∀ w < p.wires.val, p'.shares.val[w]! = p.shares.val[w]!) ∧ ∀ i < nd.len.val,
        if waits then p'.shares.val[p.wires.val + i]!.val = 0
        else Word p'.shares.val[p.wires.val + i]! (output R p (den R p) nd i R.σ)) :
      (do let w ← program.Wires.run (UScalar.cast .U32 p.wires) len; Result.ok (w, p')) ⦃ r => Made R p nd waits len.val r.1 r.2 ⦄ := by
    have q := e.quiet g ok (by rw [nl]; exact room) sh
    have ew := e.wires
    have a := run_spec q.good.toFormed (w := UScalar.cast .U32 p.wires) (len := len) (by omega)
    unfold program.Wires.run at a ⊢
    simp only [Std.lift, bind_tc_ok, spec_ok] at a ⊢
    refine ⟨nl ▸ q, a.has fun i hi => ?_, ⟨rfl, rfl, eo, nl ▸ ew⟩, fun h i hi => ?_, e⟩
    · rw [eo, e.den g.toFormed ok, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
    · rw [a.wire i (a.len ▸ hi), e.rdy g.toFormed]
      exact ⟨g.rdy_above (by omega), by simp [h]⟩
  have wait (v : alloc.vec.Vec program.Node) (hv : v.val = p.nodes.val ++ [nd]) {β} (k : alloc.vec.Vec U32 → Usize → Result β) {post}
      (h : ∀ v1 fl, (∃ j : U32, j.val = p.nodes.val.length ∧ v1.val = p.waiting.val ++ [j]) →
        fl.val = min p.wires.val p.floor.val → k v1 fl ⦃ post ⦄) :
      (do let i6 ← UScalar.cast .U32 v.len - 1#u32
          let v1 ← p.waiting.push i6
          let i8 ← if UScalar.cast .Usize (UScalar.cast .U32 p.wires) < p.floor
            then Result.ok (UScalar.cast .Usize (UScalar.cast .U32 p.wires)) else Result.ok p.floor
          k v1 i8) ⦃ post ⦄ := by
    have ev : (UScalar.cast .U32 v.len).val = p.nodes.val.length + 1 := by rw [cast32 (by simp [hv]; omega)]; simp [hv]
    have few : p.waiting.val.length ≤ p.nodes.val.length := g.toFormed.waiting_le
    have ec := (castSize (UScalar.cast .U32 p.wires)).trans eo
    refine spec_bind (U32.sub_spec (by simp [ev])) fun j hj => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v1 h1 => ?_
    have hj : j.val = p.nodes.val.length := by simpa [ev] using hj.1
    split
    · rename_i lt
      have lt : _ < p.floor.val := lt
      rw [bind_tc_ok]; exact h _ _ ⟨j, hj, h1⟩ (by omega)
    · rename_i lt
      have lt : ¬ _ < p.floor.val := lt
      rw [bind_tc_ok]; exact h _ _ ⟨j, hj, h1⟩ (by omega)
  unfold program.Program.node
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v hv => ?_
  replace hv : v.val = p.nodes.val ++ [nd] := hn ▸ hv
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun n3 h3 => ?_
  have sh := g.shares
  unfold Shares at sh
  split
  · rename_i hs
    rw [if_pos hs] at sh
    refine spec_bind (zeros_spec p.shares len (by omega)) fun s e => ?_
    have sl : s.val.length = n3.val := by rw [e]; simp; omega
    have old (w) (h : w < p.wires.val) : s.val[w]! = p.shares.val[w]! := prefix_get (e ▸ List.prefix_append _ _) (by omega)
    have new (i) (h : i < nd.len.val) : s.val[p.wires.val + i]!.val = 0 := by
      rw [getElem!_pos _ _ (by omega)]
      simp only [e]
      rw [List.getElem_append_right (by omega), List.getElem_replicate]; exact fp_zero
    cases waits
    · obtain ⟨kn, rd⟩ := hr rfl
      have lg : Longer p { p with shares := s, wires := n3, nodes := v } :=
        ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, le_rfl⟩
      simp only [Bool.false_eq_true, if_false]
      subst hn
      refine spec_bind (evaluate_spec (R := R) (p := { p with shares := s, wires := n3, nodes := v })
        (n := mkNode p len kind first count) (d := den R p)
        (σ := R.σ) ⟨g.stored, g.values⟩ hs (lg.node (R := R) ok).1 kn (by dsimp only; omega) (by omega) (fun w hw => ?_)
        (by rw [no]; exact new)) ?_
      · have lt : w < p.wires.val := no ▸ Feeds.lt ok hw
        show Word s.val[w]! _
        rw [old w lt]; exact (sh.2 w lt).1 (rd w hw)
      · rintro _ ⟨t, rfl, t1, t2, t3⟩
        refine finish _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, no, hv, by rw [nl]; exact h3, ⟨rfl, rfl⟩⟩
          fun _ => ⟨t1.trans sl, fun w h => (t2 w (by omega)).trans (old w h), fun i hi => ?_⟩
        have := t3 i hi
        rwa [(lg.node ok).2 _ i hi, no] at this
    · simp only [if_true, bind_assoc_eq, bind_tc_ok]
      refine wait v hv _ ?_
      rintro v1 fl ⟨j, h1, h2⟩ h4
      exact finish _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, no, hv, by rw [nl]; exact h3,
        ⟨j, h1, h2, h4, nl ▸ hw rfl⟩⟩ fun _ => ⟨sl, old, new⟩
  · rename_i hs
    cases waits
    · simp only [Bool.false_eq_true, if_false]
      rw [evaluate_none (by simpa using hs), bind_tc_ok]
      exact finish _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, no, hv, by rw [nl]; exact h3, ⟨rfl, rfl⟩⟩
        fun h => absurd h hs
    · simp only [if_true, bind_assoc_eq, bind_tc_ok]
      refine wait v hv _ ?_
      rintro v1 fl ⟨j, h1, h2⟩ h4
      exact finish _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, no, hv, by rw [nl]; exact h3,
        ⟨j, h1, h2, h4, nl ▸ hw rfl⟩⟩ fun h => absurd h hs
end Refine.MoulinUnaided.Prog
