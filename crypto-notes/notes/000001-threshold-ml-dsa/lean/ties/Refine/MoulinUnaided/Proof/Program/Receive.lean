import Refine.MoulinUnaided.Proof.Program.Openings
/-! # src/program.rs: the return of a round -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
variable [X : Ext] {R : Run} {p : program.Program} {ws u v r r' : program.Wires} {n : ℕ} {x : ℕ → Fp} {A B : ℕ → Val}
  {a b : ℕ → ℕ} {L : layout.Layout} {cts : ℕ} {pairs : List (ℕ × ℕ)} {shown : List ℕ}

/-- Wire w is no output of a node that waits from place k of the list on. -/
def Done (p : program.Program) (k w : ℕ) : Prop := ∀ j ∈ p.waiting.val.drop k,
  ¬ (p.nodes.val[j.val]!.out.val ≤ w ∧ w < p.nodes.val[j.val]!.out.val + p.nodes.val[j.val]!.len.val)
/-- The shares s are formed for all nodes but those that wait from place k on. -/
def SharesFrom (R : Run) (p : program.Program) (k : ℕ) (s : List U64) : Prop := p.holds_shares = true → s.length = p.wires.val ∧
  ∀ w < p.wires.val, (Done p k w → Word s[w]! (den R p w R.σ)) ∧ (¬ Done p k w → s[w]!.val = 0)

/-- The program inside receive, with the shares s. -/
abbrev midway (p : program.Program) (ret : Usize) (vals : alloc.vec.Vec U64) (fl : Usize) (s : alloc.vec.Vec U64) :
    program.Program := { p with returned := ret, values := vals, floor := fl, shares := s }
theorem receive_loop (g : Good R p) {vals : alloc.vec.Vec U64} (hv : vals.val.length = p.count.val)
    (num : ∀ i < vals.val.length, Word vals.val[i]! (R.vals i)) (ret fl : Usize) {e : Usize} (he : e.val = p.waiting.val.length) :
    program.Program.receive_loop ⟨0#usize, e⟩ (midway p ret vals fl p.shares) ⦃ q => ∃ s, q = midway p ret vals fl s ∧
      SharesFrom R p p.waiting.val.length s.val ⦄ := by
  unfold program.Program.receive_loop
  refine index_loop _ (fun k (q : program.Program) => ∃ s,
    q = midway p ret vals fl s ∧ SharesFrom R p k s.val) _ _ _ _ (by simp)
    ⟨p.shares, rfl, fun h => by have := g.shares; rwa [Shares, if_pos h] at this⟩ ?_ ?_
  · rintro i it it' _ hi e ⟨s, rfl, hs⟩
    have hi : i.val < p.waiting.val.length := by omega
    obtain ⟨K, hK⟩ : ∃ K, K = p.waiting.val[i.val] := ⟨_, rfl⟩
    have lt : K.val < p.nodes.val.length := (g.waiting.2 K (hK ▸ List.getElem_mem hi)).1
    have cons : p.waiting.val.drop i.val = K :: p.waiting.val.drop (i.val + 1) := by rw [hK, List.drop_eq_getElem_cons hi]
    have later : ∀ j ∈ p.waiting.val.drop (i.val + 1),
        p.nodes.val[K.val]!.out.val + p.nodes.val[K.val]!.len.val ≤ p.nodes.val[j.val]!.out.val := fun j hj => by
      have pw : (p.waiting.val.drop i.val).Pairwise (fun a b => a.val < b.val) :=
        (List.pairwise_map.1 g.waiting.1).sublist (List.drop_sublist _ _)
      rw [cons, List.pairwise_cons] at pw
      exact g.out_lt (pw.1 j hj) (g.waiting.2 j (List.mem_of_mem_drop hj)).1
    have step : ∀ w, Done p i.val w ↔ ¬ (p.nodes.val[K.val]!.out.val ≤ w ∧
        w < p.nodes.val[K.val]!.out.val + p.nodes.val[K.val]!.len.val) ∧ Done p (i.val + 1) w := fun w => by
      rw [Done, cons, List.forall_mem_cons]; rfl
    have ok : NodeOk p p.nodes.val[K.val]! := g.nodes _ (by rw [getElem!_pos p.nodes.val _ lt]; exact List.getElem_mem lt)
    have top := g.out_le lt; have := g.wires_lt
    simp only [program.Program.receive_loop.body, e, Std.lift, bind_tc_ok]
    refine spec_bind (vec_read _ hi) fun k hk => ?_
    rw [getElem!_pos p.waiting.val _ hi, ← hK] at hk; subst hk
    refine spec_bind (vec_read _ (by rw [castSize]; exact lt)) fun nd hn => ?_
    rw [castSize] at hn; subst hn
    by_cases hold : p.holds_shares = true
    swap
    · rw [evaluate_none (p := midway p ret vals fl s) (by simpa using hold), bind_tc_ok]
      exact spec.ret ⟨_, rfl, s, rfl, fun h => absurd h hold⟩
    obtain ⟨h1, h2⟩ := hs hold
    have lg : Longer p (midway p ret vals fl s) :=
      ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, le_rfl⟩
    refine spec_bind (evaluate_spec (R := R) (p := midway p ret vals fl s) (n := p.nodes.val[k.val]!) (d := den R p) (σ := R.σ)
      ⟨g.stored, num⟩ hold (lg.node (R := R) ok).1 (fun kind j hj => ?_) (top.trans h1.ge) (by omega) (fun w hw => ?_) fun j hj => ?_) ?_
    · unfold NodeOk at ok; rw [kind] at ok
      exact hv ▸ (ok.2 j hj).2.2
    · have := Feeds.lt (p := p) ok hw
      exact (h2 w (by omega)).1 ((step w).2 ⟨by omega, fun j hj => by have := later j hj; omega⟩)
    · exact (h2 _ (by omega)).2 fun c => ((step _).1 c).1 ⟨by omega, by omega⟩
    rintro _ ⟨s', rfl, k1, k2, k3⟩
    refine spec.ret ⟨_, rfl, s', rfl, fun _ => ⟨k1.trans h1, fun w hw => ?_⟩⟩
    by_cases inside : p.nodes.val[k.val]!.out.val ≤ w ∧ w < p.nodes.val[k.val]!.out.val + p.nodes.val[k.val]!.len.val
    · refine ⟨fun _ => ?_, fun c => absurd (fun j hj => by have := later j hj; omega) c⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le inside.1
      rw [den_waiting g.toFormed (hK ▸ List.getElem_mem hi) (by omega)]
      exact k3 j (by omega)
    · rw [k2 w inside]
      exact ⟨fun d => (h2 w hw).1 ((step w).2 ⟨inside, d⟩), fun c => (h2 w hw).2 fun d => c ((step w).1 d).2⟩
  · rintro it it' _ e ⟨s, rfl, hs⟩
    simp only [program.Program.receive_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, s, rfl, he ▸ hs⟩

theorem max_val : core.num.Usize.MAX.val = Usize.max := by simp
theorem receive_spec (g : Good R p) {sums : Slice U64} (hn : p.values.val.length + n = p.count.val)
    (hs : Fps sums.val n fun i => R.vals (p.values.val.length + i)) :
    p.receive sums ⦃ p' => Good R p' ∧ Later R p p' ∧ opens R p' = opens R p ∧ p'.count = p.count ∧
      p'.values.val.length = p.count.val ∧ p'.waiting.val = [] ∧ p'.used = p.used ∧ size p' = size p ⦄ := by
  have : p.count.val ≤ Usize.max := by scalar_tac
  have len := hs.1
  unfold program.Program.receive
  refine spec_bind (Usize.add_spec (by simp; omega)) fun t ht => ?_
  have e : t = p.count := UScalar.eq_of_val_eq (by simp at ht; omega)
  simp only [massert, e, if_true, bind_tc_ok]
  refine spec_bind (extend_spec' _ (fun _ => rfl) p.values sums (by omega)) fun vals hv => ?_
  have lv : vals.val.length = p.count.val := by rw [hv, List.length_append]; omega
  have num : ∀ i < vals.val.length, Word vals.val[i]! (R.vals i) := fun i hi => by
    by_cases c : i < p.values.val.length
    · rw [prefix_get (hv ▸ List.prefix_append _ _) c]; exact g.values i c
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
      rw [getElem!_pos vals.val _ hi]
      simp only [hv, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      rw [← getElem!_pos sums.val j (by omega)]; exact hs.2 j (by omega)
  refine spec_bind (receive_loop g lv num _ _ (by simp)) ?_
  rintro _ ⟨s, rfl, fill⟩
  have lg : Longer p { midway p p.opening.len vals core.num.Usize.MAX s with waiting := alloc.vec.Vec.new U32 } :=
    ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, le_rfl⟩
  refine spec.ret ⟨⟨⟨g.small, g.outs, g.wires, fun n hn => (lg.node (R := R) (g.nodes n hn)).1, g.stored, num,
    fun ws hw => ⟨lg.under (g.opening ws hw).1 le_rfl, fun _ _ => rdy_of_none rfl _⟩, g.count, ⟨by simp, ?_⟩,
    ⟨by simp [nats], by simp⟩, max_val, g.used, g.toFormed.outs_kept lg rfl rfl (by simp)⟩, ?_⟩, ⟨rfl, rfl, le_rfl, fun _ _ => rfl, fun _ _ _ => rdy_of_none rfl _,
    List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, le_rfl, hv ▸ List.prefix_append _ _⟩, rfl, rfl, lv, rfl, rfl, rfl⟩
  · dsimp only; rw [List.take_of_length_le (by simp), lv, g.count]
  · have old := g.shares
    unfold Shares at old ⊢; dsimp only
    split
    · rename_i hold
      obtain ⟨h1, h2⟩ := fill hold
      exact ⟨h1, fun w hw => ⟨fun _ => (h2 w hw).1 (by simp [Done]), fun c => absurd (rdy_of_none rfl _) c⟩⟩
    · rename_i hold; rwa [if_neg hold] at old
end Refine.MoulinUnaided.Prog
