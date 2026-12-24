import LedgerRules.ClosedSeedStory
/-! The hypotheses of whole_live hold together on the closed seed story (small settings, toy KEM, a back end that accepts the listed statements):
    a built plan that spends a note of 60, on an accepted chain of five blocks. -/
namespace LedgerRules.Safe.Demo.SeedStory
open LedgerRules.ChainCircuits List Fam
theorem okA_closed : okA oQ FSeal = true :=
  have g : ∀ H e, okA _ (FHSeal H e) = true → okA oQ FSeal = true := fun _ e => by subst e; exact id
  g _ tbSeed_ok okA_seed
/-- every hypothesis of whole_live at fee 1, anchored at the tip, with no extra calls, and its good outcome -/
theorem live_premises : ∃ (s : Acc) (c : Card W4) (st : St W4 (Win W4 × Ch W4) × (LbQ oQ).S) (q : Req (Note W4) W4) (ck : W4) (p : Plan W4), ∃ all f,
    let n := s.ch.length; let Q := FSeal.at' n; let x := (n - 1) / P0.E; let sig := rowsL oQ c
    (n = 5 ∧ q.ins.length = 1 ∧ sumV (q.ins.map (·.2)) = 60) ∧ AllTrue FSeal (fun _ => True) (UQ s) ∧
    AcceptedN oQ P0 ((dialSeed 0).h P0) FSeal.sch LQ (LbQ oQ) (chkQ oQ s) (xsQ oQ FSeal (LbQ oQ) s.cl) s.ch st ∧
    (Q.Wide ∧ Q.C ≤ (dialSeed n).m ∧ ∀ t < n, (dialSeed t).p.room ≤ wideQuad P0 false (dialSeed n).d) ∧
    Built oQ Q (FSeal.Au n) (ksL oQ c) (nkL oQ c) x q ck p all f ∧
    (∀ y ∈ q.ins, accept oQ P0 ((dialSeed 0).h P0) (now FSeal s.ch) (ksL oQ c y.1) y.2 = true ∧ (∃ l ∈ (now FSeal s.ch).leaves.take n, y.2.cm oQ ∈ l) ∧
      min Q.C q.ins.length * (P0.x n - (now FSeal s.ch).born P0 (y.2.cm oQ)) ≤ (dialSeed n).R) ∧
    q.ext.coin = 0 ∧ (q.ext.till = 0 ∧ p.q.hd.till.toNat < 2 ^ 32) ∧ n < (P0.x n + 2) * P0.E ∧ P0.x n ≤ x + Q.win.toNat ∧ 1 ≤ q.cap ∧ n + 1 < 2 ^ P0.dH ∧
    (sig.map Row.shape = (FSeal.Au n).shape ∧ Q.ok ((FSeal.Au n).met (val oQ) p.au (p.q.msg oQ Q) sig) = true) ∧
    (Fresh s.ch ∧ Knows oQ FSeal.at' LQ (chkQ oQ s) ((xsQ oQ FSeal (LbQ oQ) s.cl).map (·.2.2)) s.ch (Ans oQ (UQ s) LQ)) ∧
    Lives 1 .z .z QuadByteHash.p12 2 dial_ok s.ch {} (LbQ oQ) (chkQ oQ s n) st (nkL oQ c) p sig 1 n := by
  obtain ⟨s, g, c, en, st, e1, an, e2, -, age, p, ys, t, e3, -, lv, -⟩ := seed_ex
  have a := okA_closed
  simp only [okA, beq_iff_eq, runL, Option.bind_eq_bind] at a
  rw [e1, Option.bind_some, e2, Option.bind_some, e3, Option.bind_some] at a
  obtain ⟨_, -, a⟩ := Option.bind_eq_some_iff.1 a
  have a := Option.some.inj a
  simp only [preL, Bool.and_eq_true, beq_iff_eq, all_eq_true] at a
  obtain ⟨⟨⟨⟨⟨⟨ln, rr⟩, acc⟩, v⟩, -⟩, -⟩, -⟩ := a
  have ac := acc
  simp only [accept, P0_ok.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, any_eq_true, contains_iff_mem] at ac
  obtain ⟨_, _, q, all, f, r, B, _, tl, _⟩ := PS.build_built (rg := True) (FSeal.ok _) e3 (fun y m => by cases mem_singleton.1 m; exact ac.1.1)
    fun _ y m => by cases mem_singleton.1 m; show g.nt.v ≤ P0.MAX; rw [v]; decide
  obtain ⟨r1, -, r3, r4, -⟩ := PS.req_inv r
  have r1 : q.ins = [((0, g.j), g.nt)] := r1
  have pa : p.au = c.avk oQ 2 (oQ.num 11) := (B.au.resolve_right fun u => cons_ne_nil _ _ (r1.symm.trans u.1)).2.2
  have hs := (single_rows (r := 2) e2 (by decide) (by decide) (by decide) (p.q.msg oQ (FSeal.at' s.ch.length))).2.1
  have ll := congrArg length an.split.1.toNode.split.1.arch.2.2
  refine ⟨s, c, st, _, _, p, all, f, ⟨ln, by simp [r1], by simp [r1, sumV, v]⟩, fun i e m y u => ?_, an,
    ⟨⟨by show P0.branch.toNat < _; decide, by show 4 - 1 ≤ 24; decide, by show 16 < _; decide⟩, Nat.le_refl 4, fun _ _ => by show 16 ≤ wideQuad P0 false 1; decide⟩,
    B, fun y m => ?_, congrArg Ext.coin r4, ⟨congrArg Ext.till r4, tl⟩, by rw [ln]; decide, Nat.le_add_right_of_le (by rw [ln]; decide), Nat.le_trans (show 1 ≤ (2 : U).toNat by decide) (Nat.le_of_eq r3.symm),
    by rw [ln]; decide, pa ▸ hs, ⟨(lane1_fresh P0_ok.on an.split.2).2.1, fun _ _ k y m => ?_⟩, lv⟩
  · obtain ⟨x, mx, ⟨⟩⟩ := mem_map.1 m; cases mem_singleton.1 u
    exact (Option.isSome_iff_exists.1 (rr x mx).1).imp fun _ v => ⟨v, fun _ _ => trivial⟩
  · have m : y ∈ q.ins := m
    rw [r1] at m; cases mem_singleton.1 m
    refine ⟨acc, by rw [take_of_length_le (by simpa [leavesM] using Nat.le_of_eq ll)]; exact ac.1.2, ?_⟩
    show min 4 q.ins.length * _ ≤ 3
    rw [r1, age]; exact Nat.le_succ 2
  · obtain ⟨x, mx, e⟩ := any_eq_true.1 (all_eq_true.1 k y m)
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    exact ⟨.inr x.2, e.1 ▸ mem_map_of_mem mx, rfl, e.2, fun i l d => by have := (rr x mx).2; rw [d] at this; cases this⟩
/-- whole_live at these hypotheses -/
theorem live_applied : ∃ (s : Acc) (c : Card W4) (st q ck p : _), q.ins.length = 1 ∧ LivesOr 1 .z .z QuadByteHash.p12 2 dial_ok s.ch (UQ s) [] LQ (LbQ oQ) (chkQ oQ s)
    (xsQ oQ FSeal (LbQ oQ) s.cl) st (ksL oQ c) (nkL oQ c) q ck p (rowsL oQ c) 1 s.ch.length :=
  let ⟨s, c, st, q, ck, p, _, _, n, tr, an, ⟨wi, hm, wd⟩, B, ins, co, tl, age, win, fee, room, hs, _⟩ := live_premises
  ⟨s, c, st, q, ck, p, n.2.1, whole_live dial_ok tr Tg_nil an wi hm wd (fun _ => B) (Nat.le_refl _) ins (.inl co) ⟨.inl tl.1, tl.2⟩ age (.inr win) fee room hs⟩
end LedgerRules.Safe.Demo.SeedStory
#print axioms LedgerRules.Safe.Demo.SeedStory.live_premises
#print axioms LedgerRules.Safe.Demo.SeedStory.live_applied
