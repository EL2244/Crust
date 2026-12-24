import Graupel.Adaptive.Whole.Proof.JoinInv
/-! # The join: the coin's oracle and the tests of openers -/
noncomputable section
namespace Graupel.Falls.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
variable {E : Evaluator} {Z Z' σ α : Type} {R : Z → Type} {V : Z' → Type} {r : Runs R}

theorem run_via {ρ : (z : Z') → Prog Z R (V z)} {g : (z : Z') → V z} (h : ∀ z, r.run (ρ z) (g z)) :
    ∀ {p : Prog Z' V α}, NoDraw p → r.run (p.via ρ) (eval g p)
  | .ret a, _ => r.ret a
  | .draw .., n => n.elim
  | .ask z _, n => r.seq (h z) (run_via h (n _))
section
variable {g : (z : Commit.Own (seals caps engine)) → z.Ans} {ρ : (z : Commit.Own (seals caps engine)) → Prog Z R z.Ans}
  (h : ∀ z, r.run (ρ z) (g z))
include h
theorem run_test (s : Seals') (st c o) : r.run (s.test (fun z => (Commit.factored _ z).via ρ) true st c o) (tested g s st c o) := by
  rw [← Commit.test_via]; exact run_via h (noDraw_test ..)
omit h in
/-- The tests of a code whose state holds the state of the commitments. -/
theorem run_tests (c : Code R E σ) (set : σ → Seals' → σ) (get : σ → Seals') (e1 : ∀ s v, get (set s v) = v)
    (e2 : ∀ s v v', set (set s v) v' = set s v') (e3 : ∀ s, set s (get s) = s)
    (t : ∀ st d o s, r.run (c.test st d o s) ((tested g (get s) st d o).1, set s (tested g (get s) st d o).2)) (stem L o) :
    ∀ l s, r.run (c.tests stem L o l s) ((testedAll g stem L o l (get s)).1, set s (testedAll g stem L o l (get s)).2)
  | [], s => r.same (r.ret _) (congrArg _ (e3 s).symm)
  | k :: l, s => r.seq (t ..) (r.same (r.map _ (run_tests c set get e1 e2 e3 t stem L o l _)) (by simp only [e1, e2, testedAll]))
theorem run_behind (s : Seals') (st c) : r.run (behind s (fun z => ρ (.inr z)) st c) (back (streamsOf g) s st c) := by
  unfold behind back; split_ifs; exacts [r.ret _, h _]
/-- How a call of the coin's oracle is answered, as a value. -/
def dueV (P : Setting E) (gs : Stem × Digest → Stream) (s : Seals') (l : List (Task × ByParty Digest)) (kept : Coins) (tid : Digest)
    (L : ByParty Digest) (pieces : List Digest) : Option (Digest ⊕ Task × ByParty Digest) :=
  (l.find? fun y => P.tid y.1 = tid ∧ y.2 = L).bind fun y => match kept y with
    | some r => if pieces = r.1 then some (.inl r.2) else none
    | none => if (∀ k ∈ y.1.signers, ¬ s.Waits (.coin tid k) ((L k).getD 0)) ∧
        pieces = y.1.signers.sort.map fun k => (back gs s (.coin tid k) ((L k).getD 0)).1 then some (.inr y) else none
theorem run_due (P : Setting E) (s : Seals') (m : Memory E) (kept tid L pieces) :
    r.run (m.due P s (fun z => ρ (.inr z)) kept tid L pieces) (dueV P (streamsOf g) s m.listed kept tid L pieces) := by
  unfold Memory.due dueV
  cases m.listed.find? fun y => P.tid y.1 = tid ∧ y.2 = L with
  | none => exact r.ret _
  | some y =>
    simp only [Option.bind_some]
    cases kept y with
    | some v => exact r.ret _
    | none =>
      dsimp only
      split_ifs with a b b
      · exact r.same (r.map _ (r.each fun k => r.ite (fun _ => run_behind h ..) fun _ => r.ret 0)) (if_pos (b.2.trans
          (List.map_congr_left fun k l => by rw [if_pos ((mem_sort _).1 l)])))
      · exact r.same (r.map _ (r.each fun k => r.ite (fun _ => run_behind h ..) fun _ => r.ret 0)) (if_neg fun c => b ⟨a, c.trans
          (List.map_congr_left fun k l => by rw [if_pos ((mem_sort _).1 l)])⟩)
      · exact absurd b.1 a
      · exact r.ret _
end

namespace Scene
variable {G : Scene E} {m : Memory E} {w : Left E} {s : Store E} {t : Low}
theorem left_seal (z) : G.L.run (table (.own z)) (G.seals z) := rfl
theorem right_seal (t z) : (G.R t).run (cell (.seal z)) (G.seals z) := G.right_cell t (.seal z)
theorem left_tests (w : Left E) (stem L o l) : G.L.run (G.codeL.tests stem L o l w)
    ((testedAll G.seals stem L o l w.seals).1, { w with seals := (testedAll G.seals stem L o l w.seals).2 }) :=
  run_tests G.codeL (fun w v => { w with seals := v }) (·.seals) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => G.L.map _ (run_test left_seal ..)) ..
theorem right_tests (t) (s : Store E) (stem L o l) : (G.R t).run (G.codeR.tests stem L o l s)
    ((testedAll G.seals stem L o l s.seals).1, { s with seals := (testedAll G.seals stem L o l s.seals).2 }) :=
  run_tests G.codeR (fun s v => { s with seals := v }) (·.seals) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => (G.R t).map _ (run_test (right_seal t) ..)) ..
/-- Tests keep the invariant. -/
theorem Inv.tested (z : G.Inv m w s t) {v} (a : More w.seals v) : G.Inv m { w with seals := v } { s with seals := v } t :=
  ⟨z.good, z.sealed.more a, { z.tied with seals := rfl }, z.blocks,
    z.picks.grows z.good (.refl m) rfl (fun _ _ _ _ _ _ => a.stays.2) (fun _ _ _ => rfl) .inl, z.flags⟩
/-- A new coin finds room under the cap on blocks. -/
theorem Inv.room (z : G.Inv m w s t) {y} (l : y ∈ m.listed) (n : s.tossed y = none) : t.1.blocks.length + y.1.extra < caps.blocks := by
  obtain ⟨D, d1, d2, d3, d4⟩ := z.blocks.room
  obtain ⟨U, -, -, u⟩ := z.good.slots.budget
  have out : y ∉ D := fun q => by simpa [n] using (d3 y).1 q
  have sub : (y :: D).Subperm m.listed := (List.nodup_cons.2 ⟨out, d1⟩).subperm (List.cons_subset.2 ⟨l, d2⟩)
  obtain ⟨l', p, q⟩ := sub
  have a := (p.map (·.1.extra.val + 1)).sum_eq
  have b := (q.map (·.1.extra.val + 1)).sum_le_sum fun _ _ => Nat.zero_le _
  have := z.good.slots.cap
  rw [z.blocks.length, d4]
  simp only [List.map_cons, List.sum_cons] at a
  omega
theorem Blocks.more {c : Tossed} {made l} (b : G.Blocks m c made l) {y} (q : y ∈ m.listed) (n : c y = none) (p v) :
    G.Blocks m (update c y (some (p, v, made))) (made + y.1.extra + 1)
      (l ++ List.ofFn fun b : Fin (y.1.extra + 1) => streamsV G.top v (b.castLE y.1.extra.2)) := by
  have cases {y' r} (e : update c y (some (p, v, made)) y' = some r) : (y' = y ∧ r = (p, v, made)) ∨ c y' = some r := by
    by_cases d : y' = y
    · subst d; rw [update_self] at e; exact .inl ⟨rfl, (Option.some.inj e).symm⟩
    · exact .inr (by rwa [update_of_ne d] at e)
  refine ⟨by simp [b.length, Nat.add_assoc], fun e => ?_, fun e e' => ?_, ?_, fun e e' => ?_⟩
  · rcases cases e with ⟨rfl, rfl⟩ | u
    · refine ⟨Nat.lt_succ_self _, fun k hk => ?_⟩
      rw [List.getElem?_append_right (by simp [b.length]), b.length, Nat.add_sub_cancel_left, List.getElem?_ofFn,
        dif_pos (Nat.lt_succ_of_le hk)]
      rfl
    · refine ⟨by have := (b.rows u).1; omega, fun k hk => ?_⟩
      rw [List.getElem?_append_left (by have := (b.rows u).1; have : k.val ≤ _ := hk; rw [b.length]; omega)]
      exact (b.rows u).2 k hk
  · rcases cases e with ⟨rfl, rfl⟩ | u <;> rcases cases e' with ⟨c', rfl⟩ | u'
    exacts [.inl c'.symm, .inr (.inr (b.rows u').1), .inr (.inl (b.rows u).1), b.apart u u']
  · obtain ⟨D, d1, d2, d3, d4⟩ := b.room
    refine ⟨y :: D, List.nodup_cons.2 ⟨fun q => by simpa [n] using (d3 y).1 q, d1⟩, List.cons_subset.2 ⟨q, d2⟩, fun y' => ?_,
      by rw [d4, List.map_cons, List.sum_cons]; omega⟩
    by_cases d : y' = y
    · simp [d]
    · simp [d, d3]
  · obtain ⟨r, u, v⟩ := b.valid e e'
    exact ⟨r, by rw [update_of_ne fun d => by simp [d, n] at u]; exact u, v⟩
/-- One call of the coin's oracle. On a listed batch with its true pieces, the reply is the coin that is kept. -/
theorem coin_step (z : G.Inv m w s t) (b : ¬ m.bad) (l tid L pieces) :
    G.J t (G.codeL.coin m tid L pieces w) (G.codeR.coin { m with freed := l } tid L pieces s) fun x y t' => x.1 = y.1 ∧
      G.Inv m x.2 y.2 t' ∧ ∀ k, tid = G.P.tid k → (k, L) ∈ m.listed → Complete G.P G.gs w.seals (k, L) pieces →
        ∃ r, y.2.tossed (k, L) = some r ∧ r.2.1 = x.1 := by
  refine .left (run_due left_seal ..) (.right (run_due (r := G.R t) (right_seal t) ..) ?_)
  rw [z.tied.seals, ← z.tied.kept]
  have kept (y) : w.kept y = (s.tossed y).map fun r => (r.1, r.2.1) := congrFun z.tied.kept y
  have coins (v) : G.Inv m { w with coins := v } s t := { z with tied := { z.tied with } }
  generalize e : dueV G.P G.gs w.seals m.listed w.kept tid L pieces = d
  have find {k} (q : tid = G.P.tid k) (u : (k, L) ∈ m.listed) :
      (m.listed.find? fun y => G.P.tid y.1 = tid ∧ y.2 = L) = some (k, L) := q ▸ z.good.find b u
  rcases d with _ | c | y
  · refine .both (G.L.map _ (G.L.map _ (a := G.g (.coin (tid, L, pieces))) rfl)) ((G.R t).map _ (G.right_cell t (.coin _)))
      ⟨rfl, coins _, fun k q u a => ?_⟩
    rw [dueV, find q u, Option.bind_some] at e
    subst q
    cases d : w.kept (k, L) with
    | none => simp only [d] at e; exact nomatch (if_pos a).symm.trans e
    | some r => simp only [d] at e; rw [if_pos (a.2.trans (z.sealed.kept d).2.2.symm)] at e; cases e
  · refine .ret ⟨rfl, z, fun k q u _ => ?_⟩
    rw [dueV, find q u, Option.bind_some] at e
    cases d : w.kept (k, L) with
    | none => simp only [d] at e; split_ifs at e; cases e
    | some r =>
      simp only [d] at e; split_ifs at e; cases e
      obtain ⟨r', a, rfl⟩ := Option.map_eq_some_iff.1 ((kept _).symm.trans d)
      exact ⟨r', a, rfl⟩
  · obtain ⟨y', f, e⟩ := Option.bind_eq_some_iff.1 e
    have q := List.find?_some f; rw [decide_eq_true_eq] at q
    have u := List.mem_of_find?_eq_some f
    cases d : w.kept y' with
    | some r => simp only [d] at e; split_ifs at e; cases e
    | none =>
      simp only [d] at e; split_ifs at e with a; cases e
      have n : s.tossed y = none := by simpa [kept] using d
      obtain ⟨rfl, rfl⟩ := q
      refine J.map (mid := fun (x : Digest × _) (v : Option Digest) t' => v = some x.1 ∧ t' = ({ t.1 with
        blocks := t.1.blocks ++ List.ofFn fun b : Fin (y.1.extra + 1) => streamsV G.top x.1 (b.castLE y.1.extra.2) }, t.2)) ?_ ?_
      · unfold J
        rw [G.below_law, show G.sums _ t = _ from law_more (z.room u n)]
        exact Sim.draw _ fun p _ => Sim.pure ⟨rfl, rfl⟩
      rintro x _ _ ⟨rfl, rfl⟩
      have fl := z.flags.grows (c' := update s.tossed y (some (pieces, x.1, s.made))) (.refl m) (fun y' r e => ?_) rfl rfl fun _ _ => id
      refine ⟨rfl, ⟨z.good, z.sealed.keep (r := (pieces, x.1)) u a, { z.tied with seals := rfl, kept := ?_ }, z.blocks.more u n .., z.picks, { fl with }⟩,
        fun k q u' _ => ?_⟩
      · funext y'; by_cases c : y' = y
        · subst c; simp only [update_self]; rfl
        · simp only [update_of_ne c, kept]
      · rw [Option.some.inj ((find q u').symm.trans f)]; exact ⟨_, update_self .., rfl⟩
      · rw [update_of_ne fun c => by simp [c, n] at e]; exact e
theorem goal_coinOracle (tid L pieces) : G.Goal (.ora (.inl (.coin tid L pieces))) := fun _ _ _ _ l z d =>
  (coin_step z (fun b => d (.inl b)) l tid L pieces).map fun _ _ _ h => .inr ⟨h.1, ⟨l, rfl⟩, h.2.1⟩
end Scene
end Graupel.Falls.Wide
