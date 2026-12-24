import Graupel.Adaptive.Quantum.Proof.Strong.JoinFacts
/-! # The strong forms, the join: the point at the fixing of w and at a pick -/
noncomputable section
namespace Graupel.Falls.Wide.Pointed
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Scene Judge
open Graupel.Release.Marks (Points)
attribute [local irreducible] each
set_option maxRecDepth 8000
variable {E : Evaluator} {α β : Type} {G : Scene E} {m : Memory E} {s : Store E}

theorem after_run {Q τ : Type} {R : Q → Type} {H : (x : Q) → τ → PMF (R x × τ)} {w} {p : Prog Q R α} {a} {f : α → Prog Q R β}
    (h : (onHost H w).run p a) : lawWith H (p >>= f) w = lawWith H (f a) w := by rw [lawWith_seq, h, PMF.pure_bind]
theorem cell_run (w : Low × Points) (z) : (onHost (under G) w).run (cell z) (G.own z) := lawWith_call ..
attribute [local irreducible] pointV digestV in
set_option maxHeartbeats 800000 in
/-- The point that the record notes is that of the streams which the layer fixes. -/
theorem settle_out {W : Content E} {a msg} {H} (hH : H = W.t.signers \ m.book.marked) (ne : H.Nonempty)
    (ea : (m.tries (lead H) W.toFixed a).asked = some (W, msg)) (w : Low × Points) :
    ∀ r ∈ (lawWith (under G) (s.settle G.P m W a) w).support, r.1.seals = s.seals ∧ r.2.2.freed = w.2.freed ∧
      (∀ τ ≠ G.name W.toFixed a, r.2.2.point τ = w.2.point τ) ∧ ∃ (val : Handle → Party → Stream) (e : Party → Rounded),
        r.1.stream = restream m W.toFixed a H val s.stream ∧ (∀ k ∈ H, ∀ u, m.at' k W.toFixed a = some u → (val u.2.1 k).2 = e k) ∧
        (∀ k ∈ W.t.signers \ H, e k = (back G.gs s.seals (.w (W.rid G.P) a k) (((W.x a).2 k).getD 0)).2) ∧
        (r.2.1.1.used = w.1.1.used ∨ r.2.2.point (G.name W.toFixed a) =
          pointV G (digestV G.top G.P.T.pk msg) ((W.x a).1 - ∑ k ∈ W.t.signers, e k)) := by
  subst hH
  intro r u
  let H := W.t.signers \ m.book.marked
  let x : Input E := .w W.toFixed a
  let T (k : Party) : Pads := if k ∈ H then G.toward s.edge x (W.t.signers \ H) k else 0
  let f (k : Party) : Stream := if k ∈ W.t.signers \ H then back G.gs s.seals (.w (W.rid G.P) a k) (((W.x a).2 k).getD 0) else 0
  simp only [Store.settle] at u
  obtain ⟨v, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u
  let R := onHost (under G) w
  have r1 : R.run (each 128 fun k => if k ∈ H then s.toward G.P x (W.t.signers \ H) k else pure 0) T := R.each fun k => R.ite (fun _ =>
    R.among (e := fun z => (s.edge z).getD (G.g (.pad z)))
      (fun z => by unfold Store.pad; cases s.edge z; exacts [cell_run w _, R.ret _]) ..) fun _ => R.ret 0
  have r2 : R.run (each 128 fun k => if k ∈ W.t.signers \ H then behind s.seals (fun z => cell (.seal (.inr z))) (.w (W.rid G.P) a k)
      (((W.x a).2 k).getD 0) else pure 0) f := R.each fun k => R.ite (fun _ =>
    run_behind (g := G.seals) (ρ := fun z => cell (.seal z)) (fun z => cell_run w (.seal z)) ..) fun _ => R.ret 0
  replace u := (congrArg (r ∈ PMF.support ·) ((after_run r1).trans ((after_run r2).trans (lawWith_seq ..)))).mp u
  obtain ⟨b, ub, u⟩ := (PMF.mem_support_bind_iff ..).1 u
  obtain rfl := (PMF.mem_support_pure_iff ..).1 u
  rw [below, lawWith_call] at ub
  obtain ⟨⟨y, t'⟩, uc, rfl⟩ := (PMF.mem_support_map_iff ..).1 ub
  clear ub u
  let body (k : Party) : Rounded := (((m.at' k W.toFixed a).map (·.2.1)).elim 0 s.body).2
  let z := update v (lead H) ((y.getD 0, 0) - ∑ k ∈ H.erase (lead H), v k)
  let e (k : Party) : Rounded := if k ∈ H then body k - round14 (z k + T k).1 else (f k).2
  have same : y = none → t' = w.1 := by
    refine fixed_leaves (q := fun r : Option (Vec 6 Fq) × Low => r.1 = none → r.2 = w.1) ?_ _ uc
    obtain ⟨⟨t, l⟩, p⟩ := w
    simp only [Sums.Code.serve]
    repeat' split
    all_goals first | exact fun _ => rfl | skip
    exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => nofun
  refine ⟨rfl, by cases y <;> rfl, fun τ n => by cases y; exacts [rfl, update_of_ne n ..], fun g k => s.body g - (0, round14 (z k + T k).1), e,
    rfl, fun k (q : k ∈ H) u d => by simp only [e, if_pos q, body, d]; rfl,
    fun k (q : k ∈ W.t.signers \ H) => by simp only [e, if_neg (mem_sdiff.1 q).2, f, if_pos q], ?_⟩
  cases y with
  | none => exact .inl (by rw [same rfl])
  | some y =>
    refine .inr ((update_self ..).trans (congrArg₂ (pointV G) (congrArg (fun o : Option (Content E × Bytes) =>
      digestV G.top G.P.T.pk ((o.map (·.2)).getD [])) ea) ?_))
    have j : lead H ∈ H := lead_mem ne
    have a1 : y + (T (lead H) - ∑ k ∈ H.erase (lead H), v k).1 = (z (lead H) + T (lead H)).1 := by
      simp only [z, update_self, Option.getD_some, Prod.fst_add, Prod.fst_sub]; abel
    have a2 : ∑ k ∈ W.t.signers, e k = ∑ k, (f k).2 + (∑ k ∈ H, body k - ∑ k ∈ H, round14 (z k + T k).1) := by
      rw [← sum_sdiff (sdiff_subset : H ⊆ _), ← sum_sub_distrib,
        ← sum_subset (subset_univ (W.t.signers \ H)) fun k _ q => by simp only [f, if_neg q]; rfl]
      exact congrArg₂ _ (sum_congr rfl fun k q => if_neg (mem_sdiff.1 q).2) (sum_congr rfl fun k q => if_pos q)
    have a3 : ∑ k ∈ H.erase (lead H), round14 (z k + T k).1 = ∑ k ∈ H.erase (lead H), round14 (v k + T k).1 :=
      sum_congr rfl fun k q => by rw [show z k = v k from update_of_ne (ne_of_mem_erase q) ..]
    show roundTo 14 (y + (T (lead H) - ∑ k ∈ H.erase (lead H), v k).1) + _ = _
    rw [a1, a2, ← add_sum_erase H (fun k => round14 (z k + T k).1) j, a3]
    exact rounded _ _ _ _ _

/-! ## Picks -/
/-- The answer of the commitment oracle. -/
def readV (G : Scene E) (c : Seals') (st : Stem) (o : Opener) : Digest × Stream := eval G.seals (c.read (Commit.factored _) st o)
theorem tested_read {c : Seals'} {st d o x} (e : (tested G.seals c st d o).1 = some x) : readV G c st o = (d, x) := by
  unfold tested Commit.State.test at e
  split_ifs at e; · cases e
  rw [eval_map] at e
  unfold Commit.passes at e
  dsimp only at e
  split_ifs at e with q; cases e; exact Prod.ext q rfl
theorem tested_same (c : Seals') (st d o) : readV G (tested G.seals c st d o).2 = readV G c := by
  unfold tested Commit.State.test; split_ifs; · rfl
  rw [eval_map]; rfl
theorem testedAll_read {stem L o} : ∀ (l : List Party) (c : Seals'), readV G (testedAll G.seals stem L o l c).2 = readV G c ∧
    ∀ k x, (testedAll G.seals stem L o l c).1 k = some x → readV G c (stem k) ((o k).getD 0) = ((L k).getD 0, x)
  | [], _ => ⟨rfl, nofun⟩
  | k' :: l, c => ⟨(testedAll_read l _).1.trans (tested_same ..), fun k x e => by
    by_cases q : k = k'
    · subst q; exact tested_read (by simpa [testedAll] using e)
    · exact tested_same (G := G) c .. ▸ (testedAll_read l _).2 k x (by simpa [testedAll, q] using e)⟩
/-- A pick reads the streams behind the commitments, and the commitment oracle gives them at the openers. -/
theorem steer_out {w t l} (z : G.Inv m w s t) (j B a o) :
    ∀ r ∈ (lawWith G.right (G.codeR.serve G.P (.steer j B a o) ({ m with freed := l }, s)) t).support, ∀ p, r.1.1 = some p →
      ∃ u W msg, ∃ v : Party → Stream, m.at' j B a = some u ∧ (m.tries j B a).asked = some (W, msg) ∧ m.Free j ∧
        p = steerV G.top G.P.T.A W.μ ((W.x a).1 - ∑ k ∈ B.t.signers, (v k).2) ∧ ∀ k ∈ B.t.signers,
          Stays G.gs w.seals (.w (B.rid G.P) a k) (((W.x a).2 k).getD 0) (v k) ∧
          readV G r.1.2.2.seals (.w (B.rid G.P) a k) ((o a k).getD 0) = (((W.x a).2 k).getD 0, v k) := by
  have no {r : (Option (Option Pick) × Memory E × Store E) × Low} {M s'} (u : r ∈ (lawWith G.right (pure (none, M, s')) t).support) {p}
      (q : r.1.1 = some p) : False := by
    obtain rfl := (PMF.mem_support_pure_iff ..).1 u; cases q
  intro r u p q
  simp only [Code.serve, show Memory.at' { m with freed := l } = m.at' from rfl] at u
  split at u
  swap; · exact (no u q).elim
  rename_i y h own W msg e e'
  by_cases f : m.Free j ∧ (m.tries j B a).sent ∧ (m.tries j B a).steered = none
  swap; · rw [if_neg (show ¬ (Memory.Free { m with freed := l } j ∧ _) from f)] at u; exact (no u q).elim
  rw [if_pos (show Memory.Free { m with freed := l } j ∧ _ from f), after_run (right_tests ..), z.tied.seals] at u
  have more := (testedAll_more G.seals (.w (B.rid G.P) a) (W.x a).2 (o a) B.t.signers.sort w.seals).1
  obtain ⟨same, reads⟩ := testedAll_read (G := G) (stem := .w (B.rid G.P) a) (L := (W.x a).2) (o := o a) B.t.signers.sort w.seals
  dsimp only at u
  by_cases c : ∀ k ∈ B.t.signers, ((testedAll G.seals (.w (B.rid G.P) a) (W.x a).2 (o a) B.t.signers.sort w.seals).1 k).isSome
  swap; · rw [if_neg c] at u; exact (no u q).elim
  rw [if_pos c] at u
  obtain ⟨op, -⟩ := z.streams e e' f.1 fun k u => passed z.sealed.apart c u
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (z.good.seals.opened _ op)
  have hn : m.opener h = some n := hn
  simp only [hn, Option.elim_some, pure_bind] at u
  split_ifs at u
  swap; · exact (no u q).elim
  rw [show lawWith G.right _ t = _ from (G.R t).map _ (run_steer (up := G.codeR.up) (fun z _ => G.right_top t z) ..)] at u
  obtain rfl := (PMF.mem_support_pure_iff ..).1 u
  refine ⟨_, W, msg, _, e, e', f.1, (Option.some.inj q).symm, fun k i => ⟨passed z.sealed.apart c i, ?_⟩⟩
  obtain ⟨x, d⟩ := Option.isSome_iff_exists.1 (c k i)
  rw [d]; exact (congrFun₂ same ..).trans (reads k x d)
section
variable {Z σ : Type} {R : Z → Type} (P : Setting E) (c : Wide.Code R E σ) (m : Memory E) (s : σ)
theorem steer_leaves (j B a o) : Leaves (fun r => ∀ k B' a' v, (r.2.1.tries k B' a').steered = some v →
    (m.tries k B' a').steered = some v ∨ k = j ∧ B' = B ∧ a' = a ∧ v.1 = o ∧ r.1 = some v.2) (c.serve P (.steer j B a o) (m, s)) := by
  simp only [Code.serve]; split; swap; · exact fun _ _ _ _ => .inl
  split_ifs; swap; · exact fun _ _ _ _ => .inl
  refine leaves_bind (leaves_true _) fun _ _ => ?_
  split_ifs; swap; · exact fun _ _ _ _ => .inl
  refine leaves_bind (leaves_true _) fun _ _ => ?_
  split_ifs; swap; · exact fun _ _ _ _ => .inl
  refine leaves_map _ fun p k B' a' v q => ?_
  rw [Memory.put_tries] at q; split_ifs at q with d
  exacts [by cases q; exact .inr ⟨d.1, d.2.1, d.2.2, rfl, rfl⟩, .inl q]
theorem ask_leaves (j B x I msg) : Leaves (fun r => ∀ k B' a, (r.2.1.tries k B' a).asked.map (fun w => (w.1.x, w.1.μ)) =
    (r.1.elim (fun k B a => (m.tries k B a).asked.map fun w => (w.1.x, w.1.μ)) fun μ k B' a => if k = j ∧ B' = B ∧ a ∈ I then some (x, μ)
      else (m.tries k B' a).asked.map fun w => (w.1.x, w.1.μ)) k B' a) (c.serve P (.ask j B x I msg) (m, s)) := by
  simp only [Code.serve]; split_ifs; swap; · exact fun _ _ _ => rfl
  refine leaves_map _ fun μ k B' a => ?_
  show ((m.many j B I fun y => { y with asked := some (⟨B, x, I, μ⟩, msg) }).tries k B' a).asked.map _ = ite _ _ _
  rw [Memory.many_tries]; split_ifs <;> rfl
end
end Graupel.Falls.Wide.Pointed
