import Graupel.Resets.Proof.JoinFrame
/-! # The join under copies: the coin's oracle, the toss of a coin and the pick of a challenge -/
noncomputable section
namespace Graupel.Resets.Wide.Scene
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law streamsV steerV dueV testedAll_more run_streams run_steer back_opened)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide.Scene (Low Tossed left_seal law_more passed)
variable {E : Evaluator} {G : Scene E} {m m' : Memory E} {w : Left E} {s : Store E} {t : Low}

theorem due_runs {Z : Type} {R : Z → Type} {r : Runs R} {ρ : (z : Commit.Own (seals caps engine)) → Prog Z R z.Ans}
    (h : ∀ z, r.run (ρ z) (G.seals z)) (s : Seals') (m : Memory E) (kept tid L pieces) :
    r.run (m.due G.P s (fun z => ρ (.inr z)) kept tid L pieces) (dueV G.P.toSetting G.gs s m.listed kept tid L pieces) :=
  Falls.Wide.run_due h G.P.toSetting s { (Falls.Wide.Memory.start : Falls.Wide.Memory E) with listed := m.listed } kept tid L pieces
/-- A new coin finds room under the cap on blocks. -/
theorem Inv.room (z : G.Inv m w s t) {y} (l : y ∈ m.listed) (n : s.tossed y = none) : t.1.blocks.length + y.1.extra < caps.blocks := by
  obtain ⟨D, d1, d2, d3, d4⟩ := z.blocks.room
  have u := z.good.slots.budget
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
  have cases {y' r} (e : update c y (some (p, v, made)) y' = some r) : (y' = y ∧ r = (p, v, made)) ∨ c y' = some r :=
    (upd_cases e).imp_right (·.2)
  refine ⟨by simp [b.length, Nat.add_assoc], fun e => ?_, fun e e' => ?_, ?_, fun B e => ?_⟩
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
  · obtain ⟨r, u, v⟩ := b.valid B e
    exact ⟨r, stands_new n _ _ u, v⟩
/-- One call of the coin's oracle. On a listed batch with its true pieces, the reply is the coin that is kept. -/
theorem coin_step (z : G.Inv m w s t) (l tid L pieces) :
    G.J t (G.codeL.coin m tid L pieces w) (G.codeR.coin { m with freed := l } tid L pieces s) fun x y t' => x.1 = y.1 ∧
      G.Inv m x.2 y.2 t' ∧ ∀ k, tid = G.P.tid k → (k, L) ∈ m.listed → Complete G.P.toSetting G.gs w.seals (k, L) pieces →
        ∃ r, y.2.tossed (k, L) = some r ∧ r.2.1 = x.1 := by
  refine .left (due_runs left_seal ..) (.right (due_runs (r := G.R t) (right_seal t) ..) ?_)
  rw [z.tied.seals, ← z.tied.kept]
  have kept (y) : w.kept y = (s.tossed y).map fun r => (r.1, r.2.1) := congrFun z.tied.kept y
  have coins (v) : G.Inv m { w with coins := v } s t := { z with tied := { z.tied with } }
  generalize e : dueV G.P.toSetting G.gs w.seals m.listed w.kept tid L pieces = d
  have find {k} (q : tid = G.P.tid k) (u : (k, L) ∈ m.listed) :
      (m.listed.find? fun y => G.P.tid y.1 = tid ∧ y.2 = L) = some (k, L) := q ▸ z.good.find u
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
      have fl := z.flags.grows (c' := update s.tossed y (some (pieces, x.1, s.made))) (.refl m) (stands_new n) rfl fun _ _ => id
      refine ⟨rfl, ⟨z.good, z.shows, z.sealed.keep (r := (pieces, x.1)) u a, { z.tied with seals := rfl, kept := ?_ },
        z.blocks.more u n .., z.picks, { fl with }⟩, fun k q u' _ => ?_⟩
      · funext y'; by_cases c : y' = y
        · subst c; simp only [update_self]; rfl
        · simp only [update_of_ne c, kept]
      · rw [Option.some.inj ((find q u').symm.trans f)]; exact ⟨_, update_self .., rfl⟩
theorem goal_coinOracle (tid L pieces) : G.Goal (.ora (.coin tid L pieces)) := fun _ _ _ _ l z =>
  (coin_step z l tid L pieces).map fun _ _ _ h => .inr ⟨h.1, ⟨l, rfl⟩, h.2.1⟩

theorem goal_toss (x L o) : G.Goal (.toss x L o) := by
  intro m w s t l z
  simp only [Code.serve]
  split
  swap; · exact z.no _
  rename_i y e
  refine .left (left_tests ..) (.right (right_tests ..) ?_)
  rw [z.tied.seals]
  have more := (testedAll_more G.seals (.coin (G.P.tid x.task)) L o x.task.signers.sort w.seals).1
  have z' := z.tested more
  dsimp only
  refine J.ite Iff.rfl (fun a => ?_) fun _ => z'.no _
  refine (coin_step z' l _ _ _).bind ?_
  rintro ⟨c, w'⟩ ⟨_, s'⟩ t' ⟨rfl, z'', key⟩
  refine .left (run_streams G.left_top ..) (.right (run_streams (r := G.R t') (fun z _ => G.right_top t' z) ..) (.ret ?_))
  dsimp only
  generalize hb : (List.ofFn fun b : Fin (x.task.extra + 1) => E.eval G.P.T (streamsV G.top c (b.castLE x.task.extra.2))) = blocks
  by_cases n : m.Twice G.P x y ⟨x.task, L, c, blocks⟩
  · erw [if_pos n, if_pos n]; exact z''.spoil.still _
  erw [if_neg n, if_neg n]
  have st := Step.toss (P := G.P) c blocks e (hb ▸ List.length_ofFn ..) n
  have g := z.good.grows st
  refine .inr ⟨rfl, ⟨l, rfl⟩, z''.calm st ⟨rfl, rfl, rfl, rfl, .inl, fun B u => ?_⟩ z''.keeps rfl rfl (fun _ _ _ _ u => ?_) rfl rfl rfl⟩
  · simp only [Memory.toss] at u; split_ifs at u with p
    swap; · exact .inl u
    refine (List.mem_cons.1 u).symm.imp_right ?_
    rintro rfl
    obtain ⟨r, r1, r2⟩ := key x.task rfl p ⟨fun k u => (more.stays.2 (passed z.sealed.apart a u)).1,
      List.map_congr_left fun k u => by rw [(more.stays.2 (passed z.sealed.apart a ((mem_sort _).1 u))).2]⟩
    exact ⟨r, r1, r2, hb.symm⟩
  · obtain ⟨-, -, -, -, _, d⟩ := at'_data u
    exact at'_back z.good g (Option.isSome_of_mem d) u

/-- If all tests of an attempt pass at an honest party, w was fixed. On the settled view, the streams are those that were
fixed with it. -/
theorem Inv.streams (z : G.Inv m w s t) {j a u} {W : Content E} (e : m.at' j W.toFixed a = some u) (e' : (m.sent (j, W)).isSome)
    (i : a ∈ W.I) {v : Party → Stream} (h : ∀ k ∈ W.t.signers, Stays G.gs w.seals (.w (W.rid G.P) a k) (((W.x a).2 k).getD 0) (v k)) :
    m.opened u.2.1 ∧ ∀ {kp x α d}, m.settled (W.toFixed, a) = some W → G.Fix m w.seals w.stream kp W.toFixed a W x α d →
      ∑ k ∈ W.t.signers, (v k).2 = ∑ k ∈ W.t.signers, d k := by
  have opened {k u} (l : k ∈ W.t.signers) (e : m.at' k W.toFixed a = some u) (q : (W.x a).2 k = some u.2.2) : m.opened u.2.1 :=
    z.sealed.own e (by simpa only [q, Option.getD_some] using (h k l).1)
  obtain ⟨-, u', d, q⟩ := (z.good.chain.asked (z.good.chain.sent e')).2.2 a i
  cases e.symm.trans d
  refine ⟨opened (mem_sdiff.1 (z.good.at_honest e)).1 e q, fun {kp x α d} st p => sum_congr rfl fun k i => ?_⟩
  by_cases c : k ∈ G.hon W.toFixed
  · obtain ⟨y, d, q⟩ := z.good.settled_at st c
    obtain ⟨r, r1, r2⟩ := (if_pos (opened i d q)).mp (z.sealed.w d).2
    obtain ⟨r', p1, p2⟩ := p.own k c y d
    have := (h k i).2
    rw [q, Option.getD_some, back_opened z.sealed.apart r1] at this
    rw [← this, ← r2 r' p1, p2]
  · obtain ⟨r, p1, p2⟩ := p.other k (mem_sdiff.2 ⟨i, c⟩)
    rw [← (h k i).2, p1.2, p2]
theorem goal_steer (p) : G.Goal (.steer p) := by
  intro m w s t l z
  obtain ⟨j, W, o, a⟩ := p
  simp only [Code.serve, freed_at']
  split
  · exact z.no _
  swap; · exact z.no _
  rename_i u h own n e
  refine J.ite Iff.rfl (fun f => ?_) fun _ => z.no _
  refine .left (left_tests ..) (.right (right_tests ..) ?_)
  rw [z.tied.seals]
  have more := (testedAll_more G.seals (.w (W.rid G.P) a) (W.x a).2 (o a) W.t.signers.sort w.seals).1
  have z' := z.tested more
  dsimp only
  refine J.ite Iff.rfl (fun c => ?_) fun _ => z'.no _
  obtain ⟨op, fix⟩ := z'.streams e f.1 f.2 fun k u => more.stays.2 (passed z.sealed.apart c u)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (z.good.seals.opened _ op)
  have hr : m.opener h = some r := hr
  have same : update m.opener h (some r) = m.opener := hr ▸ update_eq_self ..
  simp only [hr, Option.elim_some, pure_bind, same]
  refine J.ite Iff.rfl (fun q => ?_) fun _ => z'.no _
  refine .both (G.L.map _ (run_steer G.left_top ..)) ((G.R t).map _ (run_steer (fun z _ => G.right_top t z) ..)) (.inr ⟨rfl, ⟨l, rfl⟩, ?_⟩)
  generalize hp : steerV G.top G.P.T.A W.μ _ = p
  have st := Step.steer (P := G.P) (z := ⟨j, W, o, a⟩) r p n e f.1 f.2 (fun _ q => Option.some.inj (hr.symm.trans q)) q
  rw [same] at st
  have g := z.good.grows st
  refine ⟨z.good.step st, z.shows.step z.good st, z'.sealed.calm g rfl (fun _ _ _ _ => id) rfl rfl rfl rfl,
    { z'.tied with inner := z'.tied.worth z.good g }, z'.blocks.grows g fun _ => .inl,
    ⟨fun {B' a' W'} q => ?_, fun {y} q => ?_, z'.picks.mu⟩, z'.flags.grows g (fun _ _ => id) rfl fun _ _ => id⟩
  · obtain ⟨x, α, d, y⟩ := z'.picks.fix q
    refine ⟨x, α, d, y.grows z.good g q (fun _ _ _ _ => id) (fun _ _ => id) fun k o' p' i => ?_⟩
    dsimp only at i
    rcases upd_cases i with ⟨b, rfl⟩ | ⟨-, i⟩
    · cases b
      obtain rfl := (z.good.pads.settled q).1
      exact .inr (fix q y ▸ hp.symm)
    · exact .inl i
  · dsimp only at q
    rcases upd_isSome.1 q with rfl | q
    exacts [z.good.seals.w e op, z'.picks.steered q]
end Graupel.Resets.Wide.Scene
