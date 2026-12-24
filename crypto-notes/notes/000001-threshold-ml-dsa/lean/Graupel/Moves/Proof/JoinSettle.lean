import Common.Tools.Ring
import Graupel.Moves.Proof.JoinFrame
/-! # Across resharing, the join: w is fixed -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Scene
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
variable {E : Evaluator} {L : Line} {G : Scene E L} {m : Memory E L} {w : Left E L} {s : Store E L} {t : Low L}

/-- The streams from which the block of attempt a came. -/
theorem Inv.block (z : G.Inv m w s t) {k B a u} (e : m.at' k B a = some u) : ∃ r α, s.tossed (B.t, B.l) = some r ∧
    t.1.blocks[r.2.2 + a / 7]? = some α ∧ B.blocks[a.val / 7]? = some (E.eval G.P.T α) ∧ a.val / 7 ≤ B.t.extra ∧ r.2.1 = B.coin := by
  obtain ⟨-, -, -, b, f⟩ := at'_data e
  obtain ⟨⟨y, y1, y2⟩, -⟩ := z.good.slots.bound b
  obtain ⟨r, r1, r2, r3⟩ := z.blocks.valid y1 y2
  have l := (List.getElem?_eq_some_iff.1 (z.good.chain.fixed f).2).1
  rw [r3, List.length_ofFn] at l
  have l8 : a.val / 7 < 8 := by omega
  refine ⟨r, _, r1, (z.blocks.rows r1).2 ⟨_, l8⟩ (Nat.lt_succ_iff.1 l), ?_, Nat.lt_succ_iff.1 l, r2⟩
  rw [r3, List.getElem?_ofFn, dif_pos l, r2]; rfl
/-- A position in the blocks below belongs to one attempt of one batch. -/
theorem Inv.position (z : G.Inv m w s t) {k B a u k' B' a' u' r r'} (e : m.at' k B a = some u) (e' : m.at' k' B' a' = some u')
    (d : s.tossed (B.t, B.l) = some r) (d' : s.tossed (B'.t, B'.l) = some r')
    (q : (r.2.2 + a.val / 7, Attempt.position a) = (r'.2.2 + a'.val / 7, Attempt.position a')) : B = B' ∧ a = a' := by
  obtain ⟨_, -, c, -, -, l, -⟩ := z.block e; obtain ⟨_, -, c', -, -, l', -⟩ := z.block e'
  obtain ⟨q1, q2⟩ := Prod.mk.inj q
  have same : (B.t, B.l) = (B'.t, B'.l) := (z.blocks.apart d d').elim id fun c => by dsimp only at c; omega
  cases d.symm.trans (same ▸ d')
  obtain ⟨⟨y, y1, y2⟩, -⟩ := z.good.slots.bound (at'_data e).2.2.2.1; obtain ⟨⟨y', y1', y2'⟩, -⟩ := z.good.slots.bound (at'_data e').2.2.2.1
  obtain ⟨_, r1, r2, r3⟩ := z.blocks.valid y1 y2; obtain ⟨_, r1', r2', r3'⟩ := z.blocks.valid y1' y2'
  cases d.symm.trans r1; cases d'.symm.trans r1'
  have p := congrArg Fin.val q2
  refine ⟨?_, Fin.ext (by simp only [Attempt.position, Fin.val_ofNat] at p; omega)⟩
  obtain ⟨t, v, c, b⟩ := B; obtain ⟨t', v', c', b'⟩ := B'
  cases same; dsimp only at r2 r2' r3 r3'; subst r2 r2'; rw [r3, r3']

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem goal_settle (W a) : G.Goal (.settle W a) := fun m w s t l z n => by
  simp only [Code.serve]
  by_cases g : a ∈ W.I ∧ m.settled W.toFixed a = none ∧ (W.t.signers \ (m.book W.t.c).marked).Nonempty ∧
    (∀ k ∈ W.t.signers \ (m.book W.t.c).marked, (m.tries k W.toFixed a).asked.map (·.1) = some W) ∧ (∀ i ∈ m.falling, m.Bare i) ∧
    m.count < caps.tries
  swap; · erw [if_neg g, if_neg g]; exact .ret (.inr ⟨rfl, ⟨l, rfl⟩, z⟩)
  erw [if_pos g, if_pos g]
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g
  have st := Step.settle (P := G.P) g1 g2 g3 g4 g5 g6
  have r := z.good.grows st; have g' := z.good.step st
  set H := W.t.signers \ (m.book W.t.c).marked with hH
  set x : Input E L := .w W.toFixed a
  set m' : Memory E L := { m with
    settled := update m.settled W.toFixed (update (m.settled W.toFixed) a (some H))
    count := m.count + 1, book := m.booked W.t.c (·.all (Input.name G.P) Input.set x), mus := W.μ :: m.mus }
  have nb : ¬ m.bad := fun b => n (.inl b)
  have bk : m'.book W.t.c = (m.book W.t.c).all (Input.name G.P) Input.set x := update_self ..
  have off {c} (q : c ≠ W.t.c) : m'.book c = m.book c := update_of_ne q ..
  have mk (c) : (m'.book c).marked = (m.book c).marked := books_eq (·.marked) (c := W.t.c) rfl (Book.all_marked ..) c
  have new : m'.settled W.toFixed a = some H := by simp [m']
  have out : x ∉ (m.book W.t.c).seen := fun q => by simpa [g2] using z.good.pads.fresh _ _ _ q
  have ou : (G.touched (m.book W.t.c) x).out x = W.t.signers \ H := by
    rw [Book.touch_out, if_pos ⟨rfl, out⟩, hH, sdiff_sdiff_right_self, inf_eq_inter, inter_comm]; rfl
  have hon : (G.touched (m.book W.t.c) x).honest Input.set x = H := by
    rw [Book.honest, ou]; exact Finset.sdiff_sdiff_eq_self sdiff_subset
  have other {B a'} (q : (m.settled B a').isSome) : G.name B a' ≠ G.name W.toFixed a := fun d => by
    obtain ⟨d1, rfl⟩ := Prod.mk.inj d
    obtain ⟨_, q'⟩ := Option.isSome_iff_exists.1 q
    cases batch_eq g' nb (Option.isSome_of_mem (r.settled _ _ _ q')) (Option.isSome_of_mem new) d1
    simp [g2] at q
  have old {B a' K} (q : m'.settled B a' = some K) : (B = W.toFixed ∧ a' = a ∧ K = H) ∨ m.settled B a' = some K := by
    by_cases c : B = W.toFixed
    · subst c
      by_cases c : a' = a
      · subst c; exact .inl ⟨rfl, rfl, Option.some.inj (q.symm.trans new)⟩
      · exact .inr (by simpa [m', update_of_ne c] using q)
    · exact .inr (by simpa [m', update_of_ne c] using q)
  choose u hu using fun k (q : k ∈ H) => asked_at z.good (g4 k q)
  have j := lead_mem g3
  obtain ⟨ρ, α, e1, e2, e3, -, -⟩ := z.block (hu _ j).1
  have blk (k) (q : k ∈ H) : (u k q).1.b = E.eval G.P.T α :=
    Option.some.inj ((z.good.chain.fixed (at'_data (hu k q).1).2.2.2.2).2.symm.trans e3)
  have no : ¬ t.1.opened (G.name W.toFixed a) := fun q => let ⟨_, d1, d2⟩ := z.flags.opened _ q; other d2 (Prod.ext d1 rfl)
  let v (k : Party) : Pads := if k ∈ H then G.worth m x k else 0
  let T (k : Party) : Pads := if k ∈ H then G.toward s.edge x (W.t.signers \ H) k else 0
  let f (k : Party) : Stream := if k ∈ W.t.signers \ H then back G.gs s.seals (.w (W.rid G.P) a k) (((W.x a).2 k).getD 0) else 0
  let who (k : Party) : Seed := (m.bound k W.toFixed).getD 0
  have hw (k) (q : k ∈ H) : m.bound k W.toFixed = some (who k) := by simp only [who, (at'_data (hu k q).1).2.2.2.1]; rfl
  obtain ⟨msg, ea⟩ : ∃ msg, (m.tries (lead H) W.toFixed a).asked = some (W, msg) :=
    let ⟨p, d, q⟩ := Option.map_eq_some_iff.1 (g4 _ j); ⟨p.2, d.trans (q ▸ rfl)⟩
  refine J.map (mid := fun a b t' => G.Inv m' a b t') ?_ fun _ _ _ q => .inr ⟨rfl, ⟨l, rfl⟩, q⟩
  simp only [codeL, codeR, waiting, imitating, Store.settle, padding_run, Pad.idealHost, z.tied.book, map_eq_pure_bind]
  erw [hon, ou]
  refine J.shift (Equiv.addLeft v) fun u' => ?_
  let y := update u' (lead H) (-∑ k ∈ H.erase (lead H), u' k)
  let π : Ideal E L := (m'.book, w.pads.2.1, update w.pads.2.2 W.t.c (update (w.pads.2.2 W.t.c) x y))
  refine J.left (a := (fun k => if k ∈ H then y k + T k else 0, π)) (G.U.same (G.U.seq (G.U.seq (G.U.ret u') (G.U.seq
    (G.U.each (v := T) fun k => G.U.ite (fun _ => G.U.same (left_toward w.pads x ..) (by rw [z.tied.edge])) fun _ => G.U.ret 0)
    (G.U.ret _))) (G.U.ret _)) (by simp only [merge_self]; rfl)) ?_
  refine J.left (G.U.each (v := v) fun k => G.U.ite (fun _ => run_worth (i := (W.t.c, k)) G.left_top
    (fun z _ => G.left_read z) m x (fun _ => at'_seat) fun _ => z.good.chain.seat) fun _ => G.U.ret 0) ?_
  refine J.right ((G.R t).each (v := T) fun k => (G.R t).ite (fun _ => right_toward ..) fun _ => (G.R t).ret 0) ?_
  refine J.right ((G.R t).each (v := f) fun k => (G.R t).ite (fun _ => run_behind (right_seal t) ..) fun _ => (G.R t).ret 0) ?_
  let body (k : Party) : Rounded := (((m.at' k W.toFixed a).map (·.2.1)).elim 0 s.body).2
  let X : Sums.Moment L := ⟨W.t.c, G.name W.toFixed a, ρ.2.2 + a / 7, W.t.signers, who, msg, (T (lead H) - ∑ k ∈ H.erase (lead H), (v + u') k).1,
    (W.x a).1 - ∑ k, (f k).2 - ∑ k ∈ H, body k + ∑ k ∈ H.erase (lead H), round14 ((v + u') k + T k).1⟩
  have fl : X.S \ t.1.deal.fallen X.c = H := by rw [z.flags.fallen]
  have law := law_moment (G := G) z.flags.stock (x := X) e2 (take_eq fun p q k d => by
      rcases List.mem_pair.1 q with rfl | rfl <;> exact unused z.good z.flags (hw k (fl ▸ d)) rfl no)
    ⟨no, fun q => by
      obtain ⟨B, a', r', d1, d2, d3⟩ := z.flags.used _ q
      obtain ⟨_, _, d⟩ := settled_at z.good d1
      obtain ⟨rfl, rfl⟩ := z.position (hu _ j).1 d e1 d2 d3
      simp [g2] at d1, z.flags.count ▸ g6, (z.good.slots.signer (hw _ j)).2,
      (z.good.slots.bound (hw _ j)).2 _ (List.mem_of_getElem? e3),
      fun k q => z.flags.held _ (bound_held z.good (Option.isSome_of_mem (hw k (fl ▸ q))))⟩
  rw [fl] at law
  have nonce : G.nonce X (E.eval G.P.T α) H =
      ∑ k ∈ H, (m.at' k W.toFixed a).elim 0 fun u => u.1.nonceV G.coins G.P (G.κ.2 (W.t.c, k)) := by
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    refine ⟨sum_congr rfl fun k q => ?_, sum_congr rfl fun k q => ?_⟩
    all_goals
      obtain ⟨d1, d2, d3, d4, -⟩ := at'_data (hu k q).1
      rw [(hu k q).1, Option.elim_some, At.nonceV, d1, d2, d3, blk k q, Option.some.inj (d4.symm.trans (hw k q))]
      funext i; simp only [noisy, Sums.Moment.wide, Sums.Moment.narrow, X]; rfl
  have hv : ((Common.image G.P.T.A (G.nonce X (E.eval G.P.T α) H), 0) : Pads) = ∑ k ∈ H, v k := by
    rw [nonce, image_sum, pads_sum]
    have one (k) (q : k ∈ H) : v k =
        (Common.image G.P.T.A ((m.at' k W.toFixed a).elim 0 fun u => u.1.nonceV G.coins G.P (G.κ.2 (W.t.c, k))), 0) := by
      simp only [v, if_pos q, worth, Memory.worthV, x, (hu k q).1]; rfl
    simp only [sum_congr rfl fun k q => congrArg (·.1) (one k q), sum_congr rfl fun k q => congrArg (·.2.1) (one k q),
      sum_congr rfl fun k q => congrArg (·.2.2.1) (one k q), sum_congr rfl fun k q => congrArg (·.2.2.2) (one k q)]
    simp [Prod.ext_iff]
  have hy : update (v + u') (lead H) ((Common.image G.P.T.A (G.nonce X (E.eval G.P.T α) H), 0) - ∑ k ∈ H.erase (lead H), (v + u') k) = v + y := by
    funext k
    by_cases c : k = lead H
    · subst c
      rw [update_self, hv, ← add_sum_erase _ _ j]
      simp only [y, update_self, Pi.add_apply, sum_add_distrib]; abel
    · simp only [y, update_of_ne c, Pi.add_apply]
  refine J.right (w' := _) ((G.below_law ..).trans (by erw [e1, ea]; exact law)) (.ret ?_)
  erw [hy]
  let val (g : Handle) (k : Party) : Stream := s.body g - (0, round14 ((v + y) k + T k).1)
  let e (k : Party) : Rounded := if k ∈ H then body k - round14 ((v + y) k + T k).1 else (f k).2
  have str : (fun g => if e : ∃ k ∈ H, (m.at' k W.toFixed a).map (·.2.1) = some g then some (w.body g - (0, round14 (v e.choose +
      if e.choose ∈ H then y e.choose + T e.choose else 0).1)) else w.stream g) = restream m W.toFixed a H val w.stream := by
    funext g; unfold restream; split_ifs with c q
    exacts [by simp only [val, z.tied.body, Pi.add_apply, add_assoc], absurd c.choose_spec.1 q, rfl]
  have keep (h v') (q : w.stream h = some v') : restream m W.toFixed a H val w.stream h = some v' := by
    unfold restream; split_ifs with c; swap; · exact q
    obtain ⟨k, -, c⟩ := c; obtain ⟨u, d, rfl⟩ := Option.map_eq_some_iff.1 c
    simpa [g2] using (z.sealed.w d).1.1 (Option.isSome_of_mem q)
  have mu : W.μ = digestV G.top G.P.T.pk msg := z.picks.mu ea
  suffices G.Inv m' { w with pads := π, stream := restream m W.toFixed a H val w.stream } _ _ by
    exact (congrArg (fun f => G.Inv m' { w with pads := π, stream := f } _ _) str).mpr this
  refine ⟨g', z.sealed.settle z.good g2, { z.tied with
    stream := by rw [z.tied.stream]; rfl, book := rfl, share := z.tied.share.step st mk, inner := fun c y' k q q' => ?_ },
    z.blocks.grows r fun h q => .inl ⟨_, h, q⟩, ⟨fun {B a' K} q => ?_, fun q => ?_, z.picks.mu⟩, ?_⟩
  · show update s.inner x _ y' k = _ + update w.pads.2.2 W.t.c _ c y' k
    by_cases d : c = W.t.c
    swap
    · rw [off d] at q q'
      rw [update_of_ne d, update_of_ne fun e : y' = x => d ((z.good.pads.home c y' (z.good.pads.seen q)).symm.trans (e ▸ rfl))]
      exact z.tied.worth z.good r c y' k q q'
    subst d
    rw [update_self]
    by_cases c : y' = x
    · subst c
      have : k ∈ H := by rwa [bk, Book.all_sent, if_pos rfl, hon] at q
      simp only [update_self, Pi.add_apply, v, if_pos this]; rfl
    · rw [bk, Book.all_sent, if_neg c] at q
      simp only [update_of_ne c]
      exact z.tied.worth z.good r _ y' k q (sdiff_subset_sdiff Subset.rfl ((r.book _).out _ (z.good.pads.seen q)) q')
  · rcases old q with ⟨rfl, rfl, rfl⟩ | q
    swap
    · obtain ⟨V, X', α', e', d⟩ := z.picks.fix q
      exact ⟨V, X', α', e', by
        dsimp only; rw [update_of_ne (other (Option.isSome_of_mem q))]
        exact d.grows z.good r (fun _ _ _ _ => id) keep fun _ _ _ => .inl⟩
    refine ⟨W, X, α, e, g4, fun k q u' d => ?_, fun k q => ?_, ?_, rfl, rfl, hw, e3, fun k o p d => ?_, rfl⟩
    · have d : m.at' k W.toFixed a' = some u' := d
      exact ⟨_, (restream_at z.good d).trans (if_pos ⟨rfl, rfl, q⟩), by simp only [val, e, if_pos q, body, d]; rfl⟩
    · have mk' : k ∈ (m.book W.t.c).marked := by_contra fun c => (mem_sdiff.1 q).2 (mem_sdiff.2 ⟨(mem_sdiff.1 q).1, c⟩)
      refine ⟨mk _ ▸ mk', _, ⟨fun c => ?_, rfl⟩, by simp only [e, if_neg (mem_sdiff.1 q).2, f, if_pos q, z.tied.seals]⟩
      rcases z.sealed.waits c with ⟨_, _, _, _, -, -, -, d, -⟩ | ⟨k', B, a'', u, d1, d2, d3, -⟩
      · cases d
      · cases (Up.Stem.w.inj d3).2.2
        cases z.good.slots.rids nb (at'_bound (hu _ j).1) (at'_bound d1) (Up.Stem.w.inj d3).1
        exact d2 (((Classical.em (m.falling = some (W.t.c, k))).elim (g5 _) (z.good.seals.bare (W.t.c, k) mk')).2 _ _ _ d1 rfl)
    · dsimp only
      rw [update_self, kept, ← mu, nonce, Prod.fst_sum, modq_sum, ← nonce]
      refine congrArg₂ Option.map (funext fun p => congrArg _ (sum_congr rfl fun k q => ?_)) (congrArg _ ?_)
      · show _ = G.first m _ _ _
        rw [first, (hu k q).1]; rfl
      have a1 : Common.image G.P.T.A (G.nonce X (E.eval G.P.T α) H) + X.uo = ((v + y) (lead H) + T (lead H)).1 := by
        rw [← hy, update_self]; simp only [X, Prod.fst_add, Prod.fst_sub]; abel
      have a2 : ∑ k ∈ W.t.signers, e k = ∑ k, (f k).2 + (∑ k ∈ H, body k - ∑ k ∈ H, round14 ((v + y) k + T k).1) := by
        rw [← sum_sdiff (sdiff_subset : H ⊆ _), ← sum_sub_distrib, ← sum_subset (subset_univ (W.t.signers \ H)) fun k _ q => by simp only [f, if_neg q]; rfl]
        exact congrArg₂ _ (sum_congr rfl fun k q => if_neg (mem_sdiff.1 q).2) (sum_congr rfl fun k q => if_pos q)
      have a3 : ∑ k ∈ H.erase (lead H), round14 ((v + y) k + T k).1 = ∑ k ∈ H.erase (lead H), round14 ((v + u') k + T k).1 :=
        sum_congr rfl fun k q => by rw [Pi.add_apply, Pi.add_apply, show y k = u' k from update_of_ne (ne_of_mem_erase q) ..]
      rw [a1, a2, ← add_sum_erase H (fun k => round14 ((v + y) k + T k).1) j, a3]
      exact rounded _ _ _ _ _
    · simpa [g2] using z.picks.steered (Option.isSome_of_mem d)
  · have := z.picks.steered q
    revert this; cases d : m.settled _ _ <;> simp only [Option.getD_none, notMem_empty, false_imp_iff, Option.getD_some]
    rw [r.settled _ _ _ d]; exact id
  · have f' := z.flags
    have cl {c y} (q : Closed m c y) : Closed m' c y := q.grows r
    have up {B a'} (q : (m.settled B a').isSome) : (m'.settled B a').isSome :=
      let ⟨_, q⟩ := Option.isSome_iff_exists.1 q; Option.isSome_of_mem (r.settled _ _ _ q)
    refine ⟨congrArg (· + 1) f'.count, List.forall_mem_cons.2 ⟨⟨_, a, ρ, Option.isSome_of_mem new, e1, rfl⟩, fun p q =>
      let ⟨B, a', r', d1, d2⟩ := f'.used p q; ⟨B, a', r', up d1, d2⟩⟩, fun τ q => ?_,
      fun τ q => (f'.told τ q).imp fun _ d => ⟨d.1, d.2.1, cl d.2.2⟩, fun τ q => (f'.locked τ q).imp fun _ d => ⟨d.1, d.2.1, cl d.2.2⟩,
      fun τ K q => (f'.sealed τ K q).imp fun y d => ⟨d.1, d.2.1, cl d.2.2.1, fun k c =>
        d.2.2.2 k (sdiff_subset_sdiff Subset.rfl ((r.book _).out y d.2.2.1.1) c)⟩, fun c y d q => f'.closed c y d ?_, fun p q => ?_,
      mu ▸ List.cons_subset_cons _ f'.mus, f'.freed, fun c => (f'.fallen c).trans (mk c).symm, f'.deal, f'.stock, f'.held⟩
    · by_cases c : τ = G.name W.toFixed a
      · subst c; exact ⟨_, rfl, Option.isSome_of_mem new⟩
      · exact (f'.opened τ (by simpa [X, update_of_ne c] using q)).imp fun _ d => ⟨d.1, up d.2⟩
    · by_cases e : c = W.t.c
      swap; · rwa [Closed, off e] at q
      subst e
      have c : y ≠ x := by rintro rfl; cases d
      rw [Closed, bk] at q
      obtain ⟨q1, q2⟩ := q
      rw [Book.all_sent, if_neg c, Book.honest, Book.all_out, Book.touch_out, if_neg fun d => c d.1] at q2
      exact ⟨((Book.all_seen ..).1 q1).resolve_left c, q2⟩
    · rcases List.mem_append.1 q with q | q
      · refine listed (p := fun p => ∃ B, m.bound p.j B = some p.string ∧ Given _ (G.name B p.x.attempt) p.u) (fun g d k c => ?_) p q
        rcases List.mem_pair.1 d with rfl | rfl <;> exact ⟨_, hw k c, update_self ..⟩
      · exact (f'.taken p q).imp fun B d => ⟨d.1, by
          refine given_mono (t := t.1) ?_ ?_ ?_ ?_ d.2; exacts [fun _ => opened_at, fun _ => id, fun _ => id, fun _ => id]⟩
end Graupel.Reshare.Moves.Wide.Scene
