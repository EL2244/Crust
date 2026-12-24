import Common.Tools.Ring
import Graupel.Resets.Proof.JoinCoins
/-! # The join under copies: w is fixed -/
noncomputable section
namespace Graupel.Resets.Wide.Scene
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law streamsV steerV digestV run_nonce run_behind)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide.Scene (Low Tossed law_moment take_eq lead_mem listed given_mono opened_at rounded noisy)
variable {E : Evaluator} {G : Scene E} {m : Memory E} {w : Left E} {s : Store E} {t : Low}

/-- The streams from which the block of attempt a came. -/
theorem Inv.block (z : G.Inv m w s t) {k B a u} (born : B ∈ m.born) (e : m.at' k B a = some u) : ∃ r α, s.tossed (B.t, B.L) = some r ∧
    t.1.blocks[r.2.2 + a / 7]? = some α ∧ B.blocks[a.val / 7]? = some (E.eval G.P.T α) ∧ a.val / 7 ≤ B.t.extra := by
  obtain ⟨-, -, -, -, _, f⟩ := at'_data e
  obtain ⟨r, r1, r2, r3⟩ := z.blocks.valid B born
  have l := (List.getElem?_eq_some_iff.1 (z.good.chain.fixed f).2).1
  rw [r3, List.length_ofFn] at l
  have l8 : a.val / 7 < 8 := by omega
  refine ⟨r, _, r1, (z.blocks.rows r1).2 ⟨_, l8⟩ (Nat.lt_succ_iff.1 l), ?_, Nat.lt_succ_iff.1 l⟩
  rw [r3, List.getElem?_ofFn, dif_pos l, r2]; rfl
/-- A position in the blocks below belongs to one attempt of one batch. -/
theorem Inv.position (z : G.Inv m w s t) {k B a u k' B' a' u' r r'} (born : B ∈ m.born) (born' : B' ∈ m.born)
    (e : m.at' k B a = some u) (e' : m.at' k' B' a' = some u') (d : s.tossed (B.t, B.L) = some r) (d' : s.tossed (B'.t, B'.L) = some r')
    (q : (r.2.2 + a.val / 7, Attempt.position a) = (r'.2.2 + a'.val / 7, Attempt.position a')) : B = B' ∧ a = a' := by
  obtain ⟨_, -, -, -, -, l⟩ := z.block born e; obtain ⟨_, -, -, -, -, l'⟩ := z.block born' e'
  obtain ⟨q1, q2⟩ := Prod.mk.inj q
  have same : (B.t, B.L) = (B'.t, B'.L) := (z.blocks.apart d d').elim id fun c => by dsimp only at c; omega
  cases d.symm.trans (same ▸ d')
  obtain ⟨_, r1, r2, r3⟩ := z.blocks.valid B born; obtain ⟨_, r1', r2', r3'⟩ := z.blocks.valid B' born'
  cases d.symm.trans r1; cases d'.symm.trans r1'
  have p := congrArg Fin.val q2
  refine ⟨?_, Fin.ext (by simp only [Attempt.position, Fin.val_ofNat] at p; omega)⟩
  obtain ⟨t, L, c, b⟩ := B; obtain ⟨t', L', c', b'⟩ := B'
  cases same; dsimp only at r2 r2' r3 r3'; subst r2 r2'; rw [r3, r3']
theorem settled_born (g : Good G.P m) {B a} (h : (m.settled (B, a)).isSome) : B ∈ m.born ∧ ∃ k u, m.at' k B a = some u := by
  obtain ⟨W, d⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨-, -, b, ⟨k, l⟩, -⟩ := g.pads.settled d
  exact ⟨b, k, (g.settled_at d l).imp fun _ => And.left⟩
theorem at_bound {k B a u} (e : m.at' k B a = some u) : (m.bound (k, B)).isSome :=
  let ⟨_, _, _, ⟨_, d⟩, _⟩ := at'_data e; Option.isSome_of_mem d
/-- A signer has no pad with itself. -/
theorem settle_lone {Z V M : Type} {R : Z → Type} [AddCommGroup V] (r : Runs R) (read : M × Party × Party → Prog Z R V) (n j) :
    r.run (Up.among read n (insert j ∅) j) 0 :=
  r.same (r.map _ (r.each (v := 0) fun k => by rw [if_neg (by simp)]; exact r.ret 0)) (by simp [Up.signed])

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem goal_settle (W a) : G.Goal (.settle W a) := fun m w s t l z => by
  simp only [Code.serve]
  refine J.ite Iff.rfl (fun g => J.ite Iff.rfl (fun g' => ?_) fun _ => z.spoiled _) fun _ => z.no _
  obtain ⟨g1, g3, g4, -⟩ := g; obtain ⟨g2, born, g6, g7⟩ := g'
  have st := Step.settle (P := G.P) g1 g3 g4 g2 born g6 g7
  have r := z.good.grows st; have g' := z.good.step st; have sh := z.shows.step z.good st
  set H := G.P.honest W.t.signers with hH
  set x : Input E := .w W.toFixed a
  set m' : Memory E := { m with
    settled := update m.settled (W.toFixed, a) (some W), count := m.count + 1
    book := m.book.all (Falls.Wide.Input.name G.P.toSetting) G.P.among x, mus := W.μ :: m.mus }
  have new : m'.settled (W.toFixed, a) = some W := update_self (W.toFixed, a) _ m.settled
  have seen : x ∈ m'.book.seen := (Book.all_seen ..).2 (.inl rfl)
  have ou : (m.book.touch (Falls.Wide.Input.name G.P.toSetting) G.P.among x).out x = ∅ := by
    rw [Book.touch_out, z.good.pads.marked, z.good.pads.out, empty_inter, ite_self]
  have hon : (m.book.touch (Falls.Wide.Input.name G.P.toSetting) G.P.among x).honest G.P.among x = H := by
    rw [Book.honest, ou, sdiff_empty]; rfl
  have old {B a' V} (q : m'.settled (B, a') = some V) : (B = W.toFixed ∧ a' = a ∧ V = W) ∨ m.settled (B, a') = some V :=
    (upd_cases (f := m.settled) q).imp (fun c => ⟨(Prod.mk.inj c.1).1, (Prod.mk.inj c.1).2, c.2⟩) (·.2)
  choose u hu using fun k (q : k ∈ H) => ((z.good.chain.asked (g4 k q)).2.2 a g1).2
  have j := lead_mem g3
  have other {B a'} (q : (m.settled (B, a')).isSome) : G.name B a' ≠ G.name W.toFixed a := fun d => by
    obtain ⟨d1, rfl⟩ := Prod.mk.inj d
    obtain ⟨-, _, _, e⟩ := settled_born z.good q
    cases z.good.slots.rid (at_bound e) (at_bound (hu _ j).1) d1
    simp [g2] at q
  obtain ⟨ρ, α, e1, e2, e3, -⟩ := z.block born (hu _ j).1
  have blk (k) (q : k ∈ H) : (u k q).1.b = E.eval G.P.T α :=
    let ⟨_, _, _, _, _, d⟩ := at'_data (hu k q).1; Option.some.inj ((z.good.chain.fixed d).2.symm.trans e3)
  have no : ¬ t.1.opened (G.name W.toFixed a) := fun q => let ⟨_, d1, d2⟩ := z.flags.opened _ q; other d2 (Prod.ext d1 rfl)
  let Y (k : Party) : Vec 6 Fq := if k ∈ H then (m.at' k W.toFixed a).elim 0 fun u =>
    Common.image G.P.T.A (u.1.nonceV G.coins G.P.toSetting (G.κ.2 k)) else 0
  let v (k : Party) : Pads := (Y k, 0)
  let T (k : Party) : Pads := G.P.toward x k
  let f (k : Party) : Stream := if k ∈ W.t.signers \ H then back G.gs s.seals (.w (W.rid G.P) a k) (((W.x a).2 k).getD 0) else 0
  let who (k : Party) : Seed := (m.bound (k, W.toFixed)).elim 0 (·.1)
  have str (k) (q : k ∈ H) : (u k q).1.s = who k := by
    obtain ⟨-, -, -, ⟨_, d⟩, -⟩ := at'_data (hu k q).1; simp only [who, d]; rfl
  have hw (k) (q : k ∈ H) : ∃ n, m.bound (k, W.toFixed) = some (who k, n) := str k q ▸ (at'_data (hu k q).1).2.2.2.1
  obtain ⟨msg, ea⟩ := Option.isSome_iff_exists.1 (g4 _ j)
  refine J.map (mid := fun a b t' => G.Inv m' a b t') ?_ fun _ _ _ q => .inr ⟨rfl, ⟨l, rfl⟩, q⟩
  simp only [codeL, codeR, waiting, imitating, Store.settle, padding, Pad.idealHost, z.tied.book, map_eq_pure_bind, pure_bind]
  erw [hon, ou]
  refine J.shift (Equiv.addLeft v) fun u' => ?_
  refine J.left (G.L.seq (G.L.seq (G.L.ret u') (G.L.seq (G.L.each (v := 0) fun k => by
    split_ifs; exacts [settle_lone .., G.L.ret 0]) (G.L.ret _))) (G.L.ret _)) ?_
  refine J.left (G.L.each (v := Y) fun k => G.L.ite (fun _ => by
    cases m.at' k W.toFixed a; exacts [G.L.ret _, G.L.map _ (run_nonce (fun z _ => G.left_read z) rfl)]) fun _ => G.L.ret 0) ?_
  refine J.right ((G.R t).each (v := f) fun k => (G.R t).ite (fun _ => run_behind (right_seal t) ..) fun _ => (G.R t).ret 0) ?_
  let y := update u' (lead H) (-∑ k ∈ H.erase (lead H), u' k)
  let body (k : Party) : Rounded := (((m.at' k W.toFixed a).map (·.2.1)).elim 0 s.body).2
  let X : Sums.Moment := ⟨G.name W.toFixed a, ρ.2.2 + a / 7, W.t.signers, who, msg, (T (lead H) - ∑ k ∈ H.erase (lead H), (v + u') k).1,
    (W.x a).1 - ∑ k, (f k).2 - ∑ k ∈ H, body k + ∑ k ∈ H.erase (lead H), round14 ((v + u') k + T k).1⟩
  have fl : X.S \ t.1.fallen = H := by rw [z.flags.fallen]; rfl
  have law := law_moment (G := G.toScene) (l := t.2) (x := X) e2 (take_eq fun p q k d => by
      rcases List.mem_pair.1 q with rfl | rfl <;> exact unused g' r z.flags seen rfl no)
    ⟨no, fun q => by
      obtain ⟨B, a', r', d1, d2, d3⟩ := z.flags.used _ q
      obtain ⟨b, _, _, d⟩ := settled_born z.good d1
      obtain ⟨rfl, rfl⟩ := z.position born b (hu _ j).1 d e1 d2 d3
      simp [g2] at d1, z.flags.count ▸ g6, (z.good.signer (hw _ j).choose_spec).2,
      (z.good.slots.bound (hw _ j).choose_spec).2 _ (List.mem_of_getElem? e3)⟩
  rw [fl] at law
  have nonce : G.nonce X (E.eval G.P.T α) H =
      ∑ k ∈ H, (m.at' k W.toFixed a).elim 0 fun u => u.1.nonceV G.coins G.P.toSetting (G.κ.2 k) := by
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    refine ⟨sum_congr rfl fun k q => ?_, sum_congr rfl fun k q => ?_⟩
    all_goals
      obtain ⟨d1, d2, d3, -⟩ := at'_data (hu k q).1
      rw [(hu k q).1, Option.elim_some, Falls.Wide.At.nonceV, d1, d2, d3, blk k q, str k q]
      funext i; simp only [noisy, Sums.Moment.wide, Sums.Moment.narrow, X]; rfl
  have hv : ((Common.image G.P.T.A (G.nonce X (E.eval G.P.T α) H), 0) : Pads) = ∑ k ∈ H, v k := by
    refine Prod.ext ?_ (by rw [Prod.snd_sum]; exact (sum_eq_zero fun _ _ => rfl).symm)
    rw [nonce, image_sum, Prod.fst_sum]
    exact sum_congr rfl fun k q => by simp only [v, Y, if_pos q, (hu k q).1]; rfl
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
  have keep (h v') (q : w.stream h = some v') : restream m W.toFixed a H val w.stream h = some v' := by
    unfold restream; split_ifs with c; swap; · exact q
    obtain ⟨k, -, c⟩ := c; obtain ⟨u, d, rfl⟩ := Option.map_eq_some_iff.1 c
    simpa [g2] using (z.sealed.w d).1.1 (Option.isSome_of_mem q)
  have mu : W.μ = digestV G.top G.P.T.pk msg := z.picks.mu ea
  suffices G.Inv m' { w with
      pads := ((Pad.Call.all x).step (pads G.P) m.book, w.pads.2.1, update w.pads.2.2 x y), stream := restream m W.toFixed a H val w.stream } _ _ by
    refine (congrArg (fun f => G.Inv m' { w with
      pads := ((Pad.Call.all x).step (pads G.P) m.book, w.pads.2.1, update w.pads.2.2 x y), stream := f } _ _) (?_ : _ = _)).mpr this
    funext g; unfold restream; split_ifs with c
    swap; · rfl
    simp only [val, v, T, z.tied.body, Pi.add_apply, Pi.zero_apply, add_zero, Prod.fst_add, add_assoc]
    erw [if_pos c.choose_spec.1]; rfl
  refine ⟨g', sh, z.sealed.settle z.good g2, { z.tied with stream := by rw [z.tied.stream]; rfl, book := rfl, inner := fun y' nw k q => ?_ },
    z.blocks.grows r fun _ => .inl, ⟨fun {B a' V} q => ?_, fun q => r.settled.isSome (z.picks.steered q), z.picks.mu⟩, ?_⟩
  · have c : y' ≠ x := by rintro rfl; exact nw rfl
    rw [Book.all_sent, if_neg c] at q
    show s.inner y' k = _ + update w.pads.2.2 x _ y' k
    rw [update_of_ne c]
    exact z.tied.worth z.good r y' nw k q
  · rcases old q with ⟨rfl, rfl, rfl⟩ | q
    swap
    · obtain ⟨X', α', e', d⟩ := z.picks.fix q
      exact ⟨X', α', e', by
        dsimp only; rw [update_of_ne (other (Option.isSome_of_mem q))]
        exact d.grows z.good r q (fun _ _ _ _ => id) keep fun _ _ _ => .inl⟩
    refine ⟨X, α, e, fun k (q : k ∈ H) u' d => ?_, fun k (q : k ∈ V.t.signers \ H) => ?_, ?_, rfl, rfl, hw, e3, fun k o p d => ?_⟩
    · have d : m.at' k V.toFixed a' = some u' := d
      exact ⟨_, (restream_at z.good d).trans (if_pos ⟨rfl, rfl, q⟩), by simp only [val, e, if_pos q, body, d]; rfl⟩
    · refine ⟨_, ⟨fun c => ?_, rfl⟩, by simp only [e, if_neg (mem_sdiff.1 q).2, f, if_pos q, z.tied.seals]⟩
      rcases z.sealed.waits c with ⟨_, _, _, -, -, -, d, -⟩ | ⟨k', B, a'', u, d1, -, d3, -⟩
      · cases d
      · cases (Up.Stem.w.inj d3).2.2
        exact (mem_sdiff.1 (z.good.at_honest d1)).2 (corrupt q)
    · dsimp only
      rw [update_self, Falls.Wide.Scene.kept, ← mu, nonce, Prod.fst_sum, modq_sum, ← nonce]
      refine congrArg₂ Option.map (funext fun p => congrArg _ (sum_congr rfl fun k q => ?_)) (congrArg _ ?_)
      · show _ = G.first m _ _ _
        rw [first, (hu k q).1]; rfl
      have a1 : Common.image G.P.T.A (G.nonce X (E.eval G.P.T α) H) + X.uo = ((v + y) (lead H) + T (lead H)).1 := by
        rw [← hy, update_self]; simp only [X, Prod.fst_add, Prod.fst_sub]; abel
      have a2 : ∑ k ∈ V.t.signers, e k = ∑ k, (f k).2 + (∑ k ∈ H, body k - ∑ k ∈ H, round14 ((v + y) k + T k).1) := by
        rw [← sum_sdiff (sdiff_subset : H ⊆ _), ← sum_sub_distrib,
          ← sum_subset (subset_univ (V.t.signers \ H)) fun k _ q => by simp only [f, if_neg q]; rfl]
        exact congrArg₂ _ (sum_congr rfl fun k q => if_neg (mem_sdiff.1 q).2) (sum_congr rfl fun k q => if_pos q)
      have a3 : ∑ k ∈ H.erase (lead H), round14 ((v + y) k + T k).1 = ∑ k ∈ H.erase (lead H), round14 ((v + u') k + T k).1 :=
        sum_congr rfl fun k q => by rw [Pi.add_apply, Pi.add_apply, show y k = u' k from update_of_ne (ne_of_mem_erase q) ..]
      rw [a1, a2, ← add_sum_erase H (fun k => round14 ((v + y) k + T k).1) j, a3]
      exact rounded _ _ _ _ _
    · simpa [g2] using z.picks.steered (Option.isSome_of_mem d)
  · have f' := z.flags
    have cl {y} (q : m.Closed G.P y) : m'.Closed G.P y := closed_grows q r
    have up {p} (q : (m.settled p).isSome) : (m'.settled p).isSome := r.settled.isSome q
    refine ⟨congrArg (· + 1) f'.count, List.forall_mem_cons.2 ⟨⟨_, a, ρ, Option.isSome_of_mem new, e1, rfl⟩, fun p q =>
      let ⟨B, a', r', d1, d2⟩ := f'.used p q; ⟨B, a', r', up d1, d2⟩⟩, fun τ q => ?_,
      fun τ q => (f'.told τ q).imp fun _ d => ⟨d.1, d.2.1, cl d.2.2⟩, fun τ q => (f'.locked τ q).imp fun _ d => ⟨d.1, d.2.1, cl d.2.2⟩,
      fun τ K q => let ⟨V, o, v', a', ct, d1, d2, d3⟩ := f'.sealed τ K q; ⟨V, o, v', a', ct, d1, cl d2, d3⟩,
      fun y d q => f'.closed y d ?_, fun p q => ?_, mu ▸ List.cons_subset_cons _ f'.mus, f'.freed, f'.fallen⟩
    · by_cases c : τ = G.name W.toFixed a
      · subst c; exact ⟨_, rfl, Option.isSome_of_mem new⟩
      · exact (f'.opened τ (by simpa [X, update_of_ne c] using q)).imp fun _ d => ⟨d.1, up d.2⟩
    · have c : y ≠ x := by rintro rfl; cases d
      obtain ⟨q1, q2⟩ := q
      rw [Book.all_sent, if_neg c] at q2
      exact ⟨((Book.all_seen ..).1 q1).resolve_left c, q2⟩
    · rcases List.mem_append.1 q with q | q
      · refine listed (p := fun p => ∃ x ∈ m'.book.seen, x.name G.P = (kind p.u, p.x) ∧
          Falls.Wide.Scene.Given _ (G.name x.batch x.attempt) p.u) (fun g d k c => ?_) p q
        rcases List.mem_pair.1 d with rfl | rfl <;> exact ⟨x, seen, rfl, update_self ..⟩
      · exact (f'.taken p q).imp fun B d => ⟨r.book.seen d.1, d.2.1, by
          refine given_mono (t := t.1) ?_ ?_ ?_ ?_ d.2.2; exacts [fun _ => opened_at, fun _ => id, fun _ => id, fun _ => id]⟩
end Graupel.Resets.Wide.Scene
