import Graupel.Adaptive.Whole.Proof.MirrorFall
import Graupel.Adaptive.Whole.Proof.MirrorOuter
/-! # The verdicts of both sides -/
noncomputable section
namespace Graupel.Falls.Mirror.World
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Memory Content Fixed)
variable {E : Evaluator} {G : World E} {m : Memory E} {γ : Gate.Record} {s : Real G.F G.T G.N} {h : Holding G.F G.T G.N}

theorem honest_iff (w : G.Log') (x c) : (Adaptive.model G.F G.T G.N).Honest w x c ↔ ¬ w.Corrupt c :=
  ⟨fun a b => a.2 ⟨c, rfl, b, fun e => e.1⟩, fun a => ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, b, _⟩ => a (by cases e; exact b)⟩⟩
theorem Began.started {w : G.Log'} {j r W msg} (b : G.Began w j r W msg) :
    w.Started j r (.sign (G.request W msg)) ∧ w.Noted j r (.release (W.view G.P)) :=
  let ⟨_, _, e⟩ := b; ⟨⟨_, _, e⟩, _, _, _, e, List.mem_singleton_self _⟩
/-- If all honest signers of a view took part in its request, with the μ of the message, then the message is signed. -/
theorem Rel.signed (r : G.Rel s h m γ) {msg : Bytes} (W : Content E) (same : G.D.mu G.P.T.pk msg = W.μ)
    (lone : G.D.mu G.P.T.pk msg ∉ (others G.F G.T G.N h.log msg).map (G.D.mu G.P.T.pk)) {did : Party → Request types → Prop}
    (one : ∃ j a, took m j W.toFixed a = some W)
    (all : ∀ k ∈ W.t.signers \ m.book.marked, ∃ a z, (m.tries k W.toFixed a).asked = some (W, z) ∧ did k (G.request W z)) :
    (Adaptive.model G.F G.T G.N).Trivial h.log did true ⟨G.P.T.pk, committee G.T G.N⟩ msg 4 := by
  have took (k) (u : k ∈ W.t.signers) (v : ¬ h.log.Corrupt k) : did k (G.request W msg) := by
    obtain ⟨a, z, e, d⟩ := all k (mem_sdiff.2 ⟨u, fun c => v ((r.marked k).1 c)⟩)
    obtain ⟨-, n, _, _, b⟩ := r.logged.asked _ _ _ _ e
    by_cases c : z = msg
    · exact c ▸ d
    · exact (lone (List.mem_map.2 ⟨z, List.mem_filterMap.2 ⟨_, b, if_neg c⟩, (r.low.asked _ _ _ _ e).2.1.symm.trans same.symm⟩)).elim
  obtain ⟨j, a, e⟩ := one
  obtain ⟨-, -, -, -, -, n, u, -⟩ := r.low.took e
  obtain ⟨u, u'⟩ := Option.isSome_iff_exists.1 u
  obtain ⟨⟨y, y1, y2⟩, -⟩ := r.low.good.slots.bound (Wide.at'_data u').2.2.2.1
  have inside := (r.low.tasks _ (r.low.good.slots.fit y1).2.2.2).2
  rw [← (r.low.good.slots.toss y1 y2).1] at inside
  refine ⟨G.request W msg, ⟨rfl, rfl⟩, n.trans (card_le_card fun k v => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, inside k v⟩, ?_⟩),
    fun c v w => took c v ((honest_iff ..).1 w), fun _ c _ ⟨_, i, q, run, st, x, o, l, ev, nt⟩ => ⟨?_, nofun⟩⟩
  · by_cases c : h.log.Corrupt k
    exacts [.inr fun w => (honest_iff ..).1 w c, .inl (took k v c)]
  · cases q
    obtain ⟨p, -, rfl, v, -⟩ := r.logged.noted _ _ _ _ _ ev _ nt
    cases r.logged.once _ _ _ _ st ⟨_, _, ev⟩
    exact v
/-- The μ of a message that does not count as signed is on no list below. -/
theorem Rel.unlisted (r : G.Rel s h m γ) {f : Forgery types} (org : f.origin = ⟨G.P.T.pk, committee G.T G.N⟩) (new : New G.F G.T G.N G.rel s f)
    (lone : G.D.mu G.P.T.pk f.msg ∉ (others G.F G.T G.N h.log f.msg).map (G.D.mu G.P.T.pk)) :
    G.D.mu G.P.T.pk f.msg ∉ if G.rel then m.freed else m.mus := by
  unfold New at new
  rw [r.log] at new
  split_ifs at new ⊢ <;> intro u
  · obtain ⟨W, o, v', a, ct, hv, l', e, seen, hl, all⟩ := r.low.freed _ u
    obtain ⟨-, -, -, n⟩ := origin r.low.good seen
    have data (k) (hk : k ∈ W.t.signers \ m.book.marked) : ∃ y ∈ m.live k W.toFixed a, Wide.frees G.P G.κ y l' ∧
        (m.tries k W.toFixed a).closed = some (v', l') ∧ y.onLock G.P v' l' = .lock W o v' a ct hv := by
      obtain ⟨sent, y, live, fr⟩ := all k hk
      have := (r.low.good.pads.sent _ k sent)
      rw [Memory.Sent, if_neg nofun] at this
      have i : m.input G.P k W.toFixed a .lock = _ := this.1
      simp only [Memory.input, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at i
      obtain ⟨y', l1, v, c, q⟩ := i
      cases l1.symm.trans live
      have v1 : v.1 = v' := (Wide.Input.lock.inj q).2.2.1
      have v2 : v.2 = l' := Option.some.inj ((r.low.good.chain.closed c).2.symm.trans (v1 ▸ hl))
      exact ⟨_, live, fr, by rw [c, ← v1, ← v2], by rw [← q, v1, v2]⟩
    have pick (k) (hk : k ∈ W.t.signers \ m.book.marked) {y} (live : m.live k W.toFixed a = some y) (q : y.onLock G.P v' l' = .lock W o v' a ct hv) :
        y.W = W ∧ y.o = o ∧ y.a = a ∧ some y.pick = G.D.steer G.P W.μ ((W.x a).1 - ∑ j ∈ W.t.signers,
          ((G.D.passes (.w (W.rid G.P) a j) (((W.x a).2 j).getD 0) ((o a j).getD 0)).getD 0).2) := by
      obtain ⟨q1, q2, -, q3, -⟩ := Wide.Input.lock.inj q
      obtain ⟨-, -, -, -, -, -, t, st⟩ := r.low.good.chain.live live
      obtain ⟨w, e1, z, e2⟩ := r.low.picked _ _ _ _ st
      obtain rfl : w.1 = W := by rw [Option.mem_def.1 e1] at t; exact (Option.some.inj t).trans q1
      rw [q2] at e2
      unfold Data.steered at e2
      dsimp only at e2
      split_ifs at e2
      exact ⟨q1, q2, q3, (Option.some.inj e2).symm⟩
    obtain ⟨k₀, hk₀⟩ := r.low.honest n
    obtain ⟨y₀, live₀, -, -, q₀⟩ := data k₀ hk₀
    obtain ⟨p1, -, -, p4⟩ := pick k₀ hk₀ live₀ q₀
    refine new (W.view G.P, o, v') ((Wide.Input.lock W o v' a ct hv).context G.P, (Wide.Input.response W o v' a
      (G.P.T.ctResponse y₀.pick.2)).context G.P) _ (org ▸ .first) (r.signed W e lone ⟨k₀, a, p1 ▸ (r.low.good.chain.live live₀).2.2.2.2.2.2.1⟩
      fun k hk => ?_)
    obtain ⟨y, live, fr, c, q⟩ := data k hk
    obtain ⟨u1, u2, u3, u4⟩ := pick k hk live q
    obtain ⟨run, z, e1, e2, e3, e4, e5⟩ := r.logged.closed _ _ _ _ c y live
    have e6 := e5 fr
    rw [q, Wide.Live.onResponse, u1, u2, u3, Option.some.inj (u4.trans p4.symm)] at e6
    rw [u1] at e1 e2; rw [u2] at e3
    exact ⟨a, z, e1, ⟨⟨a, Option.isSome_of_mem hl⟩, run, _, _, e2.started.1, e2.started.2, e3.choose_spec, e4.choose_spec⟩, run, e2.started.1, e6⟩
  · obtain ⟨W, a, H, e, q, all⟩ := r.low.mus _ u
    obtain ⟨-, -, sub, ⟨k, hk⟩, -⟩ := r.low.good.pads.settled e
    refine new (W.view G.P) _ (org ▸ .first) (r.signed W q lone ⟨k, a, all k hk⟩ fun k hk => ?_)
    obtain ⟨⟨W', z⟩, t, rfl⟩ := Option.map_eq_some_iff.1 (all k (sub hk))
    obtain ⟨-, n, b⟩ := r.logged.asked _ _ _ _ t
    exact ⟨a, z, t, k, rfl, n, b.started⟩
/-- The verdict of the real game gives the verdict below. -/
theorem Rel.last (r : G.Rel s h m γ) (f : Forgery types) :
    fixed G.D.query (Mirror.last G.F G.T G.N G.rel f s) true ≤ rightEnd G.F G.T G.N G.rel G.D G.κ f (h, m, γ) := by
  let ok (k : PK) := eval (fun x => G.D.H x) (verify (call (R := fun _ : Bytes => Out)) k f.msg f.sig)
  have pk : s.g.log.pub.pk = G.P.T.pk := by rw [r.log, r.pub]
  obtain ⟨n1, n2, -⟩ := mapM_mu G.F G.T G.N G.D.query s.g.log (others G.F G.T G.N s.g.log f.msg)
  have left : fixed G.D.query (Mirror.last G.F G.T G.N G.rel f s) = .pure (decide
      ((((ok f.origin.key ∧ weight f.sig.h ≤ 55) ∧ (Adaptive.model G.F G.T G.N).Protects s.g.log true f.origin) ∧ New G.F G.T G.N G.rel s f) ∧
        Apart G.F s.hashed ∧ s.strings.Nodup ∧ G.D.mu G.P.T.pk f.msg ∉ (others G.F G.T G.N s.g.log f.msg).map (G.D.mu G.P.T.pk))) := by
    have nd : NoDraw (Mirror.last G.F G.T G.N G.rel f s) := fun _ _ _ _ _ _ => noDraw_bind (f := fun _ => pure _) n1 fun _ => trivial
    refine (fixed_eval _ nd).trans (congrArg PMF.pure ?_)
    simp only [Mirror.last, eval_bind, eval_pure]
    erw [n2, ← pk]
    exact decide_eq_decide.2 Iff.rfl
  rw [left]
  by_cases win : (((ok f.origin.key ∧ weight f.sig.h ≤ 55) ∧ (Adaptive.model G.F G.T G.N).Protects s.g.log true f.origin) ∧
    New G.F G.T G.N G.rel s f) ∧ Apart G.F s.hashed ∧ s.strings.Nodup ∧
      G.D.mu G.P.T.pk f.msg ∉ (others G.F G.T G.N s.g.log f.msg).map (G.D.mu G.P.T.pk)
  swap
  · rw [decide_eq_false win]; simp
  obtain ⟨⟨⟨⟨v, hints⟩, born, -⟩, new⟩, -, -, lone⟩ := win
  have org : f.origin = ⟨G.P.T.pk, committee G.T G.N⟩ := by
    rcases born with b | ⟨c, -, i, -, run, _, -, x, o, n, e, q⟩
    · exact pk ▸ b
    · obtain ⟨_, _, -, -, e⟩ := r.logged.noted _ _ _ _ _ (r.log ▸ e) _ q; cases e
  have off := r.unlisted org new (r.log ▸ lone)
  rw [org] at v
  refine (PMF.coe_le_one ..).trans (Eq.ge ?_)
  rw [rightEnd, if_pos hints]
  have nd : NoDraw ((Wide.keyed G.F G.T G.N G.rel).last (some (f.msg, f.sig)) (G.κ, m, γ)) := fun _ _ _ _ _ _ => trivial
  refine (congrArg (· true) (fixed_eval _ nd)).trans ?_
  refine (congrArg (PMF.pure · true) (?_ : _ = true)).trans (PMF.pure_apply_self _)
  erw [eval_map]
  refine Bool.and_eq_true_iff.2 ⟨?_, @decide_eq_true _ (_) ⟨by simp [r.low.flags.1], by simp [r.low.flags.2.1], by simp [r.low.flags.2.2]⟩⟩
  simp only [Up.forges, eval_bind, eval_pure]
  refine @decide_eq_true _ (_) ⟨?_, off⟩
  have e (k : PK) : Hop.eval G.D.low (verify (Up.hashing tools.up) k f.msg f.sig) = ok k := by
    simp only [ok, verify, recompute, digest, eval_bind, eval_map, eval_pure]; rfl
  exact (e _).mpr v
end Graupel.Falls.Mirror.World
