import Graupel.Moves.Proof.MirrorFall
/-! # Across resharing: the verdicts of both sides -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror.World
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Wide (Memory Content Fixed)
variable {E : Evaluator} {L : Line} {kem : Kem} {G : World E L kem} {Γ : Ghost L} {s : Left G.F} {t : G.Right}

theorem honest_iff (w : Log (scheme G.F)) (x c) : (model G.F).Honest w x c ↔ ¬ w.Corrupt c :=
  ⟨fun a b => a.2 ⟨c, rfl, b, fun e => e.1⟩, fun a => ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, b, _⟩ => a (by cases e; exact b)⟩⟩
theorem Began.started {w : Log (scheme G.F)} {j r W msg} (b : G.Began w j r W msg) :
    w.Started (W.t.c, j) r (.sign (G.request W msg)) ∧ w.Noted (W.t.c, j) r (.release (W.view G.P)) :=
  let ⟨_, _, e⟩ := b; ⟨⟨_, _, e⟩, _, _, _, e, List.mem_singleton_self _⟩
variable (r : G.Rel Γ s t) (sane : Sane Γ s)
include r sane
/-- A party that took an attempt holds a share of a sharing of the key. -/
theorem Rel.holder {j a} {W : Content E L} (e : took t.m j W.toFixed a = some W) : Holds s.g.log (W.t.c, j) ∧ Covered s.g.log W.t.c := by
  obtain ⟨u, u'⟩ := Option.isSome_iff_exists.1 (r.low.took e).2.2.2.2.2.2.1
  have := (r.deals.name _).symm.trans (r.low.good.slots.holds (Wide.at'_data u').2.2.2.1)
  split_ifs at this with c
  exact sane.holder _ c
/-- If all honest signers of a view took part in its request, with the μ of the message, then the message is signed. -/
theorem Rel.signed {msg : Bytes} (W : Content E L) (same : G.D.mu G.P.T.pk msg = W.μ)
    (lone : G.D.mu G.P.T.pk msg ∉ (others G.F s.g.log msg).map (G.D.mu G.P.T.pk)) {did : Seat L → Threshold.Request (types L kem.EK) → Prop}
    (one : ∃ j a, took t.m j W.toFixed a = some W)
    (all : ∀ k ∈ W.t.signers \ (t.m.book W.t.c).marked, ∃ a z, (t.m.tries k W.toFixed a).asked = some (W, z) ∧ did (W.t.c, k) (G.request W z)) :
    ¬ New s.g.log did msg := fun new => by
  have took (k) (u : k ∈ W.t.signers) (v : ¬ s.g.log.Corrupt (W.t.c, k)) : did (W.t.c, k) (G.request W msg) ∧ Holds s.g.log (W.t.c, k) := by
    obtain ⟨a, z, e, d⟩ := all k (mem_sdiff.2 ⟨u, fun c => v ((r.under _).2.1 k c)⟩)
    obtain ⟨-, n, _, _, b⟩ := r.signs.logged.asked _ _ _ _ e
    refine ⟨?_, (r.holder sane (a := a) (by rw [Mirror.took, e]; rfl)).1⟩
    by_cases c : z = msg
    · exact c ▸ d
    · exact (lone (List.mem_map.2 ⟨z, List.mem_filterMap.2 ⟨_, b, if_neg c⟩, (r.low.asked _ _ _ _ e).2.1.symm.trans same.symm⟩)).elim
  obtain ⟨j, a, e⟩ := one
  obtain ⟨-, -, -, -, -, n, u, -⟩ := r.low.took e
  obtain ⟨u, u'⟩ := Option.isSome_iff_exists.1 u
  obtain ⟨⟨y, y1, y2⟩, -⟩ := r.low.good.slots.bound (Wide.at'_data u').2.2.2.1
  have inside := (r.low.tasks _ (r.low.good.slots.fit y1).2.2.2).2
  rw [← (r.low.good.slots.toss y1 y2).1] at inside
  refine new _ (r.holder sane e).2 ⟨G.request W msg, ⟨by rw [r.alike.keys.2.2]; rfl, rfl⟩,
    (n.trans (card_image_of_injective _ (Prod.mk_right_injective W.t.c)).ge).trans (card_le_card fun k v => ?_), fun c v w => ?_,
    fun _ c _ ⟨_, i, q, run, st, x, o, l, ev, nt⟩ => ⟨?_, nofun⟩⟩
  · obtain ⟨k, v', rfl⟩ := mem_image.1 v
    refine (@mem_filter _ _ (_) _ _).2 ⟨mem_filter.2 ⟨mem_univ _, rfl, inside k v'⟩, ?_⟩
    by_cases c : s.g.log.Corrupt (W.t.c, k)
    exacts [.inr fun w => (honest_iff ..).1 w c, .inl (took k v' c)]
  · obtain ⟨k, v', rfl⟩ := mem_image.1 v
    exact took k v' ((honest_iff ..).1 w)
  · cases q
    obtain ⟨p, rfl, v⟩ := sane.noted _ _ _ _ _ _ ev nt
    cases sane.once _ _ _ _ st ⟨_, _, ev⟩
    exact v
/-- The μ of a message that does not count as signed is on no list below. -/
theorem Rel.unlisted {msg : Bytes} (new : Fresh G.F G.rel s.g msg)
    (lone : G.D.mu G.P.T.pk msg ∉ (others G.F s.g.log msg).map (G.D.mu G.P.T.pk)) :
    G.D.mu G.P.T.pk msg ∉ if G.rel then t.m.freed else t.m.mus := by
  unfold Fresh at new
  split_ifs at new ⊢ <;> intro u
  · obtain ⟨W, o, v', a, ct, hv, l', e, seen, hl, all⟩ := r.low.freed _ u
    obtain ⟨-, -, -, n⟩ := sender_of r.low.good seen
    have data (k) (hk : k ∈ W.t.signers \ (t.m.book W.t.c).marked) : ∃ y ∈ t.m.live k W.toFixed a, G.frees y l' ∧
        (t.m.tries k W.toFixed a).closed = some (v', l') ∧ y.onLock G.P v' l' = .lock W o v' a ct hv := by
      obtain ⟨sent, y, live, fr⟩ := all k hk
      have := (r.low.good.pads.sent _ _ k sent)
      rw [Memory.Sent, if_neg nofun] at this
      have i : t.m.input G.P k W.toFixed a .lock = _ := this.1
      simp only [Memory.input, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at i
      obtain ⟨y', l1, v, c, q⟩ := i
      cases l1.symm.trans live
      have v1 : v.1 = v' := (Wide.Input.lock.inj q).2.2.1
      have v2 : v.2 = l' := Option.some.inj ((r.low.good.chain.closed c).2.symm.trans (v1 ▸ hl))
      exact ⟨_, live, fr, by rw [c, ← v1, ← v2], by rw [← q, v1, v2]⟩
    have pick (k) (hk : k ∈ W.t.signers \ (t.m.book W.t.c).marked) {y} (live : t.m.live k W.toFixed a = some y)
        (q : y.onLock G.P v' l' = .lock W o v' a ct hv) : y.W = W ∧ y.o = o ∧ y.a = a ∧ some y.pick = G.D.steer G.P W.μ ((W.x a).1 -
          ∑ j ∈ W.t.signers, ((G.D.passes (.w (W.rid G.P) a j) (((W.x a).2 j).getD 0) ((o a j).getD 0)).getD 0).2) := by
      obtain ⟨q1, q2, -, q3, -⟩ := Wide.Input.lock.inj q
      obtain ⟨-, -, -, -, -, -, p, st⟩ := r.low.good.chain.live live
      obtain ⟨w, e1, z, e2⟩ := r.low.picked _ _ _ _ st
      obtain rfl : w.1 = W := by rw [Option.mem_def.1 e1] at p; exact (Option.some.inj p).trans q1
      rw [q2] at e2
      unfold Data.steered at e2
      dsimp only at e2
      split_ifs at e2
      exact ⟨q1, q2, q3, (Option.some.inj e2).symm⟩
    obtain ⟨k₀, hk₀⟩ := r.low.honest n
    obtain ⟨y₀, live₀, -, -, q₀⟩ := data k₀ hk₀
    obtain ⟨p1, -, -, p4⟩ := pick k₀ hk₀ live₀ q₀
    refine r.signed sane W e lone ⟨k₀, a, p1 ▸ (r.low.good.chain.live live₀).2.2.2.2.2.2.1⟩ (fun k hk => ?_)
      (new (W.view G.P, o, v') ((Wide.Input.lock W o v' a ct hv).context G.P, (Wide.Input.response W o v' a
        (G.P.T.ctResponse y₀.pick.2)).context G.P))
    obtain ⟨y, live, fr, c, q⟩ := data k hk
    obtain ⟨u1, u2, u3, u4⟩ := pick k hk live q
    obtain ⟨run, z, e1, e2, e3, e4, e5⟩ := r.signs.logged.closed _ _ _ _ c y live
    have e6 := e5 fr
    rw [q, Wide.Live.onResponse, u1, u2, u3, Option.some.inj (u4.trans p4.symm)] at e6
    rw [u1] at e1 e2; rw [u2] at e3
    exact ⟨a, z, e1, ⟨⟨a, Option.isSome_of_mem hl⟩, run, _, _, e2.started.1, e2.started.2, e3.choose_spec, e4.choose_spec⟩, run, e2.started.1, e6⟩
  · obtain ⟨W, a, H, e, q, all⟩ := r.low.mus _ u
    obtain ⟨-, -, sub, ⟨k, hk⟩, -⟩ := r.low.good.pads.settled e
    refine r.signed sane W q lone ⟨k, a, all k hk⟩ (fun k hk => ?_) (new (W.view G.P))
    obtain ⟨⟨W', z⟩, p, rfl⟩ := Option.map_eq_some_iff.1 (all k (sub hk))
    obtain ⟨-, n, b⟩ := r.signs.logged.asked _ _ _ _ p
    exact ⟨a, z, p, _, rfl, n, b.started⟩
omit r sane in
/-- The value of the verdict on the left. -/
theorem fixed_verdict (f : Bytes × Sig) (g : Players G.F) : let k := g.log.pub.1.pk
    fixed G.D.oracles (verdict G.F G.rel f g) = .pure (decide ((eval (fun x => G.D.H x) (verify (call (R := fun _ : Bytes => Out)) k f.1 f.2) ∧
      weight f.2.h ≤ 55) ∧ Fit g.log ∧ Fresh G.F G.rel g f.1 ∧ g.trace.Alive G.F g.handle ∧ G.D.mu k f.1 ∉ (others G.F g.log f.1).map (G.D.mu k))) := by
  have all (k : PK) : ∀ K : List Bytes, let p := K.mapM (digest (fun x => (call (Sum.inl (Oracle.H x)) : Prog Oracles Oracles.Ans Out)) k)
      NoDraw p ∧ eval G.D.oracles p = K.map (G.D.mu k) := fun K => by
    induction K with
    | nil => exact ⟨trivial, rfl⟩
    | cons x K ih =>
      rw [List.mapM_cons]
      exact ⟨fun _ _ => noDraw_bind (f := fun _ => pure _) ih.1 fun _ => trivial, by simp only [eval_bind, eval_pure, ih.2]; rfl⟩
  obtain ⟨n1, n2⟩ := all g.log.pub.1.pk (others G.F g.log f.1)
  have nd : NoDraw (verdict G.F G.rel f g) := fun _ _ _ _ _ _ => noDraw_bind (f := fun _ => pure _) n1 fun _ => trivial
  refine (fixed_eval _ nd).trans (congrArg PMF.pure ?_)
  simp only [verdict, eval_bind, eval_pure]
  erw [n2]
  exact decide_eq_decide.2 Iff.rfl
/-- The verdict on the left gives the verdict below. -/
theorem Rel.last (f : Bytes × Sig) : G.leftEnd f s ≤ G.rightEnd f t := by
  unfold leftEnd
  split_ifs
  swap; · exact zero_le
  rw [fixed_verdict, r.alike.keys.2.2]
  refine (Classical.em _).elim (fun win => ?_) fun lose => by rw [decide_eq_false lose]; simp
  obtain ⟨⟨v, hints⟩, fit, new, -, lone⟩ := win
  have off := r.unlisted sane new lone
  refine (PMF.coe_le_one ..).trans (Eq.ge ?_)
  rw [rightEnd, if_pos ⟨by simp [r.low.flags.1], fun c => by simp [r.low.flags.2.1 c], by simp [r.low.flags.2.2]⟩,
    if_pos ⟨hints, r.alike.log ▸ fit⟩]
  have nd : NoDraw (Up.forges G.κ.table (up (L := L)) (some f) (if G.rel then t.m.freed else t.m.mus)) := fun _ _ _ _ _ _ => trivial
  refine (congrArg (· true) (fixed_eval _ nd)).trans ((congrArg (PMF.pure · true) (?_ : _ = true)).trans (PMF.pure_apply_self _))
  simp only [Up.forges, Option.elim, eval_bind, eval_pure]
  refine @decide_eq_true _ (_) ⟨?_, off⟩
  have e (k : PK) : eval G.D.ground (verify (Up.hashing up) k f.1 f.2) =
      eval (fun x => G.D.H x) (verify (call (R := fun _ : Bytes => Out)) k f.1 f.2) := by
    simp only [verify, recompute, digest, eval_bind, eval_pure]; rfl
  exact (e _).mpr v
end Graupel.Reshare.Moves.Mirror.World
