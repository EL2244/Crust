import Graupel.Resets.Proof.MirrorLink
/-! # Graupel under copies: step W3 on both sides -/
noncomputable section
namespace Graupel.Resets.Mirror.Scene
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Falls.Mirror (go go_pure go_map eval_forEach hashed_first hashed_later hashed_map hashed_hash hashed_forEach put_self put_ne)
open Graupel.Resets.Wide (Memory Live Content Fixed Grows)
variable {E : Evaluator} {G : Scene E} {s : Real E} {m : Memory E} {p : Process E} {q : Thin E} {r : ℕ}

/-- The data of a live attempt. -/
theorem live_shape {j} {W : Content E} {o a} {y : Live E} (e : m.live ⟨j, W, o, a⟩ = some y) :
    ∃ c b k, y = ⟨⟨j, c, W.toFixed, a, b⟩, W, o, k⟩ := by
  obtain ⟨u, k, e1, -, rfl⟩ := Memory.live_eq.1 e
  obtain ⟨c, f, _, -, -, -, rfl⟩ := Memory.at'_eq.1 e1
  exact ⟨c.1, f.1, k, rfl⟩
theorem Low.view (h : G.Low s m) {z y} (e : m.live z = some y) : Falls.Mirror.HasView G.P s.notes.hashed z.W := by
  have := (h.good.chain.steered (Option.isSome_of_mem (Wide.live_data e).2.2.2.2.2.2)).1
  obtain ⟨msg, u⟩ := Option.isSome_iff_exists.1 (h.good.chain.sent this)
  exact (h.asked _ _ msg u).1
theorem Starts.closes {v' t rid view live} (S : G.Starts s m p q r (.values v')) (e : q.state.run r = .told t rid view live) :
    G.Matches s m p q r (.values v') := by
  obtain ⟨⟨W, o⟩, vw, msg, bd, rfl, rfl, rfl, ho, took, told, all⟩ := S.link.told _ _ _ _ _ e
  replace vw : q.view r = some (W, o) := vw
  dsimp only at e bd ho took told all
  have fr : G.fillRun q.start (q.state.run r) = .told W.t (W.rid G.P) (W.told G.P o) fun a => (live a).map fun k =>
      (G.kept q.start.party k.1.string (W.rid G.P) W.t.signers a k.1.block, k.2) := by rw [e]; rfl
  have e' := (fill_run (G := G) q.start q.state r).trans fr
  by_cases alive : q.state.Alive (W.rid G.P)
  swap
  · refine S.refuse ?_ ?_
    · simp only [thin, e, vw, Option.elim_some]; exact if_pos alive
    · simp only [step, e', fill_alive]; exact if_pos alive
  by_cases form : On (fun a => (live a).isSome) v'
  swap
  · refine S.drop (alive_has alive) ?_ ?_ S.low (.refl _)
    · simp only [thin, e, vw, Option.elim_some]; rw [if_neg (not_not.2 alive), if_pos form]; rfl
    · simp only [real, step, e', fill_alive, Option.isSome_map]; rw [if_neg (not_not.2 alive), if_pos form]; rfl
  have code : step (G.fillAt q.start q.state) r (.values v') = hash (.values (W.told G.P o) v') >>= fun view' =>
      (fun y => (.responseShares y, (G.fillAt q.start q.state).put r .idle)) <$> forEach (fun a => do
        pure (← (live a).map fun k => (G.kept q.start.party k.1.string (W.rid G.P) W.t.signers a k.1.block, k.2), ← v' a))
        (shareResponse (G.sec q.start.party) W.t.signers (W.rid G.P) view') := by
    simp only [step, e', fill_alive, Option.isSome_map]
    rw [if_neg (not_not.2 alive), if_neg (not_not.2 form)]
    rfl
  have each (a k) (u : live a = some k) : ∃ b c i l', let y : Live E := ⟨⟨q.start.party, c, W.toFixed, a, b⟩, W, o, i⟩
      m.live ⟨q.start.party, W, o, a⟩ = some y ∧ k = (⟨c, b, 0, 0⟩, i) ∧ v' a = some l' ∧ (m.told ⟨q.start.party, W, o, a⟩).isSome := by
    obtain ⟨y, y1, y2, y3⟩ := all a k u
    obtain ⟨c, b, i, rfl⟩ := live_shape y1
    obtain ⟨l', w⟩ := Option.isSome_iff_exists.1 ((form _).2 (Option.isSome_of_mem u))
    exact ⟨b, c, i, l', y1, y2, w, y3⟩
  let val (a : Attempt) := (m.live ⟨q.start.party, W, o, a⟩).bind fun y => (v' a).map (G.closed y v')
  have re : G.real q r (.values v') = (.responseShares fun a => (live a).bind fun _ => val a, G.fillAt q.start (q.state.put r .idle)) := by
    rw [real, code, eval_bind, eval_map, eval_forEach, fill_put]
    refine congrArg (fun y => (Output.responseShares y, _)) (funext fun a => ?_)
    cases u : live a with
    | none => rfl
    | some k =>
      obtain ⟨b, c, i, l', y1, rfl, y2, -⟩ := each a k u
      simp only [val, y1, y2]
      exact congrArg some (G.eval_shareResponse (y := ⟨⟨q.start.party, c, W.toFixed, a, b⟩, W, o, i⟩) rfl (S.low.good.honest y1) v' l')
  obtain ⟨m₁, r1, r2, r3, -⟩ := go_along (L := live) (f := fun a _ => wide (.close ⟨q.start.party, W, o, a⟩ v')) (fun a _ => val a) S.low
    (fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial) fun a k t u l w => by
      obtain ⟨b, c, i, l', y1, rfl, y2, y3⟩ := each a k u
      have y4 := w.live y1
      obtain ⟨c1, c2⟩ := S.ask l (c := .close ⟨q.start.party, W, o, a⟩ v') fun y' u' l'' u'' => by
        cases y4.symm.trans u'; cases y2.symm.trans u''
        have view := S.low.view y1
        have vals := S.hashed (code ▸ hashed_first _ (hashed_hash _))
        have inner {x} (v) : x ∈ s.notes.hashed := S.hashed (code ▸ hashed_later _ (hashed_map _ (hashed_forEach (i := a)
          (v := (G.held ⟨⟨q.start.party, c, W.toFixed, a, b⟩, W, o, i⟩, l')) (by simp only [u, y2]; rfl) v)))
        obtain ⟨d1, d2, d3, d4⟩ := G.hashed_response ⟨⟨q.start.party, c, W.toFixed, a, b⟩, W, o, i⟩ (W.rid G.P) (W.last G.P o v') l'
        exact ⟨⟨view, ho, vals, inner d1, fun k => inner (d2 k), inner d3⟩, ⟨view, ho, vals, inner d4⟩, _, r, msg, S.of (bd.widen w),
          took.widen (List.Subset.refl _) after_past, told.widen after_past, _, S.event re nofun, rfl, rfl, ⟨_, rfl⟩, _, fr,
          by simp only [u]; rfl⟩
      exact ⟨(l.reply_close y4 y2 (w.told.isSome y3) c1.calm).trans (by simp only [val, y1, y2]; rfl), c1, c2, trivial⟩
  refine S.ends (b := q.batch) (v := q.view) ?_ re nofun r2 r3 (fun _ n => ⟨put_ne _ _ n, rfl⟩) (fits_idle (put_self ..))
    (fun _ _ u => .inl ⟨u, rfl⟩) (.inl ⟨rfl, fun u => (not_early (put_self ..) u).elim⟩)
  simp only [thin, e, vw, Option.elim_some]
  rw [if_neg (not_not.2 alive), if_neg (not_not.2 form), go_map]
  erw [r1]
end Graupel.Resets.Mirror.Scene
