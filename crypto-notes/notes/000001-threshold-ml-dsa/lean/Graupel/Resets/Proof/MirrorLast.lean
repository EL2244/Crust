import Graupel.Adaptive.Proof.Points
import Graupel.Resets.Proof.MirrorInv
/-! # Graupel under copies: the verdicts of both sides -/
noncomputable section
namespace Graupel.Resets.Mirror
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Falls.Mirror (eval_mapM)
open Graupel.Resets.Wide (Memory Content Live live_data)
variable {E : Evaluator} {G : Scene E} {s : Real E} {m : Memory E} {l : List (Thin E)}
namespace Scene

/-- The signers' shares of a phase add up to the phase. -/
theorem sum_shares (f : G.Fits) (shared : G.Shared) {S : Finset Party} (n : G.T ≤ #S) (ct : Ciphertext) :
    ∑ j ∈ S, phaseShare (G.sec j) S ct = phase G.κ.keys.x' ct := by
  obtain ⟨a, e⟩ := shared
  have one : 1 ≤ G.T := by have := f.few; omega
  have ne : S.Nonempty := card_pos.1 (by omega)
  have k : ∑ j ∈ S, lagrange S j • G.κ.share j = ringElement G.κ.keys.x' := by rw [e]; exact Adaptive.lagrange_shares one _ a n
  show ∑ j ∈ S, (ct.2 * (lagrange S j • G.κ.share j) + if IsLeast (S : Set Party) j then ct.1 else 0) = _
  rw [sum_add_distrib, ← mul_sum, k, sum_eq_single (S.min' ne) (fun j _ q => if_neg fun l => q (l.unique (isLeast_min' ..)))
    (fun q => absurd (min'_mem ..) q), if_pos (isLeast_min' ..)]
  exact add_comm ..
theorem eval_verify {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (h : Bytes → Prog Z V Out) (k msg σ) :
    eval g (verify h k msg σ) = eval (fun x => eval g (h x)) (verify (call (R := fun _ : Bytes => Out)) k msg σ) := by
  simp only [verify, recompute, digest, eval_bind, eval_pure, eval_call]
variable (G) in
/-- The signature passes the verifier, apart from the limit on hints. -/
def Valid (pk : PK) (f : Bytes × Sig) : Prop :=
  eval (fun x => G.D.oracle (.H x)) (verify (call (R := fun _ : Bytes => Out)) pk f.1 f.2)
variable (G s) in
/-- No other requested message has the μ of msg. -/
def Lone (pk : PK) (msg : Bytes) : Prop := G.D.mu pk msg ∉ (s.msgs.filter (· ≠ msg)).map (G.D.mu pk)
/-- What the verdict on the left says. -/
theorem wins {f : Bytes × Sig} (h : G.leftEnd f s) : G.Valid s.world.table.pk f ∧ weight f.2.h ≤ 55 ∧
    ¬ s.world.Signed G.F G.C G.k f.1 ∧ G.Alive s ∧ G.Lone s s.world.table.pk f.1 := by
  simp only [leftEnd, last, verdict, accepts, eval_bind, eval_map, eval_pure, eval_mapM, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨v, w⟩, n, c⟩, a, b, d, u⟩ := h
  exact ⟨(eval_verify ..).mp v, w, n, ⟨⟨a, b, d⟩, c⟩, u⟩
/-- A process that took a request on the view W took it for msg, if msg has the μ of W. -/
theorem Took.opened {p r W z msg} (t : G.Took s p r W z) (same : G.D.mu G.P.T.pk msg = W.μ) (lone : G.Lone s G.P.T.pk msg) (o v π) :
    p.Opened ⟨W.t.signers, W.rid G.P, W.I, msg⟩ ⟨W.view G.P, o, v, π⟩ r := by
  obtain ⟨e, u, t⟩ := t
  obtain rfl : z = msg := by_contra fun c =>
    lone (List.mem_map.2 ⟨z, List.mem_filter.2 ⟨u, decide_eq_true c⟩, e.symm.trans same.symm⟩)
  exact t
theorem Of.party {p j B} (h : Of s m p j B) : p.start.party = j := by obtain ⟨-, b, -, e⟩ := h; rw [e]
/-- A message whose μ is on the list of openings was opened by all honest signers of one request. -/
theorem Low.signed_opened (h : G.Low s m) {msg} (lone : G.Lone s G.P.T.pk msg) (u : G.D.mu G.P.T.pk msg ∈ m.mus) :
    s.world.Signed G.F G.C .opened msg := by
  obtain ⟨W, a, e, q⟩ := h.mus _ u
  obtain ⟨-, -, -, n, all, -⟩ := h.good.pads.settled e
  refine ⟨⟨W.t.signers, W.rid G.P, W.I, msg⟩, ⟨W.view G.P, fun _ _ => none, fun _ => none, ⟨0, a, 0⟩, ⟨0, a, 0⟩⟩, rfl, n, fun j hj => ?_⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (all j hj)
  obtain ⟨-, p, r, o, t⟩ := h.asked j W z hz
  exact ⟨p, o.1, o.party, r, t.opened q lone ..⟩
/-- The pick on one view, attempt and list of openers is the same at all parties. -/
theorem Low.pick (h : G.Low s m) {W o a j k y y'} (e : m.live ⟨j, W, o, a⟩ = some y) (e' : m.live ⟨k, W, o, a⟩ = some y') :
    y.pick = y'.pick := by
  obtain ⟨-, -, -, -, -, b, c⟩ := live_data e
  obtain ⟨-, -, -, -, -, b', c'⟩ := live_data e'
  obtain ⟨b, q⟩ := Option.isSome_iff_exists.1 b
  obtain ⟨b', q'⟩ := Option.isSome_iff_exists.1 b'
  have u := h.steered _ _ c b q
  have u' := h.steered _ _ c' b' q'
  unfold Scene.steered at u u'
  dsimp only at u u'
  split_ifs at u u'
  exact Option.some.inj ((Option.some.inj u).symm.trans (Option.some.inj u'))
/-- A message whose μ is on the list of releases was answered by all honest signers of one request, on the same pad inputs
and with each test that follows from the test below. -/
theorem Rel.tested (r : G.Rel s m l) {test : Finset Party → Secrets → Attempt → Kept E × Pick → Fin P4 → Prop}
    (pass : ∀ (y : Live E) l', G.T ≤ #y.W.t.signers → Wide.frees G.P G.κ y l' → test y.W.t.signers (G.sec y.j) y.a (G.held y) l')
    {msg} (lone : G.Lone s G.P.T.pk msg) (u : G.D.mu G.P.T.pk msg ∈ m.freed) :
    ∃ (q : Request) (y : Resets.Shared), q.msg = msg ∧ (q.signers \ G.C).Nonempty ∧ ∀ j ∈ q.signers \ G.C, ∃ p ∈ s.world.procs,
      p.start.party = j ∧ ∃ n, p.Answered q y n ∧ ∃ e ∈ p.past, e.run = n ∧ e.input = .values y.values ∧ ∃ t rid view live a k l,
        e.before = .told t rid view live ∧ live a = some k ∧ y.values a = some l ∧ test t.signers p.state.secrets a k l ∧
        y.pads = Release.padInputs G.F p.state.secrets (G.F.hash (.values view y.values)) a k l := by
  have h := r.low
  obtain ⟨W, o, v', a, ct, hv, l', hl, q, ⟨seen, shut⟩, all⟩ := h.freed _ u
  obtain ⟨k₀, hk₀⟩ := h.good.pads.used _ seen
  have n : k₀ ∈ G.P.honest W.t.signers := (h.good.pads.sent _ _ hk₀).1
  obtain ⟨y₀, live₀, -⟩ := all k₀ n
  refine ⟨⟨W.t.signers, W.rid G.P, W.I, msg⟩, ⟨W.view G.P, o, v', (Falls.Wide.Input.lock W o v' a ct hv).context G.P,
    (Falls.Wide.Input.response W o v' a (G.P.T.ctResponse y₀.pick.2)).context G.P⟩, rfl, ⟨k₀, n⟩, fun j hj => ?_⟩
  obtain ⟨y, live, fr⟩ := all j hj
  obtain ⟨y', live', l'', hl', lock, cl⟩ := (h.good.pads.sent _ _ (shut hj)).2
  cases live.symm.trans live'
  cases hl.symm.trans hl'
  obtain ⟨v, cl⟩ := Option.isSome_iff_exists.1 cl
  obtain ⟨-, p, n, z, o1, t, told, e, he, e1, e2, e3, lv, e4, e5⟩ := h.closed _ _ v cl y live
  obtain ⟨d1, d2, d3, d4, d5, bd, -⟩ := live_data live
  obtain ⟨b, bd⟩ := Option.isSome_iff_exists.1 bd
  have sec : p.state.secrets = G.sec y.j := by rw [(r.sound.honest p o1.1).2.1, o1.party, d1]
  refine ⟨p, o1.1, o1.party, n, ⟨t.opened q lone .., ⟨a, Option.isSome_of_mem hl⟩, told, e, he, e1, e2, e3⟩,
    e, he, e1, e2, _, _, _, lv, y.a, G.held y, l', e4, e5, d3 ▸ hl, ?_, ?_⟩
  · rw [sec]; exact pass y l' (d4 ▸ (h.good.signer bd).2) fr
  · rw [sec, ← lock, ← h.pick live live₀]
    refine Prod.ext rfl ?_
    dsimp only at d3 d4 d5
    rw [← d3, ← d4, ← d5]
    rfl
/-- On dealt shares, such a message was released. -/
theorem Rel.signed_released (r : G.Rel s m l) (fits : G.Fits) (shared : G.Shared) {msg} (lone : G.Lone s G.P.T.pk msg)
    (u : G.D.mu G.P.T.pk msg ∈ m.freed) : s.world.Signed G.F G.C .released msg :=
  r.tested (test := Release.Opens s.world.dealt) (fun y l' n fr => by
    have sum (ct) : ∑ j ∈ y.W.t.signers, phaseShare (s.world.dealt j).secrets y.W.t.signers ct = phase G.κ.keys.x' ct := by
      rw [r.sound.dealt]; exact sum_shares fits shared n ct
    unfold Release.Opens Release.plaintext
    rw [sum, sum]
    exact fr) lone u
/-- The verdict below holds for a valid signature on a message whose μ is off the list. -/
theorem Low.forged (h : G.Low s m) {f : Bytes × Sig} (v : G.Valid G.P.T.pk f) (hints : weight f.2.h ≤ 55)
    (off : G.D.mu G.P.T.pk f.1 ∉ if G.k.late then m.freed else m.mus) : G.rightEnd f m := by
  rw [Scene.rightEnd, if_pos hints]
  erw [eval_map]
  refine Bool.and_eq_true_iff.2 ⟨?_, @decide_eq_true _ (_) ⟨h.calm, trivial⟩⟩
  simp only [Up.forges, Option.elim_some, eval_bind, eval_pure]
  exact @decide_eq_true _ (_) ⟨(Scene.eval_verify ..).mpr v, off⟩
end Scene

/-- The verdict on the left gives the verdict below. -/
theorem ends : Ends := fun E G s m l f fits shared r win => by
  obtain ⟨v, hints, new, -, lone⟩ := Scene.wins win
  rw [r.sound.table] at v lone
  refine r.low.forged v hints ?_
  cases e : G.k <;> rw [e] at new <;> intro u
  · exact new (r.low.signed_opened lone u)
  · obtain ⟨q, y, a, b, c⟩ := r.signed_released fits shared lone u
    exact new ⟨q, y, a, b, fun j hj => let ⟨p, d, g, n, t⟩ := c j hj; ⟨p, d, g, n, t.1⟩⟩
  · exact new (r.signed_released fits shared lone u)
end Graupel.Resets.Mirror
