import Graupel.Resets.Proof.MirrorSignTell
import Graupel.Resets.Proof.MirrorTidy
/-! # Graupel under copies: step W1 on both sides, and the three steps of signing -/
noncomputable section
namespace Graupel.Resets.Mirror.Scene
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Falls.Mirror (go go_bind go_map HasView hashed_first hashed_later hashed_hash put_ne)
open Graupel.Resets.Wide (Memory Live Content Fixed Grows)
variable {E : Evaluator} {G : Scene E} {s : Real E} {m : Memory E} {p : Process E} {q : Thin E} {r : ℕ}

theorem Starts.opens {S' rid I msg} (S : G.Starts s m p q r (.sign S' rid I msg)) (e : q.state.run r = .idle) :
    G.Matches s m p q r (.sign S' rid I msg) := by
  have e' : (G.fillAt q.start q.state).run r = .idle := by rw [fill_run, e]; rfl
  by_cases ready : ∃ t view x kept, q.state.batch rid = some (.ready t view x kept)
  swap
  · refine S.refuse ?_ ?_
    · simp only [thin, e]; split
      · rename_i u _; exact (ready ⟨_, _, _, _, u⟩).elim
      · rfl
    · simp only [step, e', fill_batch]
      rcases u : q.state.batch rid with _ | _ | _ | _
      exacts [rfl, rfl, (ready ⟨_, _, _, _, u⟩).elim, rfl]
  obtain ⟨t, view, x, kept, b⟩ := ready
  obtain ⟨B, fx, bd, rfl, rfl, rfl, hb, all⟩ := S.link.ready _ _ _ _ _ b
  replace fx : q.batch = some B := fx
  let fills (f : ByAttempt (Kept E)) (a : Attempt) := (f a).map fun k => G.kept q.start.party k.string (B.rid G.P) B.t.signers a k.block
  have b' : (G.fillAt q.start q.state).batch (B.rid G.P) = some (.ready B.t (G.F.hash (.bodies (B.rid G.P) x)) x (fills kept)) := by
    rw [fill_batch, b]; rfl
  by_cases ok : S' = B.t.signers ∧ I.Nonempty ∧ ∀ a ∈ I, (kept a).isSome
  swap
  · refine S.refuse ?_ ?_
    · simp only [thin, e, b, fx]; exact if_neg ok
    · simp only [step, e', b', fills, Option.isSome_map]; exact if_neg ok
  obtain rfl := ok.1
  let W : Content E := ⟨B, x, I, G.D.mu G.P.T.pk msg⟩
  obtain ⟨-, n, bn⟩ := id bd
  have each (a) (u : a ∈ I) : ∃ f ∈ m.fixed (q.start.party, B, a), kept a = some ⟨q.start.string, f.1, 0, 0⟩ ∧
      On (· ∈ B.t.signers) (x a).2 ∧ (x a).2 q.start.party = some f.2.1 := by
    obtain ⟨k, v⟩ := Option.isSome_iff_exists.1 (ok.2.2 a u)
    obtain ⟨f, y1, rfl, y2⟩ := all a k v
    exact ⟨f, y1, v, y2⟩
  let taken (a : Attempt) := if a ∈ I then kept a else none
  let left (a : Attempt) := if a ∈ I then none else kept a
  have code : step (G.fillAt q.start q.state) r (.sign B.t.signers (B.rid G.P) I msg) = digest shake G.P.T.pk msg >>= fun μ =>
      hash (.request (G.F.hash (.bodies (B.rid G.P) x)) I μ) >>= fun view' =>
      gated (G.sec q.start.party) B.t.signers view' (fun a => if a ∈ I then some (G.opW q.start.party q.start.string (B.rid G.P) a)
        else none) >>= fun y =>
      pure (.openers view' y.1 y.2, ((G.fillAt q.start q.state).put r (.opened B.t (B.rid G.P) view' μ x (fills taken))).store (B.rid G.P)
        (.ready B.t (G.F.hash (.bodies (B.rid G.P) x)) x (fills left))) := by
    have a1 : (fun a => if a ∈ I then fills kept a else none) = fills taken := funext fun a => by simp only [fills, taken]; split_ifs <;> rfl
    have a2 : (fun a => if a ∈ I then none else fills kept a) = fills left := funext fun a => by simp only [fills, left]; split_ifs <;> rfl
    have a3 : (fun a => (if a ∈ I then fills kept a else none).map (·.opener)) =
        fun a => if a ∈ I then some (G.opW q.start.party q.start.string (B.rid G.P) a) else none := funext fun a => by
      split_ifs with u
      · obtain ⟨f, -, v, -⟩ := each a u; simp only [fills, v]; rfl
      · rfl
    rw [← a1, ← a2, ← a3]
    simp only [step, e', b']
    exact if_pos ⟨by trivial, ok.2.1, fun a u => (Option.isSome_map ..).trans (ok.2.2 a u)⟩
  let y := G.message q.start.party q.start.string W
  have re : G.real q r (.sign B.t.signers (B.rid G.P) I msg) = (.openers (W.view G.P) y.1 y.2, G.fillAt q.start
      ((q.state.put r (.opened B.t (B.rid G.P) (W.view G.P) W.μ x taken)).store (B.rid G.P)
        (.ready B.t (G.F.hash (.bodies (B.rid G.P) x)) x left))) := by
    rw [real, code, eval_bind, eval_mu, eval_bind, eval_hash, eval_bind, fill_store, fill_put]
    erw [G.eval_gated S.honest q.start.string W]
    rfl
  have view : HasView G.P s.notes.hashed W := ⟨S.low.bound _ _ (Option.isSome_of_mem bn), hb,
    S.hashed (by rw [code]; exact hashed_later _ (by rw [eval_mu]; exact hashed_first _ (hashed_hash _)))⟩
  have took : G.Took s (p.after r (.sign B.t.signers (B.rid G.P) I msg) (G.real q r (.sign B.t.signers (B.rid G.P) I msg))) r W msg :=
    ⟨rfl, S.msgs _ _ _ _ rfl, _, S.event re nofun, rfl, rfl, _, _, rfl⟩
  obtain ⟨low₁, g₁⟩ := S.ask S.low (c := .ask q.start.party B x I msg) ⟨view, _, r, S.of bd, took⟩
  obtain ⟨a1, asked⟩ := reply_ask ⟨ok.2.1, fun a u => by
    obtain ⟨f, y1, -, y2, y3⟩ := each a u
    obtain ⟨_, _, -, y4⟩ := S.low.at_of y1
    exact ⟨y2, _, y4, y3⟩⟩ low₁.calm
  have hon := (S.low.good.signer bn).1
  obtain ⟨m₂, a2, low₂, g₂, same, shown⟩ := S.tidy low₁ W ⟨_, hon⟩
  obtain ⟨low₃, g₃⟩ := S.ask low₂ (c := .emit q.start.party W) trivial
  obtain ⟨a3, sent⟩ := low₂.reply_emit (W := W) ((g₁.trans g₂).bound _ _ bn) (same ▸ asked) fun c => shown fun k hk => by
    by_cases d : k = q.start.party
    · exact d ▸ asked
    · exact same ▸ low₂.good.chain.sent (c k (mem_erase.2 ⟨d, hk⟩))
  have g := (g₁.trans g₂).trans g₃
  have now : ((q.state.put r (.opened B.t (B.rid G.P) (W.view G.P) W.μ x taken)).store (B.rid G.P)
    (.ready B.t (G.F.hash (.bodies (B.rid G.P) x)) x left)).run r = .opened B.t (B.rid G.P) (W.view G.P) W.μ x taken :=
    Falls.Mirror.put_self ..
  refine S.ends (b := q.batch) (v := update q.view r (some (W, fun _ _ => none))) ?_ re nofun low₃ g
    (fun _ n => ⟨put_ne _ _ n, update_of_ne n ..⟩) ?_ (fun d Y w => ?_) (.inr ⟨by rw [now]; exact id, .inr ⟨_, by rw [b]; nofun⟩⟩)
  · simp only [thin, e, b, fx]
    rw [if_pos (by exact ⟨trivial, ok.2⟩), go_bind, go_map]
    erw [go_wide, a1]
    rw [go_bind]
    erw [a2]
    rw [go_bind, go_map]
    erw [go_wide, a3]
    rfl
  · rw [now]
    refine ⟨(W, fun _ _ => none), update_self .., msg, bd.widen g, rfl, rfl, rfl, rfl, rfl, took, sent, fun a k u => ?_⟩
    have i : a ∈ I := by_contra fun n => by simp [taken, n] at u
    obtain ⟨f, y1, y2, -⟩ := each a i
    exact ⟨i, f, g.fixed _ _ y1, Option.some.inj (u.symm.trans ((if_pos i).trans y2))⟩
  · rcases Wide.upd_cases w with ⟨rfl, rfl⟩ | ⟨-, w⟩
    swap; · exact .inl ⟨w, rfl⟩
    refine .inr ⟨B, fx, bd.widen g, rfl, rfl, rfl, hb, fun a k u => ?_⟩
    have i : a ∉ I := fun n => by simp [left, n] at u
    obtain ⟨f, y1, y2⟩ := all a k ((if_neg i).symm.trans u)
    exact ⟨f, g.fixed _ _ y1, y2⟩
end Graupel.Resets.Mirror.Scene
namespace Graupel.Resets.Mirror
theorem sign_steps : Stepped Signing := Scene.stepped fun _ _ _ _ _ q r x S c => by
  cases e : q.state.run r <;> rw [e] at c <;> cases x <;> try exact c.elim
  exacts [S.opens e, S.tells e, S.closes e]
end Graupel.Resets.Mirror
