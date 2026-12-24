import Refine.MoulinHelpedSealed.ChosenMoves.Proof.RepliesTurn
/-! # Key generation in helped Moulin: the replies past the commit point -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.Helped (Here afterFirst keyIn Sound RoundOk)
open Refine.Helped.ShutKey (Place InnerAt Shown keyAfter greeting)
open Refine.Helped.Key (keepAt moveSent passed after24 after25 after26 after27 after28)
open MoulinHelped.Sealed.OnBytes (taggers unframe Face tagIn Listing lastEntry commits faceAt)
open MoulinHelped.ByteBlame.Road.Sight (Alike)
open MoulinHelped.Sessions (Memory Mac)
open Refine.MoulinHelpedSealed.Keys (restep renum Rests keying_renum follows_next done_at rounding_key tests_key test_key bytes_key knows_key early_key late_key tidy_keep Fit xor_bytes first_fields first_own first_common pointsOf)
open Refine.MoulinHelpedSealed.Keys.Machine (key_later sending_facts sending_quiet sending_restep)
open Refine.MoulinHelpedSealed.Ev (sendP tookLate)
variable {G : Setup} {α : Type}
namespace Machine
variable {M : Machine G} {b : Wallet G} {a : Held G} {H : Here G} {pl : Place G} {y inner : Bytes} {row : List Dig} {seed : Dig} {s} {c : Sessions.Phase G}
theorem asking_send (o : (z : Ora) → z.Ans) (own n) (S : Outgoing G OutputShares) (k) : Hop.eval o (asking own (renum n (.send S k))) =
    (.send { S with step := restep n S.step } fun r l => renum n (k r l), none) := rfl
theorem Late.waiting {k} (L : M.Late b a H c) (g : M.Given b a H pl s y inner row seed) (w : c.wait = some k) : M.Waiting b a H c k false := by
  have st := g.beside.1
  have tk : H.l.task = a.proc.t := g.shown.task.trans st.task.symm
  obtain ⟨pa, u, l, hl, r⟩ := L.last
  exact ⟨st, tk, tk ▸ g.shown.flies.ok.sound, g.shown.attempts, by simp only [faceOf, L.load], by simp only [lastEntry, L.load, hl]; rfl, w, ⟨pa, u, l, hl, r⟩,
    L.task, L.count.1, L.quiet, by have := L.count.2; omega⟩
theorem Late.bad (L : M.Late b a H c) {ρ} (ht : a.proc.t = .keygen ρ) (th r u tags z)
    (e : (Sessions.took c r u fun j e => (M.beneath b a).tests a.proc.th (faceOf a.proc.memory 0) j e (tags j)) = some (.inl z)) :
    (M.stepped b a th r u tags).1.1 = .quiet ∧ confirmed (M.stepped b a th r u tags).2.1 = .nothing := by
  rw [stepped_late ht L.load, e]; exact ⟨rfl, by simp only [confirmed, L.load, Option.any_some, L.fresh]; rfl⟩
/-- A step S that fits its round leaves from a run c₁ on the points keep, in the state H₁. -/
theorem Waiting.sends_late {O Q β : Type} {R : Q → Type} {c₀ : MoulinHelped.Run G O O Q R β} {k lock x} (w : M.Waiting b a H c₀ k lock)
    (g : M.Given b a H pl s y inner row seed) (hx : H.l.cut (unframe inner).1 (unframe inner).2 = some x) (armed) {c₁ : Sessions.Phase G} {S kk st keep} {m₀ : Memory G} {H₁ : Here G}
    (e : M.onCut b a H x inner row = ((sendP (fun _ _ => 0) c₁ (.send S kk)).1,
      { m₀ with phases := update m₀.phases 0 (some (sendP (fun _ _ => 0) c₁ (.send S kk)).2) }, st))
    (bs : m₀.batch.isSome) (pn : a.proc.past.length + 1 = H.l.n) (own : c₁.own = keep) (td : Linking.Tidy keep) (pc : c₁.party = M.i) (tc : c₁.transcript.task = a.proc.t)
    (nc : c₁.transcript.past.length = H.l.n + 1) (q : ∀ r ∈ c₁.transcript.past, r.request.1 = []) (so : Refine.Helped.Key.Quiet S.step) (ft : Fit a.proc.t M.i (H.l.n + 1) S)
    (tk : H₁.l.task = H.l.task) (hz : H₁.l.attempts = 0) (pa : H₁.l.party = M.i) (hn : H₁.l.n = H.l.n + 1) (sid : H₁.l.sid = H.l.sid)
    (dg : H₁.l.digest = List.ofFn (M.after b a inner row)) (ks : H₁.keys = H.keys) (rs : c₁.result = none) :
    let H₂ := H₁.sending (S.body keep) S.echo S.lists S.spread S.step
    ∃ u c₂, M.Sends b a u (H₂.messageAt M.X (S.body keep)) (st.map fun x => (x.1, x.2, ⟨fun j => if j ∈ G.members x.1.committee then a.ring j else none, ∅⟩))
      (M.takes b armed a (.reply y)) ∧ M.Standing b u H₂ ∧ M.Late b u H₂ c₂ ∧ c₂.own = keep ∧ c₂.wait = some kk ∧ u.proc.t = a.proc.t ∧ u.proc.rid = a.proc.rid := by
  intro H₂
  have el : H₂.l = { H₁.l with last := S.body keep, picks := [] } := sending_quiet H₁ _ _ _ _ so
  have t₂ : H₂.l.task = a.proc.t := by rw [el]; exact tk.trans w.task
  have p₂ : H₂.l.party = M.i := by rw [el]; exact pa
  have z₂ : H₂.l.attempts = 0 := by rw [el]; exact hz
  have n₂ : H₂.l.n = H.l.n + 1 := by rw [el]; exact hn
  have la : H₂.l.last = S.body keep := by rw [el]
  have pk : H₂.l.picks = [] := by rw [el]
  have fs : H₂.l.fields = a.proc.t.rounds.getD (H.l.n + 1) [] := by rw [Link.fields, if_pos z₂, t₂, n₂]
  have kn := knows_key (t₂.trans w.standing.task) z₂ pk
  have sh : Linking.Shaped H₂.l.task H₂.l.party Linking.Tidy H₂.l.fields S := by rw [t₂, p₂, fs]; exact ft.1
  have mi : M.i ∈ a.proc.t.parties := w.standing.parties ▸ w.standing.member
  let c₂ := (sendP (fun _ _ => 0) c₁ (.send S kk)).2
  have last : (M.beneath b a).Last c₂ H₂ false := ⟨pc, S, c₁.log, by rw [la, ← own]; rfl, rfl, rfl, rfl, by generalize S.step = st at so; cases st <;> first | rfl | exact so.elim, pk,
    fitted_of (s := S) kn (by rw [t₂, p₂]; exact mi) sh (by rw [t₂, p₂, fs]; exact ft.2) rfl rfl rfl⟩
  let m : Memory G := { m₀ with phases := update m₀.phases 0 (some c₂) }
  have ld : m.phases 0 = some c₂ := by simp only [m, update_self]
  obtain ⟨sn, sd⟩ := w.sends g.passes hx armed (c₂ := c₂) (m := m) (H₂ := H₂) (st := st) (e.trans (by rw [la, ← own]; rfl)) bs pn
    (by simp only [Proc.waits, moved, ld]; rfl) (t₂.trans w.task.symm) z₂ p₂ n₂ (by rw [el]; exact sid) (by rw [el]; exact dg) ks (by simp only [faceOf, ld]) last tc
    (nc.trans n₂.symm) q (by rw [la]; exact canon_of kn sh td)
  rw [la] at sn
  exact ⟨_, c₂, sn, sd, ⟨bs, ld, tc, ⟨nc.trans n₂.symm, by rw [n₂, ← pn]; rfl⟩, last, q, rs⟩, own, rfl, rfl, rfl⟩
theorem replies_stored (g : M.Given b a H .stored s y inner row seed) (armed) : M.RepliesAt b a H .stored armed y inner row seed := by
  obtain ⟨c, key, L, wt⟩ := g.beside.2
  have w := L.waiting g wt
  refine w.split g.shown.back g.passes armed (L.bad w.standing.task) fun x hx e => w.dead g.passes hx armed ?_
  rw [onCut, stepped_late w.standing.task L.load, e]; exact ⟨rfl, by simp only [confirmed, update_self]; rfl⟩
theorem replies_late {sid keep k} (g : M.Given b a H (.late sid keep k) s y inner row seed) (armed) : M.RepliesAt b a H (.late sid keep k) armed y inner row seed := by
  obtain ⟨rfl, rs, td, c, L, ow, wt⟩ := g.beside.2
  have w := L.waiting g wt
  refine w.split g.shown.back g.passes armed (L.bad w.standing.task) fun x hx e => ?_
  have n23 := g.shown.count.1
  have eo := (stepped_late w.standing.task L.load (M.after b a inner row) _ _ _).trans (by rw [e])
  have hr := w.heard_same (x := x) (inner := inner) (by omega)
  obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆, t₇, -⟩ := key_later (X := M.X) w.n0 (M.seeds M.i) seed x (unframe inner).1 (row.flatMap List.ofFn)
  rw [w.digest g.suits.laid g.passes g.short] at t₆
  have st := w.standing
  have mi : M.i ∈ a.proc.t.parties := st.parties ▸ st.member
  obtain ⟨-, f₂₄, f₂₅, f₂₆, f₃₁⟩ := late_key st.task mi
  have go {S kk v} (e : Hop.eval M.X.ora (asking c.own (renum (code a.proc.rid) (k (M.heard b a H x inner) (H.landingAt M.X x (unframe inner).1).lst))) = (.send S kk, v))
      (so : Refine.Helped.Key.Quiet S.step) (ft : Fit a.proc.t M.i (H.l.n + 1) S) :=
    w.sends_late g hx armed (c₁ := { c with transcript := ⟨a.proc.t, M.heard b a H x inner :: c.transcript.past⟩, wait := none }) (S := S) (kk := kk) (st := v)
      (m₀ := a.proc.memory) (eo.trans (by dsimp only; rw [e])) L.batch L.count.2 ow td L.last.1 rfl (congrArg (· + 1) L.count.1)
      (List.forall_mem_cons.2 ⟨rfl, L.quiet⟩) so ft t₁ (t₄.trans w.zero) (t₂.trans st.party) t₃ t₅ t₆ t₇ L.fresh
  have dead (e : k (M.heard b a H x inner) (H.landingAt M.X x (unframe inner).1).lst = .fail) : Drops a (M.takes b armed a (.reply y)) :=
    w.dead g.passes hx armed ⟨(congrArg (·.1.1) eo).trans (by dsimp only; rw [e]; rfl), (congrArg (confirmed ·.2.1) eo).trans (by
      dsimp only; rw [e]; simp only [confirmed, update_self, Option.any_some]; exact if_neg (by show ¬ c.result.isSome; rw [L.fresh]; nofun))⟩
  have nx {m e u p v} : ((keyAfter M.X H (M.seeds M.i) seed x (unframe inner).1 (row.flatMap List.ofFn)).sending m e u p v).l.n =
    H.l.n + 1 := t₃
  have fwd {S kk} (e : k (M.heard b a H x inner) (H.landingAt M.X x (unframe inner).1).lst = .send S kk) (q : Refine.Helped.Key.Quiet S.step)
      (ft : Fit a.proc.t M.i (H.l.n + 1) { S with step := restep (code a.proc.rid) S.step }) (rs : Rests a.proc.t M.i a.proc.rid (H.l.n + 1) kk) :
      let H₂ := (keyAfter M.X H (M.seeds M.i) seed x (unframe inner).1 (row.flatMap List.ofFn)).sending (S.body keep) S.echo S.lists S.spread S.step
      ∃ c, M.Sends b a c (H₂.messageAt M.X (S.body keep)) none (M.takes b armed a (.reply y)) ∧ M.Beside b c H₂ (.late a.proc.rid keep kk) := by
    obtain ⟨e₁, q'⟩ := sending_restep (keyAfter M.X H (M.seeds M.i) seed x (unframe inner).1 (row.flatMap List.ofFn)) (S.body keep) S.echo S.lists S.spread (code a.proc.rid) q
    obtain ⟨u, c₂, sn, sd, L₂, o₂, w₂, ut, ur⟩ := go (by rw [e]; exact asking_send ..) q' ft
    rw [← e₁]
    exact ⟨u, sn, sd, ur.symm, by rw [ut, nx]; exact rs, td, c₂, L₂, o₂, w₂⟩
  unfold Goes
  dsimp only
  rw [← hr]
  generalize M.heard b a H x inner = r at go dead fwd ⊢
  generalize (H.landingAt M.X x (unframe inner).1).lst = l at go dead fwd ⊢
  generalize keyAfter M.X H (M.seeds M.i) seed x (unframe inner).1 (row.flatMap List.ofFn) = H' at go nx t₁ fwd ⊢
  rcases rs with ⟨n, rfl⟩ | ⟨n, d, rfl⟩ | ⟨n, d, ω, v, rfl⟩ | ⟨n, d, ω, v, rfl⟩ | ⟨j, d, key, z, hj, n, rfl⟩
  · intro _
    obtain ⟨u, c₂, sn, sd, L₂, o₂, w₂, ut, ur⟩ := go rfl trivial (n ▸ f₂₄)
    exact ⟨u, sn, sd, ur.symm, .inr (.inl ⟨nx.trans (by rw [n]), _, by rw [ut]⟩), td, c₂, L₂, o₂, w₂⟩
  · unfold after25 at go dead ⊢
    cases hf : fit G.point a.proc.t.parties a.proc.t.f l <;> rw [hf] at go dead
    · exact dead rfl
    intro _
    obtain ⟨u, c₂, sn, sd, L₂, o₂, w₂, ut, ur⟩ := go rfl trivial (n ▸ f₂₅ _)
    exact ⟨u, sn, sd, ur.symm, .inr (.inr (.inl ⟨nx.trans (by rw [n]), _, _, _, by rw [ut]⟩)), td, c₂, L₂, o₂, w₂⟩
  · unfold after26 at go dead ⊢
    cases hf : fit G.point a.proc.t.parties a.proc.t.f l <;> rw [hf] at go dead
    · exact dead rfl
    intro _
    obtain ⟨u, c₂, sn, sd, L₂, o₂, w₂, ut, ur⟩ := go rfl trivial (n ▸ f₂₆ _ _)
    exact ⟨u, sn, sd, ur.symm, .inr (.inr (.inr (.inl ⟨nx.trans (by rw [n]), _, _, _, by rw [ut]⟩))), td, c₂, L₂, o₂, w₂⟩
  · unfold after27 at dead fwd ⊢
    cases hf : fit G.point a.proc.t.parties a.proc.t.f l <;> rw [hf] at dead fwd
    · exact dead rfl
    simp only [Option.elim_some] at dead fwd ⊢
    split_ifs at dead fwd ⊢
    rotate_left
    · exact dead rfl
    · exact dead rfl
    rw [Refine.Helped.Key.tagged, Refine.Helped.Tags.tagTest_eq] at fwd ⊢
    exact fun q => fwd rfl q (by rw [n]; exact test_key st.task mi (k := 1) (by omega) _ _ _ _ _ _) (.inr (.inr (.inr (.inr ⟨1, d, _, [], by omega, by rw [n], rfl⟩))))
  · rw [Refine.Helped.Tags.rest_eq _ _ _ _ _ _ _ _ hj] at go dead fwd ⊢
    cases hf : fit G.point a.proc.t.testers (a.proc.t.degree true) l <;> rw [hf] at go dead fwd
    · exact dead rfl
    simp only [Option.elim_some] at go dead fwd ⊢
    split_ifs at go dead fwd ⊢ with j4
    · exact fun q => fwd rfl q (by rw [n, Nat.add_assoc]; exact test_key st.task mi (k := j + 1) (by omega) _ _ _ _ _ _)
        (.inr (.inr (.inr (.inr ⟨j + 1, d, key, _, by omega, by omega, rfl⟩))))
    swap
    · exact dead rfl
    intro _
    obtain ⟨u, c₂, sn, sd, L₂, o₂, w₂, ut, ur⟩ := go rfl trivial ((show H.l.n + 1 = 31 by omega) ▸ f₃₁)
    rw [t₁, w.task]
    rw [ow] at sn
    exact ⟨(cut_cut ..).symm, u, sn, sd, c₂, _, L₂, ur ▸ w₂⟩
end Machine
end Refine.MoulinHelpedSealed.ChosenMoves
