import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreGameEnter
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
  Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinMajority.Approvals.Core (μ₀)
open MoulinMajority.Sealed.OnBytes.Core (Plain Heard' Loaded Flows)
variable {g : Fix G} {K : Keys G} {o : Origin G} {H : Path G} {i : Party G} {d d' : Dict G} {z z' : GameState G} {u : Shelf G} {used : Used G}
open MoulinMajority.Sealed.OnBytes.Core (rooted_length took_pass logged_sub sendP second)
open MoulinMajority.Lineage (names_map names_keying names_handing)
variable (td : Tidy d z) {root : Root G} {p : Base G} (st : Seated o)
include td st
/-- The names that come with the reply to round 2 give the run its true streams. -/
theorem late_named {r h} (bt : ¬ isBatch o.t) (dl : Dealt g o z root p) (sure : ∀ j ∉ G.corrupt, o.sure j = true) {named : Names G}
    (nm : named = fun k => if k ∈ G.corrupt then some (shift g K o k) else none) : ∃ w₀, z.1.late Task.plan (.reply p.no r ⟨named, h, ∅⟩) = w₀ ∧
    Tidy d (w₀, z.2) ∧ Moved (some p.no) none z (w₀, z.2) ∧ w₀.tables = z.1.tables ∧
    Mirror (w₀, z.2) (firstOf root o.x.rid) (fun _ => False) p (keyRun g o (streams g K o) []).2.1 := by
  obtain ⟨k, e⟩ := party_deal (i := o.x.i) bt
  replace e : second o.t o.x.i = _ := e
  obtain ⟨mi, un⟩ := dl
  simp only [keyRun, eval_dealt, e, Mirror, OnBytes.Core.Mirror, sendP, Sessions.next] at mi ⊢
  obtain ⟨ld, a', ha, ps, dg, head, wait, own, tab⟩ := mi
  replace un := un a' ha
  replace ha := Option.mem_def.1 ha
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  have ma := List.mem_of_getElem? ha
  have xt : a'.transcript.task = o.t := by rw [dg]; rfl
  have sh (j) (c : j ∉ G.corrupt) : shift g K o j = 0 := by simp [shift, c, sure j c]
  have zz (x : PairStreams × PairStreams) : x + 0 = x ∧ 0 + x = x :=
    ⟨Prod.ext (funext fun _ => add_zero _) (funext fun _ => add_zero _), Prod.ext (funext fun _ => zero_add _) (funext fun _ => zero_add _)⟩
  have new : renamed a'.own.1.named named = named := funext fun j => by by_cases c : j ∈ G.corrupt <;> simp [renamed, un, nm, c]
  let b : PrepRun G := { a' with
    own := ({ a'.own.1 with named := named }, a'.own.2)
    log := a'.log.modifyHead fun y => (y.1, { y.2 with
      deal := fun b j => y.2.deal b j + (dealOn Task.plan o.t o.x.i named b j - dealOn Task.plan o.t o.x.i (fun _ => none) b j) }) }
  have eb : a'.rename Task.plan named = b := by
    rw [PrepRun.rename, if_pos ⟨by rw [dg]; rfl, by rw [wait]; rfl, by rw [xt]; exact fun v => bt (isBatch_iff.trans v)⟩, new, un, xt, ps]; simp only [b, ps]
  have runs : (z.1.late Task.plan (.reply p.no r ⟨named, h, ∅⟩)).runs = z.1.runs.set p.no b := by
    simp only [World.late, List.modify_eq_set_getElem?, ha, Option.map_eq_map, Option.map_some, Option.getD_some, eb]
  refine ⟨_, rfl, td.set (rids := d.rids) (sids := d.sids) ha runs (fun j c => by simp [b, nm, c]) rfl (td.rids a' ma) td.tables td.passed (td.tasks _ _ ha).2 fun _ _ => rfl,
    ⟨by simp [runs], leaders_set ha runs rfl rfl, fun e n => by rw [runs]; exact List.getElem?_set_ne fun v => n (by rw [v]), fun _ _ _ => rfl, le_rfl,
      List.Subset.refl _, List.Subset.refl _, fun _ _ => id⟩, rfl, ld, b, by simp [runs, lt], ps, dg, ?_, wait, ?_, tab⟩
  · simp only [b, List.head?_modifyHead, head, List.head?_cons, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, Message.mk.injEq, and_true]
    funext c j
    have z₀ := congrFun (entry_add (t := o.t) (i := o.x.i) o.t.plan 0 0 0 0 0 0 0 0 c) j
    have e₁ : (fun j => (named j).getD 0) = shift g K o := funext fun j => by by_cases c : j ∈ G.corrupt <;> simp [nm, c, sh]
    rw [show (0 : Streams G) + 0 = 0 from funext fun _ => (zz 0).1, Pi.add_apply, left_eq_add] at z₀
    rw [streams_key bt, entry_add o.t.plan _ _ 0 0 0 0 0 0 c, dealOn, dealOn, e₁, show (fun j => ((fun _ => none : Names G) j).getD 0) = 0 from rfl, z₀, sub_zero]; rfl
  · have o₁ := congrArg PartyState.streams own; have o₂ := congrArg PartyState.received own; have o₃ := congrArg PartyState.dither own
    simp only [World.own, un, Option.getD_none] at o₁ o₂ o₃
    simp only [World.own, PartyState.mk.injEq]
    refine ⟨funext fun j => ?_, o₂, o₃⟩
    have := congrFun o₁ j
    by_cases c : j ∈ G.corrupt
    · simp only [b, nm, c, if_true, Option.getD_some, streams_key bt, Pi.add_apply, early, (zz _).2]
    · simp only [c, if_false] at this
      simp only [b, nm, c, if_false, Option.getD_none, streams_key bt, Pi.add_apply, sh j c, (zz _).1]; exact this
/-- A reply of a key run before the commit point, or at it. -/
theorem key_early {r h v} (bt : ¬ isBatch o.t) (ld : p.load = none)
    (mi : if H = [] then Dealt g o z root p ∧ ∀ j ∉ G.corrupt, o.sure j = true else Mirror z (firstOf root o.x.rid) (fun _ => False) p (runAt W g K o H).2)
    (s : Sent W g K o ((r, h, v) :: H)) (dry : wrote g K o ((r, h, v) :: H) = none) (hd : Heard' z (firstOf root o.x.rid) (runAt W g K o H).2 o.x.i r h)
    (sh : o.x.i ∈ o.t.parties → ¬ o.t matches .keygen _ → z.2.share o.t o.x.i = some o.share)
    (new : (o.x.i, o.x.s, v) ∉ used) {named : Names G} (nm : named = fun k => if k ∈ G.corrupt then some (shift g K o k) else none) :
    let y := runAt W g K o ((r, h, v) :: H)
    ∃ d' z', (∃ n, rights g (deed (.reply p.no r ⟨named, h, ∅⟩ (some (o.x, v, true)))) (d, z, u, used) =
            .pure ((y.1.1, n), d', z', u, (o.x.i, o.x.s, v) :: used) ∧
          Moved (some p.no) none z z' ∧ (n = none ∧ z'.2.runs.length = z.2.runs.length ∨ n = some z.2.runs.length ∧ z'.2.runs.length = z.2.runs.length + 1) ∧
          Mirror z' (firstOf root o.x.rid) (fun _ => False) { p with load := n } y.2) ∧
      Tidy d' z' ∧ d'.sids = d.sids ∧ z'.2.stored = z.2.stored ∧ Plain z z' ∧ z'.1.tables = z.1.tables ∧
      (o.x.i ∈ echoOf y.2 → tagAt z' (firstOf root o.x.rid) y.2 o.x.i (bodyOf y.1.1)) := by
  rw [run_key bt] at mi hd ⊢; rw [sent_key bt] at s; rw [wrote_key bt] at dry
  dsimp only at mi hd ⊢
  have fine := key_fine bt st.ok s.tail
  obtain ⟨bd, sn⟩ := id s
  obtain ⟨w₀, e₀, td₀, mv₀, tb₀, mi₀, a₀, ha₀, dg₀⟩ : ∃ w₀, z.1.late Task.plan (.reply p.no r ⟨named, h, ∅⟩) = w₀ ∧ Tidy d (w₀, z.2) ∧
      Moved (some p.no) none z (w₀, z.2) ∧ w₀.tables = z.1.tables ∧ Mirror (w₀, z.2) (firstOf root o.x.rid) (fun _ => False) p (keyRun g o (streams g K o) H).2.1 ∧
      ∃ a ∈ z.1.runs[p.no]?, a.transcript.task = o.t ∧ a.transcript.past.getLast? = some (firstOf root o.x.rid) := by
    split_ifs at mi with c
    · subst c
      obtain ⟨w₀, e₁, e₂, e₃, e₄, e₅⟩ := late_named (r := r) (h := h) td st bt mi.1 mi.2 nm
      have := mi.1.1
      simp only [keyRun, eval_dealt, Mirror, OnBytes.Core.Mirror] at this
      obtain ⟨-, a', ha, -, dg, -⟩ := this
      exact ⟨w₀, e₁, e₂, e₃, e₄, e₅, a', ha, by rw [dg, sendP, (OnBytes.Core.next_keeps ..).2.1]; rfl, by simp [dg, rooted]⟩
    · rcases fine with ⟨h0, a, -, -, hb, -, task, rt, len, -⟩ | ⟨b, -, -, h0, -⟩
      · have := mi
        simp only [Mirror, OnBytes.Core.Mirror, h0, hb] at this
        obtain ⟨-, a', ha, -, dg, -⟩ := this
        exact ⟨z.1, late_same ha (.inl (by rw [dg, rooted_length rt, len]; simpa using c)), td,
          ⟨rfl, fun _ => le_rfl, fun _ _ => rfl, fun _ _ _ => rfl, le_rfl, List.Subset.refl _, List.Subset.refl _, fun _ _ => id⟩, rfl, mi, a', ha,
          by rw [dg]; exact task, by simp [dg, rooted]⟩
      · simp only [Mirror, OnBytes.Core.Mirror, h0, ld] at mi; obtain ⟨_, ⟨⟩, -⟩ := mi
  replace ha₀ := Option.mem_def.1 ha₀
  have ne : a₀.transcript.past ≠ [] := fun c => by simp [c] at dg₀
  rw [key_cons s.tail] at sn dry ⊢
  dsimp only at sn dry ⊢
  generalize (keyRun g o (streams g K o) H).2.1 = m at *
  rcases fine with ⟨h0, a, s₀, k, hb, seat, task, rt, len, -, di, w, hh, al, -⟩ | ⟨b, -, -, h0, -⟩
  swap; · simp only [Mirror, OnBytes.Core.Mirror, h0, ld] at mi₀; obtain ⟨_, ⟨⟩, -⟩ := mi₀
  have na : o.t.attempts = 0 := by cases e : o.t <;> first | rfl | exact (bt (by rw [e]; rfl)).elim
  obtain ⟨own, snd, dn⟩ := feed_core (g := g) (u := u) (used := used) (x := (o.x, v, true)) (v := a.own.dither) e₀ td₀ mi₀ h0 hb seat st.honest task rt w hh
    (fun y my => ⟨(hd y my).1, fun j mj c => let ⟨b, u, e⟩ := (hd y my).2 j mj c; ⟨b, tagAt.moved u mv₀, e⟩⟩) (fun c => (c.2.2 na).elim) fun _ => rfl
  rw [eval_replied_early h0 hb] at sn dry ⊢
  erw [took_pass w hh own] at sn dry ⊢
  have al' := al.2 r (OnBytes.Core.entries s₀ r h)
  generalize k r (OnBytes.Core.entries s₀ r h) = qq at *
  rcases qq with κ | _ | ⟨s₁, k₁⟩ | ⟨yy, _⟩
  rotate_left
  · cases sn
  · obtain ⟨w', mm, td', mv, tb, mi', tg'⟩ := snd s₁ k₁ rfl
    exact ⟨d, (w', z.2), ⟨none, (deed_reply td ha₀ ne mm).trans (by dsimp only; rw [if_neg (lt_irrefl _)]; rfl), mv₀.trans' mv, .inl ⟨rfl, rfl⟩, mi' p.drawn⟩, td', rfl, rfl,
      ⟨rfl, fun _ => .inl⟩, tb.trans tb₀, fun mem => tg' (by simp only [echoOf, h0] at mem; exact mem)⟩
  · exact yy.elim
  obtain ⟨w', td', mv, tb, go⟩ := dn κ rfl
  have lk : H.length + 1 = lockK o.t := Nat.succ.inj al'
  have cm : commits m := by
    have := al.1.lock.2 lk
    simp only [commits, h0, hb, Option.any_some, hh]; cases e : s₀.step <;> simp_all
  dsimp only at sn dry ⊢
  rw [entered_eq bt, onward_at] at sn dry ⊢
  dsimp only at sn dry ⊢
  change ∀ y s', fixed g (State.enter _ ⟨_, rooted _ (tookKey o.t a r h).transcript.afterCommit, _, _, _, κ.out o.x.i (tookKey o.t a r h).own +
    Pi.single .pad (padOver o.x.i o.t.parties (tookKey o.t a r h).own.streams .online)⟩ z.2) = _ → _ at go
  have lX : (rooted (firstOf root o.x.rid) (tookKey o.t a r h).transcript).past.length = lockK o.t + 1 := by
    rw [rooted_length (d := (tookKey o.t a r h).transcript) rt.cons]; simp [tookKey, len, lk]
  have tX : (tookKey o.t a r h).transcript.task = o.t := rfl
  have ac : (tookKey o.t a r h).transcript.afterCommit = (tookKey o.t a r h).transcript := if_pos (by
    rw [tX]; cases e : o.t <;> first | rfl | exact (bt (by rw [e]; rfl)).elim)
  rw [ac] at go
  generalize tookKey o.t a r h = X at *
  let dd := rooted (firstOf root o.x.rid) X.transcript
  let E := enteredAt o.x.i o.t o.share o.x.rid (wideAt g o m v) X κ
  let y₀' : OnlineRun G := ⟨o.x.i, dd, (code o.x.rid, E.1.own), [], none, none⟩
  have dt : dd.task = o.t := tX
  obtain ⟨e₁, gd, ns, nmz, en⟩ : E.1 = ⟨o.x.i, X.transcript, E.1.own, [], none, none⟩ ∧
      Approvals.Core.Good dd.task o.x.i (Approvals.Core.Fin' dd.task) E.2 dd.past false ∧ ¬ Approvals.Stores dd.task o.x.i (dd.past.length - 1) ∧
      Lineage.Names (fun y => y.runNo = code o.x.rid ∧ y.keyNo = (keyIn o.t).elim (code o.x.rid) (·.keyNo)) E.2 ∧
      fixed g (State.enter (hooks (wideIn used (o.x, v, true))) ⟨o.x.i, dd, code o.x.rid, code o.x.rid, κ.revealed,
          κ.out o.x.i X.own + Pi.single .pad (padOver o.x.i o.t.parties X.own.streams .online)⟩ z.2) =
        fixed (ora g) (State.settle realHooks z.2.runs.length E.2 { z.2 with runs := z.2.runs ++ [y₀'] }) := by
    rw [← fixed_down, ← low_settle (wideIn used (o.x, v, true)), dt]
    change dd.past.length = _ at lX
    have r1 : (dd.reply 1).sid = o.x.rid := by simp [dd, rooted, Transcript.reply, firstOf]
    simp only [State.enter, y₀', E, wideAt, dt, r1, cm]
    generalize o.t = t at *
    cases t with
    | batch => exact (bt rfl).elim
    | keygen ρ =>
      refine ⟨rfl, Approvals.Core.good_keying lX, by simp [Approvals.Stores, lX, lockK], names_map (names_keying.mono fun _ u => ⟨u.1, u.2.1⟩), ?_⟩
      rw [bind_map_left, wideIn, Option.filter_some, if_pos (by simpa using new)]; rfl
    | reshare S key ρ =>
      refine ⟨rfl, Approvals.Core.good_handing lX, by simp [Approvals.Stores, lX, lockK], names_map (names_handing.mono fun _ u => by rw [u]; exact ⟨rfl, rfl⟩), ?_⟩
      dsimp only; rw [pure_bind]
      by_cases c : o.x.i ∈ S
      · rw [sh c nofun]; rfl
      · simp only [enteredAt, c, not_false_eq_true, if_true]
  obtain ⟨s', e, mo, runs, le, sto, met, tg⟩ := key_go (or := ora g) (τ := fun _ _ => 0) (r₁ := firstOf root o.x.rid) (c := z.2.runs.length) (a := E.1) (a' := y₀')
    (s := { z.2 with runs := z.2.runs ++ [y₀'] }) (p := E.2) (by simp) (by rw [e₁]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (good_once (or := ora g) (own := 0) gd).1
  change (Hop.eval (ora g) (asking E.1.own E.2)).2 = none at dry
  rw [dry] at sto
  have runs' : s'.runs = z.2.runs ++ [e] := by rw [runs]; simp
  have nq := (names_asking (or := ora g) (own := E.1.own) nmz).1
  refine ⟨_, (w', s'), ⟨_, (deed_reply td ha₀ ne (go _ s' (en.trans mo))).trans (by dsimp only; rw [if_pos (by simp [runs']), dg₀.1, dg₀.2]; rfl),
    (mv₀.trans' mv).trans' (.append runs' (tg ▸ logged_sub _)), .inr ⟨rfl, by simp [runs']⟩, ?_⟩,
    td'.enter gd ns mo runs' sto (by rw [le.wait]; exact names_next nq (by rw [e₁])), rfl, sto, ⟨met, fun τ mτ => ?_⟩, tb.trans tb₀, fun mem => ?_⟩
  · simp only [Mirror, OnBytes.Core.Mirror, update_self, OnBytes.Core.spend_none]
    exact ⟨_, rfl, e, by simp [runs'], le⟩
  · rw [tg] at mτ
    refine (logged_new _ τ mτ).imp_right fun e ⟨_, _, _, c⟩ => (bt ?_).elim
    rw [e, e₁] at c; rw [← tX, show X.transcript.task = _ from c]; rfl
  · simp only [echoOf, tagAt, OnBytes.Core.tagAt, update_self] at mem ⊢
    rw [tg]
    change _ ∈ (sendP _ E.1 (Hop.eval (ora g) (asking E.1.own E.2)).1).2.log.head?.elim ∅ _ at mem
    change (_, rooted _ (sendP _ E.1 (Hop.eval (ora g) (asking E.1.own E.2)).1).2.transcript, (bodyOf (sendP _ E.1 (Hop.eval (ora g) (asking E.1.own E.2)).1).1.1).entry) ∈ _
    generalize (Hop.eval (ora g) (asking E.1.own E.2)).1 = qq at *
    rw [e₁] at mem ⊢
    cases qq
    any_goals (simp [sendP, Sessions.next] at mem; done)
    simp only [Sessions.logged]; rw [if_pos (by exact mem)]; exact .head _
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Core
