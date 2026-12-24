import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreGameEnter
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Approvals.Core (μ₀)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (Plain Heard' Loaded Flows)
variable {g : Fix G} {K : Lens G} {o : Origin G} {H : Path G} {i : Party G} {d d' : Dict G} {z z' : GameState G} {u : Shelf G} {used : Used G}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (rooted_length took_pass logged_sub sendP second)
open MoulinMajority.Adaptive.Lineage (names_map)
variable (td : Tidy d z) {root : Root G} {p : Base G} (st : Seated o)
/-- The steps of a key run before the commit point read the streams within the session alone. -/
theorem key_local {σ} (bt : ¬ isBatch o.t) (ok : o.t.Ok) (s : Goes g o σ H) (h0 : (keyRun g o σ H).2.1.phases 0 = none) :
    ∀ a ∈ (keyRun g o σ H).2.1.batch, ∀ k ∈ a.wait, ∀ r l, Light.Local o.t (k r l) := by
  induction H with
  | nil =>
    simp only [keyRun, eval_dealt]
    exact fun a e => by cases e; exact OnBytes.Core.local_next rfl OnBytes.Core.local_deal
  | cons e H ih =>
    have ih := ih s.tail
    have kf := key_fine bt ok s.tail
    obtain ⟨bd, s'⟩ := id s
    rw [key_cons s.tail] at s' h0 ⊢
    generalize (keyRun g o σ H).2.1 = m at *
    rcases kf with ⟨h₀, a, s₀, k, hb, -, -, -, -, -, -, w, hd, -⟩ | ⟨a, s₀, k, h₀, -⟩
    · rw [eval_replied_early h₀ hb] at s' h0 ⊢
      rcases v : Sessions.took a e.1 e.2.1 (fun _ _ => true) with _ | _ | p <;> rw [v] at s' h0 <;> try cases s'
      obtain ⟨rfl, -⟩ := took_all w hd v
      have lo := ih h₀ a hb k w e.1 (OnBytes.Core.entries s₀ e.1 e.2.1)
      generalize k e.1 (OnBytes.Core.entries s₀ e.1 e.2.1) = p at *
      rcases p with κ | _ | ⟨s₁, k₁⟩ | ⟨y, _⟩
      · dsimp only at h0; rw [entered_eq bt, onward_at] at h0; simp at h0
      · cases s'
      · exact fun _ e => by cases e; exact fun _ e => by cases e; exact lo.2
      · exact y.elim
    · rw [eval_replied_late h₀] at s' h0
      rcases v : Sessions.took a e.1 e.2.1 (fun _ _ => true) with _ | _ | p <;> rw [v] at s' h0 <;> try cases s'
      dsimp only at h0; rw [onward_at] at h0; simp at h0
include td st
/-- The names that come with the reply to round 2 give the run its true streams. -/
theorem late_named {r h} (bt : ¬ isBatch o.t) (dl : Dealt g K o z root p)
    (same : ∀ j ∈ everyone o.t, j ∉ G.corrupt → streams g K o j = early K o.x.i o.x.rid j) {named : Late.Names G}
    (nm : ∀ j ∉ G.corrupt, named j = none) (nm' : ∀ j ∈ everyone o.t, j ∈ G.corrupt → named j = some (streams g K o j)) :
    ∃ w₀, z.1.late Task.plan (.reply p.no r ⟨named, h, ∅⟩) = w₀ ∧ Tidy d (w₀, z.2) ∧ Moved (some p.no) none z (w₀, z.2) ∧ w₀.tables = z.1.tables ∧
    Mirror (w₀, z.2) (firstOf root o.x.rid) (fun _ => False) p (keyRun g o (streams g K o) []).2.1 := by
  obtain ⟨k, e⟩ := party_deal (i := o.x.i) bt
  replace e : second o.t o.x.i = _ := e
  simp only [Dealt, keyRun, eval_dealt, e, Mirror, OnBytes.Core.Mirror, sendP, Sessions.next] at dl ⊢
  obtain ⟨ld, a', ha, ps, dg, head, wait, own, tab⟩ := dl
  replace ha := Option.mem_def.1 ha
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  have ma := List.mem_of_getElem? ha
  have hi : a'.party ∉ G.corrupt := ps ▸ st.honest
  have un := td.unnamed a' ma hi
  have xt : a'.transcript.task = o.t := by rw [dg]; rfl
  let old := a'.own.1.named; let new := Late.renamed old named
  let b : PrepRun G := { a' with
    own := ({ a'.own.1 with named := new }, a'.own.2)
    log := a'.log.modifyHead fun y => (y.1, { y.2 with
      deal := fun b j => y.2.deal b j + (Late.dealOn Task.plan o.t o.x.i new b j - Late.dealOn Task.plan o.t o.x.i old b j) }) }
  have eb : a'.rename Task.plan named = b := by
    rw [PrepRun.rename, if_pos ⟨by rw [dg]; rfl, by rw [wait]; rfl, by rw [xt]; exact fun v => bt (isBatch_iff.trans v)⟩, xt, ps]; simp only [b, ps]; rfl
  have runs : (z.1.late Task.plan (.reply p.no r ⟨named, h, ∅⟩)).runs = z.1.runs.set p.no b := by
    simp only [World.late, List.modify_eq_set_getElem?, ha, Option.map_eq_map, Option.map_some, Option.getD_some, eb]
  have n₀ (j) (c : j ∉ G.corrupt) : new j = none := by simp [new, old, Late.renamed, c, un j c]
  have n₁ (j) (m : j ∈ everyone o.t) (c : j ∈ G.corrupt) : new j = some (streams g K o j) := by simp [new, Late.renamed, c, nm' j m c]
  have o₁ (j) (m : j ∈ everyone o.t) (c : j ∈ G.corrupt) : (old j).getD 0 = early K o.x.i o.x.rid j := by
    have := own.keys j m; simp only [World.own, c, if_true] at this; exact this
  refine ⟨_, rfl, td.set (rids := d.rids) (sids := d.sids) (wides := d.wides) ha runs rfl hi n₀ rfl (td.rids a' ma) td.tables td.passed (td.tasks _ _ ha).2 fun _ _ => rfl,
    ⟨by simp [runs], leaders_set ha runs rfl rfl, fun e n => by rw [runs]; exact List.getElem?_set_ne fun v => n (by rw [v]), fun _ _ _ => rfl, le_rfl,
      List.Subset.refl _, List.Subset.refl _, fun _ _ => id⟩, rfl, ld, b, by simp [runs, lt], ps, dg, ?_, wait, ⟨fun j m => ?_, own.handed, own.dith⟩, tab⟩
  · simp only [b, List.head?_modifyHead, head, List.head?_cons, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, Message.mk.injEq, and_true]
    funext c j
    have add (x y : Streams G) := congrFun (entry_add (t := o.t) (i := o.x.i) o.t.plan x y 0 0 0 0 0 0 c) j
    have nr : Light.Near o.t (⟨early K o.x.i o.x.rid + fun j => (new j).getD 0, 0, 0⟩ : PartyState G) ⟨streams g K o + fun j => (old j).getD 0, 0, 0⟩ := by
      refine ⟨fun j m => ?_, rfl, rfl⟩
      by_cases c : j ∈ G.corrupt
      · simp only [Pi.add_apply, n₁ j m c, o₁ j m c, Option.getD_some]; exact add_comm ..
      · simp only [Pi.add_apply, n₀ j c, old, un j c, same j m c]
    have := congrFun (Light.entry_eq (i := o.x.i) nr o.t.plan c) j
    rw [add, add, Pi.add_apply, Pi.add_apply] at this
    rw [Late.dealOn, Late.dealOn, ← add_sub_assoc, sub_eq_iff_eq_add]; exact this
  · have := own.keys j m
    by_cases c : j ∈ G.corrupt
    · simp only [World.own, b, n₁ j m c, Option.getD_some]
    · simp only [World.own, un j c, Option.getD_none] at this
      simp only [World.own, b, n₀ j c, Option.getD_none, same j m c]; exact this
/-- A reply of a key run before the commit point, or at it. -/
theorem key_early {r h v} (bt : ¬ isBatch o.t) (ld : p.load = none)
    (mi : if H = [] then Dealt g K o z root p ∧ ∀ j ∈ everyone o.t, j ∉ G.corrupt → streams g K o j = early K o.x.i o.x.rid j else Mirror z (firstOf root o.x.rid) (fun _ => False) p (runAt W g K o H).2)
    (s : Sent W g K o ((r, h, v) :: H)) (dry : wrote g K o ((r, h, v) :: H) = none) (hd : Heard' z (firstOf root o.x.rid) (runAt W g K o H).2 o.x.i r h)
    (sh : o.x.i ∈ o.t.parties → ¬ o.t matches .keygen _ → z.2.share o.t o.x.i = some o.share)
    (new : (o.x.i, o.x.s, v) ∉ used) {named : Late.Names G} (nm : ∀ j ∉ G.corrupt, named j = none)
    (nm' : H = [] → ∀ j ∈ everyone o.t, j ∈ G.corrupt → named j = some (streams g K o j)) :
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
  have loc := key_local bt st.ok s.tail
  obtain ⟨bd, sn⟩ := id s
  obtain ⟨w₀, e₀, td₀, mv₀, tb₀, mi₀, a₀, ha₀, dg₀, ps₀⟩ : ∃ w₀, z.1.late Task.plan (.reply p.no r ⟨named, h, ∅⟩) = w₀ ∧ Tidy d (w₀, z.2) ∧
      Moved (some p.no) none z (w₀, z.2) ∧ w₀.tables = z.1.tables ∧ Mirror (w₀, z.2) (firstOf root o.x.rid) (fun _ => False) p (keyRun g o (streams g K o) H).2.1 ∧
      ∃ a ∈ z.1.runs[p.no]?, (a.transcript.task = o.t ∧ a.transcript.past.getLast? = some (firstOf root o.x.rid)) ∧ a.party = o.x.i := by
    split_ifs at mi with c
    · subst c
      obtain ⟨w₀, e₁, e₂, e₃, e₄, e₅⟩ := late_named (r := r) (h := h) td st bt mi.1 mi.2 nm (nm' rfl)
      have := mi.1
      simp only [Dealt, keyRun, eval_dealt, Mirror, OnBytes.Core.Mirror] at this
      obtain ⟨-, a', ha, ps, dg, -⟩ := this
      exact ⟨w₀, e₁, e₂, e₃, e₄, e₅, a', ha, ⟨by rw [dg, sendP, (OnBytes.Core.next_keeps ..).2.1]; rfl, by simp [dg, rooted]⟩, ps.trans (OnBytes.Core.next_keeps ..).1⟩
    · rcases fine with ⟨h0, a, -, -, hb, seat, task, rt, len, -⟩ | ⟨b, -, -, h0, -⟩
      · have := mi
        simp only [Mirror, OnBytes.Core.Mirror, h0, hb] at this
        obtain ⟨-, a', ha, ps, dg, -⟩ := this
        exact ⟨z.1, late_same ha (.inl (by rw [dg, rooted_length rt, len]; simpa using c)), td,
          ⟨rfl, fun _ => le_rfl, fun _ _ => rfl, fun _ _ _ => rfl, le_rfl, List.Subset.refl _, List.Subset.refl _, fun _ _ => id⟩, rfl, mi, a', ha,
          ⟨by rw [dg]; exact task, by simp [dg, rooted]⟩, ps.trans seat⟩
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
    (fun y my => ⟨(hd y my).1, fun j mj c => let ⟨b, u, e⟩ := (hd y my).2 j mj c; ⟨b, tagAt.moved u mv₀, e⟩⟩) (loc h0 a hb k w _ _) nm (fun c => (c.2.2 na).elim) fun _ => rfl
  rw [eval_replied_early h0 hb] at sn dry ⊢
  erw [took_pass w hh own] at sn dry ⊢
  have al' := al.2 r (OnBytes.Core.entries s₀ r h)
  generalize k r (OnBytes.Core.entries s₀ r h) = qq at *
  rcases qq with κ | _ | ⟨s₁, k₁⟩ | ⟨yy, _⟩
  rotate_left
  · cases sn
  · obtain ⟨w', mm, td', mv, tb, mi', tg'⟩ := snd s₁ k₁ rfl
    obtain ⟨wides, dm⟩ := deed_reply td ha₀ ne mm
    exact ⟨_, (w', z.2), ⟨none, dm.trans (by dsimp only; rw [if_neg (lt_irrefl _)]; rfl), mv₀.trans' mv, .inl ⟨rfl, rfl⟩, mi' p.drawn⟩, td'.wides wides, rfl, rfl,
      ⟨fun _ => le_rfl, fun _ => .inl⟩, tb.trans tb₀, fun mem => tg' (by simp only [echoOf, h0] at mem; exact mem)⟩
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
      Approvals.Core.Calm (Approvals.Core.Fin' dd.task) E.2 ∧ Thrift false false E.2 ∧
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
      refine ⟨rfl, Approvals.Core.calm_keying, thrift_keying.map, names_map names_keying, ?_⟩
      rw [bind_map_left, wideIn, Option.filter_some, if_pos (by simpa using new)]; rfl
    | reshare S key ρ =>
      refine ⟨rfl, Approvals.Core.calm_handing, thrift_handing.map, names_map names_handing, ?_⟩
      dsimp only; rw [pure_bind]
      by_cases c : o.x.i ∈ S
      · rw [sh c nofun]; rfl
      · simp only [enteredAt, c, not_false_eq_true, if_true]
  obtain ⟨s', e, mo, runs, le, sto, met, tg⟩ := key_go (or := ora g) (τ := fun _ _ => 0) (r₁ := firstOf root o.x.rid) (c := z.2.runs.length) (a := E.1) (a' := y₀')
    (s := { z.2 with runs := z.2.runs ++ [y₀'] }) (p := E.2) (by simp) (by rw [e₁]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (ns.once (or := ora g) (own := 0)).1
  change (Hop.eval (ora g) (asking E.1.own E.2)).2 = none at dry
  rw [dry] at sto
  have runs' : s'.runs = z.2.runs ++ [e] := by rw [runs]; simp
  have nq := (names_asking (or := ora g) (own := E.1.own) nmz).1
  obtain ⟨wides, dm⟩ := deed_reply td ha₀ ne (go _ s' (en.trans mo))
  have ek := OnBytes.Core.next_keeps E.1 E.1.own (Hop.eval (ora g) (asking E.1.own E.2)).1
  have et : e.transcript.task = o.t := by rw [le.dg, sendP, ek.2.1, e₁]; exact tX
  refine ⟨_, (w', s'), ⟨_, dm.trans (by dsimp only; rw [if_pos (by simp [runs']), dg₀.1, dg₀.2, ps₀]; rfl),
    (mv₀.trans' mv).trans' (.append runs' (tg ▸ logged_sub _)), .inr ⟨rfl, by simp [runs']⟩, ?_⟩,
    td'.enter st.honest gd mo runs' (by rw [le.seat, sendP, ek.1, e₁]) sto (by rw [le.wait]; exact names_next nq (by rw [e₁]))
      (by rw [le.wait, et, Bool.eq_false_iff.2 bt]; exact thrift_next ns (by rw [e₁])), rfl, sto,
    ⟨spent_append runs' fun ⟨_, _, _, c⟩ => (bt (by rw [← et, c]; rfl)).elim, fun τ mτ => ?_⟩, tb.trans tb₀, fun mem => ?_⟩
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
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
