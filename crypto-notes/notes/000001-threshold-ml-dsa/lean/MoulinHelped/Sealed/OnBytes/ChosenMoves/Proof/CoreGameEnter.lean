import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreGameStart
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Approvals.Core (μ₀)
open MoulinHelped.Sealed.OnBytes.Core (Plain Heard' Loaded Flows)
variable {g : Fix G} {K : Keys G} {o : Origin G} {H : Path G} {i : Party G} {d d' : Dict G} {z z' : GameState G} {u : Shelf G} {used : Used G}
open MoulinHelped.Sealed.OnBytes.Core (rooted_cons rooted_after took_pass late_go logged_sub sendP)
open MoulinHelped.Lineage (names_map names_loading names_keying names_handing)
variable (td : Tidy d z) {root : Root G} {p : Base G} (st : Seated o)
theorem after_sub (d : Transcript G) : ∀ r ∈ d.afterCommit.past, r ∈ d.past ∨ r = {} := by
  unfold Transcript.afterCommit; split_ifs
  · exact fun _ m => .inl m
  · intro r m
    simp only [List.mem_reverse, List.mem_append, List.mem_cons] at m
    rcases m with m | rfl | m
    · exact .inl (List.mem_reverse.1 (List.mem_of_mem_take m))
    · rw [Transcript.reply, List.getD_eq_getElem?_getD]
      rcases e : d.past.reverse[7 - 1]? with _ | x
      exacts [.inr rfl, .inl (List.mem_reverse.1 (List.mem_of_getElem? e))]
    · exact .inl (List.mem_reverse.1 (List.mem_of_mem_drop m))
theorem names_next {P} {a : Phase G} {q : PostCommit G (Option ReadyBatch)} (h : Lineage.Names P q) (w : a.wait = none) :
    ∀ k ∈ (Sessions.next a a.own q).wait, ∀ r l, Lineage.Names P (k r l) := by
  cases q with
  | send m k => exact fun _ e => by cases e; exact h
  | _ => exact fun _ e => by cases w.symm.trans e
theorem quiet_past {D : Form G Unit} {g K recs t x} (ad : Admits (Sown.i x) (mine recs x.i) t) {H : Hist G} (s : OnBytes.Core.Sent D g K recs t x H) :
    ∀ e ∈ H, e.1.request.1 = [] := by
  induction H with
  | nil => nofun
  | cons e H ih => exact fun y m => (List.mem_cons.1 m).elim (fun v => v ▸ s.plain ad) (ih (s.tail ad) y)
include td st
/-- A reply of a batch before the commit point, or at it. -/
theorem feed_early {r h v} (bt : isBatch o.t) (ld : p.load = none) (mi : Mirror z (firstOf root o.x.rid) o.t (lined g K o) (fun _ => False) p (runAt W g K o H).2)
    (s : Sent W g K o ((r, h, v) :: H)) (q : r.request.1 = []) (hd : Heard' z (firstOf root o.x.rid) (runAt W g K o H).2 o.x.i r h)
    (known : o.x.i ∈ o.t.rounders → u.sown.lookup o.x = some (seeds g o.x)) (sh : z.2.share o.t o.x.i = some o.share) :
    let y := runAt W g K o ((r, h, v) :: H); let salt := ((r :: H.map (·.1)).getLastD {}).sid
    ∃ d' z', (∃ n, rights g (deed (.reply p.no r ⟨fun _ => none, h, ∅⟩ (some (o.x, salt, false)))) (d, z, u, used) = .pure ((y.1.1, n), d', z', u, used) ∧
          Moved (some p.no) none z z' ∧ (n = none ∧ z'.2.runs.length = z.2.runs.length ∨ n = some z.2.runs.length ∧ z'.2.runs.length = z.2.runs.length + 1) ∧
          ∀ dr, Mirror z' (firstOf root o.x.rid) o.t (lined g K o) (fun _ => False) { p with load := n, drawn := dr } y.2) ∧
      Tidy d' z' ∧ d'.sids = d.sids ∧ z'.2.stored = z.2.stored ∧ Plain z z' ∧ z'.1.tables = z.1.tables ∧
      (o.x.i ∈ echoOf y.2 → tagAt z' (firstOf root o.x.rid) y.2 o.x.i (bodyOf y.1.1)) := by
  intro y salt
  have ad := admits bt st.ok st.mem
  rw [run_batch bt] at mi hd; rw [sent_batch bt] at s
  have ey : y = _ := (run_batch bt).trans (OnBytes.Core.batch_cons (e := (r, h)) (H := flat H) q)
  obtain ⟨bd, sn⟩ := id s
  replace sn : y.1.1 = .sent bd := by rw [show y = _ from run_batch bt]; exact sn
  have s₀ : OnBytes.Core.Sent (formOf W) (narrow g) (keysOf g K o.x.i o.ring) o.recs o.t o.x (flat H) := s.tail ad
  obtain ⟨a, hb, seat, task, ea, -⟩ := s₀.fine ad
  have w₂ := (s₀.waits ad).2
  have past : (batchAt (formOf W) (narrow g) (keysOf g K o.x.i o.ring) o.recs o.t o.x (flat H)).2.phases 0 = none → ∀ x ∈ a.transcript.past, x.request.1 = [] := fun h0 => by
    rcases s₀.cases ad with ⟨-, -, a₁, _, _, e₁, e₂, -⟩ | ⟨-, -, -, _, _, _, e₁, -⟩
    · cases hb.symm.trans e₁; rw [e₂]
      intro x mx; rcases List.mem_append.1 mx with mx | mx
      · obtain ⟨e, me, rfl⟩ := List.mem_map.1 mx; exact quiet_past ad s₀ e me
      · cases List.mem_singleton.1 mx; rfl
    · cases h0.symm.trans e₁
  clear_value y
  generalize (batchAt (formOf W) (narrow g) (keysOf g K o.x.i o.ring) o.recs o.t o.x (flat H)).2 = m at *
  rcases h0 : m.phases 0 with _ | b
  swap; · simp only [Mirror, OnBytes.Core.Mirror, h0, ld] at mi; obtain ⟨_, ⟨⟩, -⟩ := mi
  obtain ⟨k, ⟨s, bm⟩, w, hh⟩ := w₂ h0 a hb
  obtain ⟨rt, len, sm, df⟩ := ea h0
  replace df := df k w r (OnBytes.Core.entries s r h)
  obtain ⟨a', ha, dg⟩ : ∃ a', z.1.runs[p.no]? = some a' ∧ a'.transcript = rooted (firstOf root o.x.rid) a.transcript := by
    simp only [Mirror, OnBytes.Core.Mirror, h0, hb] at mi; obtain ⟨-, a', ha, -, dg, -⟩ := mi; exact ⟨a', ha, dg⟩
  have xt : a'.transcript.task = o.t := by rw [dg]; exact task
  let X := OnBytes.Core.tookBy o.x.i (OnBytes.Core.coinsAt (narrow g) o.t o.x (flat H) r) a r h
  have eX : X = tookWith o.t a r h X.own.dither := by simp only [X, OnBytes.Core.tookBy, tookWith, task]
  obtain ⟨own, snd, dn⟩ := feed_core (g := g) (u := u) (used := used) (x := (o.x, salt, false)) (named := fun _ => none) (v := X.own.dither)
    (late_same ha (.inr (xt ▸ bt))) td mi h0 hb seat st.honest task rt w hh hd (fun c => by
      obtain ⟨c₁, c₂, c₃⟩ := c
      obtain rfl : H = [] := List.length_eq_zero_iff.1 (by rw [len, flat, List.length_map] at c₁; omega)
      refine ⟨rfl, known c₂, ?_⟩
      simp only [X, OnBytes.Core.tookBy, c₁, task, c₂, OnBytes.Core.coinsAt, salt]; simp [c₃, c₂, flat]) (fun c => by simp only [X, OnBytes.Core.tookBy, task, if_neg c])
  rw [← eX] at snd dn
  have off : OnBytes.Core.Off X.own.streams (lined g K o) := by rw [show X.own.streams = _ from sm]; exact OnBytes.Core.off_lined _ _ _ _
  have ne : a'.transcript.past ≠ [] := by simp [dg, rooted]
  obtain ⟨dn', nd⟩ := OnBytes.Core.before_eval (D := formOf W) (o := ora g) (κ := OnBytes.Core.streams (narrow g) (keysOf g K o.x.i o.ring) o.x.i o.x.rid)
    (τ := fun _ _ => 0) (ok := fun _ _ _ => true) (i := o.x.i) (l := mine o.recs o.x.i) (c := OnBytes.Core.coinsAt (narrow g) o.t o.x (flat H) r) (tags := 0) hb h0 q
    (took_pass w hh own)
  by_cases c : ∃ k', k r (OnBytes.Core.entries s r h) = .done k'
  · obtain ⟨k', c⟩ := c
    obtain ⟨w', td', mv, tb, go⟩ := dn k' c
    obtain ⟨S, key, n, S', n', bt', at'⟩ := OnBytes.Core.after_batched ad.2.1
    have xa : X.transcript.afterCommit.task = .batch S' key n' := by rw [Transcript.after_t]; exact (congrArg _ task).trans at'
    rw [ey, OnBytes.Core.calm]; erw [dn' k' c]; rw [OnBytes.Core.commit_eval xa]
    obtain ⟨-, -, r4⟩ := rooted_after (r₁ := firstOf root o.x.rid) (d := X.transcript) rt.cons
    let y₀ := OnBytes.Core.enteredBy o.x.i (mine o.recs o.x.i) X k'
    have mem : o.x.i ∈ (Task.batch S key n : Task G).parties := bt' ▸ ad.2.2.1
    have sh' : share (mine o.recs o.x.i) (.batch S' key n') o.x.i = z.2.share (.batch S' key n') o.x.i := by
      rw [bt'] at sh
      simp only [State.share, if_pos mem] at sh
      rw [mine_recs]; simp only [share, State.share, sh, Origin.recs, bt', keyIn]; simp
    obtain ⟨do₁, do₂⟩ := (c ▸ df : OnBytes.Core.Deaf (.done k')) o.x.i X.own _ off
    let π := padOver o.x.i o.t.holders (lined g K o) .online
    rw [do₁, show o.t.padSet o.x.i = o.t.holders by rw [bt']; rfl] at go
    let y₀' : OnlineRun G := ⟨o.x.i, rooted (firstOf root o.x.rid) X.transcript.afterCommit,
      (code o.x.rid, update (k'.out o.x.i X.own + Pi.single .pad π) .key (y₀.own .key)), [], none, none⟩
    have same : OnBytes.Core.Same y₀.own y₀'.own.2 := fun x n₁ _ => by
      by_cases c : x = .key
      · subst c; simp only [y₀', update_self]
      · simp only [y₀', y₀, OnBytes.Core.enteredBy, update_of_ne c, Pi.add_apply, Pi.single_eq_of_ne n₁, add_zero]
    obtain ⟨s', mo, runs, le, fl, sto, met, fa, tg, yw, yn, pu⟩ := late_go (o := ora g) (κ := OnBytes.Core.streams (narrow g) (keysOf g K o.x.i o.ring) o.x.i o.x.rid)
      (τ := fun _ _ => 0) (ok := fun _ _ _ => true) (t := X.transcript.task) (r₁ := firstOf root o.x.rid) (c := z.2.runs.length) (a := y₀) (a' := y₀')
      (s := { z.2 with runs := z.2.runs ++ [y₀'] })
      (p := some <$> openMaskedKey X.transcript.afterCommit.task o.x.i key (X.transcript.afterCommit.reply 4).word k'.revealed) (by simp)
      ⟨rfl, rfl, same, rfl, rfl, rfl⟩ rfl ⟨names_map names_loading, OnBytes.Core.numb_loading _ _ _ _ _⟩
    rw [ey, OnBytes.Core.calm] at sn; erw [dn' k' c] at sn; rw [OnBytes.Core.commit_eval xa] at sn
    obtain ⟨p₁, p₂⟩ := pu fun b e => by have := yw.symm.trans sn; rw [e] at this; cases this
    rw [p₁] at mo
    have nr := OnBytes.Core.next_sent (a := y₀) rfl (yw.symm.trans sn)
    rw [← yn] at nr
    obtain ⟨kp, -⟩ := OnBytes.Core.proceed_keeps (o := ora g) (κ := OnBytes.Core.streams (narrow g) (keysOf g K o.x.i o.ring) o.x.i o.x.rid) (τ := fun _ _ => 0)
      (ok := fun _ _ _ => true) (t := X.transcript.task) y₀
      (some <$> openMaskedKey X.transcript.afterCommit.task o.x.i key (X.transcript.afterCommit.reply 4).word k'.revealed)
    generalize (settled y₀' _).2 = e at runs le p₂
    generalize Hop.eval (answers (ora g) _ (fun _ _ => 0) fun _ _ _ => true) (proceed X.transcript.task y₀ _) = yy at *
    have runs' : s'.runs = z.2.runs ++ [e] := by rw [runs]; simp
    have Et : (rooted (firstOf root o.x.rid) X.transcript.afterCommit).task = .batch S' key n' := xa
    have mm := go yy.1.1 s' (by
      rw [← mo, ← fixed_down, ← low_settle (wideIn used (o.x, salt, false))]
      simp only [State.enter, Et, y₀', y₀, OnBytes.Core.enteredBy, xa, sh', update_self, pure_bind, r4]; rfl)
    refine ⟨_, (w', s'), ⟨_, (deed_reply td ha ne mm).trans (by dsimp only; rw [if_pos (by simp [runs'])]; rfl), mv.trans' (.append runs' (tg ▸ logged_sub _) fa),
      .inr ⟨rfl, by simp [runs']⟩, fun dr => ?_⟩, td'.enter (by rw [Et]; rw [xa]; exact Approvals.Core.good_loading) (by rw [Et]; exact id) mo runs' sto
        (fun k hk r l => ((fl k (le.wait ▸ hk) r l).1).mono fun _ v => v.elim), rfl, sto,
      plain_of (dd := rooted (firstOf root o.x.rid) X.transcript.afterCommit) met fa (fun τ mτ => logged_new _ τ (tg ▸ mτ)) fun _ x mx => ?_, tb, fun mem => ?_⟩
    · simp only [Mirror, OnBytes.Core.Mirror, update_self, OnBytes.Core.spend_none]
      refine ⟨_, rfl, e, by simp [runs'], le, ?_, fun pool mp => by rw [nr] at mp; cases mp⟩
      rw [p₂, kp]
      simp only [y₀']
      rw [update_of_ne (by nofun), Pi.add_apply, do₂, zero_add, Pi.single_eq_same]; rfl
    · rcases List.mem_append.1 (List.mem_of_mem_head? mx) with mx | mx
      · rcases after_sub _ x (List.dropLast_subset _ mx) with mx | rfl
        · exact (List.mem_cons.1 mx).elim (fun v => v ▸ q) (past h0 x)
        · rfl
      · cases List.mem_singleton.1 mx; rfl
    · simp only [echoOf, tagAt, OnBytes.Core.tagAt, update_self] at mem ⊢
      rw [tg, yw, yn]; rw [yn] at mem
      generalize Hop.eval (ora g) (Sessions.asked _) = qq at *
      cases qq
      any_goals (simp [Sessions.next, y₀, OnBytes.Core.enteredBy] at mem; done)
      simp only [Sessions.logged]; rw [if_pos (by exact mem)]; exact .head _
  · obtain ⟨tg, e⟩ := nd fun k' e => c ⟨k', e⟩
    rw [ey, OnBytes.Core.calm] at sn ⊢; erw [e] at sn ⊢
    generalize k r (OnBytes.Core.entries s r h) = qq at *
    rcases qq with _ | _ | ⟨s₁, k₁⟩ | ⟨yy, _⟩
    iterate 2 cases sn
    swap; · exact yy.elim
    obtain ⟨w', mm, td', mv, tb, mi', tg'⟩ := snd s₁ k₁ rfl (df.1 X.own _ off)
    exact ⟨d, (w', z.2), ⟨none, (deed_reply td ha ne mm).trans (by dsimp only; rw [if_neg (lt_irrefl _)]; rfl), mv, .inl ⟨rfl, rfl⟩, mi'⟩, td', rfl, rfl,
      plain_same rfl, tb, fun mem => tg' (by simp only [echoOf, h0] at mem; exact mem)⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
