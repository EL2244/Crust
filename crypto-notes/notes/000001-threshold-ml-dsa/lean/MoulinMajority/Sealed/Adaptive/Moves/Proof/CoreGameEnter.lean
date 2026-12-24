import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreGameStart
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
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (rooted_cons rooted_after took_pass late_go logged_sub sendP)
open MoulinMajority.Adaptive.Lineage (names_map names_loading)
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
theorem logged_new {O Q : Type} {R : Q → Type} {i d} {own : O} {old} (p : PartySteps G O Q R β) : ∀ τ ∈ Sessions.logged i d own old p, τ ∈ old ∨ τ.2.1 = d := by
  intro τ m
  cases p <;> simp only [Sessions.logged] at m
  case send => split_ifs at m; exacts [(List.mem_cons.1 m).elim (fun e => .inr (by rw [e])) .inl, .inl m]
  all_goals exact .inl m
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
theorem feed_early {r h v} (bt : isBatch o.t) (ld : p.load = none) (mi : Mirror z (firstOf root o.x.rid) (fun _ => False) p (runAt W g K o H).2)
    (s : Sent W g K o ((r, h, v) :: H)) (q : r.request.1 = []) (hd : Heard' z (firstOf root o.x.rid) (runAt W g K o H).2 o.x.i r h)
    (known : o.x.i ∈ o.t.rounders → u.sown.lookup o.x = some (seeds g o.x)) (sh : z.2.share o.t o.x.i = some o.share) :
    let y := runAt W g K o ((r, h, v) :: H); let salt := ((r :: H.map (·.1)).getLastD {}).sid
    ∃ d' z', (∃ n, rights g (deed (.reply p.no r ⟨fun _ => none, h, ∅⟩ (some (o.x, salt, false)))) (d, z, u, used) = .pure ((y.1.1, n), d', z', u, used) ∧
          Moved (some p.no) none z z' ∧ (n = none ∧ z'.2.runs.length = z.2.runs.length ∨ n = some z.2.runs.length ∧ z'.2.runs.length = z.2.runs.length + 1) ∧
          ∀ dr, Mirror z' (firstOf root o.x.rid) (fun _ => False) { p with load := n, drawn := dr } y.2) ∧
      Tidy d' z' ∧ d'.sids = d.sids ∧ z'.2.stored = z.2.stored ∧ Plain z z' ∧ z'.1.tables = z.1.tables ∧
      (o.x.i ∈ echoOf y.2 → tagAt z' (firstOf root o.x.rid) y.2 o.x.i (bodyOf y.1.1)) := by
  intro y salt
  have ad := admits bt st.ok st.mem
  rw [run_batch bt] at mi hd; rw [sent_batch bt] at s
  have ey : y = _ := (run_batch bt).trans (OnBytes.Core.batch_cons (e := (r, h)) (H := flat H) q)
  obtain ⟨bd, sn⟩ := id s
  replace sn : y.1.1 = .sent bd := by rw [show y = _ from run_batch bt]; exact sn
  have s₀ : OnBytes.Core.Sent (formOf W) (seenBy g K o.x.i o.ring) noKeys o.recs o.t o.x (flat H) := s.tail ad
  obtain ⟨a, hb, seat, task, ea, -⟩ := s₀.fine ad
  have w₂ := (s₀.waits ad).2
  have past : (batchAt (formOf W) (seenBy g K o.x.i o.ring) noKeys o.recs o.t o.x (flat H)).2.phases 0 = none → ∀ x ∈ a.transcript.past, x.request.1 = [] := fun h0 => by
    rcases s₀.cases ad with ⟨-, -, a₁, _, _, e₁, e₂, -⟩ | ⟨-, -, -, _, _, _, e₁, -⟩
    · cases hb.symm.trans e₁; rw [e₂]
      intro x mx; rcases List.mem_append.1 mx with mx | mx
      · obtain ⟨e, me, rfl⟩ := List.mem_map.1 mx; exact quiet_past ad s₀ e me
      · cases List.mem_singleton.1 mx; rfl
    · cases h0.symm.trans e₁
  clear_value y
  generalize (batchAt (formOf W) (seenBy g K o.x.i o.ring) noKeys o.recs o.t o.x (flat H)).2 = m at *
  rcases h0 : m.phases 0 with _ | b
  swap; · simp only [Mirror, OnBytes.Core.Mirror, h0, ld] at mi; obtain ⟨_, ⟨⟩, -⟩ := mi
  obtain ⟨k, ⟨s, bm⟩, w, hh⟩ := w₂ h0 a hb
  obtain ⟨rt, len, -, lo⟩ := ea h0
  obtain ⟨a', ha, ps, dg⟩ : ∃ a', z.1.runs[p.no]? = some a' ∧ a'.party = o.x.i ∧ a'.transcript = rooted (firstOf root o.x.rid) a.transcript := by
    simp only [Mirror, OnBytes.Core.Mirror, h0, hb] at mi; obtain ⟨-, a', ha, ps, dg, -⟩ := mi; exact ⟨a', ha, ps.trans seat, dg⟩
  have xt : a'.transcript.task = o.t := by rw [dg]; exact task
  let X := OnBytes.Core.tookBy o.x.i (OnBytes.Core.coinsAt (seenBy g K o.x.i o.ring) o.t o.x (flat H) r) a r h
  have eX : X = tookWith o.t a r h X.own.dither := by simp only [X, OnBytes.Core.tookBy, tookWith, task]
  obtain ⟨own, snd, dn⟩ := feed_core (g := g) (u := u) (used := used) (x := (o.x, salt, false)) (named := fun _ => none) (v := X.own.dither)
    (late_same ha (.inr (xt ▸ bt))) td mi h0 hb seat st.honest task rt w hh hd (lo k w _ _) (fun _ _ => rfl) (fun c => by
      obtain ⟨c₁, c₂, c₃⟩ := c
      obtain rfl : H = [] := List.length_eq_zero_iff.1 (by rw [len, flat, List.length_map] at c₁; omega)
      refine ⟨rfl, known c₂, ?_⟩
      simp only [X, OnBytes.Core.tookBy, c₁, task, c₂, OnBytes.Core.coinsAt, salt]; simp [c₃, c₂, flat]; rfl) (fun c => by simp only [X, OnBytes.Core.tookBy, task, if_neg c])
  rw [← eX] at snd dn
  have ne : a'.transcript.past ≠ [] := by simp [dg, rooted]
  obtain ⟨dn', nd⟩ := OnBytes.Core.before_eval (D := formOf W) (o := ora g) (κ := OnBytes.Core.streams (seenBy g K o.x.i o.ring) noKeys o.x.i o.x.rid)
    (τ := fun _ _ => 0) (ok := fun _ _ _ => true) (i := o.x.i) (l := mine o.recs o.x.i) (c := OnBytes.Core.coinsAt (seenBy g K o.x.i o.ring) o.t o.x (flat H) r) (tags := 0) hb h0 q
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
    let y₀' : OnlineRun G := ⟨o.x.i, rooted (firstOf root o.x.rid) X.transcript.afterCommit, (code o.x.rid, y₀.own), [], none, none⟩
    obtain ⟨s', e, mo, runs, le, -, sto, met, tg, yw, yn⟩ := late_go (o := ora g) (κ := OnBytes.Core.streams (seenBy g K o.x.i o.ring) noKeys o.x.i o.x.rid)
      (τ := fun _ _ => 0) (ok := fun _ _ _ => true) (t := X.transcript.task) (r₁ := firstOf root o.x.rid) (c := z.2.runs.length) (a := y₀) (a' := y₀')
      (s := { z.2 with runs := z.2.runs ++ [y₀'] })
      (p := some <$> openMaskedKey X.transcript.afterCommit.task o.x.i key (X.transcript.afterCommit.reply 4).word k'.revealed) (by simp)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (names_map names_loading)
    generalize Hop.eval (answers (ora g) _ (fun _ _ => 0) fun _ _ _ => true) (proceed X.transcript.task y₀ _) = yy at *
    have runs' : s'.runs = z.2.runs ++ [e] := by rw [runs]; simp
    have Et : (rooted (firstOf root o.x.rid) X.transcript.afterCommit).task = .batch S' key n' := xa
    have mm := go yy.1.1 s' (by
      rw [← mo, ← fixed_down, ← low_settle (wideIn used (o.x, salt, false))]
      simp only [State.enter, Et, y₀', y₀, OnBytes.Core.enteredBy, xa, sh', pure_bind, r4]
      rw [show X.transcript.task = o.t from task])
    obtain ⟨wides, dm⟩ := deed_reply td ha ne mm
    have ek := OnBytes.Core.next_keeps y₀ y₀.own (Hop.eval (ora g) (Sessions.asked
      (some <$> openMaskedKey X.transcript.afterCommit.task o.x.i key (X.transcript.afterCommit.reply 4).word k'.revealed : PostCommit G (Option ReadyBatch))))
    have qt : ∀ x ∈ (rooted (firstOf root o.x.rid) X.transcript.afterCommit).past, x.request.1 = [] := fun x mx => by
      rcases List.mem_append.1 mx with mx | mx
      · rcases after_sub _ x (List.dropLast_subset _ mx) with mx | rfl
        · exact (List.mem_cons.1 mx).elim (fun v => v ▸ q) (past h0 x)
        · rfl
      · cases List.mem_singleton.1 mx; rfl
    refine ⟨_, (w', s'), ⟨_, dm.trans (by dsimp only; rw [if_pos (by simp [runs']), ps]; rfl), mv.trans' (.append runs' (tg ▸ logged_sub _)),
      .inr ⟨rfl, by simp [runs']⟩, fun dr => ?_⟩, td'.enter st.honest (by rw [Et]; rw [xa]; exact Approvals.Core.calm_loading) mo runs' (by rw [le.seat, yn, ek.1]; rfl) sto (by
        rw [le.wait, yn, ← asking_fst (own := y₀.own)]; exact names_next (names_asking (names_map names_loading)).1 rfl) (by
        rw [le.wait, yn, ← asking_fst (own := y₀.own)]; exact thrift_next (thrift_map names_loading) rfl), rfl, sto,
      ⟨spent_append runs' fun _ => by rw [le.dg, yn, ek.2.1]; exact qt, fun τ mτ => ?_⟩, tb, fun mem => ?_⟩
    · simp only [Mirror, OnBytes.Core.Mirror, update_self, OnBytes.Core.spend_none]
      exact ⟨_, rfl, e, by simp [runs'], le⟩
    · rw [tg] at mτ
      refine (logged_new _ τ mτ).imp_right fun e _ x mx => ?_
      rw [e] at mx
      exact qt x (List.mem_of_mem_head? mx)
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
    obtain ⟨w', mm, td', mv, tb, mi', tg'⟩ := snd s₁ k₁ rfl
    obtain ⟨wides, dm⟩ := deed_reply td ha ne mm
    exact ⟨_, (w', z.2), ⟨none, dm.trans (by dsimp only; rw [if_neg (lt_irrefl _)]; rfl), mv, .inl ⟨rfl, rfl⟩, mi'⟩, td'.wides wides, rfl, rfl,
      ⟨fun _ => le_rfl, fun _ => .inl⟩, tb, fun mem => tg' (by simp only [echoOf, h0] at mem; exact mem)⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
