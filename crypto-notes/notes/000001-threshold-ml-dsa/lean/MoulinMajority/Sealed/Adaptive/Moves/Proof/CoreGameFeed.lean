import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreGameEarly
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreGameLate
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
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (take_pass rooted_cons rooted_length rooted_sid rooted_after)
variable {t : Task G} {rid : Dig} {root : Root G} {p : Base G} {m : Memory G} {a : Batch G} {w₀ : World G} {r : Broadcast G} {h : Bool → Party G → Vals}

/-- The run after it has taken a reply, with the dithers v. -/
def tookWith (t : Task G) (a : Batch G) (r : Broadcast G) (h : Bool → Party G → Vals) (v : ℕ → Pair) : Batch G :=
  { a with transcript := ⟨t, r :: a.transcript.past⟩, wait := none, own := ⟨a.own.streams, t.receives a.transcript.past.length a.own.received h, v⟩ }
/-- The wide integers that a move reads. -/
def wideIn (used : Used G) (x : Sown G × Dig × Bool) : Low G Vals :=
  ((some x).filter fun o => o.2.2 ∧ (o.1.i, o.1.s, o.2.1) ∉ used).elim (down drawWideMask) fun o => wideOf <$> peek (.wide o.1.i o.1.s o.2.1)
/-- A reply before the commit point, which the run takes in the world w₀ after the new names. It sends, or it enters the steps after the commit point. -/
theorem feed_core {k s bm v named} {x : Sown G × Dig × Bool} (e₀ : z.1.late Task.plan (.reply p.no r ⟨named, h, ∅⟩) = w₀) (td : Tidy d (w₀, z.2))
    (mi : Mirror (w₀, z.2) (firstOf root rid) (fun _ => False) p m) (h0 : m.phases 0 = none) (hb : m.batch = some a) (seat : a.party = i) (hi : i ∉ G.corrupt)
    (task : a.transcript.task = t) (rt : Sessions.Rooted a.transcript.past) (w : a.wait = some k) (hh : a.log.head? = some (s, bm))
    (hd : Heard' (w₀, z.2) (firstOf root rid) m i r h) (lo : Light.Local t (k r (OnBytes.Core.entries s r h))) (nm : ∀ j ∉ G.corrupt, named j = none)
    (dr : a.transcript.past.length = 1 ∧ i ∈ t.rounders ∧ t.attempts ≠ 0 →
      x.2.2 = false ∧ u.sown.lookup x.1 = some (seeds g x.1) ∧ v = nth (OnBytes.Core.dithers (narrow g) x.1 x.2.1))
    (nd : ¬ (a.transcript.past.length = 1 ∧ i ∈ t.rounders ∧ t.attempts ≠ 0) → v = a.own.dither) : let X := tookWith t a r h v
    (s.lists → OnBytes.Core.entries s r h a.party = bm.entry a.party) ∧
    (∀ s₁ k₁, k r (OnBytes.Core.entries s r h) = .send s₁ k₁ → ∃ w', let m' : Memory G := { m with batch := some (Sessions.next X X.own (.send s₁ k₁)) }
      plays g (move (.reply p.no r ⟨named, h, ∅⟩) (some x)) (z, u, used) = .pure (.sent (s₁.body X.own), (w', z.2), u, usedBy (some x) used) ∧
      Tidy d (w', z.2) ∧ Moved (some p.no) none (w₀, z.2) (w', z.2) ∧ w'.tables = w₀.tables ∧
      (∀ dr, Mirror (w', z.2) (firstOf root rid) (fun _ => False) { p with load := none, drawn := dr } m') ∧
      (i ∈ s₁.echo → tagAt (w', z.2) (firstOf root rid) m' i (s₁.body X.own))) ∧
    ∀ κ, k r (OnBytes.Core.entries s r h) = .done κ → ∃ w', Tidy d (w', z.2) ∧ Moved (some p.no) none (w₀, z.2) (w', z.2) ∧ w'.tables = w₀.tables ∧
      ∀ y s', fixed g (State.enter (hooks (wideIn used x)) ⟨i, rooted (firstOf root rid) X.transcript.afterCommit, code rid, code rid, κ.revealed,
          κ.out i X.own + Pi.single .pad (padOver i t.parties X.own.streams .online)⟩ z.2) = .pure (y, s') →
        plays g (move (.reply p.no r ⟨named, h, ∅⟩) (some x)) (z, u, used) = .pure (y, (w', s'), u, usedBy (some x) used) := by
  intro X
  simp only [Mirror, OnBytes.Core.Mirror, h0, hb] at mi
  obtain ⟨-, a', ha, ps, dg, head, wait, own, tab⟩ := mi
  replace ha := Option.mem_def.1 ha
  obtain ⟨ownT, auth⟩ := hd (s.echo, s.lists, s.spread, bm) (by simp [lastOf, h0, hb, hh])
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  have ma := List.mem_of_getElem? ha
  have xt : a'.transcript.task = t := by rw [dg]; exact task
  have hi' : a'.party ∉ G.corrupt := by rw [ps, seat]; exact hi
  have sid : a'.transcript.sid = some (sidOf t root rid) := by rw [dg]; exact rooted_sid.trans (by rw [task])
  obtain ⟨T, hT⟩ : ∃ T, w₀.tables.lookup (sidOf t root rid) = some T := by rw [sid] at tab; exact Option.isSome_iff_exists.1 tab
  let pr : Private G := ⟨named, h, ∅⟩
  have len' : a'.transcript.past.length = a.transcript.past.length := by rw [dg, rooted_length rt]
  have pos : a.transcript.past.length ≠ 0 := by obtain ⟨l, e⟩ := rt; simp [e]
  have tk := take_pass (a := a') (tags := w₀.tags) (apart := fun j => a'.transcript.past.length = 2 ∧ w₀.KeysDiffer a' j) (named := named) (r := r) (h := h)
    (wait.trans w) (head.trans hh) (by rw [ps, seat]; exact ownT) (by
      rw [ps, seat, dg]; intro j mj c
      refine ⟨fun ap => ap.2.elim (· (td.unnamed a' ma hi' j c)) fun ⟨o, mo, no⟩ => no (td.unnamed o (List.mem_of_find?_eq_some mo)
        ((of_decide_eq_true (List.find?_some (p := fun b : PrepRun G => decide (b.party = j ∧ b.transcript.sid.isSome ∧ b.transcript.sid = a'.transcript.sid)) mo)).1 ▸ c) _ hi'), ?_⟩
      obtain ⟨f, hf, v⟩ := auth j mj c; simp only [OnBytes.Core.tagAt, h0, hb] at hf; exact ⟨_, hf, v⟩)
  have hr : w₀.hears p.no r pr = some (.inr (k r (OnBytes.Core.entries s r h))) := by
    simp only [World.hears, ha, Option.bind_eq_bind, Option.bind_some, pr, tk]
    simp only [len', pos, false_and, if_false]; rfl
  let X' := heard a' r pr v
  have dg' : X'.transcript = rooted (firstOf root rid) X.transcript := by
    show (⟨a'.transcript.task, r :: a'.transcript.past⟩ : Transcript G) = rooted _ ⟨t, r :: a.transcript.past⟩
    rw [← task, rooted_cons rt, ← dg]
  have sid' : X'.transcript.sid = some (sidOf t root rid) := by rw [dg']; exact rooted_sid
  have ow (w : World G) (c : w.tables = w₀.tables) (b : PrepRun G) (e₁ : b.transcript = X'.transcript) (e₂ : b.own = X'.own) (e₃ : b.party = a'.party) :
      Light.Near t (w.own b) X.own := by
    rw [own_eq (e₁ ▸ sid') (c ▸ hT)]
    rw [own_eq sid hT, task] at own
    simp only [ownWith, e₂, e₃, X', X, heard, tookWith, len', pos, if_false, xt]
    exact ⟨own.keys, by rw [← own.handed]; rfl, rfl⟩
  have drawn {M : Type → Type 1} [Monad M] (μ : Mode G (StateT (State G) M)) : w₀.drawn μ ⟨a'.transcript.task, r :: a'.transcript.past⟩ = pure w₀ := by
    rw [World.drawn, show (⟨a'.transcript.task, r :: a'.transcript.past⟩ : Transcript G).sid = _ from sid']; simp only [hT, Option.isSome_some, if_true]
  have dd : Draws a' ↔ a.transcript.past.length = 1 ∧ i ∈ t.rounders ∧ t.attempts ≠ 0 := by rw [Draws, len', xt, ps, seat]
  have go {yy w' s'} (e : fixed g (w₀.settle (coded (fed false (u, used) (some x))) p.no X' (k r (OnBytes.Core.entries s r h)) z.2) = .pure ((yy, w'), s')) :=
    reply_move (u := u) (used := used) e₀ ha hr nm (by rw [drawn]; rfl) (fun c => dr (dd.1 c)) (fun c => (nd (mt dd.2 c)).trans own.dith.symm) e
  have tidy {w' : World G} {b : PrepRun G} (runs : w'.runs = w₀.runs.set p.no b) (e₁ : b.transcript = X'.transcript) (e₂ : b.own = X'.own) (e₃ : b.party = a'.party) (tb : w'.tables = w₀.tables)
      (cm : ∀ x ∈ w'.committed, x.2 = 0) : Tidy d (w', z.2) :=
    td.set (rids := d.rids) (sids := d.sids) (wides := d.wides) ha runs e₃ hi' (fun j c => by simp only [e₂, X', heard, len', pos, if_false]; exact td.unnamed a' ma hi' j c) (by rw [e₁]; rfl)
      (fun I e => td.rids a' ma I (by rw [e₁, sid'] at e; rwa [sid])) (tb ▸ td.tables) cm
      ((td.tasks _ _ ha).2.trans (by rw [e₁]; show _ = Option.map _ (r :: a'.transcript.past).getLast?; rw [List.getLast?_cons_of_ne_nil (by intro c; simp [c] at len'; exact pos len'.symm)]))
      fun _ _ => rfl
  have moved {w' : World G} {b : PrepRun G} (runs : w'.runs = w₀.runs.set p.no b) (e₁ : b.transcript = X'.transcript) (e₃ : b.party = a'.party) (tb : w'.tables = w₀.tables)
      (tg : w₀.tags ⊆ w'.tags) : Moved (some p.no) none (w₀, z.2) (w', z.2) :=
    ⟨by simp [runs], leaders_set ha runs e₃ (by rw [e₁]; rfl), fun e n => by rw [runs]; exact List.getElem?_set_ne fun v => n (by rw [v]), fun _ _ _ => rfl, le_rfl, tg,
      List.Subset.refl _, fun _ _ => by rw [tb]; exact id⟩
  refine ⟨by rw [seat]; exact ownT, fun s₁ k₁ e => ?_, fun κ e => ?_⟩
  · rw [e] at lo
    have eb := lo.1 _ _ (ow w₀ rfl X' rfl rfl rfl)
    refine ⟨w₀.flown p.no X' s₁ k₁, go (e ▸ by rw [settle_fly, eb]; rfl), tidy rfl rfl rfl rfl rfl td.passed, moved rfl rfl rfl rfl ?_, rfl, fun dr => ?_, fun mem => ?_⟩
    · simp only [World.flown]; split_ifs
      exacts [List.subset_cons_self _ _, List.Subset.refl _]
    · simp only [Mirror, OnBytes.Core.Mirror, h0]
      refine ⟨trivial, { X' with wait := some k₁, log := (s₁, s₁.body (w₀.own X')) :: X'.log }, by simp [World.flown, lt], ps, dg', ?_, rfl, ow _ rfl _ rfl rfl rfl, ?_⟩
      · rw [eb]; rfl
      · show (X'.transcript.sid.bind (w₀.tables.lookup ·)).isSome; simp [sid', hT]
    · simp only [tagAt, OnBytes.Core.tagAt, h0]
      simp only [World.flown, eb, show X'.party = i from ps.trans seat, dg']
      rw [if_pos mem]; exact .head _
  obtain ⟨ps₀, zero, all, first⟩ : ∃ ps, (ps.lookup (sidOf t root rid)).getD 0 = 0 ∧ (∀ x ∈ ps, x.2 = 0) ∧ ∀ w : World G, w.committed = w₀.committed → ∀ a κ s,
      w.firstAt (coded (fed false (u, used) (some x))) (sidOf t root rid) a κ s = pure ({ w with committed := ps }, s) := by
    rcases v : w₀.committed.lookup (sidOf t root rid) with _ | v'
    · exact ⟨w₀.committed ++ [(sidOf t root rid, 0)], by simp [List.lookup_append, v],
        fun x mx => (List.mem_append.1 mx).elim (td.passed x) fun c => by cases List.mem_singleton.1 c; rfl, fun w u _ _ _ => by
          rw [World.firstAt, u, v, if_neg (by simp)]; rfl⟩
    · refine ⟨w₀.committed, ?_, td.passed, fun w u _ _ _ => by rw [World.firstAt, u, v, if_pos Option.isSome_some, ← u]; rfl⟩
      obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 v
      rw [v]; exact td.passed (sidOf t root rid, v') (by show _ ∈ w₀.committed; rw [e']; simp)
  let w' : World G := { w₀ with runs := w₀.runs.set p.no { X' with result := some κ }, committed := ps₀ }
  refine ⟨w', tidy rfl rfl rfl rfl rfl all, moved rfl rfl rfl rfl (List.Subset.refl _), rfl, fun y s' en => go (e ▸ ?_)⟩
  obtain ⟨ua, -, -⟩ := rooted_after (r₁ := firstOf root rid) (d := X.transcript) rt.cons
  let E := w'.entryAt (sidOf t root rid) { X' with result := some κ } κ
  have Ed : E.transcript = rooted (firstOf root rid) X.transcript.afterCommit := by rw [ua, ← dg']; rfl
  have Eo : E.out = κ.out i X.own + Pi.single .pad (padOver i t.parties X.own.streams .online) := by
    have nr : Light.Near t (w'.own { X' with result := some κ }) X.own := ow _ rfl _ rfl rfl rfl
    have ou : Light.Outs t κ := by rwa [e] at lo
    simp only [E, World.entryAt, show w'.committed = ps₀ from rfl, zero, Pi.zero_apply, add_zero]
    rw [show X'.transcript.task = t from xt, ou _ _ _ nr, Light.pad_old nr, show X'.party = i from ps.trans seat]
  have E1 : (E.transcript.reply 1).sid = rid := by rw [Ed]; simp [rooted, Transcript.reply, firstOf]
  rw [settle_done, pass_eq (a := { X' with result := some κ }) (h := sid')]
  show fixed _ (World.firstAt (coded (fed false (u, used) (some x))) _ _ _ _ z.2 >>= _) = _
  rw [first _ (by rfl), pure_bind]
  show fixed _ (State.enter (hooks (wideIn used x)) ⟨E.party, E.transcript, code (E.transcript.reply 1).sid, code (E.transcript.reply 1).sid, κ.revealed, E.out⟩ z.2 >>= _) = _
  rw [E1, Ed, Eo, show E.party = i from ps.trans seat, fixed_bind, en, PMF.pure_bind]; rfl
theorem thrift_next {b} {a : Phase G} {own c} {q : PostCommit G (Option ReadyBatch)} (h : Thrift b c q) (w : a.wait = none) :
    ∀ k ∈ (Sessions.next a own (Hop.eval (ora g) (asking own q)).1).wait, ∀ r l, Thrift b false (k r l) := by
  have := h.asked (or := ora g) (own := own)
  generalize (Hop.eval (ora g) (asking own q)).1 = y at *
  cases y with
  | send m k => exact fun _ e => by cases e; exact this _ _ rfl
  | _ => exact fun _ e => by cases w.symm.trans e
/-- A run enters the steps after the commit point, which store nothing before they send. -/
theorem Tidy.enter {w : World G} {s s' : State G} (td : Tidy d (w, s)) {j dd own q y x e wides} (hj : j ∉ G.corrupt)
    (gd : Approvals.Core.Calm (Approvals.Core.Fin' dd.task) q)
    (mv : fixed (ora g) (State.settle realHooks s.runs.length q { s with runs := s.runs ++ [⟨j, dd, own, [], none, none⟩] }) = .pure (y, s'))
    (runs : s'.runs = s.runs ++ [e]) (seat : e.party = j) (st : s'.stored = s.stored)
    (nm : ∀ k ∈ e.wait, ∀ r l, Lineage.Names (fun y => y.runNo = x.1 ∧ y.keyNo = x.2) (k r l))
    (th : ∀ k ∈ e.wait, ∀ r l, Thrift (isBatch e.transcript.task) false (k r l)) :
    Tidy { d with late := (s.runs.length, x) :: d.late, later := d.later ++ [j], wides := wides } (w, s') := by
  obtain ⟨en, wv⟩ := Approvals.Core.at_new (ora g) td.ok hj gd (y, s') (by rw [mv]; exact (PMF.mem_support_pure_iff ..).2 rfl)
  refine ⟨td.unnamed, td.rids, td.tables, td.passed, td.tasks, td.stored.trans (by rw [st]), td.early, by simp [runs, seat, td.later], td.idle, wv ▸ td.waves,
    td.beyond, en.runs, fun a m => ?_, fun c => ?_⟩
  · rcases List.mem_append.1 (runs ▸ m) with m | m
    exacts [td.thrift a m, by cases List.mem_singleton.1 m; exact th]
  dsimp only; rw [runs, List.lookup_cons]
  rcases lt_trichotomy c s.runs.length with l | rfl | l
  · rw [beq_false_of_ne l.ne, List.getElem?_append_left l]; exact ⟨fun v => by simp at v; omega, (td.late c).2⟩
  · simp only [beq_self_eq_true, List.length_append, List.length_singleton]
    exact ⟨fun v => by omega, fun a ha => by simp at ha; subst ha; exact ⟨fun _ => rfl, fun x' e => by cases e; exact nm⟩⟩
  · rw [beq_false_of_ne l.ne']
    exact ⟨fun _ => (td.late c).1 l.le, fun a ha => by rw [List.getElem?_eq_none (by simp; omega)] at ha; cases ha⟩
theorem Tidy.wides (td : Tidy d z) (l) : Tidy { d with wides := l } z :=
  ⟨td.1, td.2, td.3, td.4, td.5, td.6, td.7, td.8, td.9, td.10, td.11, td.12, td.13, td.14⟩
/-- A new run that names no attempt costs nothing. -/
theorem spent_append {s s' : State G} {e} (runs : s'.runs = s.runs ++ [e]) (q : Batched e.transcript.task → ∀ r ∈ e.transcript.past, r.request.1 = []) (F) :
    OnBytes.Core.spentBy F s' ≤ OnBytes.Core.spentBy F s := by
  rw [OnBytes.Core.spentBy_eq, OnBytes.Core.spentBy_eq, runs, List.map_append, List.map_append, List.sum_append, List.map_singleton, List.map_singleton,
    List.sum_singleton, OnBytes.Core.cost_quiet q]; rfl
theorem Moved.trans' {c} {z'' : GameState G} (h : Moved c none z z') (h' : Moved c none z' z'') : Moved c none z z'' :=
  ⟨h'.len.trans h.len, fun k => (h'.leads k).trans (h.leads k), fun e n => (h'.early e n).trans (h.early e n),
    fun e l n => (h'.late e (l.trans_le h.grow) n).trans (h.late e l n), h.grow.trans h'.grow, fun _ v => h'.tags (h.tags v), fun _ v => h'.tags' (h.tags' v),
    fun I T v => h'.tables I T (h.tables I T v)⟩
theorem Moved.append {c} {w : World G} {s s' : State G} {e} (runs : s'.runs = s.runs ++ [e]) (tg : s.tags ⊆ s'.tags) : Moved c none (w, s) (w, s') :=
  ⟨rfl, fun _ => le_rfl, fun _ _ => rfl, fun e l _ => by dsimp only; rw [runs, List.getElem?_append_left l], by simp [runs], List.Subset.refl _, tg, fun _ _ => id⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
