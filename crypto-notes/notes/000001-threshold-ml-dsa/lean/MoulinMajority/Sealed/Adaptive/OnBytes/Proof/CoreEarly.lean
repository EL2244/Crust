import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreSigns
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
open MoulinMajority.Adaptive.Approvals (Does)
open MoulinMajority.Adaptive.Approvals.Core (μ₀)
open MoulinMajority.Adaptive.Lineage (Names names_map names_loading names_signing)
variable {g : Fix G} {z z' : GameState G} {u : Shelf G} {o : Oracles} {κ τ ok} {t : Task G} {i : Party G} {l : Shares G} {c : Sessions.Coins G} {m : Memory G}

/-! ## The steps of a batch as functions -/
/-- The steps after round 1. -/
abbrev dealSteps (t : Task G) (i : Party G) : PreCommit G (PrepResult G) := match t.plan.party t i with | .send _ k => k {} 0 | p => p
theorem begin_eval (ad : Admits i l t) : ∃ tags, Hop.eval (answers o κ τ ok) (Sessions.step (V := V) D.level i l c {} 0 (.inl (.other (.task t)))) =
    let a : Batch G := ⟨i, ⟨t, [{}]⟩, ⟨κ, 0, 0⟩, [], none, none⟩
    ((Sessions.word a.own (dealSteps t i), tags), { batch := some (Sessions.next a a.own (dealSteps t i)) }) := by
  obtain ⟨tags, e⟩ := send_eval (o := o) (κ := κ) (τ := τ) (ok := ok) (t := t) false (⟨i, ⟨t, [{}]⟩, ⟨κ, 0, 0⟩, [], none, none⟩ : Batch G) (dealSteps t i)
  refine ⟨tags, ?_⟩
  have : Sessions.step (V := V) D.level i l c {} 0 (.inl (.other (.task t))) = (each G.n (fetch t) >>= fun keys =>
      send t false ⟨i, ⟨t, [{}]⟩, ⟨keys, 0, 0⟩, [], none, none⟩ (dealSteps t i) >>= fun y => pure (y.1, { batch := some y.2 })) := if_pos ⟨rfl, ad⟩
  rw [this, eval_bind, eval_each, show (fun j => Hop.eval (answers o κ τ ok) (fetch t j)) = κ from rfl, eval_bind, e]
  generalize dealSteps t i = p; rfl
/-- The batch after it has taken a reply. -/
def tookBy (i : Party G) (c : Sessions.Coins G) (a : Batch G) (r : Broadcast G) (h : Bool → Party G → Vals) : Batch G := let t := a.transcript.task; let n := a.transcript.past.length
  { a with transcript := ⟨t, r :: a.transcript.past⟩, wait := none, own := ⟨a.own.streams, t.receives n a.own.received h,
      if n = 1 ∧ i ∈ t.rounders ∧ t.attempts ≠ 0 then nth (c i) else a.own.dither⟩ }
theorem before_eval {a r h tags p} (hb : m.batch = some a) (h0 : m.phases 0 = none) (q : r.request.1 = [])
    (e : Sessions.took a r h (fun j e => ok j e (tags j)) = some (.inr p)) : let y := Hop.eval (answers o κ τ ok) (Sessions.step (V := V) D.level i l c m 0 (.inr (.reply r h tags)))
    (∀ k, p = .done k → y = Hop.eval (answers o κ τ ok) (commit i l m (tookBy i c a r h) k)) ∧ ((∀ k, p ≠ .done k) → ∃ tg,
      y = ((Sessions.word (tookBy i c a r h).own p, tg), { m with batch := some (Sessions.next (tookBy i c a r h) (tookBy i c a r h).own p) })) := by
  simp only [Sessions.step, hb, h0, q, ne_eq, not_true, if_false, if_true, replyBefore]
  rw [eval_bind, hear_eval, e]
  refine ⟨fun k v => by subst v; rfl, fun n => ?_⟩
  obtain ⟨tg, v⟩ := send_eval (o := o) (κ := κ) (τ := τ) (ok := ok) (t := a.transcript.task) false (tookBy i c a r h) p
  refine ⟨tg, ?_⟩
  cases p with
  | done k => exact (n k rfl).elim
  | _ => exact (eval_map ..).trans (congrArg (fun y : Out G × Batch G => (y.1, ({ m with batch := some y.2 } : Memory G))) v)
theorem before_word {a r h tags y} (hb : m.batch = some a) (h0 : m.phases 0 = none) (q : r.request.1 = [])
    (e : Sessions.took a r h (fun j e => ok j e (tags j)) = some (.inl y)) :
    (Hop.eval (answers o κ τ ok) (Sessions.step (V := V) D.level i l c m 0 (.inr (.reply r h tags)))).1.1 = y := by
  simp only [Sessions.step, hb, h0, q, ne_eq, not_true, if_false, if_true, replyBefore]
  rw [eval_bind, hear_eval, e]; rfl
theorem later_step {a b r h tags} (hb : m.batch = some a) (h0 : m.phases 0 = some b) (q : r.request.1 = []) :
    Sessions.step (V := V) D.level i l c m 0 (.inr (.reply r h tags)) = replyAfter a.transcript.task m 0 b r h tags := by
  simp only [Sessions.step, hb, h0, q, ne_eq, not_true, if_false]
/-- The run that starts at the commit point. -/
def enteredBy (i : Party G) (l : Shares G) (a : Batch G) (k : PrepResult G) : Phase G := let d := a.transcript.afterCommit
  ⟨i, d, update (k.out i a.own + Pi.single .pad (padOver i a.transcript.task.parties a.own.streams .online)) .key ((share l d.task i).getD 0), [], none, none⟩
theorem commit_eval {a : Batch G} {k S key n} (e : a.transcript.afterCommit.task = .batch S key n) : Hop.eval (answers o κ τ ok) (commit i l m a k) =
    let y := Hop.eval (answers o κ τ ok) (proceed a.transcript.task (enteredBy i l a k)
      (some <$> openMaskedKey a.transcript.afterCommit.task i key (a.transcript.afterCommit.reply 4).word k.revealed))
    (y.1, ⟨some a, update m.phases 0 (some y.2)⟩) := by
  simp only [commit, enteredBy, e]; exact eval_bind ..
theorem after_batched (b : t matches .batch ..) : ∃ S key n S' n', t = .batch S key n ∧ t.afterCommit = .batch S' key n' := by
  cases t with
  | batch S key n => rcases n with ⟨K, _ | k, w⟩ <;> exact ⟨_, _, _, _, _, rfl, rfl⟩
  | _ => cases b

/-- What each true state of a batch keeps. -/
def Fine (t : Task G) (i : Party G) (κ : Party G → PairStreams × PairStreams) (n : ℕ) (m : Memory G) : Prop := ∃ a, m.batch = some a ∧ a.party = i ∧
  a.transcript.task = t ∧ (m.phases 0 = none → Sessions.Rooted a.transcript.past ∧ a.transcript.past.length = n ∧ a.own.streams = κ ∧
    ∀ k ∈ a.wait, ∀ r l, Light.Local t (k r l)) ∧
  ∀ b ∈ m.phases 0, b.party = i ∧ Sessions.Rooted b.transcript.past ∧ Flows b
theorem next_keeps {O H Q β : Type} {R : Q → Type} (a : Run G H O Q R β) (own : O) (p) : (Sessions.next a own p).party = a.party ∧
    (Sessions.next a own p).transcript = a.transcript ∧ (Sessions.next a own p).own = a.own := by cases p <;> exact ⟨rfl, rfl, rfl⟩
theorem proceed_keeps (a : Phase G) (p) : (Hop.eval (answers o κ τ ok) (proceed t a p)).2.party = a.party ∧
    (Hop.eval (answers o κ τ ok) (proceed t a p)).2.transcript = a.transcript := by
  obtain ⟨tg, v⟩ := proceed_eval (o := o) (κ := κ) (τ := τ) (ok := ok) (t := t) a p
  rw [v]; exact ⟨(next_keeps ..).1, (next_keeps ..).2.1⟩
theorem fine_late {κ n} {a : Batch G} {ph : ℕ → Option (Phase G)} {b : Phase G} (seat : a.party = i) (task : a.transcript.task = t) (bs : b.party = i)
    (rt : Sessions.Rooted b.transcript.past) (fl : Flows b) : Fine t i κ n ⟨some a, update ph 0 (some b)⟩ :=
  ⟨a, rfl, seat, task, by simp, fun b' hb => by simp only [update_self, Option.mem_def, Option.some.injEq] at hb; exact hb ▸ ⟨bs, rt, fl⟩⟩
theorem local_next {a : Batch G} {own p} (w : a.wait = none) (h : Light.Local t p) : ∀ k ∈ (Sessions.next a own p).wait, ∀ r l, Light.Local t (k r l) := by
  cases p with
  | send m k => exact fun _ e => by cases e; exact h.2
  | _ => exact fun _ e => by cases w.symm.trans e
theorem local_deal : Light.Local t (dealSteps t i) := (Light.local_party (t := t) (i := i)).2 {} 0
variable {K : Keys G} {recs : Shares G} {x : Sown G} {H : Hist G}
/-- The run that waits in a true state, with its steps and its last message. -/
theorem Sent.waits (ad : Admits x.i (mine recs x.i) t) (s : Sent D g K recs t x H) : let m := (batchAt D g K recs t x H).2
    (∀ b ∈ m.phases 0, ∃ k y, b.wait = some k ∧ b.log.head? = some y) ∧ (m.phases 0 = none → ∀ a ∈ m.batch, ∃ k y, a.wait = some k ∧ a.log.head? = some y) := by
  obtain ⟨-, -, -, -, -, -, w, -, -, ⟨y, hy, -⟩, -⟩ := s.stage ad
  refine ⟨fun b hb => ?_, fun h0 a ha => ?_⟩
  all_goals
    simp only [Proc.waits, lastOf, Option.mem_def.1 ‹_ ∈ _›, Option.mem_def, *] at w hy
    obtain ⟨k, w⟩ := Option.isSome_iff_exists.1 w
    obtain ⟨v, hv, -⟩ := Option.map_eq_some_iff.1 hy
    exact ⟨k, v, w, hv⟩
theorem Sent.fine (ad : Admits x.i (mine recs x.i) t) (s : Sent D g K recs t x H) : Fine t x.i (streams g K x.i x.rid) (H.length + 1) (batchAt D g K recs t x H).2 := by
  induction H with
  | nil =>
    obtain ⟨tags, e⟩ := begin_eval (D := D) (o := ora g) (κ := streams g K x.i x.rid) (τ := fun _ _ => 0) (ok := fun _ _ _ => true) (c := 0) ad
    rw [show batchAt D g K recs t x [] = _ from e]
    obtain ⟨a, b, c⟩ := next_keeps (⟨x.i, ⟨t, [{}]⟩, ⟨streams g K x.i x.rid, 0, 0⟩, [], none, none⟩ : Batch G) ⟨streams g K x.i x.rid, 0, 0⟩ (dealSteps t x.i)
    exact ⟨_, rfl, a, by rw [b], fun _ => ⟨by rw [b]; exact ⟨[], rfl⟩, by rw [b]; rfl, by rw [c], local_next rfl local_deal⟩, nofun⟩
  | cons e H ih =>
    obtain ⟨a, hb, seat, task, early, late⟩ := ih (s.tail ad)
    obtain ⟨w₁, w₂⟩ := (s.tail ad).waits ad
    have q := s.plain ad
    obtain ⟨bd, sn⟩ := s
    rw [batch_cons q] at sn ⊢
    rcases h0 : (batchAt D g K recs t x H).2.phases 0 with _ | b
    · obtain ⟨k, ⟨s, y⟩, w, hd⟩ := w₂ h0 a hb
      obtain ⟨rt, len, st, lo⟩ := early h0
      have own : s.lists → entries s e.1 e.2 a.party = y.entry a.party := by_contra fun n => by
        rw [calm, before_word hb h0 q (took_fail w hd n)] at sn; cases sn
      obtain ⟨dn, nd⟩ := before_eval (D := D) (o := ora g) (κ := streams g K x.i x.rid) (τ := fun _ _ => 0) (ok := fun _ _ _ => true) (i := x.i) (l := mine recs x.i)
        (c := coinsAt g t x H e.1) (tags := 0) hb h0 q (took_pass w hd own)
      by_cases d : ∃ k', k e.1 (entries s e.1 e.2) = .done k'
      · obtain ⟨k', d⟩ := d
        obtain ⟨S, key, n, S', n', bt, at'⟩ := after_batched ad.2.1
        rw [calm, dn k' d, commit_eval (by rw [Transcript.after_t]; exact (congrArg _ task).trans at')]
        exact fine_late seat task (proceed_keeps ..).1 (by rw [(proceed_keeps ..).2]; exact (rooted_after (r₁ := {}) rt.cons).2.1)
          (proceed_flows (names_map names_loading) rfl)
      · obtain ⟨tg, v⟩ := nd fun k' e => d ⟨k', e⟩
        rw [calm, v]
        obtain ⟨n₁, n₂, n₃⟩ := next_keeps (tookBy x.i (coinsAt g t x H e.1) a e.1 e.2) (tookBy x.i (coinsAt g t x H e.1) a e.1 e.2).own (k e.1 (entries s e.1 e.2))
        exact ⟨_, rfl, n₁.trans seat, by rw [n₂]; exact task, fun _ => ⟨by rw [n₂]; exact rt.cons, by rw [n₂]; exact congrArg (· + 1) len,
          by rw [n₃]; exact st, local_next rfl (lo k w _ _)⟩, fun b hb => by cases h0.symm.trans hb⟩
    · obtain ⟨k, ⟨s, y⟩, w, hd⟩ := w₁ b h0
      obtain ⟨bs, rt, fl⟩ := late b h0
      rw [later_step hb h0 q] at sn ⊢
      have own : s.lists → entries s e.1 e.2 b.party = y.entry b.party := by_contra fun n => by
        rw [calm, after_word (took_fail w hd n)] at sn; cases sn
      generalize (batchAt D g K recs t x H).2 = m at *
      rw [calm, after_eval (ok := fun _ _ _ => true) (tags := 0) (took_pass w hd own)]
      dsimp only; rw [hb]
      exact fine_late seat task ((proceed_keeps ..).1.trans bs) (by rw [(proceed_keeps ..).2]; exact rt.cons) (proceed_flows (fl k w _ _) rfl)
/-- The replies before a ready state name no request. -/
theorem ready_bare (ad : Admits x.i (mine recs x.i) t) (rd : ready (batchAt D g K recs t x H).2) {a} (e : (batchAt D g K recs t x H).2.phases 0 = some a)
    (root : Root G) (rid : Dig) : ∀ r ∈ (rooted (firstReply root rid) a.transcript).past, r.request.1 = [] := by
  have all {H : Hist G} (h : (batchAt D g K recs t x H).2.batch.isSome) : ∀ e ∈ H, e.1.request.1 = [] := by
    induction H with
    | nil => nofun
    | cons e H ih =>
      have q : e.1.request.1 = [] := by_contra fun q => by rw [batchAt, if_pos q] at h; cases h
      refine List.forall_mem_cons.2 ⟨q, ih ?_⟩
      rw [batch_cons q, calm, eval_reply] at h
      rcases v : (batchAt D g K recs t x H).2.batch with _ | b
      · simp only [v] at h; cases h
      · rfl
  obtain ⟨len, bs, -, c, pool, p, tr, -⟩ := ready_cases ad rd
  cases e.symm.trans p
  have rs : ∀ r ∈ (H.map Prod.fst).drop (H.length - (lockAt t + 2)), r.request.1 = [] := fun r m => by
    obtain ⟨e, me, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop m); exact all bs e me
  rw [tr]
  generalize (H.map Prod.fst).drop (H.length - (lockAt t + 2)) = l at rs
  have one {l : List (Broadcast G)} (h : ∀ r ∈ l, r.request.1 = []) : ∀ r ∈ l ++ [({} : Broadcast G)], r.request.1 = [] := fun r m =>
    (List.mem_append.1 m).elim (h r) fun m => by cases List.mem_singleton.1 m; rfl
  have aft (d : Transcript G) (h : ∀ r ∈ d.past, r.request.1 = []) : ∀ r ∈ d.afterCommit.past, r.request.1 = [] := by
    unfold Transcript.afterCommit; split
    · exact h
    intro r m
    simp only [List.mem_reverse, List.mem_append, List.mem_cons] at m
    rcases m with m | rfl | m
    · exact h r (List.mem_reverse.1 (List.mem_of_mem_take m))
    · unfold Transcript.reply; rw [List.getD_eq_getElem?_getD]
      rcases v : d.past.reverse[7 - 1]? with _ | y
      · rfl
      · exact h y (List.mem_reverse.1 (List.mem_of_getElem? v))
    · exact h r (List.mem_reverse.1 (List.mem_of_mem_drop m))
  have sc : ∀ r ∈ (script t l).past, r.request.1 = [] := by
    unfold script; split
    · exact one rs
    · exact fun r m => (List.mem_append.1 m).elim (fun m => rs r (List.mem_of_mem_take m)) (aft _ (one fun r m => rs r (List.mem_of_mem_drop m)) r)
  exact fun r m => (List.mem_append.1 m).elim (fun m => sc r (List.mem_of_mem_dropLast m)) fun m => by cases List.mem_singleton.1 m; rfl

/-! ## A reply before the commit point -/
theorem each_support {n : ℕ} {P : Fin n → PMF α} {v : Fin n → α} (h : ∀ j, v j ∈ (P j).support) : v ∈ (each n P).support := by
  induction n with
  | zero => exact (PMF.mem_support_pure_iff ..).2 (funext fun j => j.elim0)
  | succ n ih => exact (PMF.mem_support_bind_iff ..).2 ⟨_, h 0, (PMF.mem_support_bind_iff ..).2 ⟨_, ih fun j => h j.succ,
      (PMF.mem_support_pure_iff ..).2 (Fin.cons_self_tail v).symm⟩⟩
theorem fixed_up_each {n : ℕ} {f : Fin n → Cells G α} {v : Fin n → α} (h : ∀ j, fixed g (up (f j)) = .pure (v j)) : fixed g (up (each n f)) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (funext fun j => j.elim0)
  | succ n ih =>
    have b {β γ : Type} (p : Cells G β) (k : β → Cells G γ) : up (p >>= k) = up p >>= fun a => up (k a) := Hop.via_bind ..
    rw [each, b, fixed_bind, h 0, PMF.pure_bind, b, fixed_bind, ih fun j => h j.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem reply_move (sd : Sound g) {n r pr a q w₁ v y w s} {o : Sown G × Dig} (ha : z.1.runs[n]? = some a) (bt : Batched a.transcript.task) (hr : z.1.hears n r pr = some (.inr q))
    (d₁ : fixed g (z.1.drawn (fed false u (some o)) ⟨a.transcript.task, r :: a.transcript.past⟩ z.2) = .pure (w₁, z.2))
    (d₂ : (w₁, z.2) ∈ (fixed (ora g) (z.1.drawn μ₀ ⟨a.transcript.task, r :: a.transcript.past⟩ z.2)).support)
    (dr : Draws a → u.sown.lookup o.1 = some (seeds g o.1) ∧ v = nth (dithers g o.1 o.2) ∧ a.transcript.task.roundingRow = G.roundingRow (G.committee o.1.i))
    (nd : ¬ Draws a → v = a.own.2) (st : fixed (ora g) (w₁.settle μ₀ n (heard a r pr v) q z.2) = .pure ((y, w), s)) :
    rights g (move (.reply n r pr) (some o)) (z, u) = .pure (y, (w, s), u) ∧ Does (ora g) (.reply n r pr) z y (w, s) := by
  have us : Usual z.1 (.reply n r pr) := if_neg fun ⟨b, hb, v⟩ => by
    cases ha.symm.trans hb; obtain ⟨S, key, k, e⟩ := bt; rw [e] at v; exact v rfl
  constructor
  · rw [rights_move us, answer_reply _ _ _ ha hr]
    have : fixed g (((if Draws a then (fed false u (some o)).dither w₁ (Adaptive.took a r) else pure a.own.2 : StateT (State G) (Low G) _)) z.2) = .pure (v, z.2) := by
      split_ifs with d
      · obtain ⟨e₁, e₂, -⟩ := dr d
        simp only [fed, Option.filter_some, e₁, Option.isSome_some, decide_true, if_true, Option.elim_some]
        rw [fixed_map, fixed_up_each (v := dithers g o.1 o.2) fun j => by simp only [Aid.under, e₁]; rfl, e₂]; exact PMF.pure_map ..
      · rw [nd d]; rfl
    show (fixed g (_ >>= _)).map _ = _
    rw [fixed_bind, d₁, PMF.pure_bind]
    show (fixed g (_ >>= _)).map _ = _
    rw [fixed_bind, this, PMF.pure_bind]
    show (fixed g (w₁.settle (fed false u (some o)) n (heard a r pr v) q z.2)).map _ = _
    rw [fed_settle, fixed_down, st]; exact PMF.pure_map ..
  · unfold Does
    rw [core_eq' us, answer_reply _ _ _ ha hr]
    refine (PMF.mem_support_map_iff ..).2 ⟨((y, w), s), ?_, rfl⟩
    show _ ∈ (fixed _ (_ >>= _)).support
    rw [fixed_bind]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, d₂, ?_⟩
    show _ ∈ (fixed _ (_ >>= _)).support
    rw [fixed_bind]
    refine (PMF.mem_support_bind_iff ..).2 ⟨(v, z.2), ?_, by erw [st]; exact (PMF.mem_support_pure_iff ..).2 rfl⟩
    split_ifs with d
    · obtain ⟨-, e₂, e₃⟩ := dr d
      refine (PMF.mem_support_bind_iff ..).2 ⟨dithers g o.1 o.2, ?_, (PMF.mem_support_pure_iff ..).2 (by rw [e₂])⟩
      show _ ∈ (each 64 fun _ => Moulin.Proof.dither a.transcript.task.roundingRow).support
      rw [e₃]; exact each_support fun j => ditherAt_mem _ _
    · rw [nd d]; exact (PMF.mem_support_pure_iff ..).2 rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
