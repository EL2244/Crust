import MoulinHelped.Sealed.OnBytes.Proof.CoreCloseGame
import MoulinHelped.Sealed.OnBytes.Proof.CoreGame
import MoulinHelped.Sealed.OnBytes.Proof.CoreSplit
import MoulinHelped.Sealed.OnBytes.Proof.CoreMark
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {g : Fix G} {K : Keys G} {recs : Shares G} {t : Task G} {z z' : GameState G} {u : Shelf G} {root : Root G} {rid v : Dig}
  {r : Broadcast G} {ts : List ℕ} {msg : Bytes} {d : Transcript G}

theorem rights_known' {b : Books D} (shown : ∀ i j, i ∈ G.corrupt ∨ j ∈ G.corrupt → b.key i j = K.1 (pairOf i j)) (i v S σ) :
    rights g (b.known i v S) σ = .pure (known g K i v S, σ) :=
  rights_map _ (rights_mapM _ fun j _ => rights_map _ (by
    dsimp only
    split_ifs with c
    · rw [shown i j (.inr c)]; exact rights_cell ..
    · exact rights_pure ..))
theorem deposit_pad {t : Task G} {i} (p p' : ReadyBatch) (c : Vals) : depositShare t i p (Pi.single .pad c) = depositShare t i p' (Pi.single .pad c) := by
  have s : Same (0 : OutputShares) (Pi.single .pad c) := fun x n _ => Pi.single_eq_of_ne n _
  unfold depositShare; rw [products_same s, products_same s, products_zero, products_zero]
theorem mem_acts {p : Act D α} {f : α → Act D β} {b σ y} : y ∈ (acts g (p >>= f) b σ).support ↔ ∃ x ∈ (acts g p b σ).support, y ∈ (acts g (f x.1.1) x.1.2 x.2).support := by
  show y ∈ (rights g (p.run b >>= fun x => (f x.1).run x.2) σ).support ↔ _
  rw [rights_bind, PMF.mem_support_bind_iff]; rfl
theorem mem_lift {p : Calls G α} {b : Books D} {σ y} (h : y ∈ (acts g (monadLift p : Act D α) b σ).support) : (y.1.1, y.2) ∈ (rights g p σ).support ∧ y.1.2 = b := by
  have : acts g (monadLift p : Act D α) b σ = (rights g p σ).bind fun x => .pure ((x.1, b), x.2) := rights_bind p (fun a => pure (a, b)) σ
  rw [this, PMF.mem_support_bind_iff] at h
  obtain ⟨x, m, e⟩ := h
  cases (PMF.mem_support_pure_iff ..).1 e; exact ⟨m, rfl⟩
/-- The data of one signer: its runs, its true memory, its load and pool, the spent attempts, and the shadow that spoke first. -/
structure Seat (G : Setup) where
  (p : Base G) (c : ℕ) (m : Memory G) (a : Phase G) (pool : ReadyBatch) (spent : ℕ → Prop) (b : Phase G) (look : Proc G × ℕ × Dig × Vals)
/-- Signer j can open four rounds on ts: its load has ended in the game, or takes its last reply now. -/
structure Poised (D : Form G V) (g : Fix G) (K : Keys G) (recs : Shares G) (t : Task G) (root : Root G) (rid v : Dig) (r : Broadcast G) (ts : List ℕ) (msg : Bytes)
    (d : Transcript G) (z : GameState G) (j : Party G) (s : Seat G) : Prop where
  (load : s.p.load = some s.c) (lt : s.c < z.2.runs.length) (ph : s.m.phases 0 = some s.a) (party : s.a.party = j) (task : s.a.transcript.task = t.afterCommit)
  (res : s.a.result = some (some s.pool)) (rooted : Sessions.Rooted s.a.transcript.past) (sg : j ∈ t.signers)
  (first : quickAt (ora g) (armed g K t j rid s.a) ts msg [] = some s.b) (script : Core.rooted (firstReply root rid) s.b.transcript = d)
  free : ∀ n ∈ ts, ¬ s.spent n ∧ s.pool.image n ≠ none
  shade : s.look.1.t = t ∧ s.look.1.rid = rid ∧ s.look.1.past.headD {} = r ∧ s.look.1.phase s.look.2.1 = (v, v) ∧
    (∃ b' ∈ s.look.1.memory.phases (s.look.2.1 + 1), Like s.b b') ∧
    ∃ y ∈ pool s.look.1.memory, y.1.transcript.task = t.afterCommit ∧ y.2.maskedKey = s.pool.maskedKey
  state : s.p.ready ∧ Mirror z (firstReply root rid) t (lined g K j rid) s.spent s.p s.m ∨ ¬ s.p.ready ∧ s.spent = (fun _ => False) ∧ ∃ x H,
    x.i = j ∧ x.rid = rid ∧ Admits j (mine recs j) t ∧ Mirror z (firstReply root rid) t (lined g K j rid) (fun _ => False) s.p (batchAt D g K recs t x H).2 ∧
    ((batchAt D g K recs t x H).2.phases 0).isSome ∧ Sent D g K recs t x H ∧ s.m = (batchAt D g K recs t x ((r, 0) :: H)).2 ∧ ready s.m ∧
    Heard' z (firstReply root rid) (batchAt D g K recs t x H).2 j r 0
theorem Poised.move {j s c} (h : Poised D g K recs t root rid v r ts msg d z j s) (mv : Shifted none (some c) z z') (ne : s.c ≠ c) :
    Poised D g K recs t root rid v r ts msg d z' j s :=
  have off : ∀ n ∈ s.p.load, some n ≠ some c := fun n m e => ne (by rw [h.load] at m; cases m; exact Option.some.inj e)
  { h with
    lt := h.lt.trans_le mv.grow
    state := h.state.imp (fun ⟨a, b⟩ => ⟨a, b.shifted mv (fun _ => nofun) off⟩) fun ⟨a, b, x, H, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hd⟩ =>
      ⟨a, b, x, H, h₁, h₂, h₃, h₄.shifted mv (fun _ => nofun) off, h₅, h₆, h₇, h₈, fun y my => ⟨(hd y my).1, fun k mk hk =>
        let ⟨b, tb, eb⟩ := (hd y my).2 k mk hk; ⟨b, tb.shifted mv, eb⟩⟩⟩ }
theorem Shifted.trans {c c₁ c₂ z''} (h : Shifted none c₁ z z') (h' : Shifted none c₂ z' z'') (e : ∀ n < z.2.runs.length, some n ≠ c → some n ≠ c₁ ∧ some n ≠ c₂) :
    Shifted none c z z'' :=
  ⟨h'.good, h'.stored.trans h.stored, h'.len.trans h.len, h'.leads.trans h.leads, fun n u => (h'.early n u).trans (h.early n u),
    fun n l u => (h'.late n (l.trans_le h.grow) (e n l u).2).trans (h.late n l (e n l u).1), h.grow.trans h'.grow, fun _ m => h'.tags (h.tags m),
    fun _ m => h'.tags' (h.tags' m), fun I T u => h'.tables I T (h.tables I T u)⟩
/-- The first message of signer j, with the pads of corrupt signers. -/
def said₀ (g : Fix G) (K : Keys G) (t : Task G) (v : Dig) (j : Party G) (s : Seat G) : Vals := bodyAt s.b + known g K j v t.signers
/-- What one pass leaves. -/
structure Fed (g : Fix G) (K : Keys G) (t : Task G) (r₁ : Broadcast G) (rid v : Dig) (ts : List ℕ) (d : Transcript G) (j : Party G) (s : Seat G) (p' : Base G)
    (π : Party G → Vals) (z z' : GameState G) : Prop where
  (move : Shifted none (some s.c) z z') (early : z'.1 = z.1) (len : z'.2.runs.length = z.2.runs.length + 1)
  (ready : p'.ready) (load : p'.load = some s.c) (no : p'.no = s.p.no) (mirror : Mirror z' r₁ t (lined g K j rid) (fun n => s.spent n ∨ n ∈ ts) p' s.m)
  waits : Waits z' r₁ s.b z.2.runs.length (owedAt g K t j rid s.a) (said₀ g K t v j s + π j)
  (pads : z'.2.fast.pads = (d, π) :: z.2.fast.pads) (marks : ∃ y, z'.2.fast.marks = ((j, d), y) :: z.2.fast.marks)
  (next : ∃ k, z'.2.fast.waits = (z.2.runs.length, k) :: z.2.fast.waits)
  (drawn : z.2.fast.pads.lookup d = some π ∨ z.2.fast.pads.lookup d = none ∧ ∑ i ∈ t.signers \ G.corrupt, π i = 0)
  (new : ∀ a, Sessions.Spoke z' a → Sessions.Spoke z a ∨ Sessions.Shut a.2 ∨ a = (j, d))
  met : z'.2.attemptsSpent = z.2.attemptsSpent + if t.afterCommit.IsSpender j then ts.length else 0
variable (hG : G.Ok) (sd : Sound g) (q : r.request.1 = []) (ne : ts ≠ []) (up : ts.Pairwise (· < ·))
include hG sd q ne up
omit ne up in
theorem ready_one {j s} (gd : Sessions.Good z) (keep : ∃ keep : KeyInfo → Bool, recs = z.2.stored.filter (keep ·.2.1)) (hj : j ∉ G.corrupt)
    (h : Poised D g K recs t root rid v r ts msg d z j s) {B : Books D} (hb : B.base.lookup (rid, j) = some s.p) : ∃ p' z₁ τ, acts g (readying j s.look.1) B (z, u) =
      .pure ((some (s.c, τ), { B with base := (if s.p.ready then [] else [((rid, j), p')]) ++ B.base }), z₁, u) ∧ Moved none (some s.c) z z₁ ∧ z₁.1 = z.1 ∧
      z₁.2.runs.length = z.2.runs.length ∧ Plain z z₁ ∧ Mirror z₁ (firstReply root rid) t (lined g K j rid) s.spent p' s.m ∧ p'.ready ∧ p'.load = some s.c ∧
      p'.no = s.p.no ∧ (s.p.ready → p' = s.p) := by
  obtain ⟨-, e₂, e₃, -⟩ := h.shade
  rcases h.state with ⟨rd, mi⟩ | ⟨rd, sp, x, H, rfl, rfl, ad, mi, -, sn, em, rm, hd⟩
  · refine ⟨s.p, z, s.p.term, ?_, ⟨⟨gd, rfl, rfl, le_rfl, fun _ _ => rfl, fun _ _ _ => rfl, le_rfl, List.Subset.refl _, List.Subset.refl _, fun _ _ u => u⟩, rfl⟩, rfl, rfl,
      ⟨rfl, fun _ => .inl⟩, mi, rd, h.load, rfl, fun _ => rfl⟩
    unfold readying
    refine (acts_then _ (acts_get ..)).trans ?_
    simp only [e₂, hb, h.load, rd, if_true, List.nil_append]; exact acts_pure ..
  · obtain ⟨y, z₁, e, mv, ea, pl, ln, mi'⟩ := game_ready (u := u) hG sd gd keep ad hj h.load mi sn (em ▸ rm) q hd
    refine ⟨{ s.p with ready := true, term := (bodyOf y).sum }, z₁, (bodyOf y).sum, ?_, mv, ea, ln, pl, by rw [sp, em]; exact mi', rfl, h.load, rfl, fun c => (rd c).elim⟩
    unfold readying
    refine (acts_then _ (acts_get ..)).trans ?_
    simp only [e₂, hb, h.load, rd, Bool.false_eq_true, if_false, List.singleton_append]
    rw [← e₃] at e
    refine (acts_then _ (acts_lift _ e)).trans ?_
    refine (acts_then _ (acts_modify ..)).trans ((acts_pure ..).trans ?_)
    simp only [e₂, h.load]
omit hG sd q ne up in
theorem Poised.form {j s} (h : Poised D g K recs t root rid v r ts msg d z j s) : ∃ k, Brief (armed g K t j rid s.a) ts msg [] s.b (sentW s.pool.A ts (s.pool.on ts)) k ∧
    k = fun r _ => (fun _ => none) <$> shortGv s.a.transcript.task s.a.party s.pool ts (Hop.eval (ora g) (Sessions.answered (.spend s.pool.key s.pool.A msg))) r.sum := by
  have eb := Option.some.inj ((quick_nil (o := ora g) (ts := ts) (msg := msg) (a := armed g K t j rid s.a) h.res).symm.trans h.first)
  obtain ⟨f, k, br⟩ := quick_brief h.first
  have e₁ := br.head; have e₂ := br.wait
  rw [← eb] at e₁ e₂
  exact ⟨k, (Prod.mk.inj (Option.some.inj e₁)).1 ▸ br, (Option.some.inj e₂).symm⟩
/-- The pad that the books name for the first message. -/
def named₀ (g : Fix G) (K : Keys G) (t : Task G) (rid v : Dig) (j : Party G) (s : Seat G) (f : Outgoing G OutputShares) : Vals :=
  known g K j v t.signers + (f.body (additiveShares t.afterCommit j (Pi.single .part (owedAt g K t j rid s.a)))).sum - (f.body (additiveShares t.afterCommit j 0)).sum
omit sd q in
theorem fed_after {j s p' z₁} (h : Poised D g K recs t root rid v r ts msg d z j s)
    (room : z.2.attemptsSpent + (if t.afterCommit.IsSpender j then ts.length else 0) ≤ G.maxAttempts) (mv₁ : Moved none (some s.c) z z₁) (ea : z₁.1 = z.1)
    (ln : z₁.2.runs.length = z.2.runs.length) (pl : Plain z z₁) (mi : Mirror z₁ (firstReply root rid) t (lined g K j rid) s.spent p' s.m) (r₁ : p'.ready)
    (r₂ : p'.load = some s.c) (r₃ : p'.no = s.p.no) :
    ∀ r₀ ∈ (rights g (move (.online (.fastSign s.c ts msg (named₀ g K t rid v j s (sentW s.pool.A ts (s.pool.on ts)))))) (z₁, u)).support, ∃ π, r₀.2.2 = u ∧
      (bodyOf r₀.1).sum = leaves t.signers (sizeOf t ts (stepOf s.b)) (ownOf s.b) j (said₀ g K t v j s + π j) ∧
      Fed g K t (firstReply root rid) rid v ts d j s p' π z r₀.2.1 := by
  obtain ⟨k, br, ek⟩ := h.form
  have ap : (armed g K t j rid s.a).party = j := h.party
  have tk : (armed g K t j rid s.a).transcript.task = t.afterCommit := h.task
  have sgs : (armed g K t j rid s.a).transcript.task.signers = t.signers := by rw [tk, after_signers]
  have mi₀ := mi
  simp only [Mirror, h.ph] at mi₀
  obtain ⟨c', hc, a', at', lt, pd, pt⟩ := mi₀
  obtain rfl : s.c = c' := Option.some.inj (r₂.symm.trans hc)
  obtain ⟨pt, tm⟩ := pt s.pool (by rw [h.res]; rfl)
  have same : Same (armed g K t j rid s.a).own a'.own.2 := fun n n₁ n₂ => (lt.own n n₁ n₂).trans (update_of_ne n₂ ..).symm
  have part : (armed g K t j rid s.a).own .part = a'.own.2 .part + owedAt g K t j rid s.a := by
    simp only [armed, update_self, owedAt, h.res, Option.join_some, Option.elim_some]
    have pd' := pd; have pt' := pt
    rw [h.party] at pd' pt'
    rw [← pd', deposit_split (o := s.a.own) lt.own, ← pt']
  intro r₀ m₀
  obtain ⟨π, old, new, w₁, w₂, w₃, w₄, w₅, w₆, w₇, fa⟩ := game_fast (a := armed g K t j rid s.a) hG mv₁.good h.res h.rooted at'
    ⟨lt.seat, lt.dg, same, lt.head, lt.wait, lt.kept⟩ (by rw [sgs, ap]; exact h.sg) ne up h.free (by rw [pl.1, tk, ap]; exact room) _ r₀ m₀
  generalize (sentW s.pool.A ts (s.pool.on ts) : Outgoing G OutputShares) = f at br w₁ fa
  have val : (f.body (additiveShares (armed g K t j rid s.a).transcript.task (armed g K t j rid s.a).party a'.own.2)).sum + π (armed g K t j rid s.a).party +
      named₀ g K t rid v j s f = said₀ g K t v j s + π j := by
    have := br.linear _ _ _ same part
    simp only [said₀, bodyAt, br.head, Option.elim_some, br.party, br.own, br.script]
    rw [this, imageOf', ap, tk, named₀]; abel
  rw [val] at w₁ fa
  have dn : new.transcript = d := by rw [w₇, ← h.script, br.script]; rfl
  have lc := (List.getElem?_eq_some_iff.1 at').1
  have oldAt : r₀.2.1.2.runs[s.c]? = some old := by rw [fa.runs, List.getElem?_append_left (by simpa using lc)]; simp [lc]
  have newAt : r₀.2.1.2.runs[z.2.runs.length]? = some new := by rw [fa.runs, ← ln, ← List.length_set (i := s.c) (a := old)]; simp
  have sh : Shifted none (some s.c) z₁ r₀.2.1 := ⟨fa.good, fa.stored, by rw [fa.early], by rw [fa.early], fun _ _ => by rw [fa.early],
    fun n l c => by rw [fa.runs, List.getElem?_append_left (by simpa using l), List.getElem?_set_ne fun e => c (by rw [e])], by simp [fa.runs],
    by rewrite [fa.early]; exact List.Subset.refl _, by rewrite [fa.tags]; exact List.Subset.refl _, fun _ _ => by rw [fa.early]; exact id⟩
  have wt : Waits r₀.2.1 (firstReply root rid) s.b z.2.runs.length (owedAt g K t j rid s.a) (said₀ g K t v j s + π j) :=
    ⟨new, newAt, w₅.trans br.party.symm, dn.trans h.script.symm, by rw [br.own, w₆]; exact same, by rw [br.own, w₆]; exact part,
      ⟨_, by rw [Option.mem_def, fa.waits, ln]; exact lookup_at, br.wait.trans (congrArg some ek)⟩, by rw [fa.marks, br.party, ← w₅]; exact lookup_at⟩
  have mi' : Mirror r₀.2.1 (firstReply root rid) t (lined g K j rid) (fun n => s.spent n ∨ n ∈ ts) p' s.m := by
    simp only [Mirror, h.ph]
    exact ⟨_, r₂, old, oldAt, ⟨w₄.seat, w₄.dg, by rw [w₃]; exact lt.own, w₄.head, w₄.wait, w₄.kept⟩, by rw [w₃]; exact pd, fun pool m => by
      rw [h.res] at m; cases m; rw [w₃]; exact ⟨pt, tm⟩⟩
  have dr := fa.drawn
  have sg' : new.transcript.task.signers = t.signers := by rw [w₇]; exact sgs
  rw [sg', dn, mv₁.fast] at dr
  refine ⟨π, w₂, ?_, mv₁.toShifted.trans sh fun _ _ c => ⟨c, c⟩, fa.early.trans ea, by simp [fa.runs, ln], r₁, r₂, r₃, mi', wt,
    by rw [fa.pads, dn, mv₁.fast], ⟨_, by rw [fa.marks, dn, w₅, ap, mv₁.fast]⟩, ⟨_, by rw [fa.waits, ln, mv₁.fast]⟩, dr, fun c m => ?_,
    by rw [fa.met, pl.1, tk, ap]⟩
  · rw [w₁, br.shown, sgs, ap, tk]
    simp only [bodyOf, stepOf, ownOf, br.head, Option.elim_some]
    have := br.stage
    cases e : f.step <;> rw [e] at this <;> first | rfl | cases this
  · rcases m with ⟨τ', m, e⟩ | ⟨y, m, e⟩
    · exact (pl.2 c (.inl ⟨τ', fa.tags ▸ m, e⟩)).imp_right .inl
    rw [fa.marks] at m
    rcases List.mem_cons.1 m with rfl | m
    · exact .inr (.inr (by rw [← e, dn, w₅, ap]))
    · exact (pl.2 c (.inr ⟨y, m, e⟩)).imp_right .inl
theorem feed_one {j s} (gd : Sessions.Good z) (keep : ∃ keep : KeyInfo → Bool, recs = z.2.stored.filter (keep ·.2.1)) (hj : j ∉ G.corrupt)
    (h : Poised D g K recs t root rid v r ts msg d z j s)
    (room : z.2.attemptsSpent + (if t.afterCommit.IsSpender j then ts.length else 0) ≤ G.maxAttempts) {B : Books D}
    (shown : ∀ i j, i ∈ G.corrupt ∨ j ∈ G.corrupt → B.key i j = K.1 (pairOf i j)) (hb : B.base.lookup (rid, j) = some s.p) :
    ∀ y ∈ (acts g (feeding j s.look.1 s.look.2.1 s.look.2.2.1) B (z, u)).support, ∃ π p', y.2.2 = u ∧
      y.1.1 = leaves t.signers (sizeOf t ts (stepOf s.b)) (ownOf s.b) j (said₀ g K t v j s + π j) ∧
      y.1.2 = { B with base := (if s.p.ready then [] else [((rid, j), p')]) ++ B.base, phases := ((v, j), z.2.runs.length) :: B.phases
                       waiting := ((v, j), z.2.runs.length) :: B.waiting } ∧ (s.p.ready → p' = s.p) ∧
      Fed g K t (firstReply root rid) rid v ts d j s p' π z y.2.1 := by
  obtain ⟨e₁, e₂, e₃, e₄, ⟨b', hb', lk⟩, y₀, hy, e₅, e₆⟩ := h.shade
  obtain ⟨k, br, -⟩ := h.form
  obtain ⟨p', z₁, τ, rdy, mv₁, ea, ln, pl, mi, r₁, r₂, r₃, r₄⟩ := ready_one (u := u) hG sd q gd keep hj h hb
  have aft := fed_after (u := u) hG ne up h room mv₁ ea ln pl mi r₁ r₂ r₃
  generalize (sentW s.pool.A ts (s.pool.on ts) : Outgoing G OutputShares) = f at br aft
  obtain ⟨mm, hd⟩ : ∃ mm, b'.log.head? = some (f, mm) := by
    have := lk.head; rw [br.head] at this
    obtain ⟨⟨_, mm⟩, e, rfl⟩ := Option.map_eq_some_iff.1 this; exact ⟨mm, e⟩
  have tr : b'.transcript = ⟨t.afterCommit, { request := (ts, msg), fast := true } :: s.a.transcript.past⟩ := by rw [lk.transcript, br.script, ← h.task]; rfl
  have one : b'.log.length = 1 := lk.len.trans br.len
  have owe : rights g (B.owed j s.look.1) (z, u) = .pure (owedAt g K t j rid s.a, z, u) := by
    simp only [Books.owed, Option.mem_def.1 hy, Option.elim_some, owedAt, h.res, Option.join_some, e₁, e₂, e₅, e₆, h.task]
    exact (rights_then _ (rights_cell ..)).trans ((rights_then _ (rights_known' shown ..)).trans ((rights_pure ..).trans (by rw [deposit_pad y₀.2 s.pool, e₂, e₆])))
  have hx : rights g (do pure ((← B.known j v t.signers) + (f.body (additiveShares t.afterCommit j (Pi.single .part (← B.owed j s.look.1)))).sum -
      (f.body (additiveShares t.afterCommit j 0)).sum)) (z, u) = .pure (named₀ g K t rid v j s f, z, u) := by
    rw [rights_then _ (rights_known' shown ..), rights_then _ owe]; rfl
  intro y my
  unfold feeding at my
  simp only [Option.mem_def.1 hb', hd, e₄, tr, one, if_true, e₁, List.headD_cons] at my
  rw [acts_then _ (acts_get ..), acts_then _ (acts_lift _ hx), acts_then _ rdy, mem_acts] at my
  obtain ⟨⟨⟨⟨n, o⟩, B₁⟩, σ₂⟩, m₁, my⟩ := my
  obtain ⟨m₁, rfl⟩ := mem_lift m₁
  rw [rights_then _ rights_lateRuns, rights_bind, PMF.mem_support_bind_iff] at m₁
  obtain ⟨r₀, m₀, e⟩ := m₁
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (n = z₁.2.runs.length ∧ o = r₀.1) ∧ σ₂ = r₀.2 := by
    have := (PMF.mem_support_pure_iff ..).1 e
    exact ⟨Prod.mk.inj (Prod.mk.inj this).1, (Prod.mk.inj this).2⟩
  rw [acts_then _ (acts_modify ..), acts_pure, PMF.mem_support_pure_iff] at my
  subst my
  rw [tr] at m₀
  obtain ⟨π, w₁, w₂, fd⟩ := aft r₀ m₀
  exact ⟨π, p', w₁, w₂, by rw [ln], r₄, fd⟩
/-- What the loop leaves. -/
structure Round (g : Fix G) (K : Keys G) (t : Task G) (r₁ : Broadcast G) (rid v : Dig) (ts : List ℕ) (d : Transcript G) (L : List (Party G)) (s : Party G → Seat G)
    (π : Party G → Vals) (bs bs' : List ((Dig × Party G) × Base G)) (ps ps' wt wt' : List ((Dig × Party G) × ℕ)) (z z' : GameState G) : Prop where
  (good : Sessions.Good z') (stored : z'.2.stored = z.2.stored) (early : z'.1 = z.1) (grow : z.2.runs.length ≤ z'.2.runs.length) (tags : z.2.tags ⊆ z'.2.tags)
  late : ∀ e < z.2.runs.length, (∀ j ∈ L, e ≠ (s j).c) → z'.2.runs[e]? = z.2.runs[e]?
  base : ∀ j ∈ L, ∃ p', bs'.lookup (rid, j) = some p' ∧ p'.ready ∧ p'.load = some (s j).c ∧ p'.no = (s j).p.no ∧
    Mirror z' r₁ t (lined g K j rid) (fun n => (s j).spent n ∨ n ∈ ts) p' (s j).m
  phase : ∀ j ∈ L, ∃ n, ps'.lookup (v, j) = some n ∧ wt'.lookup (v, j) = some n ∧ z.2.runs.length ≤ n ∧
    Waits z' r₁ (s j).b n (owedAt g K t j rid (s j).a) (said₀ g K t v j (s j) + π j)
  base' : ∀ k, (∀ j ∈ L, k ≠ (rid, j)) → bs'.lookup k = bs.lookup k
  phase' : ∀ k, (∀ j ∈ L, k ≠ (v, j)) → ps'.lookup k = ps.lookup k ∧ wt'.lookup k = wt.lookup k
  apart : ∀ j ∈ L, ∀ j' ∈ L, ps'.lookup (v, j) = ps'.lookup (v, j') → j = j'
  new : ∀ a, Sessions.Spoke z' a → Sessions.Spoke z a ∨ Sessions.Shut a.2 ∨ ∃ j ∈ L, a = (j, d)
  met : z'.2.attemptsSpent ≤ z.2.attemptsSpent + if ∃ j ∈ L, t.afterCommit.IsSpender j then ts.length else 0
  pads : ∀ y ∈ z'.2.fast.pads, y ∈ z.2.fast.pads ∨ y = (d, π)
  marks : ∀ c, (∀ j ∈ L, c ≠ (j, d)) → z'.2.fast.marks.lookup c = z.2.fast.marks.lookup c
  waits : ∀ n < z.2.runs.length, z'.2.fast.waits.lookup n = z.2.fast.waits.lookup n
  below : ∀ y ∈ z'.2.fast.waits, y ∈ z.2.fast.waits ∨ y.1 < z'.2.runs.length
theorem feed_all {s : Party G → Seat G} (L : List (Party G)) (nd : L.Nodup) (inj : ∀ j ∈ L, ∀ j' ∈ L, (s j).c = (s j').c → j = j') {B : Books D}
    (gd : Sessions.Good z) (keep : ∃ keep : KeyInfo → Bool, recs = z.2.stored.filter (keep ·.2.1))
    (shown : ∀ i j, i ∈ G.corrupt ∨ j ∈ G.corrupt → B.key i j = K.1 (pairOf i j))
    (h : ∀ j ∈ L, j ∉ G.corrupt ∧ B.base.lookup (rid, j) = some (s j).p ∧ Poised D g K recs t root rid v r ts msg d z j (s j))
    (room : z.2.attemptsSpent + (if ∃ j ∈ L, t.afterCommit.IsSpender j then ts.length else 0) ≤ G.maxAttempts)
    (zero : ∀ π ∈ z.2.fast.pads.lookup d, ∑ i ∈ t.signers \ G.corrupt, π i = 0) :
    ∀ y ∈ (acts g (L.mapM fun j => feeding j (s j).look.1 (s j).look.2.1 (s j).look.2.2.1) B (z, u)).support, ∃ π bs ps wt,
      ∑ i ∈ t.signers \ G.corrupt, π i = 0 ∧ (∀ π' ∈ z.2.fast.pads.lookup d, π = π') ∧ y.2.2 = u ∧
      y.1.1 = L.map (fun j => leaves t.signers (sizeOf t ts (stepOf (s j).b)) (ownOf (s j).b) j (said₀ g K t v j (s j) + π j)) ∧
      y.1.2 = { B with base := bs, phases := ps, waiting := wt } ∧ Round g K t (firstReply root rid) rid v ts d L s π B.base bs B.phases ps B.waiting wt z y.2.1 := by
  induction L generalizing z B with
  | nil =>
    intro y my
    rw [List.mapM_nil, acts_pure, PMF.mem_support_pure_iff] at my
    subst my
    refine ⟨(z.2.fast.pads.lookup d).getD 0, B.base, B.phases, B.waiting, ?_, fun π' e => by rw [Option.mem_def.1 e]; rfl, rfl, rfl, rfl, gd, rfl, rfl, le_rfl,
      List.Subset.refl _, fun _ _ _ => rfl, nofun, nofun, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, nofun, fun _ => .inl, Nat.le_add_right .., fun _ => .inl,
      fun _ _ => rfl, fun _ _ => rfl, fun _ => .inl⟩
    rcases e : z.2.fast.pads.lookup d with _ | π
    exacts [by simp, zero π e]
  | cons j L ih =>
    intro y my
    obtain ⟨nj, nd'⟩ := List.nodup_cons.1 nd
    obtain ⟨hj, hb, hs⟩ := h j (.head _)
    have one (u : t.afterCommit.IsSpender j) : ¬ ∃ k ∈ L, t.afterCommit.IsSpender k := fun ⟨k, hk, w⟩ => nj (by cases u.symm.trans w; exact hk)
    rw [List.mapM_cons, mem_acts] at my
    obtain ⟨⟨⟨y₁, B₁⟩, z₁, u₁⟩, m₁, my⟩ := my
    obtain ⟨π, p', rfl, rfl, rfl, rp, fd⟩ := feed_one hG sd q ne up gd keep hj hs (le_trans (by
      split_ifs with x y
      exacts [le_rfl, (y ⟨j, .head _, x⟩).elim, Nat.add_le_add_left (Nat.zero_le _) _, le_rfl]) room) shown hb _ m₁
    rw [mem_acts] at my
    obtain ⟨⟨⟨l₂, B₂⟩, σ₂⟩, m₂, my⟩ := my
    rw [acts_pure, PMF.mem_support_pure_iff] at my
    subst my
    have off (k) (mk : k ∈ L) : (s k).c ≠ (s j).c := fun e => nj (inj k (.tail _ mk) j (.head _) e ▸ mk)
    have skip' {k} (n : k ≠ (rid, j)) : List.lookup k ((if (s j).p.ready then [] else [((rid, j), p')]) ++ B.base) = B.base.lookup k := by
      split_ifs
      exacts [rfl, lookup_ne n]
    have sum0 : ∑ i ∈ t.signers \ G.corrupt, π i = 0 := fd.drawn.elim (zero π) (·.2)
    have pad₁ : z₁.2.fast.pads.lookup d = some π := by rw [show z₁.2.fast.pads = _ from fd.pads]; exact lookup_at
    obtain ⟨π', bs, ps, wt, -, eπ, e₁, e₂, e₃, lp⟩ := ih (z := z₁) nd' (fun a ma b mb => inj a (.tail _ ma) b (.tail _ mb)) fd.move.good (fd.move.stored ▸ keep)
      (B := { B with base := (if (s j).p.ready then [] else [((rid, j), p')]) ++ B.base, phases := ((v, j), z.2.runs.length) :: B.phases
                     waiting := ((v, j), z.2.runs.length) :: B.waiting }) shown
      (fun k mk => ⟨(h k (.tail _ mk)).1, (skip' fun e => nj (by cases e; exact mk)).trans (h k (.tail _ mk)).2.1, (h k (.tail _ mk)).2.2.move fd.move (off k mk)⟩) (by
        rw [show z₁.2.attemptsSpent = _ from fd.met]
        by_cases x : t.afterCommit.IsSpender j
        · rw [if_pos x, if_neg (one x)]; rwa [if_pos ⟨j, .head _, x⟩] at room
        · rw [if_neg x]; refine le_trans ?_ room
          split_ifs with y y'
          exacts [le_rfl, (y' (y.imp fun _ u => ⟨.tail _ u.1, u.2⟩)).elim, Nat.le_add_right .., le_rfl])
      (fun π' e => by cases pad₁.symm.trans e; exact sum0) _ m₂
    obtain rfl : π' = π := eπ π pad₁
    have nk {e : Dig} (k) (mk : k ∈ L) : (e, j) ≠ (e, k) := fun e => nj (by cases e; exact mk)
    have len : z₁.2.runs.length = z.2.runs.length + 1 := fd.len
    have here : ps.lookup (v, j) = some z.2.runs.length := (lp.phase' _ nk).1.trans lookup_at
    obtain ⟨y₀, mk₀⟩ := fd.marks
    obtain ⟨k₀, wt₀⟩ := fd.next
    refine ⟨π', bs, ps, wt, sum0, fun π₀ e => fd.drawn.elim (fun e' => Option.some.inj (e'.symm.trans e)) fun e' => (nomatch e'.1.symm.trans e), e₁, by rw [List.map_cons, ← e₂], e₃,
      lp.good, lp.stored.trans fd.move.stored, lp.early.trans fd.early, fd.move.grow.trans lp.grow, fun _ m => lp.tags (fd.move.tags' m),
      fun e l n => (lp.late e (l.trans_le fd.move.grow) fun k mk => n k (.tail _ mk)).trans (fd.move.late e l fun x => n j (.head _) (Option.some.inj x)),
      fun k mk => ?_, fun k mk => ?_, fun k n => (lp.base' k fun a ma => n a (.tail _ ma)).trans (skip' (n j (.head _))),
      fun k n => ⟨(lp.phase' k fun a ma => n a (.tail _ ma)).1.trans (lookup_ne (n j (.head _))), (lp.phase' k fun a ma => n a (.tail _ ma)).2.trans (lookup_ne (n j (.head _)))⟩,
      fun k mk k' mk' e => ?_, fun a m => ?_, ?_, fun y m => (lp.pads y m).elim (fun m => ?_) .inr,
      fun c n => (lp.marks c fun a ma => n a (.tail _ ma)).trans (by rw [show z₁.2.fast.marks = _ from mk₀]; exact lookup_ne (n j (.head _))),
      fun n l => (lp.waits n (l.trans_le fd.move.grow)).trans (by rw [show z₁.2.fast.waits = _ from wt₀]; exact lookup_ne l.ne), fun y m => (lp.below y m).elim (fun m => ?_) .inr⟩
    · rcases List.mem_cons.1 mk with rfl | mk
      · refine ⟨p', (lp.base' _ nk).trans ?_, fd.ready, fd.load, fd.no, ?_⟩
        · show List.lookup _ (_ ++ _) = _
          split_ifs with x
          · rw [List.nil_append, hb, rp x]
          · exact lookup_at
        · have mi := fd.mirror
          simp only [Mirror, hs.ph] at mi ⊢
          obtain ⟨c, hc, a', h₁, h₂⟩ := mi
          obtain rfl : (s k).c = c := Option.some.inj (fd.load.symm.trans hc)
          exact ⟨_, hc, a', (lp.late _ (hs.lt.trans_le fd.move.grow) fun k' mk' => (off k' mk').symm).trans h₁, h₂⟩
      · exact lp.base k mk
    · rcases List.mem_cons.1 mk with rfl | mk
      · obtain ⟨a', h₁, h₂, h₃, h₄, h₅, ⟨k₁, h₆, h₇⟩, h₈⟩ := fd.waits
        have dn : a'.transcript = d := h₃.trans hs.script
        have pa : (s k).b.party = k := (quick_brief hs.first).choose_spec.choose_spec.party.trans hs.party
        exact ⟨_, here, (lp.phase' _ nk).2.trans lookup_at, le_rfl, a', (lp.late _ (by omega) fun k' mk' e => (h k' (.tail _ mk')).2.2.lt.ne e.symm).trans h₁, h₂, h₃, h₄, h₅,
          ⟨k₁, (lp.waits _ (by omega)).trans h₆, h₇⟩, (lp.marks _ fun k' mk' e => nj (by rw [pa] at e; cases e; exact mk')).trans h₈⟩
      · obtain ⟨n, x₁, x₂, x₃, x₄⟩ := lp.phase k mk
        exact ⟨n, x₁, x₂, fd.move.grow.trans x₃, x₄⟩
    · have far (k) (mk : k ∈ L) : ps.lookup (v, k) ≠ ps.lookup (v, j) := fun e => by
        obtain ⟨n, x₁, -, x₂, -⟩ := lp.phase k mk
        rw [x₁, here] at e; cases e; omega
      rcases List.mem_cons.1 mk with x | x <;> rcases List.mem_cons.1 mk' with y | y
      exacts [x.trans y.symm, (far _ y (x ▸ e.symm)).elim, (far _ x (y ▸ e)).elim, lp.apart k x k' y e]
    · rcases lp.new a m with m | m | ⟨k, mk, m⟩
      · exact (fd.new a m).imp_right (·.imp_right fun e => ⟨j, .head _, e⟩)
      exacts [.inr (.inl m), .inr (.inr ⟨k, .tail _ mk, m⟩)]
    · refine lp.met.trans ?_
      rw [show z₁.2.attemptsSpent = _ from fd.met]
      by_cases x : t.afterCommit.IsSpender j
      · rw [if_pos x, if_neg (one x), if_pos ⟨j, .head _, x⟩]; rfl
      · rw [if_neg x]
        split_ifs with y y'
        exacts [le_rfl, (y' (y.imp fun _ u => ⟨.tail _ u.1, u.2⟩)).elim, Nat.le_add_right .., le_rfl]
    · rw [show z₁.2.fast.pads = _ from fd.pads] at m
      exact (List.mem_cons.1 m).symm
    · rw [show z₁.2.fast.waits = _ from wt₀] at m
      rcases List.mem_cons.1 m with rfl | m
      exacts [.inr (lt_of_lt_of_le (by omega) lp.grow), .inl m]
end MoulinHelped.Sealed.OnBytes.Core
