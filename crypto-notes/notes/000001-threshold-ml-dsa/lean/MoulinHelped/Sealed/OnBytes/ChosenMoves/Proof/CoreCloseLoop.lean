import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreCloseGame
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreOnlineLoop
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreMarkA
import MoulinHelped.Sealed.OnBytes.Proof.CoreCloseLoop
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf lastOf echoAt quickAt stepOf bodyAt Same ownOf Brief quick_brief
  lookup_at lookup_ne lookup_mem Loaded Plain Heard' quick_nil deposit_pad deposit_split imageOf')
variable {G : Setup} {α β : Type} {W : Wire G}
variable {g : Fix G} {K : Keys G} {t : Task G} {δ : Dict G} {z z' : GameState G} {u : Shelf G} {us : Used G} {root : Root G} {rid v : Dig}
  {r : Broadcast G} {ts : List ℕ} {msg : Bytes} {d : Transcript G}
namespace First
theorem rights_known {b : Books W} (shown : Shows b K) (o : Origin G) (v S σ) : rights g (b.known o.x.i o.ring v S) σ = .pure (known g K o v S, σ) :=
  rights_map _ (rights_mapM _ fun j _ => rights_map _ (by
    dsimp only
    split_ifs with c
    · refine (rights_then _ (rights_key shown c ..)).trans ((rights_cell ..).trans ?_)
      have : (if (pairOf o.x.i j).1 = o.x.i then (pairOf o.x.i j).2 else (pairOf o.x.i j).1) = j := by
        unfold pairOf; rcases le_total o.x.i j with l | l
        · simp [min_eq_left l, max_eq_right l]
        · simp only [min_eq_right l, max_eq_left l]; split_ifs with e
          exacts [e.symm, rfl]
      show _ = PMF.pure (cellAt g (.base (.keyed (keyAt g K o.x.i (if _ then _ else _) (o.ring (if _ then _ else _))) _)), σ)
      rw [this]
    · exact rights_pure ..))
theorem mem_acts {p : Act W α} {f : α → Act W β} {b σ y} : y ∈ (acts g (p >>= f) b σ).support ↔ ∃ x ∈ (acts g p b σ).support, y ∈ (acts g (f x.1.1) x.1.2 x.2).support := by
  show y ∈ (rights g (p.run b >>= fun x => (f x.1).run x.2) σ).support ↔ _
  rw [rights_bind, PMF.mem_support_bind_iff]; rfl
theorem mem_lift {p : Deeds G α} {b : Books W} {σ y} (h : y ∈ (acts g (monadLift p : Act W α) b σ).support) : (y.1.1, y.2) ∈ (rights g p σ).support ∧ y.1.2 = b := by
  have : acts g (monadLift p : Act W α) b σ = (rights g p σ).bind fun x => .pure ((x.1, b), x.2) :=
    (rights_bind p (fun a => pure (a, b)) σ).trans (congrArg (PMF.bind _) (funext fun _ => rights_pure ..))
  rw [this, PMF.mem_support_bind_iff] at h
  obtain ⟨x, m, e⟩ := h
  cases (PMF.mem_support_pure_iff ..).1 e; exact ⟨m, rfl⟩
/-- The data of one signer: its origin, its runs, its load and pool, the spent attempts, and the shadow that spoke first. -/
structure Spot (G : Setup) where
  (o : Origin G) (p : Base G) (c : ℕ) (a : Phase G) (pool : ReadyBatch) (spent : ℕ → Prop) (b : Phase G) (look : Seat G × ℕ × Dig × Vals)
/-- Signer j can open four rounds on ts. -/
structure Poised (W : Wire G) (g : Fix G) (K : Keys G) (t : Task G) (root : Root G) (rid v : Dig) (r : Broadcast G) (ts : List ℕ) (msg : Bytes)
    (d : Transcript G) (z : GameState G) (j : Party G) (s : Spot G) : Prop where
  set : Set' W g K t root rid r ts z j s.o s.p s.c s.a s.spent
  (res : s.a.result = some (some s.pool)) (sg : j ∈ t.signers)
  (first : quickAt (ora g) (armed g K s.o s.a) ts msg [] = some s.b) (script : rooted (firstOf root rid) s.b.transcript = d)
  shade : s.look.1.proc.t = t ∧ s.look.1.proc.rid = rid ∧ s.look.1.proc.past.headD {} = r ∧ s.look.1.proc.phase s.look.2.1 = (v, v) ∧ s.look.1.ring = s.o.ring ∧
    (∃ b' ∈ s.look.1.proc.memory.phases (s.look.2.1 + 1), Like s.b b') ∧
    ∃ y ∈ pool s.look.1.proc.memory, y.1.transcript.task = t.afterCommit ∧ y.2.maskedKey = s.pool.maskedKey
/-- The first message of a signer, with the pads of corrupt signers. -/
def said₀ (g : Fix G) (K : Keys G) (t : Task G) (v : Dig) (s : Spot G) : Vals := bodyAt s.b + known g K s.o v t.signers
/-- What one pass leaves. -/
structure Fed (g : Fix G) (K : Keys G) (δ : Dict G) (t : Task G) (r₁ : Broadcast G) (v : Dig) (ts : List ℕ) (d : Transcript G) (j : Party G) (s : Spot G) (p' : Base G)
    (π : Party G → Vals) (z z' : GameState G) : Prop where
  (tidy : Tidy δ z') (early : z'.1 = z.1) (stored : z'.2.stored = z.2.stored) (tags : z.2.tags ⊆ z'.2.tags) (len : z'.2.runs.length = z.2.runs.length + 1)
  late : ∀ e < z.2.runs.length, e ≠ s.c → z'.2.runs[e]? = z.2.runs[e]?
  holds : Holds z' r₁ t (lined g K s.o) (fun n => s.spent n ∨ n ∈ ts) p' s.a s.c
  waits : Waits z' r₁ s.b z.2.runs.length (owedAt g K s.o s.a) (said₀ g K t v s + π j)
  (pads : z'.2.fast.pads = (d, π) :: z.2.fast.pads) (marks : ∃ y, z'.2.fast.marks = ((j, d), y) :: z.2.fast.marks)
  (next : ∃ k, z'.2.fast.waits = (z.2.runs.length, k) :: z.2.fast.waits)
  (drawn : z.2.fast.pads.lookup d = some π ∨ z.2.fast.pads.lookup d = none ∧ ∑ i ∈ t.signers \ G.corrupt, π i = 0)
  (new : ∀ a, Sessions.Spoke z' a → Sessions.Spoke z a ∨ Sessions.Shut a.2 ∨ a = (j, d))
  met : z'.2.attemptsSpent = z.2.attemptsSpent + if t.afterCommit.IsSpender j then ts.length else 0
variable (hG : G.Ok) (q : r.request.1 = []) (ne : ts ≠ []) (up : ts.Pairwise (· < ·))
include hG q ne up
omit ne up in
theorem ready_one {j s} (gd : Tidy δ z) (h : Poised W g K t root rid v r ts msg d z j s) {B : Books W} (hb : B.base.lookup (rid, j) = some s.p) : ∃ z₁ τ,
    acts g (readying j s.look.1.proc) B (δ, z, u, us) = .pure ((some (s.c, τ),
      { B with base := (if s.p.ready then [] else [((rid, j), { s.p with ready := true, term := τ })]) ++ B.base }), δ, z₁, u, us) ∧ Went δ s.c z z₁ ∧
      z₁.2.runs.length = z.2.runs.length ∧ Plain z z₁ ∧ Holds z₁ (firstOf root rid) t (lined g K s.o) s.spent { s.p with ready := true, term := τ } s.a s.c ∧
      (s.p.ready → τ = s.p.term) := by
  obtain ⟨-, e₂, e₃, -⟩ := h.shade
  rcases h.set.state with ⟨rd, mi⟩ | ⟨rd, sp, H, th, hi, ad, mi, -, sn, rm, ph, hd⟩
  · refine ⟨z, s.p.term, ?_, .refl gd _, rfl, ⟨rfl, fun _ => .inl⟩, mi, fun _ => rfl⟩
    unfold readying
    refine (acts_then _ (acts_get ..)).trans ?_
    simp only [e₂, hb, h.set.load, rd, if_true, List.nil_append]; exact acts_pure ..
  · have e₀ := h.set.orid
    obtain rfl := h.set.oi
    obtain rfl := h.set.ot
    rw [← e₀] at mi hd
    obtain ⟨y, z₁, e, mv, pl, ln, mi'⟩ := on_ready (u := u) (us := us) hG gd ad hi h.set.load mi sn rm q hd
    simp only [OnBytes.Core.Mirror, ph, e₀] at mi'
    obtain ⟨c', hc, mi'⟩ := mi'
    cases h.set.load.symm.trans hc
    refine ⟨z₁, (bodyOf y).sum, ?_, mv, ln, pl, sp ▸ mi', fun c => (rd c).elim⟩
    unfold readying
    refine (acts_then _ (acts_get ..)).trans ?_
    simp only [e₂, hb, h.set.load, rd, Bool.false_eq_true, if_false, List.singleton_append]
    rw [← e₃] at e
    refine (acts_then _ (acts_lift _ e)).trans ?_
    refine (acts_then _ (acts_modify ..)).trans ((acts_pure ..).trans ?_)
    simp only [e₂, h.set.load]
omit hG q ne up in
theorem Poised.form {j s} (h : Poised W g K t root rid v r ts msg d z j s) : ∃ k, Brief (armed g K s.o s.a) ts msg [] s.b (sentW s.pool.A ts (s.pool.on ts)) k ∧
    k = fun r _ => (fun _ => none) <$> shortGv s.a.transcript.task s.a.party s.pool ts (Hop.eval (ora g) (Sessions.answered (.spend s.pool.key s.pool.A msg))) r.sum := by
  have eb := Option.some.inj ((quick_nil (o := ora g) (ts := ts) (msg := msg) (a := armed g K s.o s.a) h.res).symm.trans h.first)
  obtain ⟨f, k, br⟩ := quick_brief h.first
  have e₁ := br.head; have e₂ := br.wait
  rw [← eb] at e₁ e₂
  exact ⟨k, (Prod.mk.inj (Option.some.inj e₁)).1 ▸ br, (Option.some.inj e₂).symm⟩
/-- The pad that the books name for the first message. -/
def named₀ (g : Fix G) (K : Keys G) (t : Task G) (v : Dig) (j : Party G) (s : Spot G) (f : Outgoing G OutputShares) : Vals :=
  known g K s.o v t.signers + (f.body (additiveShares t.afterCommit j (Pi.single .part (owedAt g K s.o s.a)))).sum - (f.body (additiveShares t.afterCommit j 0)).sum
omit q in
theorem fed_after {j s p' z₁} (h : Poised W g K t root rid v r ts msg d z j s)
    (room : z.2.attemptsSpent + (if t.afterCommit.IsSpender j then ts.length else 0) ≤ G.maxAttempts) (mv₁ : Went δ s.c z z₁)
    (ln : z₁.2.runs.length = z.2.runs.length) (pl : Plain z z₁) (mi : Holds z₁ (firstOf root rid) t (lined g K s.o) s.spent p' s.a s.c) :
    ∀ r₀ ∈ (rights g (deed (.fast s.c ts msg (named₀ g K t v j s (sentW s.pool.A ts (s.pool.on ts))))) (δ, z₁, u, us)).support, ∃ π z', r₀.2 = (δ, z', u, us) ∧
      r₀.1.1 = z.2.runs.length ∧ (bodyOf r₀.1.2).sum = leaves t.signers (sizeOf t ts (stepOf s.b)) (ownOf s.b) j (said₀ g K t v s + π j) ∧
      Fed g K δ t (firstOf root rid) v ts d j s p' π z z' := by
  obtain ⟨k, br, ek⟩ := h.form
  have ap : (armed g K s.o s.a).party = j := h.set.loaded.1
  have tk : (armed g K s.o s.a).transcript.task = t.afterCommit := h.set.loaded.2.1
  have sgs : (armed g K s.o s.a).transcript.task.signers = t.signers := by rw [tk, after_signers]
  obtain ⟨a', at', lt, pd, pt⟩ := mi
  obtain ⟨pt, tm⟩ := pt s.pool (by rw [h.res]; rfl)
  have same : Same (armed g K s.o s.a).own a'.own.2 := fun n n₁ n₂ => (lt.own n n₁ n₂).trans (update_of_ne n₂ ..).symm
  have part : (armed g K s.o s.a).own .part = a'.own.2 .part + owedAt g K s.o s.a := by
    simp only [armed, OnBytes.Core.armed, update_self, owedAt, OnBytes.Core.owedAt, h.res, Option.join_some, Option.elim_some]
    have pd' := pd; have pt' := pt
    rw [show s.a.party = s.o.x.i from ap.trans h.set.oi.symm] at pd' pt'
    rw [← h.set.ot, lined] at pd'
    rw [← pd', deposit_split (o := s.a.own) lt.own, ← pt']
  intro r₀ m₀
  obtain ⟨π, old, new, z', w₁, w₂, w₃, w₄, w₅, w₆, w₇, fa⟩ := game_fast (a := armed g K s.o s.a) hG mv₁.tidy h.set.loaded h.res h.set.rooted at'
    ⟨lt.seat, lt.dg, same, lt.head, lt.wait, lt.kept⟩ (by rw [sgs, ap]; exact h.sg) ne up (fun n m => ⟨(h.set.free n m).1, (h.set.free n m).2 _ (by rw [h.res]; rfl)⟩)
    (by rw [pl.1, tk, ap]; exact room) _ r₀ m₀
  generalize (sentW s.pool.A ts (s.pool.on ts) : Outgoing G OutputShares) = f at br w₁ fa
  have val : (f.body (additiveShares (armed g K s.o s.a).transcript.task (armed g K s.o s.a).party a'.own.2)).sum + π (armed g K s.o s.a).party +
      named₀ g K t v j s f = said₀ g K t v s + π j := by
    have := br.linear _ _ _ same part
    simp only [said₀, bodyAt, br.head, Option.elim_some, br.party, br.own, br.script]
    rw [this, imageOf', ap, tk, named₀]; abel
  rw [val] at w₁ fa
  have dn : new.transcript = d := by rw [w₇, ← h.script, br.script]; rfl
  have lc := (List.getElem?_eq_some_iff.1 at').1
  have oldAt : z'.2.runs[s.c]? = some old := by rw [fa.runs, List.getElem?_append_left (by simpa using lc)]; simp [lc]
  have newAt : z'.2.runs[z.2.runs.length]? = some new := by rw [fa.runs, ← ln, ← List.length_set (i := s.c) (a := old)]; simp
  have wt : Waits z' (firstOf root rid) s.b z.2.runs.length (owedAt g K s.o s.a) (said₀ g K t v s + π j) :=
    ⟨new, newAt, w₅.trans br.party.symm, dn.trans h.script.symm, by rw [br.own, w₆]; exact same, by rw [br.own, w₆]; exact part,
      ⟨_, by rw [Option.mem_def, fa.waits, ln]; exact lookup_at, br.wait.trans (congrArg some ek)⟩, by rw [fa.marks, br.party, ← w₅]; exact lookup_at⟩
  have dr := fa.drawn
  have sg' : new.transcript.task.signers = t.signers := by rw [w₇]; exact sgs
  rw [sg', dn, mv₁.fast] at dr
  refine ⟨π, z', w₂, by rw [w₁, ln], ?_, fa.tidy, fa.early.trans mv₁.early, fa.stored.trans mv₁.stored, by rw [fa.tags]; exact mv₁.tags, by simp [fa.runs, ln],
    fun n l c => by rw [fa.runs, List.getElem?_append_left (by simpa [ln] using l), List.getElem?_set_ne c.symm, mv₁.late n l c],
    ⟨old, oldAt, ⟨w₄.seat, w₄.dg, by rw [w₃]; exact lt.own, w₄.head, w₄.wait, w₄.kept⟩, by rw [w₃]; exact pd, fun pool m => by
      rw [h.res] at m; cases m; rw [w₃]; exact ⟨pt, tm⟩⟩, wt,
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
theorem feed_one {j s} (gd : Tidy δ z) (h : Poised W g K t root rid v r ts msg d z j s)
    (room : z.2.attemptsSpent + (if t.afterCommit.IsSpender j then ts.length else 0) ≤ G.maxAttempts) {B : Books W}
    (shown : Shows B K) (hb : B.base.lookup (rid, j) = some s.p) :
    ∀ y ∈ (acts g (feeding j s.look.1 s.look.2.1 s.look.2.2.1) B (δ, z, u, us)).support, ∃ π τ z', y.2 = (δ, z', u, us) ∧
      y.1.1 = leaves t.signers (sizeOf t ts (stepOf s.b)) (ownOf s.b) j (said₀ g K t v s + π j) ∧
      y.1.2 = { B with base := (if s.p.ready then [] else [((rid, j), { s.p with ready := true, term := τ })]) ++ B.base
                       phases := ((v, j), z.2.runs.length) :: B.phases, waiting := ((v, j), z.2.runs.length) :: B.waiting } ∧ (s.p.ready → τ = s.p.term) ∧
      Fed g K δ t (firstOf root rid) v ts d j s { s.p with ready := true, term := τ } π z z' := by
  obtain ⟨e₁, e₂, e₃, e₄, er, ⟨b', hb', lk⟩, y₀, hy, e₅, e₆⟩ := h.shade
  obtain ⟨k, br, -⟩ := h.form
  obtain ⟨z₁, τ, rdy, mv₁, ln, pl, mi, r₄⟩ := ready_one (u := u) (us := us) hG q gd h hb
  have aft := fed_after (u := u) (us := us) hG ne up h room mv₁ ln pl mi
  generalize (sentW s.pool.A ts (s.pool.on ts) : Outgoing G OutputShares) = f at br aft
  obtain ⟨mm, hd⟩ : ∃ mm, b'.log.head? = some (f, mm) := by
    have := lk.head; rw [br.head] at this
    obtain ⟨⟨_, mm⟩, e, rfl⟩ := Option.map_eq_some_iff.1 this; exact ⟨mm, e⟩
  have task : s.a.transcript.task = t.afterCommit := h.set.loaded.2.1
  have tr : b'.transcript = ⟨t.afterCommit, { request := (ts, msg), fast := true } :: s.a.transcript.past⟩ := by rw [lk.transcript, br.script, ← task]; rfl
  have one : b'.log.length = 1 := lk.len.trans br.len
  have kn (v S σ) : rights g (B.known j s.look.1.ring v S) σ = .pure (known g K s.o v S, σ) := by rw [er, ← h.set.oi]; exact rights_known shown ..
  have owe : rights g (B.owed j s.look.1) (δ, z, u, us) = .pure (owedAt g K s.o s.a, δ, z, u, us) := by
    simp only [Books.owed, Option.mem_def.1 hy, Option.elim_some, owedAt, OnBytes.Core.owedAt, h.res, Option.join_some, e₁, e₂, e₅, e₆, task, h.set.ot, h.set.orid, h.set.oi]
    refine (rights_then _ (rights_cell ..)).trans ((rights_then _ (kn ..)).trans ((rights_pure ..).trans ?_))
    rw [deposit_pad y₀.2 s.pool, e₂, e₆, known, h.set.oi]
    have : cellAt g (.base (.hash (.deposit rid (slotted s.pool.maskedKey)))) = OnBytes.Core.base (narrow g) (.hash (.deposit rid (slotted s.pool.maskedKey))) := rfl
    rw [this, h.set.orid]
  have hx : rights g (do pure ((← B.known j s.look.1.ring v t.signers) + (f.body (additiveShares t.afterCommit j (Pi.single .part (← B.owed j s.look.1)))).sum -
      (f.body (additiveShares t.afterCommit j 0)).sum)) (δ, z, u, us) = .pure (named₀ g K t v j s f, δ, z, u, us) := by
    rw [rights_then _ (kn ..), rights_then _ owe]; exact rights_pure ..
  intro y my
  unfold feeding at my
  simp only [Option.mem_def.1 hb', hd, e₄, tr, one, if_true, e₁, List.headD_cons] at my
  rw [acts_then _ (acts_get ..), acts_then _ (acts_lift _ hx), acts_then _ rdy, mem_acts] at my
  obtain ⟨⟨⟨⟨n, o⟩, B₁⟩, σ₂⟩, m₁, my⟩ := my
  obtain ⟨m₁, rfl⟩ := mem_lift m₁
  rw [acts_then _ (acts_modify ..), acts_pure, PMF.mem_support_pure_iff] at my
  subst my
  rw [tr] at m₁
  obtain ⟨π, z', w₁, w₀, w₂, fd⟩ := aft _ m₁
  cases w₀
  exact ⟨π, τ, z', w₁, w₂, rfl, r₄, fd⟩
/-- What the loop leaves. -/
structure Round (g : Fix G) (K : Keys G) (δ : Dict G) (t : Task G) (r₁ : Broadcast G) (rid v : Dig) (ts : List ℕ) (d : Transcript G) (L : List (Party G))
    (s : Party G → Spot G) (π : Party G → Vals) (bs bs' : List ((Dig × Party G) × Base G)) (ps ps' wt wt' : List ((Dig × Party G) × ℕ)) (z z' : GameState G) : Prop where
  (good : Tidy δ z') (stored : z'.2.stored = z.2.stored) (early : z'.1 = z.1) (grow : z.2.runs.length ≤ z'.2.runs.length) (tags : z.2.tags ⊆ z'.2.tags)
  late : ∀ e < z.2.runs.length, (∀ j ∈ L, e ≠ (s j).c) → z'.2.runs[e]? = z.2.runs[e]?
  base : ∀ j ∈ L, ∃ τ, bs'.lookup (rid, j) = some { (s j).p with ready := true, term := τ } ∧
    Holds z' r₁ t (lined g K (s j).o) (fun n => (s j).spent n ∨ n ∈ ts) { (s j).p with ready := true, term := τ } (s j).a (s j).c
  phase : ∀ j ∈ L, ∃ n, ps'.lookup (v, j) = some n ∧ wt'.lookup (v, j) = some n ∧ z.2.runs.length ≤ n ∧
    Waits z' r₁ (s j).b n (owedAt g K (s j).o (s j).a) (said₀ g K t v (s j) + π j)
  base' : ∀ k, (∀ j ∈ L, k ≠ (rid, j)) → bs'.lookup k = bs.lookup k
  phase' : ∀ k, (∀ j ∈ L, k ≠ (v, j)) → ps'.lookup k = ps.lookup k ∧ wt'.lookup k = wt.lookup k
  apart : ∀ j ∈ L, ∀ j' ∈ L, ps'.lookup (v, j) = ps'.lookup (v, j') → j = j'
  new : ∀ a, Sessions.Spoke z' a → Sessions.Spoke z a ∨ Sessions.Shut a.2 ∨ ∃ j ∈ L, a = (j, d)
  met : z'.2.attemptsSpent ≤ z.2.attemptsSpent + if ∃ j ∈ L, t.afterCommit.IsSpender j then ts.length else 0
  pads : ∀ y ∈ z'.2.fast.pads, y ∈ z.2.fast.pads ∨ y = (d, π)
  marks : ∀ c, (∀ j ∈ L, c ≠ (j, d)) → z'.2.fast.marks.lookup c = z.2.fast.marks.lookup c
  waits : ∀ n < z.2.runs.length, z'.2.fast.waits.lookup n = z.2.fast.waits.lookup n
  below : ∀ y ∈ z'.2.fast.waits, y ∈ z.2.fast.waits ∨ y.1 < z'.2.runs.length
theorem feed_all {s : Party G → Spot G} (L : List (Party G)) (nd : L.Nodup) (inj : ∀ j ∈ L, ∀ j' ∈ L, (s j).c = (s j').c → j = j') {B : Books W}
    (gd : Tidy δ z) (shown : Shows B K) (h : ∀ j ∈ L, B.base.lookup (rid, j) = some (s j).p ∧ Poised W g K t root rid v r ts msg d z j (s j))
    (room : z.2.attemptsSpent + (if ∃ j ∈ L, t.afterCommit.IsSpender j then ts.length else 0) ≤ G.maxAttempts)
    (zero : ∀ π ∈ z.2.fast.pads.lookup d, ∑ i ∈ t.signers \ G.corrupt, π i = 0) :
    ∀ y ∈ (acts g (L.mapM fun j => feeding j (s j).look.1 (s j).look.2.1 (s j).look.2.2.1) B (δ, z, u, us)).support, ∃ π bs ps wt z',
      ∑ i ∈ t.signers \ G.corrupt, π i = 0 ∧ (∀ π' ∈ z.2.fast.pads.lookup d, π = π') ∧ y.2 = (δ, z', u, us) ∧
      y.1.1 = L.map (fun j => leaves t.signers (sizeOf t ts (stepOf (s j).b)) (ownOf (s j).b) j (said₀ g K t v (s j) + π j)) ∧
      y.1.2 = { B with base := bs, phases := ps, waiting := wt } ∧ Round g K δ t (firstOf root rid) rid v ts d L s π B.base bs B.phases ps B.waiting wt z z' := by
  induction L generalizing z B with
  | nil =>
    intro y my
    rw [List.mapM_nil, acts_pure, PMF.mem_support_pure_iff] at my
    subst my
    refine ⟨(z.2.fast.pads.lookup d).getD 0, B.base, B.phases, B.waiting, z, ?_, fun π' e => by rw [Option.mem_def.1 e]; rfl, rfl, rfl, rfl, gd, rfl, rfl, le_rfl,
      List.Subset.refl _, fun _ _ _ => rfl, nofun, nofun, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, nofun, fun _ => .inl, Nat.le_add_right .., fun _ => .inl,
      fun _ _ => rfl, fun _ _ => rfl, fun _ => .inl⟩
    rcases e : z.2.fast.pads.lookup d with _ | π
    exacts [by simp, zero π e]
  | cons j L ih =>
    intro y my
    obtain ⟨nj, nd'⟩ := List.nodup_cons.1 nd
    obtain ⟨hb, hs⟩ := h j (.head _)
    have one (u : t.afterCommit.IsSpender j) : ¬ ∃ k ∈ L, t.afterCommit.IsSpender k := fun ⟨k, hk, w⟩ => nj (by cases u.symm.trans w; exact hk)
    rw [List.mapM_cons, mem_acts] at my
    obtain ⟨⟨⟨y₁, B₁⟩, σ₁⟩, m₁, my⟩ := my
    obtain ⟨π, τ, z₁, rfl, rfl, rfl, rp, fd⟩ := feed_one hG q ne up gd hs (le_trans (by
      split_ifs with x y
      exacts [le_rfl, (y ⟨j, .head _, x⟩).elim, Nat.add_le_add_left (Nat.zero_le _) _, le_rfl]) room) shown hb _ m₁
    rw [mem_acts] at my
    obtain ⟨⟨⟨l₂, B₂⟩, σ₂⟩, m₂, my⟩ := my
    rw [acts_pure, PMF.mem_support_pure_iff] at my
    subst my
    have off (k) (mk : k ∈ L) : (s k).c ≠ (s j).c := fun e => nj (inj k (.tail _ mk) j (.head _) e ▸ mk)
    have skip' {k} (n : k ≠ (rid, j)) : List.lookup k ((if (s j).p.ready then [] else [((rid, j), { (s j).p with ready := true, term := τ })]) ++ B.base) =
        B.base.lookup k := by
      split_ifs
      exacts [rfl, lookup_ne n]
    have sum0 : ∑ i ∈ t.signers \ G.corrupt, π i = 0 := fd.drawn.elim (zero π) (·.2)
    have pad₁ : z₁.2.fast.pads.lookup d = some π := by rw [fd.pads]; exact lookup_at
    have len : z₁.2.runs.length = z.2.runs.length + 1 := fd.len
    have grow : z.2.runs.length ≤ z₁.2.runs.length := by omega
    obtain ⟨π', bs, ps, wt, z₂, -, eπ, e₁, e₂, e₃, lp⟩ := ih (z := z₁) nd' (fun a ma b mb => inj a (.tail _ ma) b (.tail _ mb)) fd.tidy
      (B := { B with base := (if (s j).p.ready then [] else [((rid, j), { (s j).p with ready := true, term := τ })]) ++ B.base
                     phases := ((v, j), z.2.runs.length) :: B.phases, waiting := ((v, j), z.2.runs.length) :: B.waiting }) shown
      (fun k mk => let P := (h k (.tail _ mk)).2; ⟨(skip' fun e => nj (by cases e; exact mk)).trans (h k (.tail _ mk)).1,
        { P with set := P.set.move (fd.late _ P.set.lt (off k mk)) grow (fd.early ▸ List.Subset.refl _) fd.tags }⟩) (by
        rw [fd.met]
        by_cases x : t.afterCommit.IsSpender j
        · rw [if_pos x, if_neg (one x)]; rwa [if_pos ⟨j, .head _, x⟩] at room
        · rw [if_neg x]; refine le_trans ?_ room
          split_ifs with y y'
          exacts [le_rfl, (y' (y.imp fun _ u => ⟨.tail _ u.1, u.2⟩)).elim, Nat.le_add_right .., le_rfl])
      (fun π' e => by cases pad₁.symm.trans e; exact sum0) _ m₂
    obtain rfl : π' = π := eπ π pad₁
    have nk {e : Dig} (k) (mk : k ∈ L) : (e, j) ≠ (e, k) := fun e => nj (by cases e; exact mk)
    have here : ps.lookup (v, j) = some z.2.runs.length := (lp.phase' _ nk).1.trans lookup_at
    obtain ⟨y₀, mk₀⟩ := fd.marks
    obtain ⟨k₀, wt₀⟩ := fd.next
    refine ⟨π', bs, ps, wt, z₂, sum0, fun π₀ e => fd.drawn.elim (fun e' => Option.some.inj (e'.symm.trans e)) fun e' => (nomatch e'.1.symm.trans e), e₁,
      by rw [List.map_cons, ← e₂], e₃, lp.good, lp.stored.trans fd.stored, lp.early.trans fd.early, grow.trans lp.grow, fun _ m => lp.tags (fd.tags m),
      fun e l n => (lp.late e (l.trans_le grow) fun k mk => n k (.tail _ mk)).trans (fd.late e l (n j (.head _))),
      fun k mk => ?_, fun k mk => ?_, fun k n => (lp.base' k fun a ma => n a (.tail _ ma)).trans (skip' (n j (.head _))),
      fun k n => ⟨(lp.phase' k fun a ma => n a (.tail _ ma)).1.trans (lookup_ne (n j (.head _))), (lp.phase' k fun a ma => n a (.tail _ ma)).2.trans (lookup_ne (n j (.head _)))⟩,
      fun k mk k' mk' e => ?_, fun a m => ?_, ?_, fun y m => (lp.pads y m).elim (fun m => ?_) .inr,
      fun c n => (lp.marks c fun a ma => n a (.tail _ ma)).trans (by rw [mk₀]; exact lookup_ne (n j (.head _))),
      fun n l => (lp.waits n (l.trans_le grow)).trans (by rw [wt₀]; exact lookup_ne l.ne), fun y m => (lp.below y m).elim (fun m => ?_) .inr⟩
    · rcases List.mem_cons.1 mk with rfl | mk
      · refine ⟨τ, (lp.base' _ nk).trans ?_, OnBytes.Core.Holds.same fd.holds (lp.late _ (hs.set.lt.trans_le grow) fun k' mk' => (off k' mk').symm)⟩
        show List.lookup _ (_ ++ _) = _
        split_ifs with x
        · rw [List.nil_append, hb, rp x, ← x]
        · exact lookup_at
      · exact lp.base k mk
    · rcases List.mem_cons.1 mk with rfl | mk
      · obtain ⟨a', h₁, h₂, h₃, h₄, h₅, ⟨k₁, h₆, h₇⟩, h₈⟩ := fd.waits
        have dn : a'.transcript = d := h₃.trans hs.script
        have pa : (s k).b.party = k := (quick_brief hs.first).choose_spec.choose_spec.party.trans hs.set.loaded.1
        exact ⟨_, here, (lp.phase' _ nk).2.trans lookup_at, le_rfl, a', (lp.late _ (by omega) fun k' mk' e => (h k' (.tail _ mk')).2.set.lt.ne e.symm).trans h₁, h₂, h₃, h₄, h₅,
          ⟨k₁, (lp.waits _ (by omega)).trans h₆, h₇⟩, (lp.marks _ fun k' mk' e => nj (by rw [pa] at e; cases e; exact mk')).trans h₈⟩
      · obtain ⟨n, x₁, x₂, x₃, x₄⟩ := lp.phase k mk
        exact ⟨n, x₁, x₂, grow.trans x₃, x₄⟩
    · have far (k) (mk : k ∈ L) : ps.lookup (v, k) ≠ ps.lookup (v, j) := fun e => by
        obtain ⟨n, x₁, -, x₂, -⟩ := lp.phase k mk
        rw [x₁, here] at e; cases e; omega
      rcases List.mem_cons.1 mk with x | x <;> rcases List.mem_cons.1 mk' with y | y
      exacts [x.trans y.symm, (far _ y (x ▸ e.symm)).elim, (far _ x (y ▸ e)).elim, lp.apart k x k' y e]
    · rcases lp.new a m with m | m | ⟨k, mk, m⟩
      · exact (fd.new a m).imp_right (·.imp_right fun e => ⟨j, .head _, e⟩)
      exacts [.inr (.inl m), .inr (.inr ⟨k, .tail _ mk, m⟩)]
    · refine lp.met.trans ?_
      rw [fd.met]
      by_cases x : t.afterCommit.IsSpender j
      · rw [if_pos x, if_neg (one x), if_pos ⟨j, .head _, x⟩]; rfl
      · rw [if_neg x]
        split_ifs with y y'
        exacts [le_rfl, (y' (y.imp fun _ u => ⟨.tail _ u.1, u.2⟩)).elim, Nat.le_add_right .., le_rfl]
    · rw [fd.pads] at m
      exact (List.mem_cons.1 m).symm
    · rw [wt₀] at m
      rcases List.mem_cons.1 m with rfl | m
      exacts [.inr (lt_of_lt_of_le (by omega) lp.grow), .inl m]
end First
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
