import MoulinHelped.Sealed.OnBytes.Proof.CoreSane
import MoulinHelped.Sealed.OnBytes.Proof.CoreReplyA
import MoulinHelped.Sealed.OnBytes.Proof.CoreOnlineProc
import MoulinHelped.Sealed.OnBytes.Proof.CoreRelog
import MoulinHelped.Sealed.OnBytes.Proof.CoreErase
import MoulinHelped.Sealed.OnBytes.Proof.CoreSum
/-! # A step on bytes is a step on the input that both sides read -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i : Party G} {run p : ℕ} {a a' : Proc G}
namespace Both

theorem sane_online {k e tags} (h : w.Inv m) (ok : w.ProcOk i a a') (S : Sane D w.g w.K w.S.recs w.s.seen) (lg : Legible D w.g i a (.online k e tags)) (l armed) :
    Sane D w.g w.K w.S.recs (lefts w.g i (a.take i D l armed (.online k e tags)) w.s).2.seen := by
  by_cases aw : Awaits a k
  swap; · rw [online_none aw]; exact S
  obtain ⟨H, b, spent, ts, msg, X, y, bg, -, -, -, -, -, sd, ph, sent, ld, -⟩ := ok.awaits aw
  obtain ⟨wt, -, -, tr, s, hd, -, ec, sp, ls, -⟩ := phase_stage bg.shape.1 ⟨y, sent⟩
  obtain ⟨κ, wt⟩ := Option.isSome_iff_exists.1 wt
  obtain ⟨ne, rb⟩ := lg.2 _ ph
  rw [online_some aw.1 ph wt hd, runs_then _ (lefts_hash _), Mum.seen]
  swap; · exact (mum_inner ..).bind fun _ => .ret _
  refine S.cons fun _ => ⟨a.t, a.sown i, a.th, H, ts, msg, _, _, bg.1.2.2.2, bg.2.2.2.2.2.2.2.2, ld, ?_⟩
  rw [commons_length]
  have fc : faceAt (w.P a.t b ts msg X).2 = ⟨a.t.afterCommit, w.C a.t b ts msg X ++ { request := (ts, msg) } :: b.transcript.past, s.1.step, s.1.echo, s.1.lists, s.1.spread⟩ := by
    have hd' : (w.P a.t b ts msg X).2.log.head? = some s := hd
    simp only [faceAt, hd', tr, bg.shape.1.2.1]
  by_cases c : X.length < 2
  · refine .inl ⟨c, ?_⟩
    unfold shape
    split_ifs with u v
    · rfl
    · obtain rfl : X = [] := List.eq_nil_of_length_eq_zero (by have := mt sp.2 u; omega)
      obtain ⟨-, s', hd', -, nl, -⟩ := phase_nil (D := D) (o := ora w.g) (ts := ts) (msg := msg) bg.shape.1
      cases hd.symm.trans hd'; rw [nl] at v; cases v
    · rfl
  · have u : ¬ s.1.spread := fun u => by have := sp.1 u; omega
    rw [fc] at ne rb
    have v : s.1.lists := ls (by rintro rfl; simp at c) (ec.resolve_right ne)
    refine .inr ⟨by omega, D.wire.listed (faceAt (w.P a.t b ts msg X).2) (only a.t.holders e), ?_⟩
    have := rb v u
    rw [Face.depth, depth_at (h.phases.opened _ _ _ _ _ _ _ _ _ _ bg sd).2.1] at this
    dsimp only at this
    rw [shape, if_neg u, if_pos v, fc, this]
theorem sane_sum {k y} (h : w.Inv m) (ok : w.ProcOk i a a') (S : Sane D w.g w.K w.S.recs w.s.seen) (l armed) :
    Sane D w.g w.K w.S.recs (lefts w.g i (a.take i D l armed (.sum k y)) w.s).2.seen := by
  by_cases go : Hears a k
  swap; · rw [deaf go]; exact S
  obtain ⟨lv, qk, pl₀, q₀, e, wt, -⟩ := go
  obtain ⟨H, b, spent, po⟩ := ok.poised lv (by
    obtain ⟨_, hp⟩ := Option.isSome_iff_exists.1 pl₀
    simp only [pool, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
    obtain ⟨_, e, _, u, -⟩ := hp; simp [e, u])
  obtain ⟨u, -⟩ | ⟨q₁, g, ts, msg, r₁, o, r₃, r₄, r₅, -, -, r₈⟩ := po.phases k
  · cases (Option.mem_def.1 e).symm.trans u
  cases (Option.mem_def.1 e).symm.trans r₁
  obtain rfl : g = true := r₄.symm.trans qk
  obtain ⟨u, -⟩ | ⟨-, Y, qu, qm, sm, -⟩ | ⟨u, -⟩ := r₈
  · rw [u] at wt; cases wt
  swap; · exact (u rfl).elim
  have ld := po.loaded
  obtain ⟨pl, res⟩ := ld.2.2.2.2.2
  have pc : pool a.memory = some (spend spent b, { pl with image := fun n => if spent n then none else pl.image n }) := by simp [pool, po.held, spend, res]
  obtain ⟨f₀, k₀, B₀⟩ := quick_brief qu
  have bg : w.Began i true (a.phase k).1 a.t (a.sown i) a.th H b ts msg := ⟨po.at', po.passed, po.holder, po.known, po.load, po.ready, po.gave, r₅, o⟩
  have ne := (h.phases.opened _ _ _ _ _ _ _ _ _ _ bg r₃).2.1
  have st : stepOf q₀ = f₀.step := by simp only [stepOf, B₀.head, Option.elim_some]
  have cc (n : ℕ × ℕ) (y : Vals) : cut n (cut n y) = cut n y := by funext c; simp only [cut]; split_ifs <;> rfl
  have cy := cc (sizeOf a.t ts (stepOf q₀)) y
  generalize ey : cut (sizeOf a.t ts (stepOf q₀)) y = y' at cy
  rw [show a.take i D l armed (.sum k y) = a.sum i D k y by unfold Proc.take; rw [if_neg (not_not.2 lv)],
    sum_eq r₁ qm pc B₀.wait B₀.head, B₀.attempts ne, ← st, ey, lefts, runs_bind, lefts_asked (Sessions.still_asked _)]
  have nx : quickAt (ora w.g) b ts msg (y' :: Y) = match Hop.eval (ora w.g) (Sessions.asked (k₀ { sum := y' } 0)) with
      | .send f k' => some { q₀ with transcript := ⟨q₀.transcript.task, { sum := y' } :: q₀.transcript.past⟩, wait := some k', log := (f, {}) :: q₀.log }
      | _ => none := by
    have qu' : quickAt (ora w.g) b ts msg Y = some q₀ := qu
    simp only [quickAt, qu', Option.bind_some, B₀.wait]; rfl
  dsimp only
  generalize Hop.eval (ora w.g) (Sessions.asked (k₀ { sum := y' } 0)) = c at nx
  rcases c with _ | _ | ⟨f, next⟩ | _
  any_goals exact S
  have mt : Mum (tested f (a.phase k).2 a.t.signers (sizeOf a.t ts (stepOf q₀)) (bodyAt q₀) y') := by
    unfold tested; split
    exacts [.want rfl, .ret _]
  have S₁ := (mt.seen (g := w.g) (i := i) w.s).symm ▸ S
  rw [afterSum, runs_bind]
  split
  · exact S₁
  show Sane D w.g w.K w.S.recs (lefts w.g i (want (.hash _) >>= _) _).2.seen
  rw [runs_then _ (lefts_hash _), (mum_padded ..).seen]
  refine S₁.cons fun _ => ?_
  rw [mt.seen]
  exact ⟨a.t, a.sown i, a.th, H, ts, msg, _, Y, b, q₀, _, po.at'.2.2.2, po.at'.2.2.1, o, sm, po.load, ld.2.1, qu, nx, rfl, by simp only [maskedOf, res]; rfl, cy, rfl⟩
theorem sane_take {x} (h : w.Inv m) (ok : w.ProcOk i a a') (nm : D.wire.task (w.S.recs.map (·.2.1)) a.parts = some a.t)
    (S : Sane D w.g w.K w.S.recs w.s.seen) (lg : Legible D w.g i a x) (l armed) :
    Sane D w.g w.K w.S.recs (lefts w.g i (a.take i D l armed x) w.s).2.seen := by
  by_cases o : ∃ k e tags, x = .online k e tags
  · obtain ⟨k, e, tags, rfl⟩ := o; exact sane_online h ok S lg l armed
  by_cases o' : ∃ k y, x = .sum k y
  · obtain ⟨k, y, rfl⟩ := o'; exact sane_sum h ok S l armed
  unfold Proc.take
  split
  · exact S
  rename_i lv
  cases x with
  | first nonces list => dsimp only; split; exacts [sane_first S nm lg, S]
  | reply r hd tags sm list own =>
    dsimp only; split
    swap; · exact S
    obtain ⟨H, at', -, -, -, -, em, -, -, dp, -⟩ := ok.waiting (not_not.1 lv) ‹_›
    exact sane_reply S at'.2.2.2 em dp lg
  | handed marks => dsimp only; split; exacts [by rw [(mum_handed _).seen]; exact S, S]
  | stop => dsimp only; split; exacts [by rw [mum_stop.seen]; exact S, S]
  | sign k r => dsimp only; split; exacts [sane_sign S, S]
  | online k e tags => exact (o ⟨_, _, _, rfl⟩).elim
  | fast k r => dsimp only; split; exacts [sane_fast S, S]
  | sum k y => exact (o' ⟨_, _, rfl⟩).elim
  | drop => dsimp only; split <;> exact S
  | spoil k => exact S
  | pass => exact S
theorem named_put {S : Seats D} (n : Tasked S) {L : Log (layered D)} {d} (h : ∀ q b, d.procs q = some b → D.wire.task (S.recs.map (·.2.1)) b.parts = some b.t) :
    Tasked ⟨L, S.recs, update S.desk i d⟩ := fun j q b u => by
  by_cases c : j = i
  · subst c; simp only [update_self] at u; exact h q b u
  · simp only [update_of_ne c] at u; exact n j q b u
theorem mine_pub (l : Shares G) (i : Party G) : (mine l i).map (·.2.1) = l.map (·.2.1) := by
  rw [mine, List.map_map]; exact List.map_congr_left fun y _ => by dsimp only [comp]; split_ifs <;> rfl
/-- A step on an input that was read keeps the log of hashes sane. -/
theorem fine_left {x} (h : w.Inv m) (f : w.Fine) (hi : i ∉ G.corrupt) (nf : ∀ p y, x ≠ .inr (.feed p y))
    (lg : ∀ p z a, x = .inr (.give p z) → (w.S.desk i).procs p = some a → Legible D w.g i a z) :
    Sane D w.g w.K w.S.recs (w.left i x).2.seen ∧ Tasked (w.seats i run x) := by
  have S : Sane D w.g w.K w.S.recs w.s.seen := fun _ => ⟨f.1, f.2.1⟩
  have old := f.2.2 i
  have put {q : ℕ} {y : Option (Proc G)} (u : ∀ b ∈ y, D.wire.task (w.S.recs.map (·.2.1)) b.parts = some b.t) (q' b)
      (e : update (w.S.desk i).procs q y q' = some b) : D.wire.task (w.S.recs.map (·.2.1)) b.parts = some b.t := by
    by_cases c : q' = q
    · subst c; rw [update_self] at e; exact u b e
    · rw [update_of_ne c] at e; exact old q' b e
  rcases x with c | ⟨q, t, s, pt⟩ | ⟨q, q'⟩ | ⟨q, z⟩ | ⟨q, y⟩
  · cases c <;> exact ⟨S, named_put f.2.2 old⟩
  · unfold seats left
    rw [Desk.step]
    split_ifs with c
    · rw [lefts, runs_map, runs_want, does_nonce]
      exact ⟨S.cons fun _ => trivial, named_put f.2.2 (put fun b u => by cases u; exact mine_pub w.S.recs i ▸ c.2.2)⟩
    · exact ⟨S, named_put f.2.2 old⟩
  · refine ⟨S, named_put f.2.2 ?_⟩
    show ∀ q₁ b, (if (w.S.desk i).procs q' = none then ({ w.S.desk i with procs := update (w.S.desk i).procs q' ((w.S.desk i).procs q) } : Desk G V) else w.S.desk i).procs q₁ = some b → _
    split_ifs
    exacts [put fun b u => old q b u, old]
  · rcases h.procs i hi q with ⟨hl, -⟩ | ⟨a, a', hl, -, ok⟩
    · have l : w.left i (.inr (.give q z)) = (((.nothing, none), w.S.desk i), w.s) := by simp only [left, Desk.step, Desk.give, hl]; rfl
      unfold seats; rw [l]; exact ⟨S, named_put f.2.2 old⟩
    have s₁ := sane_take h ok (old q a hl) S (lg q z a rfl hl) (mine w.S.recs i) (w.S.desk i).armed
    have s₂ := leaves_runs (g := w.g) (i := i) (take_keeps (D := D) (i := i) (l := mine w.S.recs i) (a := a) (w.S.desk i).armed z) w.s
    rcases L : lefts w.g i (a.take i D (mine w.S.recs i) (w.S.desk i).armed z) w.s with ⟨_ | ⟨wd, b⟩, s'⟩ <;> rw [L] at s₁ s₂ <;> unfold seats
    · rw [left_none hl L]; exact ⟨s₁, named_put f.2.2 old⟩
    · rw [left_some hl L]
      obtain ⟨e₁, e₂⟩ := s₂ _ rfl
      exact ⟨s₁, named_put f.2.2 (put fun c u => by cases u; show D.wire.task _ b.parts = some b.t; rw [e₁, e₂]; exact old q a hl)⟩
  · exact (nf _ _ rfl).elim

/-! ## The shadow reads the same input -/
theorem truly_nothing (c c' : Proc G) (x : Input G V) : (truly i c c' x .nothing : Act D _) = pure .nothing := by cases x <;> rfl
/-- Two inputs on which the shadow says nothing and ends alike. -/
theorem giving_same {x x'} {o : Option (Proc G)} (hr : (w.B.desk i).procs p = some a')
    (r : rights w.g (((w.B.mended i a').take i D w.shares (w.B.desk i).armed x).via (w.B.mock i)) (w.z, w.u) = .pure (o.map (.nothing, ·), w.z, w.u))
    (r' : rights w.g (((w.B.mended i a').take i D w.shares (w.B.desk i).armed x').via (w.B.mock i)) (w.z, w.u) = .pure (o.map (.nothing, ·), w.z, w.u)) :
    acts w.g (giving i (.inr (.give p x'))) w.B (w.z, w.u) = acts w.g (giving i (.inr (.give p x))) w.B (w.z, w.u) := by
  let y : OnBytes.Said G × Desk G V := o.elim ((.nothing, none), w.mendedDesk i) fun b =>
    ((.nothing, stamp (w.B.mended i a') b), placed (w.mendedDesk i) p (aged (w.B.mended i a') b))
  have one {x} (r : rights w.g (((w.B.mended i a').take i D w.shares (w.B.desk i).armed x).via (w.B.mock i)) (w.z, w.u) = .pure (o.map (.nothing, ·), w.z, w.u)) :
      acts w.g (giving i (.inr (.give p x))) w.B (w.z, w.u) = .pure ((y.1, { w.B with desk := update w.B.desk i y.2 }), w.z, w.u) := by
    have r' : rights w.g (((w.mendedDesk i).step i D w.shares (.inr (.give p x))).via (w.B.mock i)) (w.z, w.u) = .pure (y, w.z, w.u) := by
      simp only [Desk.step, Desk.give, hr, Option.map_some, Common.via_bind]
      rw [rights_then _ r]; cases o <;> exact rights_pure ..
    unfold giving
    refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_lift _ r')).trans ((acts_then _ (acts_set ..)).trans ?_))
    cases o <;> simp only [y, Option.elim, hr, Option.map_some, update_self, truly_nothing] <;> exact (acts_then _ (acts_pure ..)).trans (acts_pure ..)
  rw [one r, one r']
theorem entry_of {μ : Memory G} {y} (e : lastOf μ 0 = some y) : lastEntry i μ = y.2.2.2.entry i := by
  unfold lastOf at e; unfold lastEntry
  rcases u : μ.phases 0 with _ | c
  · rcases v : μ.batch with _ | c
    · simp [u, v] at e
    · simp only [u, v, if_true] at e ⊢
      rcases hd : c.log.head? with _ | z <;> rw [hd] at e <;> cases e; rfl
  · simp only [u] at e ⊢
    rcases hd : c.log.head? with _ | z <;> rw [hd] at e <;> cases e; rfl
/-- A shadow holds the last message of a six-round phase that waits. -/
theorem head_same {k b b'} (ok : w.ProcOk i a a') (aw : Awaits a k) (u : a.memory.phases (k + 1) = some b) (u' : (w.B.mended i a').memory.phases (k + 1) = some b')
    (lk : Like b b') : b'.log.head? = b.log.head? := by
  obtain ⟨H, b₀, spent, ts, msg, X, y₀, bg, -, -, -, -, -, -, ph, sent, -, sp, -⟩ := ok.awaits aw
  obtain ⟨-, -, -, -, s₀, hd, sn, -⟩ := phase_stage bg.shape.1 ⟨y₀, sent⟩
  cases u.symm.trans ph
  obtain ⟨v, -⟩ | ⟨s, z, z', v, v'⟩ := lk.heads
  · cases v.symm.trans hd
  cases v.symm.trans hd
  obtain rfl : y₀ = z := by have := sent.symm.trans sn; cases this; rfl
  have ph' : a'.phase = a.phase := by rw [ok.1.1]
  simp only [Books.mended, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, ph', show w.B.said.lookup ((a.phase k).2, i) = some y₀ from sp] at u'
  obtain ⟨b₁, -, rfl⟩ := Option.map_eq_some_iff.1 u'
  rw [v', v]
  unfold OnBytes.told at v'
  rcases lg : b₁.log with _ | ⟨⟨s₁, d₁⟩, tl⟩ <;> simp only [lg] at v' <;> cases v'
  rfl
/-- A reply in a phase is read alike, and fails alike. -/
theorem online_same (ok : w.ProcOk i a a') (lv : a.live) (k y) : let x := readAt D w.g i (mine w.S.recs i) a (.online k y)
    readAt D w.g i w.shares (w.B.mended i a') (.online k y) = x ∧ ∀ wd, (w.B.mended i a').falls i D x wd = a.falls i D x wd := by
  have sh := ok.1.mended (i := i) w.B
  have et : (w.B.mended i a').t = a.t := by rw [sh.1]
  refine ⟨?_, fun wd => ?_⟩
  · simp only [readAt, Proc.reads, et, sh.2.2 k]
    obtain ⟨u, u'⟩ | ⟨b, b', u, u', lk⟩ := sh.2.1.2 (k + 1)
    · simp only [u, u']
    simp only [u, u', lk.wait, lk.face]
    rcases wb : b.wait with _ | κ
    · rfl
    obtain ⟨v, v'⟩ | ⟨s, z, z', v, v'⟩ := lk.heads
    · simp only [v, v']
    by_cases q : (a.quick k).isSome
    · simp only [v, v', q, if_true]
    simp only [head_same ok ⟨⟨lv, by simpa using q⟩, b, κ, _, u, wb, v⟩ u u' lk]
  · have lg := legible_read (D := D) (g := w.g) (i := i) (l := mine w.S.recs i) (a := a) (.online k y)
    generalize readAt D w.g i (mine w.S.recs i) a (.online k y) = x at lg
    cases x with
    | online k e tags =>
      obtain ⟨⟨q, c, κ, s, u₀, wb, v⟩, -⟩ := lg
      obtain ⟨u, -⟩ | ⟨b, b', u, u', lk⟩ := sh.2.1.2 (k + 1)
      · cases u.symm.trans u₀
      simp only [Proc.falls, u, u', et, Option.any_some, lk.face, head_same ok ⟨⟨lv, q⟩, c, κ, s, u₀, wb, v⟩ u u' lk]
    | _ => rfl
theorem reads_same (h : w.Inv m) (A : Apart w.s.seen) (hr : (w.B.desk i).procs p = some a') (ok : w.ProcOk i a a') (y : Feed) :
    acts w.g (giving i (.inr (.give p (readAt D w.g i w.shares (w.B.mended i a') y)))) w.B (w.z, w.u) =
      acts w.g (giving i (.inr (.give p (readAt D w.g i (mine w.S.recs i) a y)))) w.B (w.z, w.u) := by
  have sh := ok.1.mended (i := i) w.B
  obtain ⟨dp, wt, rd, cm, -, p0⟩ := sh.public
  generalize e : w.B.mended i a' = c at sh dp wt rd cm p0
  have et : c.t = a.t := by rw [sh.1]
  have er : c.rid = a.rid := by rw [sh.1]
  have el : c.live = a.live := by rw [sh.1]
  have eh : c.th = a.th := by rw [sh.1]
  by_cases lv : a.live
  swap
  · refine giving_same (o := none) hr ?_ ?_ <;> rw [e] <;> unfold Proc.take <;> rw [if_pos (el ▸ lv)] <;> exact rights_pure ..
  cases y with
  | handed y => simp only [readAt, Proc.reads, et, dp, rd]
  | stop => simp only [readAt, Proc.reads, dp, rd, cm, p0]
  | sign k y =>
    have : w.shares.map (·.2.1) = (mine w.S.recs i).map (·.2.1) := by
      simpa [List.map_map, comp_def] using congrArg (List.map (·.2)) (h.shares_pub (i := i))
    simp only [readAt, Proc.reads, et, er, this]
  | online k y => rw [← e, (online_same ok lv k y).1]
  | reply y =>
    simp only [readAt, et, er, dp, rd]
    split_ifs with c₁ c₂ c₃
    · rfl
    · rfl
    · rfl
    have shape' (en u) : replyOf D a.t a.depth y a.rid i en u = .drop ∨ ∃ r hd tags own,
        replyOf D a.t a.depth y a.rid i en u = .reply r hd tags (markOf a.t a.depth y) (listOf a.t a.depth y) own := by
      unfold replyOf; split
      exacts [.inr ⟨_, _, _, _, rfl⟩, .inl rfl]
    by_cases wa : a.waits
    swap
    · have no (en u) : c.take i D w.shares (w.B.desk i).armed (replyOf D a.t a.depth y a.rid i en u) = pure none := by
        obtain v | ⟨_, _, _, _, v⟩ := shape' en u <;> rw [v] <;> simp [Proc.take, wt, wa, dp, c₃]
      refine giving_same (o := none) hr ?_ ?_ <;> rw [e, no] <;> exact rights_pure ..
    by_cases du : dueIn w.g w.K w.B i c (markOf a.t a.depth y)
    swap
    · have no (en u) : rights w.g ((c.take i D w.shares (w.B.desk i).armed (replyOf D a.t a.depth y a.rid i en u)).via (w.B.mock i)) (w.z, w.u) =
          .pure (some (.nothing, { c with live := false }), w.z, w.u) := by
        obtain v | ⟨_, _, _, _, v⟩ := shape' en u <;> rw [v, Proc.take, if_neg (by rw [el]; exact not_not.2 lv)]
        · rw [if_pos (.inr (wt ▸ wa))]; exact rights_pure ..
        · rw [if_pos (wt ▸ wa)]; exact right_bad h.static.shown (.inr (.inl du))
      refine giving_same (o := some { c with live := false }) hr ?_ ?_ <;> rw [e] <;> exact no _ _
    obtain ⟨H, at', -, -, -, -, em, sn, -, dH, nil, gave, -⟩ := ok.waiting lv wa
    obtain ⟨z, lz, ez⟩ := (Core.Sent.stage (x := a.sown i) ok.2.1 sn).2.2.2.2.2.2.2.2.2.1
    rw [← em] at lz
    have sp : w.Spoke a.th i (w.msg a.t (a.sown i) H) := by
      by_cases n : H = []
      · exact nil n
      rw [dueIn, if_neg (by rw [dp, dH]; simpa using n), eh, et, dp, dH] at du
      rw [show w.msg a.t (a.sown i) H = w.word a.t (a.sown i) H from (Core.Sent.word (x := a.sown i) ok.2.1 sn).1.symm]
      refine (h.opened A at' n (fun j mj => ?_) (gave n)).1
      by_cases q : j = i
      · exact q ▸ gave n
      · exact du.1 j (mem_sdiff.2 ⟨mem_erase.2 ⟨q, (mem_sdiff.1 mj).1⟩, (mem_sdiff.1 mj).2⟩)
    have := lastOf_mended (i := i) ok.1 (B := w.B) lz (by rw [ez]; exact sp)
    rw [e, show lastOf a.memory 0 = some z from lz] at this
    rw [entry_of this, entry_of lz]

/-! ## One step -/
theorem erase_dead {d : Desk G V} (h : ∀ c ∈ d.procs p, c.live = false) : d.erase p = d := by
  have : (d.procs p).map ({ · with live := false }) = d.procs p := by
    rcases e : d.procs p with _ | c
    · rfl
    · have := h c e; cases c; cases this; rfl
  rw [Desk.erase, this, update_eq_self]
theorem steps_fed (all : ∀ x, (∀ p y, x ≠ .inr (.feed p y)) → w.Steps' i run x m) (h : w.Inv (m + 1)) (f : w.Fine) (hi : i ∉ G.corrupt) (x) :
    w.StepsFed i run x m := fun R bu fd => by
  have fine {x B z u fx op fy tl} (S : Sane D w.g w.K w.S.recs (w.left i x).2.seen) (R : RawApart (w.left i x).2.seen) {T : Seats D} (e : T.recs = w.S.recs) (n : Tasked T) :
      Fine ⟨w.g, T, (w.left i x).2, B, z, u, fx, op, fy, tl⟩ := ⟨(S R).1, by
    show Formed D w.g (w.left i x).2.keys T.recs _
    rw [e, show (w.left i x).2.keys = w.K from keys_runs ..]; exact (S R).2, n⟩
  by_cases nf : ∀ p y, x ≠ .inr (.feed p y)
  · obtain ⟨S, n⟩ := fine_left (run := run) h f hi nf fun p z a e _ => (fd i run p z (w.left i x).1.1 [] (by subst e; exact .head _)).elim
    intro r mr
    have : (stepping i x : Act D _) = giving i x := by
      rcases x with _ | _ | _ | _ | _
      exacts [rfl, rfl, rfl, rfl, (nf _ _ rfl).elim]
    obtain ⟨e, fx, op, fy, tl, J⟩ := all x nf (S R).1 bu r (this ▸ mr)
    exact ⟨e, fx, op, fy, tl, J, fine S R rfl n⟩
  simp only [not_forall, not_not] at nf
  obtain ⟨p, y, rfl⟩ := nf
  let x : Input G V := ((w.S.desk i).procs p).elim .pass fun a => readAt D w.g i (mine w.S.recs i) a y
  let z := w.left i (.inr (.give p x))
  let gone := ((w.S.desk i).procs p).any (·.falls i D x z.1.1.1)
  have L : w.left i (.inr (.feed p y)) = (((printed i D (z.1.2.face p y) z.1.1.1, z.1.1.2), if gone then z.1.2.erase p else z.1.2), z.2) := by
    have : lefts w.g i (((w.S.desk i).procs p).elim (pure .pass) fun a => a.reads i D (mine w.S.recs i) y) w.s = (x, w.s) := by
      simp only [x]; cases (w.S.desk i).procs p
      exacts [rfl, left_reads y]
    rw [left, Desk.step, runs_then _ this, lefts, runs_bind]; rfl
  obtain ⟨S, n⟩ := fine_left (x := .inr (.give p x)) (run := run) h f hi nofun fun q x' a e hl => by
    cases e; simp only [x, hl]; exact legible_read y
  simp only [seats, L] at R bu ⊢
  let x' : Input G V := ((w.B.desk i).procs p).elim .pass fun a => readAt D w.g i w.shares (w.B.mended i a) y
  have E : acts w.g (stepping i (.inr (.feed p y))) w.B (w.z, w.u) = (acts w.g (giving i (.inr (.give p x))) w.B (w.z, w.u)).map fun r =>
      (((printed i D ((r.1.2.desk i).face p y) r.1.1.1, r.1.1.2), if ((w.B.desk i).procs p).any fun a => (w.B.mended i a).falls i D x' r.1.1.1 then
        { r.1.2 with desk := update r.1.2.desk i ((r.1.2.desk i).erase p) } else r.1.2), r.2) := by
    have e' : acts w.g (giving i (.inr (.give p x'))) w.B (w.z, w.u) = acts w.g (giving i (.inr (.give p x))) w.B (w.z, w.u) := by
      rcases h.procs i hi p with ⟨hl, hr⟩ | ⟨a, a', hl, hr, ok⟩
      · simp only [x, x', hl, hr, Option.elim]
      · simpa only [x, x', hl, hr, Option.elim] using reads_same h f.1 hr ok y
    unfold stepping
    refine (acts_then _ (acts_get ..)).trans ((acts_then (a := x') (σ' := (w.z, w.u)) _ (acts_lift _ ?_)).trans ?_)
    · simp only [x']; cases (w.B.desk i).procs p
      exacts [rights_pure .., right_reads y]
    rw [acts_seq, e']
    refine congrArg _ (funext fun r => (acts_then _ (acts_get ..)).trans ?_)
    dsimp only [comp]
    split_ifs
    exacts [acts_then _ (acts_modify ..), rfl]
  rw [E]
  intro r₀ mr₀
  obtain ⟨r, mr, rfl⟩ := (PMF.mem_support_map_iff ..).1 mr₀
  clear mr₀
  obtain ⟨e, fx, op, fy, tl, J⟩ := all (.inr (.give p x)) nofun (S R).1 (budget_relog bu) r mr
  have pr := J.procs i hi p
  simp only [seats, update_self] at pr
  have fc : (r.1.2.desk i).face p y = z.1.2.face p y := by
    obtain ⟨u, u'⟩ | ⟨c, c', u, u', ok⟩ := pr
    · simp only [Desk.face, u', show z.1.2.procs p = none from u]
    · simp only [Desk.face, u', show z.1.2.procs p = some c from u, Option.elim, ok.1.2.1.face]
  have e : r.1.1 = z.1.1 := e
  refine ⟨by rw [fc, e], fx, op, fy, tl, ?_⟩
  have J' := Inv.relog (x' := .feed p y) (y' := printed i D (z.1.2.face p y) z.1.1.1) J
  have kept := And.intro J' (fine (B := { r.1.2 with log := w.B.log.add (.step i run (.inr (.feed p y)) (printed i D (z.1.2.face p y) z.1.1.1, z.1.1.2) []) })
    (z := r.2.1) (u := r.2.2) (fx := fx) (op := op) (fy := fy) (tl := tl) S R
    (T := ⟨w.S.log.add (.step i run (.inr (.feed p y)) (printed i D (z.1.2.face p y) z.1.1.1, z.1.1.2) []), w.S.recs, update w.S.desk i z.1.2⟩) rfl fun j q a u => n j q a u)
  rw [e]
  rcases h.procs i hi p with ⟨hl, hr⟩ | ⟨a, a', hl, hr, ok⟩
  · simp only [gone, hl, hr, Option.any_none, Bool.false_eq_true, if_false]; exact kept
  by_cases lv : a.live
  · have same : (w.B.mended i a').falls i D x' z.1.1.1 = a.falls i D x z.1.1.1 := by
      simp only [x, x', hl, hr, Option.elim]
      by_cases c : ∃ k b, y = .online k b
      · obtain ⟨k, b, rfl⟩ := c
        rw [(online_same ok lv k b).1]; exact (online_same ok lv k b).2 _
      · rw [falls_other fun k b u => c ⟨k, b, u⟩, falls_other fun k b u => c ⟨k, b, u⟩]
    simp only [gone, hl, hr, Option.any_some, same]
    split_ifs
    swap; · exact kept
    have := kept.1.erase (p := p) hi
    simp only [update_self, update_idem] at this
    refine ⟨this, fine S R rfl (named_put f.2.2 fun q b u => ?_)⟩
    have old q b (u : z.1.2.procs q = some b) := n i q b (by simpa only [seats, update_self] using u)
    by_cases c : q = p
    · subst c
      simp only [Desk.erase, update_self] at u
      obtain ⟨b', u', rfl⟩ := Option.map_eq_some_iff.1 u
      exact old q b' u'
    · simp only [Desk.erase, update_of_ne c] at u; exact old q b u
  · have l : z = (((.nothing, none), w.S.desk i), w.s) := left_none hl (by unfold Proc.take; rw [if_pos lv]; rfl)
    have d₁ : z.1.2.erase p = z.1.2 := erase_dead fun c u => by rw [l] at u; cases hl.symm.trans u; simpa using lv
    have d₂ : (r.1.2.desk i).erase p = r.1.2.desk i := erase_dead fun c u => by
      obtain ⟨-, u'⟩ | ⟨c₁, c', u₁, u', ok'⟩ := pr
      · cases u'.symm.trans u
      cases u'.symm.trans u
      have u₁ : z.1.2.procs p = some c₁ := u₁
      rw [l] at u₁; cases hl.symm.trans u₁
      rw [ok'.1.1]; simpa using lv
    simp only [d₁, d₂, update_eq_self, ite_self]; exact kept
end Both
end MoulinHelped.Sealed.OnBytes.Core
