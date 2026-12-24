import Graupel.Resets.Proof.MirrorLowFlag
/-! # Graupel under copies: each request keeps the invariant of the memory below front -/
noncomputable section
namespace Graupel.Resets.Mirror
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Falls.Mirror (HasTask HasBatch HasView HasInput task_inj batch_inj view_inj name_inj)
open Graupel.Falls.Wide (handle_eq)
open Graupel.Resets.Wide (Memory Step Grows Stands Live Content Fixed Handle Held handle plain upd_cases upd_isSome at'_kind at'_data live_data)
variable {E : Evaluator}
namespace Scene
variable {G : Scene E} {s : Real E} {m : Memory E} (h : G.Low s m)
include h
theorem Low.idle {x} (e : (G.ask x m).2 = m) : G.Low s (G.ask x m).2 := e.symm ▸ h
theorem keeps_fix (j B) (a : Attempt) : G.Low s (G.ask (.fix j B a) m).2 := by
  cases n : m.fixed (j, B, a) with
  | some f => exact h.idle (by rw [ask_fix_old G m n])
  | none =>
    by_cases c : ∃ b block, ∃ k : Handle, m.bound (j, B) = some b ∧ B.blocks[a.val / 7]? = some block ∧
        handle (some a.position) (b.2 + a / 7) = some k
    · obtain ⟨b, block, k, e1, e2, e3⟩ := c
      have st := G.ask_step m (.fix j B a)
      rw [ask_fix G m n e1 e2 e3] at st ⊢
      exact h.of st h.calm (fixed := upd_or ⟨b, e1, rfl⟩)
    · refine h.idle ?_
      simp only [ask, Wide.Code.serve, n]; split
      · rfl
      · rename_i u _ e
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
        obtain ⟨b, e1, block, e2, k, e3, -⟩ := e
        exact absurd ⟨b, block, k, e1, e2, e3⟩ c
      · rfl
theorem keeps_unseal (j W a) : G.Low s (G.ask (.unseal j W a) m).2 := by
  cases e : m.at' j W.toFixed a with
  | none => exact h.idle (by simp only [ask, Wide.Code.serve, e]; rfl)
  | some u =>
    have st := G.ask_step m (.unseal j W a)
    rw [ask_unseal G m e, h.own e] at st ⊢
    dsimp only at st ⊢; split_ifs at st ⊢
    exacts [h.of st h.calm (opener := upd_or (.inr ⟨j, _, a, u, e, rfl, rfl⟩)), h]
theorem keeps_emit (j W) : G.Low s (G.ask (.emit j W) m).2 := by
  cases n : m.sent (j, W) with
  | some y => exact h.idle (by rw [ask_emit_old G m n])
  | none =>
    cases e : m.bound (j, W.toFixed) with
    | none => exact h.idle (by simp only [ask, Wide.Code.serve, n, e]; rfl)
    | some b =>
      have st := G.ask_step m (.emit j W)
      rw [h.ask_emit n e] at st ⊢
      split_ifs at st ⊢
      exacts [h.of st h.calm (sent := upd_or ⟨b, e, rfl⟩), h]
theorem keeps_steer (z) : G.Low s (G.ask (.steer z) m).2 := by
  cases n : m.steered z with
  | some p => exact h.idle (by rw [ask_steer_old G m n])
  | none =>
    cases e : m.at' z.j z.W.toFixed z.a with
    | none => exact h.idle (by simp only [ask, Wide.Code.serve, n, e]; rfl)
    | some u =>
      by_cases g : (m.sent (z.j, z.W)).isSome ∧ z.a ∈ z.W.I
      swap; · exact h.idle (by simp only [ask, Wide.Code.serve, n, e, if_neg g]; rfl)
      have st := G.ask_step m (.steer z)
      obtain ⟨m', c, q⟩ := ask_steer G m n e g (h.own e)
      obtain ⟨-, -, -, ⟨_, d⟩, -⟩ := at'_data e
      rw [q] at st ⊢
      rcases c with ⟨rfl, c⟩ | rfl
      · rw [c]; exact h
      cases v : G.steered z (G.opW z.j u.1.s (z.W.rid G.P) z.a) <;> rw [v] at st
      · exact h.of st h.calm (opener := upd_or (.inr ⟨_, _, _, u, e, rfl, rfl⟩))
      · exact h.of st h.calm (opener := upd_or (.inr ⟨_, _, _, u, e, rfl, rfl⟩)) (steered := upd_or ⟨_, d, v⟩)
variable (so : G.Sound s) (al : G.Alive s)
include al
theorem keeps_ask (j B x I msg) (pre : G.Pre s m (.ask j B x I msg)) : G.Low s (G.ask (.ask j B x I msg) m).2 := by
  have st := G.ask_step m (.ask j B x I msg)
  simp only [ask_ask] at st ⊢
  split_ifs at st ⊢ with g c
  · obtain ⟨W', u, n, e⟩ := c
    obtain ⟨k, v⟩ := h.good.chain.viewed W' u
    exact absurd (view_inj al.1.1 (h.took v).1 pre.1 e) n
  · refine h.of st h.calm (asked := upd_or ?_)
    cases e : m.asked (j, ⟨B, x, I, G.D.mu G.P.T.pk msg⟩)
    exacts [pre, h.asked _ _ _ e]
  · exact h
theorem keeps_reveal (x L) (pre : G.Pre s m (.reveal x L)) : G.Low s (G.ask (.reveal x L) m).2 := by
  cases e : m.slot x with
  | none => exact h.idle (by simp only [ask, Wide.Code.serve, e]; rfl)
  | some y =>
    obtain ⟨k, q⟩ : ∃ k : Handle, handle none y.no = some k := ⟨_, dif_pos ((h.good.slots.fit e).2.2.1.trans_le h.good.slots.few)⟩
    have st := G.ask_step m (.reveal x L)
    rw [ask_reveal G m L e q] at st ⊢
    split_ifs at st ⊢ with g a b c
    · exact h
    · exact h.of st h.calm (kept := upd_or ⟨pre, nofun⟩) (next := .inr ⟨(x, L), Option.not_isSome_iff_eq_none.1 a, upd_isSome.2 (.inl rfl), rfl⟩)
    · exact h.of st h.calm (kept := upd_or ⟨pre, nofun⟩) (next := .inr ⟨(x, L), Option.not_isSome_iff_eq_none.1 a, upd_isSome.2 (.inl rfl), rfl⟩)
        (opener := upd_or (.inl ⟨x, y, e, q, rfl⟩))
    · obtain ⟨U, u, v⟩ := h.next
      have := (lists_le s.world (U := insert (x, L) U) (forall_mem_insert .. |>.2 ⟨pre, fun z w =>
        let ⟨k, d⟩ := Option.isSome_iff_exists.1 (v z w); (h.kept z.1 z.2 k d).1⟩)).trans al.2.2.1
      rw [sum_insert fun w => a (v _ w), ← u] at this
      exact absurd (show m.next + x.task.extra < 2 ^ 64 by dsimp only at this; omega) b
    · exact h
include so
theorem keeps_coin (x) (pre : G.Pre s m (.coin x)) : G.Low s (G.ask (.coin x) m).2 := by
  have st := G.ask_step m (.coin x)
  have task : HasTask G.P s.notes.hashed x.task := let ⟨p, u, e⟩ := pre; e ▸ (so.honest p u).2.2.1
  rw [ask_coin] at st ⊢
  by_cases g : x.party ∈ G.P.honest x.task.signers ∧ G.P.n ≤ #x.task.signers
  swap; · rw [if_neg g]; exact h
  rw [if_pos g] at st ⊢
  split at st
  · exact h
  · rename_i k n q
    split_ifs at st ⊢ with c
    · obtain ⟨t, u, d, e⟩ := c; exact absurd (task_inj al.1.1 (h.tasks t u) task e) d
    · exact h.of st h.calm (tasks := fun t u => (List.mem_cons.1 u).elim (fun e => .inr (e ▸ task)) .inl) (slot := upd_or ⟨rfl, pre⟩)
        (starts := .inr ⟨x, n, by simp only [update_self, Option.isSome_some], rfl⟩)
  · rename_i n q
    obtain ⟨U, u, v⟩ := h.starts
    have := (starts_le s.world (U := insert x U) (forall_mem_insert .. |>.2 ⟨pre, fun z w =>
      let ⟨y, d⟩ := Option.isSome_iff_exists.1 (v z w); (h.slot z y d).2.1⟩)).trans al.2.2.1
    rw [card_insert_of_notMem fun w => by simpa [n] using v x w, u] at this
    exact nomatch q.symm.trans (dif_pos this)
theorem keeps_toss (x L o) (pre : G.Pre s m (.toss x L o)) : G.Low s (G.ask (.toss x L o) m).2 := by
  cases e : m.kept (x, L) with
  | none => exact h.idle (by simp only [ask, Wide.Code.serve, e]; rfl)
  | some y =>
    have st := G.ask_step m (.toss x L o)
    rw [ask_toss G m o e] at st ⊢
    cases q : G.tossed x.task L o with
    | none => exact h
    | some B =>
      simp only [q, Option.elim, if_neg (h.once so al e q (pre B q))] at st ⊢
      obtain ⟨coin, blocks, rfl⟩ := tossed_data q
      refine h.of st h.calm (kept := upd_or ⟨(h.kept x L y e).1, fun _ u => ?_⟩) (bound := fun z u => ?_)
      · cases u
        refine ⟨⟨o, q, (pre _ q).2⟩, ?_⟩
        by_cases c : (x.task, L) ∈ m.listed
        · exact .inl (by simp only [Memory.toss, if_pos c]; exact List.mem_cons_self)
        · obtain ⟨-, -, y', k, a, b, d, -⟩ := h.good.slots.kept e
          obtain ⟨L', u, v⟩ := h.good.slots.first a b d
          exact .inr ⟨L', fun (w : L' = L) => c (w ▸ u), v⟩
      · simp only [Memory.toss] at u; split_ifs at u
        exacts [(upd_isSome.1 u).elim (fun e => .inr (by rw [e]; exact (pre _ q).1)) .inl, .inl u]
variable (one : OneOrder)
include one
theorem keeps_settle (W a) : G.Low s (G.ask (.settle W a) m).2 := by
  have st := G.ask_step m (.settle W a)
  simp only [ask_settle] at st ⊢
  split_ifs at st ⊢ with g c
  · obtain ⟨k, u⟩ := g.2.1
    exact h.of st h.calm (seen := fun x v => ((Book.all_seen ..).1 v).elim (fun e => .inr (by rw [e]; exact (h.took (g.2.2.1 k u)).1.1)) .inl)
      (mus := fun μ v => (List.mem_cons.1 v).symm.imp_right fun e => ⟨W, a, update_self .., e⟩)
  · exact absurd (h.settles one so al g.1 g.2.1 g.2.2.1 g.2.2.2) c
  · exact h
theorem keeps_tell (z) (pre : G.Pre s m (.tell z)) : G.Low s (G.ask (.tell z) m).2 := by
  cases n : m.told z with
  | some v => exact h.idle (by rw [ask_tell_old G m n])
  | none =>
    cases e : m.live z with
    | none => exact h.idle (by simp only [ask, Wide.Code.serve, n, e]; rfl)
    | some y =>
      have st := G.ask_step m (.tell z)
      obtain ⟨hx, p, r, msg, a, b, c⟩ := pre y e
      rw [ask_tell G m n e, if_neg (h.unbarred one so al ⟨z, y, e, rfl, p, r, msg, a, b, c, .inl rfl⟩ nofun hx)] at st ⊢
      exact h.of st h.calm (told := upd_or ⟨y, e, rfl, p, r, msg, a, b, c⟩)
        (seen := fun x v => ((Book.send_seen ..).1 v).elim (fun e => .inr (e ▸ hx)) .inl)
theorem keeps_close (z v') (pre : G.Pre s m (.close z v')) : G.Low s (G.ask (.close z v') m).2 := by
  cases n : m.closed (z, v') with
  | some v => exact h.idle (by rw [ask_close_old G m n])
  | none =>
    by_cases c : ∃ y l', m.live z = some y ∧ v' z.a = some l' ∧ (m.told z).isSome
    swap
    · refine h.idle ?_
      simp only [ask, Wide.Code.serve, n]; split
      · rfl
      · rw [if_neg fun t => c ⟨_, _, ‹_›, ‹_›, t⟩]; rfl
      · rfl
    obtain ⟨y, l', e, l, t⟩ := c
    have st := G.ask_step m (.close z v')
    obtain ⟨x1, x2, p, r, msg, a, b, c, d⟩ := pre y e l' l
    rw [ask_close G m n e l t, if_neg (not_or.2
      ⟨h.unbarred one so al ⟨z, y, e, rfl, p, r, msg, a, b, c, .inr ⟨v', d, .inl rfl⟩⟩ nofun x2,
        h.unbarred one so al ⟨z, y, e, rfl, p, r, msg, a, b, c, .inr ⟨v', d, .inr ⟨l', l, rfl⟩⟩⟩ nofun x1⟩)] at st ⊢
    have seen (x) (v : x ∈ ((m.book.send (Falls.Wide.Input.name G.P) G.P.among (y.onResponse G.P v') z.j).send
        (Falls.Wide.Input.name G.P) G.P.among (y.onLock G.P v' l') z.j).seen) : x ∈ m.book.seen ∨ HasInput G.P s.notes.hashed x :=
      ((Book.send_seen ..).1 v).elim (fun q => .inr (q ▸ x1)) fun v => ((Book.send_seen ..).1 v).elim (fun q => .inr (q ▸ x2)) .inl
    have val : ∀ l'' ∈ v' z.a, G.closed y v' l' = G.closed y v' l'' := fun _ u => by rw [Option.some.inj (l.symm.trans u)]
    simp only [Wide.Code.note] at st ⊢
    split_ifs at st ⊢ with last all
    · refine h.of st h.calm (closed := upd_or ⟨y, e, val, p, r, msg, a, b, c, d⟩) (seen := seen)
        (freed := fun μ v => (List.mem_cons.1 v).symm.imp_right fun q => ?_)
      obtain ⟨-, -, ya, yW, yo, -⟩ := live_data e
      refine ⟨y.W, y.o, v', y.a, _, _, l', ya ▸ l, yW ▸ q, ⟨(Book.send_seen ..).2 (.inl rfl), ?_⟩, by rw [ya, yW, yo]; exact all⟩
      refine (subset_insert_iff.2 last).trans (Eq.ge ?_)
      exact (Book.send_sent ..).trans ((if_pos rfl).trans (congrArg _ ((Book.send_sent ..).trans (if_neg nofun))))
    · exact h.of st h.calm (closed := upd_or ⟨y, e, val, p, r, msg, a, b, c, d⟩) (seen := seen)
    · exact h.of st h.calm (closed := upd_or ⟨y, e, val, p, r, msg, a, b, c, d⟩) (seen := seen)
end Scene
theorem keeps (one : OneOrder) : Keeps := fun _ G _ m x _ so al h p => by
  cases x
  exacts [h.idle (by rw [G.ask_ora m]), Scene.keeps_coin h so al _ p, Scene.keeps_reveal h al _ _ p, Scene.keeps_toss h so al _ _ _ p,
    Scene.keeps_fix h .., Scene.keeps_ask h al _ _ _ _ _ p, Scene.keeps_settle h so al one .., Scene.keeps_unseal h ..,
    Scene.keeps_emit h .., Scene.keeps_steer h _, Scene.keeps_tell h so al one _ p, Scene.keeps_close h so al one _ _ p]
end Graupel.Resets.Mirror
