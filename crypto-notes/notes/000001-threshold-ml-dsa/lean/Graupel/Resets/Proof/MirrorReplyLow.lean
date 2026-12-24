import Graupel.Resets.Proof.MirrorReply
/-! # Graupel under copies: the replies below the layer front while the flag is not set -/
noncomputable section
namespace Graupel.Resets.Mirror.Scene
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Resets.Wide (Memory Content Handle handle)
variable {E : Evaluator} {G : Scene E} {m : Memory E} {s : Real E} (h : G.Low s m)
include h
theorem Low.at_of {j B a f} (e : m.fixed (j, B, a) = some f) : ∃ b, ∃ k : Handle, m.bound (j, B) = some b ∧
    m.at' j B a = some (⟨j, b.1, B, a, f.1⟩, k, f.2.1) := by
  obtain ⟨b, q⟩ := Option.isSome_iff_exists.1 (h.good.chain.fixed e).1
  have z := (h.good.slots.bound q).1
  have l := (List.getElem?_eq_some_iff.1 (h.good.chain.fixed e).2).1
  rw [(h.good.slots.toss z rfl).2.2] at l
  have := (h.good.slots.kept z).2.1; have := h.good.slots.cap
  exact ⟨b, _, q, Memory.at'_eq.2 ⟨b, f, _, q, e, dif_pos (by dsimp only at *; omega), rfl⟩⟩
theorem Low.reply_coin {x : Start} (g : x.party ∈ G.P.honest x.task.signers ∧ G.P.n ≤ #x.task.signers) (c : ¬ (G.ask (.coin x) m).2.bad) :
    (G.ask (.coin x) m).1 = some (G.commit x) ∧ ∃ no, (G.ask (.coin x) m).2.slot x = some ⟨no, G.commit x⟩ := by
  rw [ask_coin, if_pos g] at c ⊢
  split at c
  · rename_i y e; exact ⟨congrArg some (h.slot x y e).1, y.no, (h.slot x y e).1 ▸ e⟩
  · split_ifs at c ⊢; exacts [absurd rfl c, ⟨rfl, m.starts, by simp only [update_self]⟩]
  · exact absurd rfl c
theorem Low.reply_reveal {x : Start} {L y} (e : m.slot x = some y) (g : On (· ∈ x.task.signers) L ∧ L x.party = some y.c)
    (c : ¬ (G.ask (.reveal x L) m).2.bad) :
    (G.ask (.reveal x L) m).1 = some (G.opC x) ∧ ((G.ask (.reveal x L) m).2.kept (x, L)).isSome := by
  obtain ⟨k, q⟩ : ∃ k : Handle, handle none y.no = some k := ⟨_, dif_pos ((h.good.slots.fit e).2.2.1.trans_le h.good.slots.few)⟩
  have v (o : m.opened k) : m.opener k = some (G.opC x) := by
    obtain ⟨o, d⟩ := Option.isSome_iff_exists.1 (h.good.seals.opened _ o); rw [d, (h.slot x y e).2.2 k q o d]
  rw [ask_reveal G m L e q, if_pos g] at c ⊢
  split_ifs at c ⊢ with a b d
  · obtain ⟨_, a'⟩ := Option.isSome_iff_exists.1 a
    obtain ⟨-, -, y', k', e', q', o, -⟩ := h.good.slots.kept a'
    cases e.symm.trans e'; cases q.symm.trans q'; exact ⟨v o, a⟩
  · exact ⟨v d, Wide.upd_isSome.2 (.inl rfl)⟩
  · exact ⟨rfl, Wide.upd_isSome.2 (.inl rfl)⟩
  · exact absurd rfl c
omit h in
theorem reply_toss {x : Start} {L o} (e : (m.kept (x, L)).isSome) (c : ¬ (G.ask (.toss x L o) m).2.bad) :
    (G.ask (.toss x L o) m).1 = G.tossed x.task L o ∧ ∀ B ∈ G.tossed x.task L o, (∀ b ∈ B.blocks, E.passes b) →
      ∃ n, (G.ask (.toss x L o) m).2.bound (x.party, B) = some (x.string, n) := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 e
  rw [ask_toss G m o e] at c ⊢
  cases q : G.tossed x.task L o with
  | none => exact ⟨rfl, nofun⟩
  | some B =>
    simp only [q, Option.elim] at c ⊢
    split_ifs at c ⊢; · exact absurd rfl c
    refine ⟨rfl, fun _ u p => ⟨y.no, ?_⟩⟩
    cases u; simp only [Memory.toss, if_pos p, update_self]
theorem Low.reply_fix {j B} {a : Attempt} {b block} (e : m.bound (j, B) = some b) (k : B.blocks[a.val / 7]? = some block) :
    (G.ask (.fix j B a) m).1 = some (G.fixes ⟨j, b.1, B, a, block⟩) ∧
      (G.ask (.fix j B a) m).2.fixed (j, B, a) = some (block, G.fixes ⟨j, b.1, B, a, block⟩) := by
  cases n : m.fixed (j, B, a) with
  | some f =>
    obtain rfl : f.1 = block := Option.some.inj ((h.good.chain.fixed n).2.symm.trans k)
    rw [ask_fix_old G m n, ← h.fixed j B a f n b e]; exact ⟨rfl, n⟩
  | none =>
    have z := (h.good.slots.bound e).1
    have l := (List.getElem?_eq_some_iff.1 k).1
    rw [(h.good.slots.toss z rfl).2.2] at l
    have := (h.good.slots.kept z).2.1; have := h.good.slots.cap
    rw [ask_fix G m n e k (dif_pos (by dsimp only at *; omega))]; exact ⟨rfl, update_self ..⟩
omit h in
theorem reply_ask {j B x I msg} (g : I.Nonempty ∧ ∀ a ∈ I, On (· ∈ B.t.signers) (x a).2 ∧ ∃ u ∈ m.at' j B a, (x a).2 j = some u.2.2)
    (c : ¬ (G.ask (.ask j B x I msg) m).2.bad) : (G.ask (.ask j B x I msg) m).1 = some (G.D.mu G.P.T.pk msg) ∧
      ((G.ask (.ask j B x I msg) m).2.asked (j, ⟨B, x, I, G.D.mu G.P.T.pk msg⟩)).isSome := by
  simp only [ask_ask, if_pos g] at c ⊢
  split_ifs at c ⊢; exacts [absurd rfl c, ⟨rfl, Wide.upd_isSome.2 (.inl rfl)⟩]
omit h in
theorem reply_settle {W : Content E} {a} (l : a ∈ W.I) (n : (G.P.honest W.t.signers).Nonempty)
    (all : ∀ k ∈ G.P.honest W.t.signers, (m.asked (k, W)).isSome) (c : ¬ (G.ask (.settle W a) m).2.bad) :
    (G.ask (.settle W a) m).2.settled (W.toFixed, a) = some W := by
  simp only [ask_settle] at c ⊢
  split_ifs at c ⊢ with g
  exacts [update_self .., absurd rfl c, by_contra fun q => g ⟨l, n, all, q⟩]
omit h in
theorem reply_unseal {j} {W : Content E} {a u} (e : m.at' j W.toFixed a = some u) (l : m.settled (W.toFixed, a) = some W) :
    (G.ask (.unseal j W a) m).2.opened u.2.1 := by
  rw [ask_unseal G m e]; dsimp only
  split_ifs with g; exacts [update_self .., by_contra fun q => g ⟨q, l⟩]
theorem Low.reply_emit {j} {W : Content E} {b} (e : m.bound (j, W.toFixed) = some b) (a : (m.asked (j, W)).isSome)
    (g : (∀ k ∈ (G.P.honest W.t.signers).erase j, (m.sent (k, W)).isSome) → m.Shown G.P W) :
    (G.ask (.emit j W) m).1 = some (G.message j b.1 W) ∧ ((G.ask (.emit j W) m).2.sent (j, W)).isSome := by
  cases n : m.sent (j, W) with
  | some y => rw [ask_emit_old G m n, h.sent j W y n b e]; exact ⟨rfl, Option.isSome_of_mem n⟩
  | none => rw [h.ask_emit n e, if_pos ⟨a, g⟩]; exact ⟨rfl, Wide.upd_isSome.2 (.inl rfl)⟩
theorem Low.reply_steer {z : Wide.Spot E} {u} (e : m.at' z.j z.W.toFixed z.a = some u) (g : (m.sent (z.j, z.W)).isSome ∧ z.a ∈ z.W.I) :
    (G.ask (.steer z) m).1 = G.steered z (G.opW z.j u.1.s (z.W.rid G.P) z.a) ∧
      ∀ p ∈ (G.ask (.steer z) m).1, (G.ask (.steer z) m).2.steered z = some p := by
  cases n : m.steered z with
  | some p =>
    obtain ⟨-, -, -, ⟨_, d⟩, -⟩ := Wide.at'_data e
    rw [ask_steer_old G m n, h.steered z p n _ d]; exact ⟨rfl, fun _ q => n.trans q⟩
  | none =>
    obtain ⟨m', -, q⟩ := ask_steer G m n e g (h.own e)
    rw [q]; exact ⟨rfl, fun p v => by dsimp only at v ⊢; rw [Option.mem_def.1 v]; simp only [Option.elim, update_self]⟩
theorem Low.reply_tell {z y} (e : m.live z = some y) (c : ¬ (G.ask (.tell z) m).2.bad) :
    (G.ask (.tell z) m).1 = some (G.told y) ∧ ((G.ask (.tell z) m).2.told z).isSome := by
  cases n : m.told z with
  | some v => rw [ask_tell_old G m n, (h.told z v n).1 y e]; exact ⟨rfl, Option.isSome_of_mem n⟩
  | none =>
    rw [ask_tell G m n e] at c ⊢
    split_ifs at c ⊢; exacts [absurd rfl c, ⟨rfl, by simp only [update_self, Option.isSome_some]⟩]
theorem Low.reply_close {z : Wide.Spot E} {v' y l'} (e : m.live z = some y) (l : v' z.a = some l') (t : (m.told z).isSome)
    (c : ¬ (G.ask (.close z v') m).2.bad) : (G.ask (.close z v') m).1 = some (G.closed y v' l') := by
  cases n : m.closed (z, v') with
  | some v => rw [ask_close_old G m n, (h.closed z v' v n y e).1 l' l]
  | none =>
    rw [ask_close G m n e l t] at c ⊢
    split_ifs at c ⊢; exacts [absurd rfl c, rfl, rfl]
end Graupel.Resets.Mirror.Scene
