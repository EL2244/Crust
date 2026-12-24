import Refine.Serac.Proof.Labels.Views
import Refine.Serac.Proof.Labels.Reads
import Refine.Serac.Proof.Party.Sub
noncomputable section
namespace Refine.Serac.Proof.Trails
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical Signing
open serac.party (Party Approval)
open Refine.NunatakCores (Ident out keyBytes)
open Refine.Serac.Model (Approves)
open Common (Bytes)

variable {sh : key.Share} {m m' : Memory Flying} {P : Party} {A : Approval} {secrets : ℕ → Bytes → ℕ → Secrets} {σ σ' : State} {i : ℕ}
  {a : Opened Flying} {x : Flying} {b M : Bytes} {t : Trail}
theorem trailed_of (h : Trailed sh m) (n : ∀ x ∈ m'.keys ++ m'.kits.map (·.1), x.1.length = 64)
    (s : ∀ a ∈ m'.attempts, a ∈ m.attempts ∨ a.flight = none) : Trailed sh m' :=
  ⟨n, fun a c x f => (s a c).elim (h.2 a · x f) fun e => by rw [e] at f; cases f⟩
theorem trailed_sub (h : Trailed sh m) (s : Sub m m') : Trailed sh m' := by
  refine trailed_of h (fun x c => h.1 x ?_) fun a c => .inl (s.attempts c)
  simp only [Memory.keys, List.mem_append, List.mem_map] at c ⊢
  exact c.imp (fun ⟨y, c, e⟩ => ⟨y, s.attempts c, e⟩) fun ⟨y, c, e⟩ => ⟨y, s.kits c, e⟩
theorem trailed_fly (h : Trailed sh σ.mem) (ha : σ.mem.attempts[i]? = some a) (on : On sh a x t) : Trailed sh (fly σ i x).mem := by
  have mem (a' : Opened Flying) (c : a' ∈ (fly σ i x).mem.attempts) : a' ∈ σ.mem.attempts ∨ a' = { a with flight := some x } := by
    obtain ⟨j, e⟩ := List.getElem?_of_mem c
    simp only [fly, List.getElem?_modify, Option.map_eq_map, Option.map_eq_some_iff] at e
    obtain ⟨g, e, q⟩ := e
    split at q
    · subst ‹i = j›
      exact .inr (by rw [← q, Option.some.inj (e.symm.trans ha)])
    · exact .inl (q ▸ List.mem_of_getElem? e)
  refine ⟨fun y c => h.1 y ?_, fun a' c y f => (mem a' c).elim (h.2 a' · y f) fun e => ?_⟩
  · simp only [Memory.keys, List.mem_append, List.mem_map] at c ⊢
    refine c.imp (fun ⟨a', c, e⟩ => (mem a' c).elim (⟨a', ·, e⟩) fun q => ⟨a, List.mem_of_getElem? ha, by rw [← e, q]⟩) id
  · subst e
    cases f
    exact ⟨t, on.formed, on.d, on.names, on.replies, on.view, on.kit⟩
theorem spend_sub {φ : Type} {m m' : Memory φ} {part h} (e : m.spend i part = some (h, m')) : Sub m m' ∧ m'.attempts = m.attempts ∧
    h ∈ m.items ∧ ∀ a ∈ m.attempts[i]?, a.names[part]? = some h.id := by
  obtain ⟨j, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨g, e2, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  refine ⟨erase_sub _ _, rfl, List.mem_of_getElem? e2, fun a ha => ?_⟩
  obtain ⟨a', ha', e1⟩ := Option.bind_eq_some_iff.1 e1
  obtain rfl := Option.some.inj (ha'.symm.trans ha)
  obtain ⟨y, hy, e1⟩ := Option.bind_eq_some_iff.1 e1
  have := List.mem_of_getLast? (Option.filter_eq_some_iff.1 e1).1
  have := (List.mem_filter.1 this).2
  simp only [decide_eq_true_eq] at this
  obtain ⟨z, hz, q⟩ := this
  rw [hy, ← q, Option.some.inj (e2.symm.trans hz)]

theorem reply_on {s ok} (on : On P.share a x t) (w : x.waits = true) (c : x.sent ≤ stages P.share.group.profile)
    (q : take P.share.group.profile x.view x.sent b = .ok (s, ok)) : On P.share a { x with view := s, d := next x.d b, waits := false } (.reply t b) := by
  have rep := on.replies
  rw [if_pos w] at rep
  refine ⟨on.formed, congrArg (next · _) on.d, on.names, ?_, ?_, on.kit⟩
  · simp only [Trail.replies, rep, Bool.false_eq_true, if_false]; omega
  · have : t.replies = x.sent := by omega
    have v := on.view
    simp only [Trail.view, startOf, Trail.message, this] at v ⊢
    rw [v, Option.bind_some, q]
    rfl
theorem reply_trailed {r} (h : Trailed P.share σ.mem) (ha : σ.mem.attempts[i]? = some a) (on : On P.share a x t) (w : x.waits = true)
    (e : reply P σ i x b = (r, σ')) : Trailed P.share σ'.mem := by
  have rep := on.replies
  rw [if_pos w] at rep
  unfold reply at e
  dsimp only at e
  split at e
  · split at e <;> cases e
    · exact h
    · exact trailed_fly h ha ⟨on.formed, on.d, on.names, by simp only [rep, Bool.false_eq_true, if_false]; omega, on.view, on.kit⟩
  repeat' split at e
  all_goals cases e
  all_goals first
    | exact h
    | exact trailed_sub h (empty_sub _)
    | exact trailed_sub h (close_sub _ _)
    | exact trailed_fly (t := .reply t _) h ha (reply_on on w (by omega) ‹_›)

theorem takeKit_on {x'} (h : Trailed P.share σ.mem) (on : On P.share a { x with waits := false, sent := x.sent - 1 } t)
    (e : takeKit P σ i a x b = .ok (x', σ')) : Sub σ.mem σ'.mem ∧ σ'.mem.attempts = σ.mem.attempts ∧ x'.sent = x.sent ∧ x'.waits = x.waits ∧
      ∃ κ, On P.share a { x' with waits := false, sent := x.sent - 1 } (.kit t κ) := by
  unfold takeKit at e
  obtain ⟨-, -, e⟩ := bind_ok e
  obtain ⟨k, e0, e⟩ := bind_ok e
  obtain ⟨κ, e1, e⟩ := bind_ok e
  split at e
  · obtain ⟨_, e2, e⟩ := bind_ok e
    cases e
    have e1 := orElse_ok e1
    obtain ⟨hk, q, -⟩ := List.findIdx?_eq_some_iff_getElem.1 (orElse_ok e0)
    rw [List.getElem?_eq_getElem hk, Option.some.injEq] at e1
    have small : κ.1.2 < 2 ^ 16 := by
      rw [← e1, (of_decide_eq_true q).1]
      exact (number_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (List.length_take_le 2 _))
    refine ⟨kit_sub _ _, rfl, rfl, rfl, κ.1, ⟨on.formed, h.1 _ (List.mem_append_right _ (List.mem_map_of_mem (e1 ▸ List.getElem_mem hk))), small⟩,
      congrArg (withKit · _) on.d, ⟨on.names.1, on.names.2.1, rfl⟩, on.replies, on.view, fun y c => ?_⟩
    cases c
    exact (need_ok e2).1
  · cases e

/-- The message of a step on the streams of the party's keys. -/
abbrev sent (P : Party) (secrets : ℕ → Bytes → ℕ → Secrets) (m : Memory Flying) (a : Opened Flying) (x : Flying) (y : Option pool.Item) :=
  OnStreams.step P.share (streams (layer P)) (hands P.share (layer P) a.signers) secrets m a x y
theorem stage_sends {more x'} (n0 : x.sent ≠ 0) (n1 : x.sent ≤ stages P.share.group.profile) (m : Memory Flying)
    (e : stage P σ i a x = some (.ok (more, x'), σ')) : ∃ y, (∀ z ∈ y, z ∈ σ.mem.items.map (·.item)) ∧ sent P secrets m a x y = some more := by
  unfold stage at e
  dsimp only at e
  split at e
  · rename_i id y st _ c
    refine ⟨some (.Block y), fun z hz => ?_, ?_⟩
    · cases hz; exact List.mem_map.2 ⟨_, (spend_sub c).2.2.1, rfl⟩
    unfold sent OnStreams.step
    dsimp only
    rw [if_neg n0, if_pos n1]
    simp only [stage_eq, mask_eq, tags_eq, seal_eq] at e
    obtain ⟨u, e1, e⟩ := Option.bind_eq_some_iff.1 e
    rw [e1]
    split at e <;> obtain ⟨v, e2, e⟩ := Option.bind_eq_some_iff.1 e <;> split at e <;> obtain ⟨w, e3, e⟩ := Option.bind_eq_some_iff.1 e <;>
      cases e <;> simp_all
  all_goals cases e
theorem released_sends {more} {κ : Ident × items.Kit} {spent : Option pool.Item} (n1 : stages P.share.group.profile < x.sent) (k : x.kit = some κ)
    (hκ : κ.2.signers.val = a.signers) (kind : x.sent = stages P.share.group.profile + 1 ↔ ∃ y pool, spent = some (.Nonce y pool))
    {m : Memory Flying} (pools : m.pools = σ.mem.pools) (e : Signing.released P secrets σ a x κ spent = some (.ok more)) :
    sent P secrets m a x spent = some more := by
  have ok {o : Option Bytes} (c : (Except.ok <$> o : Option (Except seed_engine.Abort Bytes)) = some (.ok more)) : o = some more := by
    cases o <;> cases c; rfl
  unfold sent OnStreams.step
  dsimp only
  rw [if_neg (by omega), if_neg n1.not_ge, k, Option.bind_some]
  unfold Signing.released at e
  split at e
  · rw [if_pos ‹_›, ← release_eq]
    exact ok e
  rw [if_neg ‹_›]
  split at e
  · rw [if_pos (kind.2 ⟨_, _, rfl⟩)]
    dsimp only
    rw [show m.pool κ.1.1 = σ.mem.pool κ.1.1 by simp only [Memory.pool, pools], pools]
    split at e
    · rename_i c
      rw [c, Option.bind_some, ← open_eq hκ]
      exact ok e
    · cases e
  · rename_i no
    rw [if_neg fun q => let ⟨y, pool, e⟩ := kind.1 q; no y pool e]
    split at e
    · rename_i c
      rw [c, Option.bind_some, ← answer_eq hκ]
      exact ok e
    · cases e

end Refine.Serac.Proof.Trails
