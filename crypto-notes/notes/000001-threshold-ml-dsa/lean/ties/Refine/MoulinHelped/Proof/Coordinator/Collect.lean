import Refine.MoulinHelped.Proof.Coordinator.Brief
import Refine.MoulinHelped.Proof.Deposit.Of
open Common MoulinMajority MoulinHelped MoulinHelped.ByteBlame
/-! # The coordinator's batch after the deposit -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
open Refine.Helped.Short
open Refine.Helped.Sign (Loaded ReadyAs ReadyIn Same Admits less muAt)
variable {G : Setup} (X : Tables) {S : List (Party G)} {l : Link G} {p : ReadyBatch} {pub : ℕ → Vec 5 Fq} {terms : Vals} {at' : ℕ → Party G} {ρ : ℕ}

/-- The coordinator's ready batch: the follower's, with the sum of the helpers' terms. -/
def HelpReady (S : List (Party G)) (ρ : ℕ) (b : moulin_helped.deposit.Ready) (l : Link G) (p : ReadyBatch) (pub : ℕ → Vec 5 Fq) (terms : Vals) : Prop :=
  ∃ H keep, ReadyIn .follower (fun τ => nth (pub τ)) (GuardIs H.l.task (coordinatorShares terms)) b H keep p ∧ Signer .follower b H keep (coordinatorShares terms) p ∧
    b.guards.val ≠ [] ∧ Alike l H.l ∧ (p.A = X.ora (.a p.key.rho) ∧ l.task.partyList ⊆ S) ∧ (∀ j ∈ S, j ∈ G.members l.task.committee) ∧ S.Nodup ∧ S ≠ [] ∧ l.fast = false ∧ l.task.committee = ρ ∧
      nats b.set.val = S.map G.point
/-- The task names the set S and the signers of t. -/
def Tasked (S : List (Party G)) (t : MoulinHelped.Task G) (task : committee.Task) : Prop := nats task.group.old.val = S.map G.point ∧
  bytes (task.parts.val.getD 6 default).val = counted ((t.signers.sort (· ≤ ·)).map G.point)
variable {X}
theorem Tells.swap {t : MoulinHelped.Task G} {f f' : select.Findings} {y : Finding G} {z} (h : Tells t f y) (h' : Tells t f' { disputes := z }) :
    Tells t { f with disputes := f'.disputes } { y with disputes := z } := fun at' R =>
  let ⟨S, e, u⟩ := h at' R; let ⟨_, _, u'⟩ := h' at' R; ⟨S, e, u.names, u'.pairs, u.silent, u.misfit⟩
theorem signers_spec (c : committee.Task) {ns : List ℕ} (h : bytes (c.parts.val.getD 6 default).val = counted ns) (hn : ∀ n ∈ ns, n < 256) :
    moulin_helped.committee.signers c ⦃ r => nats r.val = ns ⦄ := by
  have l6 : 6 < c.parts.val.length := by
    by_contra u
    rw [List.getD_eq_default _ _ (by omega)] at h
    cases h
  rw [List.getD_eq_getElem _ _ l6] at h
  unfold moulin_helped.committee.signers
  step as ⟨v, ev⟩
  have lv : 1 ≤ v.val.length := by rw [ev, ← bytes_length, h]; simp [counted, le]
  step as ⟨s, es⟩
  refine spec_mono (to_vec_any _ (fun _ => rfl) s) fun r er => ?_
  have fm (l : List ℕ) : l.flatMap (le 1) = l.map (.ofNat 256) := by induction l <;> simp_all [le]
  have : bytes (v.val.drop 1) = ns.map (.ofNat 256) := by
    rw [show bytes (v.val.drop 1) = (bytes v.val).drop 1 by simp [bytes], ev, h]; exact fm ns
  have e2 := congrArg (List.map Fin.val) this
  simp only [bytes, List.map_map, Function.comp_def, byte_val, Fin.val_ofNat] at e2
  rw [er, es, nats, e2, List.map_congr_left fun n a => Nat.mod_eq_of_lt (hn n a), List.map_id']
/-- The form of the helpers' terms. -/
def depositSize (t : MoulinHelped.Task G) : ℕ × ℕ := (512 + 2788 * t.attempts, (8 + 8 * #t.signers) * t.attempts)
theorem collecting (R : Plan.Committee G ρ #(G.members ρ) (G.minBatch ρ) at') (S : List (Party G)) :
    Collecting X at' S (fun b l p pub => (CoordinatorReady X S b.batch l p pub ∧ l.task.committee = ρ ∧ l.n = 19 ∧ l.attempts = 0 ∧ l.fast = false ∧
      l.task.partyList ⊆ S) ∧ Tasked S l.task b.task) (HelpReady X S ρ) := by
  rintro ⟨b, task⟩ l p pub ms w ⟨⟨⟨H, keep, h, a, hA, hS, nd, ne⟩, hρ, hn, h0, hl, held⟩, hset, hsg⟩ hw
  dsimp only at h hset hsg
  have hg : GroupIs b.ch.group l.task := a.t ▸ h.ch.group
  have so := hg.sound
  obtain ⟨S₀, K, T, et⟩ := h.task
  replace et := a.t.symm.trans et
  have nw : l.task.receivers = ∅ := by rw [et]; rfl
  have set : SetIs task.group.old.deref l.task S := ⟨by rwa [deref_val], hS, nd, ne, nw⟩
  have e : l.fields = [.sum (l.task.partyList.filter (· ∉ l.task.signers)) [(false, (depositSize l.task).1), (true, (depositSize l.task).2)]] := by
    rw [Link.fields, if_pos h0, hn, et]; simp [Task.rounds, checkRounds, depositSize, Task.attempts]
  have cs := complaints_spec hg set hw
  unfold moulin_helped.coordinator.Prepared.collect moulin_helped.coordinator.collect
  dsimp only
  refine spec_bind (signers_spec task hsg fun n hn => ?_) fun sg es => spec_bind (field_spec (l := l) hg nw (a.t ▸ h.count) so.attempts_le (by rwa [deref_val])) fun c hc => ?_
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hn
    have := (point_le so.setup j).2; omega
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (sums_spec (U := l.task.parties \ l.task.signers) (roundOk_session so h0 (.inl nw)) ⟨_, _, _, et⟩ sdiff_subset e
    (List.filter_congr fun j hj => by simp [mem_olds.1 hj]) (.inl rfl) (by rw [FieldsAre, e]; exact .cons hc .nil) hg set hw) fun r hr =>
    spec_bind cs fun f ⟨f1, f2, f3, f4, _, f6⟩ => ?_
  set y := ByteBlame.sortMessages { l with task := l.task.among (l.task.parties \ l.task.signers) } w (fun j d => (ByteBlame.parts l j d).isSome) S with ey
  set z := (ByteBlame.sortMessages l w (fun _ _ => True) S).disputes with ez
  have sub (u : z = []) : y.disputes = [] := by
    simp only [ey, ez, ByteBlame.sortMessages, List.filterMap_eq_nil_iff, among_olds ⟨_, _, _, et⟩ sdiff_subset] at u ⊢
    intro j hj
    have := u j (List.mem_of_mem_filter hj)
    simp only [complainedOf, et] at this ⊢
    exact this
  have em : f.disputes.val = [] ↔ z = [] := by
    rw [← List.map_eq_nil_iff (f := fun p : U8 × U8 => (p.1.val, p.2.val)), show f.disputes.val.map _ = pairNums f.disputes.val from rfl, f6]
    simp [ez, ByteBlame.sortMessages, List.filterMap_eq_nil_iff, disputeOf, Option.bind_eq_none_iff]
  have ym : y.misfit = none := rfl
  rw [show collected l w S = { y with disputes := z } from rfl]
  by_cases c0 : y.Nonempty
  · obtain ⟨g, rfl, hg'⟩ := (if_pos c0).mp hr
    have c : ({ y with disputes := z } : Finding G).Nonempty := by have := mt sub; simp only [Finding.Nonempty, ym] at c0 ⊢; tauto
    exact (spec_ok _).2 ((if_pos c).mpr ⟨_, rfl, (hg'.swap f1) at' (hρ ▸ R)⟩)
  obtain ⟨v, rfl, hv⟩ := (if_neg c0).mp hr
  have n0 : y.blamed = [] ∧ y.silent = [] := by simp only [Finding.Nonempty, ym] at c0; tauto
  have c : ({ y with disputes := z } : Finding G).Nonempty ↔ ¬ f.disputes.val = [] := by simp [Finding.Nonempty, n0, ym, em]
  clear hr
  dsimp only
  step as ⟨u, eu⟩
  split
  · have l6 : 6 < task.parts.val.length := by_contra fun n => by rw [List.getD_eq_default _ _ (by omega)] at hsg; cases hsg
    refine spec_bind (Short.named_spec l6) fun _ _ => spec_bind (collected_spec h _ (by rw [deref_val, es, a.t]) (a.t ▸ hv)) fun b' ⟨_, u1, u3, u2, u4⟩ => (spec_ok _).2
      ((if_neg (mt c.1 (by simp_all))).mpr ⟨_, rfl, H, keep, u1, u2, u3, a, ⟨hA, held⟩, hS, nd, ne, hl, hρ, by rwa [u4, deref_val]⟩)
  · refine spec_bind cs fun f' u => (spec_ok _).2 ((if_pos (c.2 (by simp_all))).mpr ⟨_, rfl, ?_⟩)
    rw [show ({ y with disputes := z } : Finding G) = { disputes := z } by rw [n0.1, n0.2]; rfl]
    exact u.1 at' (hρ ▸ R)
end Refine.Helped.Coordinator
