import Refine.SeedEngineFirm.Statement.SearchOwner
import Refine.SeedEngineFirm.Proof.HonestSearch.History
import Refine.SeedEngineFirm.Proof.HonestSearch.GapLink
import Refine.SeedEngineFirm.Proof.Honest.Gap.Paced
/-! # The steps of a noted party, with no desk -/
noncomputable section
namespace Refine.SeedEngineFirm.Dispute.Owner.Wires
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang line_mem)
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok in_batch now_eq Good moves mem_moves flows reached_good)
open Refine.SeedEngineFirm.Proof.Bridge (Live live_ends reached_held reached_settled once_of)
open Refine.SeedEngineFirm.Honest (Beside Values Shared OneSetup Slotted Sited Entered IsLast)
open Refine.SeedEngineFirm.Honest.Pair (cutAt)
open Refine.SeedEngineFirm.Honest.Gap (bare)
variable {aes : Cipher} {k : keys.Keys} {T : Table} {H : ℕ → Vec} {x y : Member} {D D' : Desk} {o : Option Bytes} {out : Bytes}

theorem beside (h : Noted aes k T H x D o) : Beside aes k x D o := by
  induction h with
  | start c s q held P coins x out a b c' e => exact .start c s q held P coins x out a b c' e
  | send x D out y _ e _ ih => exact .send x D out y ih e
  | reply x D out m b replies D' a _ e1 e2 e3 _ ih => exact .reply x D out m b replies D' a ih e1 e2 e3
  | settle x D _ _ ih => exact .settle x D ih
  | gift x D y _ g _ l _ _ ih => exact .gift x D y ih g l
  | given x D o i u _ g ih => exact .given x D o i u ih g
theorem batch (h : Noted aes k T H x D o) : x.plan.run = false := by
  induction h with
  | start c s q held P coins x out a b c' e =>
    unfold Member.start at e
    split at e <;> cases e
    next c => exact c.2.2.2.2.2.2.1
  | send x D out y h e _ ih => exact (Bridge.send_plan (Bridge.beside_good (beside h)) e).symm ▸ ih
  | reply x D out m b replies D' a _ _ _ e _ ih => exact (Bridge.take_plan e).symm ▸ ih
  | settle x D _ _ ih => unfold Member.settle; split <;> exact ih
  | gift x D y _ g _ _ _ _ ih => cases g <;> exact ih
  | given x D o i u _ g ih => exact ih
theorem covers (h : Noted aes k T H x D o) : T.Covers x.me x.mem := by
  induction h with
  | start c s q held P coins x out a b c' e =>
    unfold Member.start at e
    split at e <;> cases e
    exact ⟨fun _ t => absurd rfl t, fun _ t => absurd rfl t, fun _ t => absurd rfl t⟩
  | given x D o i u h g ih => exact ih
  | send z D out y h e c => exact (Honest.Whole.send_cases (Bridge.beside_good (beside h)) e).1.2.1 ▸ c
  | reply z D out m b replies D' a h _ _ e c => exact (Honest.Parts.next_take (Bridge.beside_good (beside h)) (batch h) e).1.2.1 ▸ c
  | settle z D h c => unfold Member.settle at c ⊢; split <;> rename_i s <;> simp only [s, if_true, if_false] at c <;> exact c
  | gift z D y h g c => cases g <;> exact c
variable (W : Words64) {X : Ext} (A : Aes X aes) (al : Aligns X) (K : Either k)
include W A al K
theorem reached (h : Noted aes k T H x D o) : Member.Reached aes x := (Honest.Pair.beside_inv W below safeFirm_holds A al K (beside h)).1
theorem once (h : Noted aes k T H x D o) : GivenOnce aes x := by
  induction h with
  | start c s q held P coins x out a b c' e => exact .start k c s q held P coins x out K a b c' e
  | send x D out y _ e _ ih => exact .send x k _ ih K e
  | reply x D out m b replies D' a h em ea e _ ih =>
    obtain ⟨R, N, fit, p⟩ := Honest.Pair.beside_inv W below safeFirm_holds A al K (beside h)
    obtain ⟨r, R'⟩ := (safeFirm_holds W X aes A al x R).2.1
    obtain ⟨c, ea⟩ := Honest.Pair.answer_ok ea
    obtain ⟨len, -⟩ := (p.change (u := D.publics) (b := c) id).reply (aes := aes) W below (reached_good R) (Honest.Pair.logs_of R') N fit em ea
    by_cases live : x.now = .Joining ∨ x.now = .Working
    · obtain ⟨v, -, ev⟩ := WP.spec_imp_exists (vec_spec _ (len live))
      exact .take x k v.deref a ih K (by rwa [deref_val, ev])
    · rw [Honest.Pair.take_off (fun t => live (.inl t)) fun t => live (.inr t)] at e
      cases e
      exact ih
  | settle x D _ _ ih => exact .settle x ih
  | gift x D y h g c _ l _ ih =>
    have F := (reached_good (reached W A al K h)).1.1
    obtain ⟨m, e, gr⟩ := Bridge.gift_grows F g
    have em : y.mem = m := congrArg (·.mem) e
    have b := covers h
    exact .gift x y ih g (fun w t => (c.points w (em ▸ gr.points w t)).trans (b.points w t).symm)
      (fun w t => (c.publics w (em ▸ gr.publics w t)).trans (b.publics w t).symm) l
  | given x D o i u _ _ ih => exact ih

/-- The reply gives each place a value, and each own list as it was sent. -/
def Back (x : Member) (reply : Bytes) : Prop := let r := x.done + 1
  ∀ i (hi : i < (places x.plan r).length), let p := (places x.plan r)[i]; ∃ e, Values (step x.plan p).ring (step x.plan p).count.val e ∧
    x.openedAt reply i = some (e, .none) ∧ ∀ l < (loads x.plan r).length, (loads x.plan r)[l]!.carry = .list p → (loads x.plan r)[l]!.senders.testBit x.me →
      decode (step x.plan p).ring (step x.plan p).count.val (cutAt x.plan r x.me l x.sent[r]!) = some e
omit W A al K in
theorem back {b replies M} (C : Safe.Core x.toParty) (h : Honest.Pair.InRound x D x.sent[x.done + 1]!) (hm : M[Honest.rank x]! = x.sent[x.done + 1]!)
    (a : Honest.answer x.plan D M b = (.ok replies, D')) : Back x replies[Honest.rank x]! := fun i hi => by
  obtain ⟨e, e1, e2⟩ := (Honest.Whole.reply_reads C h hm a).2.1 i hi
  refine ⟨e, ⟨_, e1⟩, e2, fun l hl c s => ?_⟩
  obtain ⟨c', a⟩ := Honest.Pair.answer_ok a
  obtain ⟨len, u, e, -⟩ := Honest.Whole.step_is (D := { D with more := c' }) h.even.1 a
  have hd := h.round
  rw [Honest.Pair.stepOf, if_neg (by omega), if_pos (by omega)] at e
  obtain ⟨v, me⟩ := Honest.Pair.rank_mem C
  generalize Honest.Pair.entered _ = D0 at e
  obtain ⟨_, q⟩ | ⟨g, -⟩ := Desk.round_cases (P := x.plan) (x := D0) (m := M) (r := x.done + 1)
  · rw [q] at e; cases e
  have sa := Desk.mem_sendersAt.2 ⟨v, me ▸ s⟩
  rwa [(Desk.list_shown C.1.carried (by omega) hd hl c sa fun n => (g _ v).2 ⟨l, hl, sa, n⟩).1, hm, me] at e1
/-- The live states. -/
inductive Pace (aes : Cipher) (k : keys.Keys) (T : Table) (H : ℕ → Vec) : Member → Prop
  | join x : Member.Reached aes x → x.now = .Joining → x.mem = bare → Pace aes k T H x
  | pass x y reply : Pace aes k T H x → x.now = .Joining → x.take aes k reply = .ok (.ok (), y) → y.now = .Working → Member.Reached aes y →
      T.Covers x.me y.mem → Pace aes k T H y
  | send x y out : Pace aes k T H x → x.now = .Working → x.send aes k = .ok (.ok out, y) → Member.Reached aes y → T.Covers x.me y.mem → Pace aes k T H y
  | take x reply a : Pace aes k T H x → x.now = .Working → x.taken reply = .ok a → (a.1 = .ok () ∨ a.2.phase ≠ x.phase) → Back x reply →
      Member.Reached aes a.2 → Live a.2 → T.Covers x.me a.2.mem → Pace aes k T H a.2
  | form x : Pace aes k T H x → x.stage = .Ready → Member.Reached aes { x with toParty := x.form } → T.Covers x.me x.form.mem →
      Pace aes k T H { x with toParty := x.form }
  | gift x y : Pace aes k T H x → Gift x.toParty y → Member.Reached aes (x.on y) → T.Covers x.me y.mem →
      (∀ p, (step x.plan p).kind = .Sum → (y.mem.handed p).There → y.mem.handed p = H p) → Pace aes k T H (x.on y)
theorem pace (h : Noted aes k T H x D o) (w : OwnWires x.plan) (L : Live x) : Pace aes k T H x ∧ (x.now = .Joining → x.mem = bare) := by
  induction h with
  | start c s q held P coins x out a b c' e =>
    have R := Member.Reached.start k c s q held P coins x out K a b c' e
    have m : x.mem = bare := by
      unfold Member.start at e
      split at e <;> cases e
      rfl
    exact ⟨.join x R (Honest.Whole.started e).2.2.2.2.2 m, fun _ => m⟩
  | given x D o i u _ g ih => exact ih w L
  | send x D out y h e c ih =>
    have R := reached W A al K h
    have R' : Member.Reached aes y := .send x k _ R K e
    have G := reached_good R
    obtain ⟨⟨p, -⟩, -, n | n | n⟩ := Honest.Whole.send_cases G e
    · have := (Honest.Gap.send_idle (by rw [n.1]; nofun) e).2.2
      rw [n.1, Member.now, if_neg L.1] at this
      simp [Live, this] at L
    · have m := ((ih (p ▸ w) ⟨(now_eq n.1 nofun).1, batch h, .inl (now_eq n.1 nofun).2⟩).2 n.1).symm.trans
        (Honest.Gap.send_idle (by rw [n.1]; nofun) e).1.symm
      exact ⟨.join y R' n.2 m.symm, fun _ => m.symm⟩
    · refine ⟨.send x y out (ih (p ▸ w) ⟨(now_eq n nofun).1, batch h, .inr (.inl (now_eq n nofun).2)⟩).1 n e R' c, fun j => ?_⟩
      rcases (Bridge.round_keeps G n (Honest.Gap.round_of n e).2).2 with t | t <;> cases t.symm.trans (now_eq j nofun).2
  | settle x D h c ih =>
    have R' := Member.Reached.settle x (reached W A al K h)
    unfold Member.settle at L w c R' ⊢
    split at L
    swap
    · exact absurd rfl L.1
    next s =>
    rw [if_pos s] at w c R' ⊢
    refine ⟨.form x (ih w L).1 s R' c, fun j => ?_⟩
    cases s.symm.trans (((reached_good R').2 (now_eq j nofun).1).1 (now_eq j nofun).2).1
  | gift x D y h g c _ _ s ih =>
    have R := reached W A al K h
    obtain ⟨m, e, -⟩ := Bridge.gift_grows (reached_good R).1.1 g
    have p : (x.on y).plan = x.plan := by rw [e]
    refine ⟨.gift x y (ih (p ▸ w) (by rwa [e] at L)).1 g (.gift x y R g) c s, fun j => ?_⟩
    rw [e] at j
    exact (Honest.Gap.not_alone (reached_good R) j (.gift y g ‹_›)).elim
  | reply x D out m b replies D' a h em ea e c ih =>
    have R' := reached W A al K (.reply x D out m b replies D' a h em ea e c)
    obtain ⟨R, -, fit, post⟩ := Honest.Pair.beside_inv W below safeFirm_holds A al K (beside h)
    have G := reached_good R
    rw [Bridge.take_plan e] at w
    have e0 := e
    unfold Member.take at e
    split at e
    swap
    · cases halts_pure.1 e; exact ih w L
    rename_i c'
    obtain ⟨z, q, rfl⟩ : ∃ z, (if x.now = .Joining then x.joining aes k replies[Honest.rank x]! else x.taken replies[Honest.rank x]!) = .ok z ∧
        a = if z.2.phase = x.phase then Member.ends z else z := by
      generalize (if x.now = .Joining then x.joining aes k _ else x.taken _) = r at e
      cases r <;> cases e; exact ⟨_, rfl, rfl⟩
    obtain ⟨go, e'⟩ : (z.1 = .ok () ∨ z.2.phase ≠ x.phase) ∧ (if z.2.phase = x.phase then Member.ends z else z) = z := by
      split at L
      · obtain ⟨⟨_, u⟩, -⟩ := live_ends L
        exact ⟨.inl u, by rw [if_pos ‹_›]; obtain ⟨_, _⟩ := z; cases u; rfl⟩
      · exact ⟨.inr ‹_›, if_neg ‹_›⟩
    rw [e'] at L R' c e0 ⊢
    split at q
    · rename_i n
      obtain ⟨ns, ph⟩ := now_eq n nofun
      obtain ⟨i1, i2⟩ := ih w ⟨ns, batch h, .inl ph⟩
      have ok : z.1 = .ok () := by
        unfold Member.joining at q
        split at q
        · obtain ⟨t, e2⟩ := Safe.takeRoot_keeps x replies[Honest.rank x]!
          cases halts_pure.1 q
          exact go.resolve_right fun c => c (by rw [e2])
        split at q
        · cases halts_pure.1 (need_bind.1 q).2; rfl
        · cases halts_pure.1 q; simp [Live] at L
      obtain ⟨_, z⟩ := z
      cases ok
      rcases Honest.Gap.join_pass n e0 with ⟨a, b⟩ | ⟨a, -⟩
      · exact ⟨.join z R' a (b.trans (i2 n)), fun _ => b.trans (i2 n)⟩
      · exact ⟨.pass x z _ i1 n e0 a R' c, fun j => nomatch a.symm.trans j⟩
    · have n := c'.2.resolve_left ‹_›
      obtain ⟨ns, ph⟩ := now_eq n nofun
      have lx : Live x := ⟨ns, batch h, .inr (.inl ph)⟩
      obtain rfl := (Bridge.beside_history W below safeFirm_holds A al K (beside h) lx (once_of G.1.1 w)).2.2.1 out rfl ph
      obtain ⟨-, -, -, g, o, t, p, f, l, more, -, ez, -, f3, -⟩ := Bridge.taken_ok G n (((reached_held R).2 ns lx.2.1).2.1 ph).2.1 q go
      refine ⟨.take x _ z (ih w lx).1 n q go (back G.1 ?_ em ea) R' L c, fun j => ?_⟩
      · cases post with
        | commit _ a => cases n.symm.trans a
        | reveal a => cases n.symm.trans a
        | round a => exact a
        | lock a => cases n.symm.trans a
      · have := (now_eq j nofun).2
        rw [ez] at this
        rcases f3 with rfl | rfl | rfl <;> cases this

end Refine.SeedEngineFirm.Dispute.Owner.Wires
