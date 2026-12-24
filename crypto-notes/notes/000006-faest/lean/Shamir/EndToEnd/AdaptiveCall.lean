import Shamir.EndToEnd.AdaptiveNet
import Rep3.EndToEnd.AdaptiveCall
/-! With all keys fixed, the static adversary with the right guess wins whenever the adaptive one does. -/
namespace Faest.Shamir.E2E.Adaptive
open Prog hiding pure bind
open Rep3 (Output withHash)
open Rep3.E2E (readPub)
open Rep3.E2E.Adaptive (Twins sum_le mapList_quiet)
variable {α : Type} (D : Scenario) (g : List D.G.Party) (owner : Option (Owner D.G)) (κ κ₁ κ₂ : KeyFn D.G)

structure Split : Prop where
  own : ∀ name i, i ∈ g → i ∈ name.2 → κ₁ name = κ name
  other : ∀ name, (∀ i ∈ name.2, i ∉ g) → κ₂ name = κ name

def dealt : Dealt D.G := owner.map fun o => (o.pk, fun i => if i ∈ g then some (o.share i) else none)
def kept (mem : Memory D.G) : List D.G.Vote × D.C.Signed := (mem.votes.filter (·.party ∉ g), mem.signed)

structure Rel (a w : Game D.G) (l : List (Batch D.G × Bits)) : Prop where
  guess : a.corrupt ⊆ g
  corrupt : w.corrupt = a.corrupt
  own : ∀ job, Own g (a.runs job) (w.runs job)
  started : w.memory.started = a.memory.started
  copied : ∀ job i, w.memory.output job i = (a.memory.output job i).map (blind D g i)
  output : ∀ job i, i ∉ g → outputs (view D g job (a.runs job)) i = a.memory.output job i
  sub : l.Nodup ∧ l ⊆ a.memory.started

def Post (x : α × Game D.G) (y : (α × Game D.G) × Whole D.G) : Prop :=
  x.1 = y.1.1 ∧ ∃ l, Rel D g x.2 y.1.2 l ∧ y.2 = st D g x.2.runs l (kept D g x.2.memory)

def boxA (c : List D.G.Party) (m : Move D.G) (runs : Job D.G → Run D.G) : Prog Sig.empty (View D.G.n Output × (Job D.G → Run D.G)) :=
  (serve (realBox D) c (.box m) runs).lift (pin κ)
def boxW (c : List D.G.Party) (m : Move D.G) (s : (Job D.G → Run D.G) × Whole D.G) :
    Prog Sig.empty (View D.G.n Output × (Job D.G → Run D.G) × Whole D.G) :=
  comp (S := Needs D.G) (serve (relayBox D g) c) (low D g owner κ₁ κ₂) (.box m) s

theorem real_call (q) (a : Game D.G) : (oracles D (realBox D) owner (.call q) a).lift (pin κ) =
    (closed D κ a.corrupt owner (boxA D κ a.corrupt) a.memory a.runs q).bind fun r => .pure (r.1.1, ⟨a.corrupt, r.1.2, r.2⟩) := by
  simp only [oracles, bind_eq, pure_eq, lift_bind, lift_pure]
  exact congrArg (Prog.bind · _) ((lift_simulate ..).trans (parties_closed D κ a.corrupt owner (fun _ _ => rfl) ..))

theorem copy_call (o q) (w : Game D.G) (t) : (oracles D (relayBox D g) o (.call q) w).simulate (low D g owner κ₁ κ₂) t =
    (closed D κ₁ w.corrupt o (boxW D g owner κ₁ κ₂ w.corrupt) w.memory (w.runs, t) q).bind fun r =>
      .pure ((r.1.1, ⟨w.corrupt, r.1.2, r.2.1⟩), r.2.2) := by
  simp only [oracles, bind_eq, pure_eq, simulate_bind, simulate_pure]
  rw [simulate_simulate, bind_assoc']
  exact congrArg (Prog.bind · _) (parties_closed D κ₁ w.corrupt o (fun _ _ => rfl) ..)

theorem allowed_sub {l m m' : List (Batch D.G × Bits)} (h : l.Nodup ∧ l ⊆ m) {i job} (e : allowed D m i job = some m') :
    m ⊆ m' ∧ ∃ l', allowed D l i job = some l' ∧ l'.Nodup ∧ l' ⊆ m' := by
  cases job with
  | keyGen => cases e; exact ⟨fun _ => id, l, rfl, h⟩
  | presign b n =>
    obtain ⟨⟨pos, tot⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    have nd : (if i ∈ b.signers ∧ (b, n) ∉ l then (b, n) :: l else l).Nodup := by
      split
      next k => exact List.nodup_cons.2 ⟨k.2, h.1⟩
      next => exact h.1
    have sub : (if i ∈ b.signers ∧ (b, n) ∉ l then (b, n) :: l else l) ⊆ if i ∈ b.signers ∧ (b, n) ∉ m then (b, n) :: m else m := by
      intro x; have := @h.2 x; clear tot e nd; split <;> split <;> grind
    exact ⟨by split <;> simp, _, ite_eq_left ⟨pos, Nat.le_trans (sum_le _ nd sub) tot⟩, nd, sub⟩

variable {D g κ κ₁ κ₂} {a w : Game D.G} {l : List (Batch D.G × Bits)}

theorem Rel.move (h : Rel D g a w l) {l' m job x pk x' pk'} (sub : l'.Nodup ∧ l' ⊆ m) (f : View D.G.n Bits → α)
    (r : Relays D g owner κ₁ κ₂ a.corrupt a.runs (w.runs job) l l' (kept D g a.memory) job x pk x' pk') :
    Twins (Post D g)
      (((boxA D κ a.corrupt ⟨job, x, pk⟩ a.runs).bind fun r => .pure ((f (shown r.1), moved a.memory m job r.1), r.2)).bind fun r =>
        .pure (r.1.1, ⟨a.corrupt, r.1.2, r.2⟩))
      (((boxW D g owner κ₁ κ₂ a.corrupt ⟨job, x', pk'⟩ (w.runs, st D g a.runs l (kept D g a.memory))).bind fun r =>
        .pure ((f (shown r.1), moved w.memory m job r.1), r.2)).bind fun r => .pure ((r.1.1, ⟨a.corrupt, r.1.2, r.2.1⟩), r.2.2)) := by
  simp only [boxA, boxW, comp, serve, realBox, relayBox, bind_eq, pure_eq, lift_bind, lift_pure, step_lift, simulate_bind, simulate_pure,
    bind_assoc', pure_bind']
  refine Twins.bind r fun R y ⟨o, e⟩ => ?_
  rw [e, low_look, update_same]
  obtain ⟨v1, v2⟩ := splice_eq h.guess o job
  refine Twins.pure ⟨congrArg f v1, l', ⟨h.guess, rfl, fun j => ?_, rfl, fun j => ?_, fun j => ?_, sub⟩, rfl⟩ <;>
    by_cases q : j = job <;> simp only [moved, update, q, ite_true, ite_false]
  · exact o
  · exact h.own j
  · exact v2
  · exact h.copied j
  · intro i k; simp only [outputs, view, Net.view, trace_other h.guess k]
  · exact h.output j

theorem Rel.output_own (h : Rel D g a w l) {i} (e : i ∈ g) (job) : w.memory.output job i = a.memory.output job i := by
  rw [h.copied]; cases a.memory.output job i <;> simp [blind, e]

theorem Rel.held_own (h : Rel D g a w l) {i} (e : i ∈ g) (c) :
    held D c (copyOwner (dealt D g owner)) w.memory i = held D c owner a.memory i := by
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  cases owner
  · exact congrArg (Option.bind · _) (h.output_own e _)
  · simp [dealt, copyOwner, e]

theorem Rel.held_other (h : Rel D g a w l) {i} (e : i ∉ g) (V) :
    held D g owner (st D g a.runs l V).1 i = held D a.corrupt owner a.memory i := by
  refine (ite_eq_right e).trans (Eq.trans ?_ (ite_eq_right fun k => e (h.guess k)).symm)
  cases owner
  · exact congrArg (Option.bind · _) (h.output _ _ e)
  · rfl

theorem Rel.offer_some (h : Rel D g a w l) (c i job) :
    (offer D κ₁ c (copyOwner (dealt D g owner)) w.memory i job).isSome = (offer D κ c owner a.memory i job).isSome := by
  cases job with
  | keyGen => cases owner <;> rfl
  | presign b n =>
    simp only [offer, Option.isSome_map, held, Scenario.holding]
    split
    · rfl
    cases owner
    · simp only [dealt, copyOwner, Option.map_none, h.copied]
      cases a.memory.output .keyGen i with
      | none => rfl
      | some r =>
        simp only [Option.map_some, Option.bind_some, blind]; split
        · rfl
        · simp only [readKey]; cases r.opened.dropWhile id <;> rfl
    · rfl

theorem readyAt_eq (c o mem ses i) : readyAt D c o mem ses i = if i ∈ ses.batch.signers ∧ ses.index < ses.batch.size then
    (held D c o mem i).bind fun h => (mem.output ses.job i).bind fun r =>
      (readPub D.C D.H h.1 ses.batch.size r.opened ses.index).map fun pub => (h.1, pub.ch2) else none := rfl

theorem Rel.ready_own (h : Rel D g a w l) {i} (e : i ∈ g) (c ses) :
    readyAt D c (copyOwner (dealt D g owner)) w.memory ses i = readyAt D c owner a.memory ses i := by
  rw [readyAt_eq, readyAt_eq, h.held_own owner e, h.output_own e]

theorem Rel.ready_other (h : Rel D g a w l) {i} (e : i ∉ g) (V ses) :
    readyAt D g owner (st D g a.runs l V).1 ses i = readyAt D a.corrupt owner a.memory ses i := by
  rw [readyAt_eq, readyAt_eq, h.held_other owner e, ← h.output _ _ e]; rfl

theorem mem_pairName (ses i j) (k : D.G.Party) : k ∈ (pairName D ses i j).2 ↔ k = i ∨ k = j := by
  simp only [pairName, Group.pair]; split <;> simp [or_comm]

theorem Split.coins_own (s : Split D g κ κ₁ κ₂) {i} (e : i ∈ g) (pk ses) : coinsAt D κ₁ pk ses i = coinsAt D κ pk ses i :=
  congrArg (D.prf.coins · _) (s.own _ i e (.head _))
theorem Split.coins_other (s : Split D g κ κ₁ κ₂) {i} (e : i ∉ g) (pk ses) : coinsAt D κ₂ pk ses i = coinsAt D κ pk ses i :=
  congrArg (D.prf.coins · _) (s.other _ fun _ m => List.mem_singleton.1 m ▸ e)

theorem Rel.call (h : Rel D g a w l) (s : Split D g κ κ₁ κ₂) (q : Call D.G) :
    Twins (Post D g) ((oracles D (realBox D) owner (.call q) a).lift (pin κ))
      ((copy D g (dealt D g owner) (.call q) w).simulate (low D g owner κ₁ κ₂) (st D g a.runs l (kept D g a.memory))) := by
  rw [real_call]
  have same {v s v' s'} : Rel D g ⟨a.corrupt, { a.memory with votes := v, signed := s }, a.runs⟩
    ⟨a.corrupt, { w.memory with votes := v', signed := s' }, w.runs⟩ l := { h with corrupt := rfl }
  have left {v s} : Rel D g ⟨a.corrupt, { a.memory with votes := v, signed := s }, a.runs⟩ w l := { h with }
  cases q with
  | send job i j x =>
    simp only [copy]; rw [copy_call, h.corrupt]; simp only [closed, h.started]
    exact h.move owner h.sub id (relays_send _ _ _ h.guess (h.own job) ..)
  | deliver job i j =>
    simp only [copy]; rw [copy_call, h.corrupt]; simp only [closed, h.started]
    exact h.move owner h.sub id (relays_deliver _ _ _ h.guess (h.own job) ..)
  | join job i d =>
    simp only [copy]; rw [copy_call, h.corrupt]; simp only [closed, h.started]
    have k := h.offer_some (κ := κ) (κ₁ := κ₁) owner a.corrupt i job
    cases e1 : offer D κ a.corrupt owner a.memory i job <;> cases e2 : offer D κ₁ a.corrupt (copyOwner (dealt D g owner)) w.memory i job <;>
      rw [e1, e2] at k <;> try cases k
    · exact Twins.pure ⟨rfl, l, same, rfl⟩
    rename_i x x'
    cases e3 : allowed D a.memory.started i job with
    | none => exact Twins.pure ⟨rfl, l, same, rfl⟩
    | some m =>
      obtain ⟨more, l', e4, sub⟩ := allowed_sub D h.sub e3
      by_cases e : i ∈ g
      · obtain rfl : x' = x := Option.some.inj (e2.symm.trans (Eq.trans (by
          cases job
          · cases owner <;> rfl
          · simp only [offer, h.held_own owner e, s.coins_own e]) e1))
        exact h.move owner ⟨h.sub.1, fun _ k => more (h.sub.2 k)⟩ some (relays_own _ _ _ (h.own job) e ..)
      · refine h.move owner sub some (relays_other _ _ _ (h.own job) e _ _ _ (Eq.trans ?_ e1) e4)
        cases job
        · simp only [offer, e, show i ∉ a.corrupt from fun k => e (h.guess k)]
        · simp only [offer, h.held_other owner e, s.coins_other e]
  | sign msg rho => exact Twins.pure ⟨rfl, l, left, rfl⟩
  | round2 ses i msg x m =>
    simp only [copy]; split
    next e =>
      rw [copy_call, h.corrupt]
      exact Twins.pure ⟨by simp only [answer2, h.ready_own owner e, s.coins_own e], l, same, rfl⟩
    next e => exact Twins.pure ⟨by simp only [answer2, h.ready_other owner e, s.coins_other e], l, left, rfl⟩
  | round1 ses i Q msg key =>
    simp only [copy]; split
    next e =>
      rw [copy_call, h.corrupt]
      have k (j) := s.own (pairName D ses i j) i e ((mem_pairName ..).2 (.inl rfl))
      refine Twins.pure ⟨by simp only [answer1, h.ready_own owner e, s.coins_own e, k], l, same, ?_⟩
      cases answer1 D κ a.corrupt owner a.memory ses i Q msg key <;> simp [kept, e]
    next e =>
      rw [simulate_bind, mapList_quiet (f := fun j => κ₁ (pairName D ses i j)) fun _ => rfl, pure_bind']
      generalize hk : (fun j => if j ∈ w.corrupt then key j else (g.map fun j => κ₁ (pairName D ses i j)).getD (g.idxOf j) 0) = key'
      have k (j) : (if j ∈ g then key' j else κ₂ (pairName D ses i j)) = if j ∈ a.corrupt then key j else κ (pairName D ses i j) := by
        by_cases d : j ∈ g
        · have := s.own (pairName D ses i j) j d ((mem_pairName ..).2 (.inr rfl))
          simp [← hk, h.corrupt, d, this, List.idxOf_lt_length_iff.2 d]
        · rw [ite_eq_right d, ite_eq_right fun c => d (h.guess c)]
          exact s.other _ fun x m => by rcases (mem_pairName ..).1 m with rfl | rfl <;> assumption
      have k : answer1 D κ₂ g owner (st D g a.runs l (kept D g a.memory)).1 ses i Q msg key' =
          answer1 D κ a.corrupt owner a.memory ses i Q msg key := by
        simp only [answer1, h.ready_other owner e, s.coins_other e, k]
      refine Twins.pure ⟨congrArg (Option.map _) k.symm, l, left, ?_⟩
      refine (congrArg (fun x => st D g a.runs l
        (Option.elim x (kept D g a.memory).1 fun x => ⟨x.2, i, msg⟩ :: (kept D g a.memory).1, a.memory.signed)) k).trans ?_
      cases answer1 D κ a.corrupt owner a.memory ses i Q msg key <;> simp [kept, e]

variable (D κ) in
def fixedGame : Handler (Requests D.G) Sig.empty (Game D.G) := fun q a => (oracles D (realBox D) owner q a).lift (pin κ)

theorem stays {i} (e : i ∈ a.corrupt) (X : Prog (Requests D.G) α) : All (i ∈ ·.2.corrupt) (X.simulate (fixedGame D owner κ) a) := by
  refine all_simulate (I := fun a : Game D.G => i ∈ a.corrupt) (fun q a e => ?_) X e
  unfold fixedGame
  cases q with
  | call q => rw [real_call]; exact all_bind.2 (all_of_forall (fun _ => e) _)
  | corrupt j =>
    simp only [oracles]; split
    · exact e
    · exact List.mem_filter.2 ⟨List.mem_finRange i, by simp [e]⟩
  | key n => simp only [oracles]; split <;> exact e

theorem Rel.wins (h : Rel D g a w l) (e : a.corrupt = g) (strong out) :
    (D.corrupting g).wins owner strong out (st D g a.runs l (kept D g a.memory)).1 = wins D owner strong out a := by
  have k (i) : (D.corrupting g).holding owner (st D g a.runs l (kept D g a.memory)).1 i = held D a.corrupt owner a.memory i := by
    by_cases d : i ∈ g
    · exact (ite_eq_left d).trans (ite_eq_left (e ▸ d)).symm
    · exact h.held_other owner d _
  subst e
  simp only [Scenario.wins, k]; rfl

theorem Rel.run (h : Rel D g a w l) (s : Split D g κ κ₁ κ₂) (strong) (X : Prog (Requests D.G) (Bits × List Bits)) :
    (X.simulate (fixedGame D owner κ) a).expect (fun r => ind (r.2.corrupt = g ∧ Adaptive.wins D owner strong r.1 r.2 = true)) ≤
    ((X.simulate (copy D g (dealt D g owner)) w).simulate (low D g owner κ₁ κ₂) (st D g a.runs l (kept D g a.memory))).expect
      fun r => ind ((D.corrupting g).wins owner strong r.1.1 r.2.1 = true) := by
  induction X generalizing a w l with
  | pure out => exact ind_mono fun k => (h.wins owner k.1 ..).trans k.2
  | unif n k ih => simp only [simulate_unif, expect_unif]; exact avg_mono fun i => ih i h
  | query q k ih =>
    simp only [simulate_query, simulate_bind, expect_bind]
    cases q with
    | call q => exact (h.call owner s q).le fun x y ⟨e, l, r, t⟩ => by rw [t, e]; exact ih _ r
    | key name =>
      rw [fixedGame]; simp only [copy, oracles, h.corrupt]; split
      next c =>
        obtain ⟨i, m, e⟩ := List.any_eq_true.1 c
        have := ih (some (κ name)) h
        conv at this => rhs; rw [← s.own name i (h.guess (of_decide_eq_true e)) m]
        exact this
      next => exact ih _ h
    | corrupt i =>
      rw [fixedGame]; simp only [copy, oracles, h.corrupt]; split
      · exact ih _ h
      simp only [pure_eq, lift_pure, simulate_pure, expect_pure]
      by_cases e : i ∈ g
      · have sh : (copyOwner (dealt D g owner)).map (·.share i) = owner.map (·.share i) := by cases owner <;> simp [copyOwner, dealt, e]
        simp only [sh, fun job => (h.own job).joins i e, fun job j => (h.own job).arrived j i (.inr e)]
        refine ih (a := { a with corrupt := _ }) (w := { w with corrupt := _ }) _ { h with guess := fun j k => ?_, corrupt := rfl }
        rcases of_decide_eq_true (List.mem_filter.1 k).2 with rfl | k
        · exact e
        · exact h.guess k
      · refine expect_le_on (stays owner (i := i) (List.mem_filter.2 ⟨List.mem_finRange i, by simp⟩) _) fun r c => ?_
        rw [ind_false fun k : r.2.corrupt = g ∧ _ => e (k.1 ▸ c)]
        exact expect_nonneg _ fun _ => ind_nonneg _

end Faest.Shamir.E2E.Adaptive
