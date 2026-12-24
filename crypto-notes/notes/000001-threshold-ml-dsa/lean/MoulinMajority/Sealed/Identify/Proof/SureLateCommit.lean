import MoulinMajority.Sealed.Identify.Proof.SureLateReply
import MoulinMajority.Sealed.Identify.Proof.SureProgram
import MoulinMajority.Proof.Packed.NameLoad
/-! # The reply that commits -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {e : Seat G} {dec : Reader G} {c : Party G → ℕ} {γ : Type}
open MoulinMajority.Packed (heardOf)
open MoulinMajority.Packed in
/-- Each party's last step is the echo that commits, and all signers end with the same outputs. -/
theorem lock_step (hG : G.Ok) (hb : t.Batch) {l : List (Broadcast G)} {r : Broadcast G} {i κ} (len : l.length = lock t) (hi : i ∈ t.signers)
    (done : (t.plan.party t i).after (heardOf (l ++ [r])) = .done κ) {j} (hj : j ∈ t.parties) :
    ∃ E k, (t.plan.party t j).after (heardOf l) = .send { echo := E, step := .commit } k ∧ E ⊆ t.parties ∧ j ∈ E ∧ (j ∈ t.signers → k r r.list = .done κ) := by
  have split : heardOf (l ++ [r]) = heardOf l ++ [(r, r.list)] := by simp [heardOf]
  obtain ⟨s₀, k₀, e₀⟩ : ∃ s k, (t.plan.party t i).after (heardOf l) = .send s k := by
    have a := along_lock (batched hb) hb.1 (signers_sub hi)
    rw [split, PartySteps.after_append] at done
    have : ∀ (p : PreCommit G (PrepResult G)) n γ κ', Along (Locked t) (fun n _ => n = lock t + 1) n p → p.after γ = .done κ' → lock t + 1 ≤ n + γ.length := by
      intro p n γ κ' u v
      induction γ generalizing p n with
      | nil => rw [PartySteps.after_nil] at v; subst v; exact le_of_eq (Eq.symm u)
      | cons g γ ih =>
        cases p with
        | send s k => have := ih _ _ (u.2 g.1 g.2) v; simp only [List.length_cons]; omega
        | done b => have : n = lock t + 1 := u; omega
        | fail => cases v
        | ask x => exact x.elim
    rcases e : (t.plan.party t i).after (heardOf l) with b | _ | ⟨s, k⟩ | ⟨x, -⟩
    · have := this _ _ _ _ a e; rw [length_heard] at this; omega
    · rw [e] at done; cases done
    · exact ⟨s, k, rfl⟩
    · exact x.elim
  obtain ⟨s, k, e⟩ := follows hG hb e₀ j
  have last (hs : j ∈ t.signers) (u : (t.plan.party t j).after (heardOf (l ++ [r])) = .done κ) : k r r.list = .done κ := by
    rwa [split, PartySteps.after_append, e, PartySteps.after_fly_cons, PartySteps.after_nil] at u
  by_cases hk : t.slots = 0
  · have c := (shape hb hj e).2.2.2.2.1.2 (by rw [length_heard, len])
    obtain ⟨σ, hσ, rfl⟩ := (member_fly hk).1 ⟨k, e⟩
    cases σ with
    | lock E κ' =>
      have hE : E = t.parties := by rw [stage_lock_echo hb.1 hσ, hb.new, union_empty]
      exact ⟨E, k, e, hE.subset, hE ▸ hj, fun hs => last hs ((member_done hk).2 ((member_done hk).1 done))⟩
    | _ => cases c
  · have ok : Ok t := ⟨hG, hb.1, hk⟩
    have n17 : l.length = 17 := by rw [len, lock, if_neg hk]
    obtain ⟨-, -, rfl⟩ := Call.stage_fly stages ok e
    rw [sentAt_lock (by omega)] at e
    refine ⟨_, k, e, packed_echo hj, by unfold echo; split_ifs <;> simp [hj], fun hs => ?_⟩
    have all (a) (ha : a ∈ t.signers) {κ'} (u : (t.plan.party t i).after (heardOf (l ++ [r])) = .done κ') :
        (t.plan.party t a).after (heardOf (l ++ [r])) = .done (ended t (Call.replyOf (l ++ [r]))) := by
      rcases Call.stage_cases stages ok t.plan a (l ++ [r]) with ⟨b, -⟩ | ⟨-, -, c⟩ | ⟨b, -⟩
      · simp at b; omega
      · rwa [if_pos ha] at c
      · rcases Call.stage_cases stages ok t.plan i (l ++ [r]) with ⟨b', -⟩ | ⟨-, go, -⟩ | ⟨-, c⟩
        · simp at b'; omega
        · exact (b (by rwa [min_eq_right (by simp; omega)])).elim
        · rw [u] at c; cases c
    have := (all i hi done).symm.trans done
    cases this
    have u := all j hs done
    rwa [split, PartySteps.after_append, e, PartySteps.after_fly_cons, PartySteps.after_nil] at u
section
variable {i : Party G} {O Q : Type} {R : Q → Type}
theorem Legible.map {E : List (Broadcast G) → β → Prop} (f : β → γ) {p : PartySteps G O Q R β} {past} (u : Legible D dec t i E p past) :
    Legible D dec t i (fun _ _ => True) (f <$> p) past := by
  induction p generalizing past with
  | done b => trivial
  | fail => trivial
  | send s k ih => exact ⟨u.1, fun r l => ih r l (u.2 r l)⟩
  | ask x k ih => exact fun y => ih y (u y)
theorem Legible.after {E : List (Broadcast G) → β → Prop} {p : PartySteps G O Empty (fun _ => Unit) β} {past} {l : List (Broadcast G)} {b} (u : Legible D dec t i E p past)
    (v : p.after (heardOf l) = .done b) (short : ∀ l', l' <+: l → l' ≠ l → ∀ b, p.after (heardOf l') ≠ .done b) : E (l.reverse ++ past) b := by
  induction l generalizing p past with
  | nil => rw [show heardOf ([] : List (Broadcast G)) = [] from rfl, PartySteps.after_nil] at v; subst v; exact u
  | cons r l ih =>
    cases p with
    | done b' => exact (short [] List.nil_prefix nofun b' rfl).elim
    | fail => cases v
    | ask x => exact x.elim
    | send s k =>
      have := ih (u.2 r r.list) v fun l' a n b => short (r :: l') (List.cons_prefix_cons.2 ⟨rfl, a⟩) (fun e => n (List.cons.inj e).2) b
      rwa [List.reverse_cons, List.append_assoc]
end
theorem gots_heard (l : RoundLog G) : l.gots = heardOf (l.rounds.map (·.2.broadcast)) := by simp [RoundLog.gots, heardOf]
/-- The reader reads the messages of the load. -/
theorem legible_load (hG : G.Ok) {S key K} (ht : t = .batch S key K) (ok : t.Ok) (reads : Reads D dec) {i} (hi : i ∈ t.signers) {κ} (tied : Tied w t h e c m z)
    (done : (t.plan.party t i).after h.log.gots = .done κ) (len : h.log.rounds.length = lock t + 1) (word) :
    ∀ j ∈ t.signers, Legible D dec t j (fun _ _ => True) (some <$> openMaskedKey t.afterCommit j key word κ.revealed) h.past := by
  intro j hj
  have hb : t.Batch := ⟨ok, S, key, K, ht⟩
  have big : 16 ≤ lock t := by unfold lock; split_ifs <;> omega
  obtain ⟨l, y, el⟩ := (List.eq_nil_or_concat' h.log.rounds).resolve_left fun u => by simp [u] at len
  rw [gots_heard, el, List.map_append, List.map_singleton] at done
  have ll : (l.map (·.2.broadcast)).length = lock t := by simpa [el] using len
  obtain ⟨E, k, ej, -, -, dj⟩ := lock_step hG hb ll hi done (signers_sub hj)
  have head := tied.head
  rcases l with _ | ⟨y₀, _ | ⟨y₁, l⟩⟩
  · simp at ll; omega
  · simp at ll; omega
  rw [el] at head
  cases head
  obtain ⟨K₀, h₀⟩ : ∃ K₀, t.plan.party t j = .send {} K₀ := ⟨_, rfl⟩
  obtain ⟨s₁, K₁, h₁, -⟩ := member_short (t := t) (P := t.plan) (i := j) (γ := [({}, 0)]) (by simp)
  rw [h₀, PartySteps.after_fly_cons, PartySteps.after_nil] at h₁
  dsimp only at h₁
  have one := reads S key K j (ht ▸ ok) (by have := signers_sub hj; rwa [ht] at this) _ _ _ _ (ht ▸ h₀) h₁ y₁.2.broadcast y₁.2.broadcast.list
  rw [← ht] at one
  have cut (l' : List (Broadcast G)) : (t.plan.party t j).after (heardOf ({} :: y₁.2.broadcast :: l')) = (K₁ y₁.2.broadcast y₁.2.broadcast.list).after (heardOf l') := by
    rw [h₀]; show (K₀ {} 0).after _ = _; rw [h₁]; rfl
  have fin : (K₁ y₁.2.broadcast y₁.2.broadcast.list).after (heardOf (l.map (·.2.broadcast) ++ [y.2.broadcast])) = .done κ := by
    rw [show heardOf (l.map (·.2.broadcast) ++ [y.2.broadcast]) = heardOf (l.map (·.2.broadcast)) ++ [(y.2.broadcast, y.2.broadcast.list)] by simp [heardOf],
      PartySteps.after_append, ← cut]
    simp only [List.map_cons] at ej
    rw [ej, PartySteps.after_fly_cons, PartySteps.after_nil, dj hj]
  have := Legible.after one fin fun l' a n b u => by
    obtain ⟨x, ex⟩ := (List.prefix_concat_iff.1 a).resolve_left n
    simp only [List.map_cons] at ej
    rw [cut, ← ex, show heardOf (l' ++ x) = heardOf l' ++ heardOf x by simp [heardOf], PartySteps.after_append, u, PartySteps.after_done] at ej
    cases ej
  have past : h.past = (l.map (·.2.broadcast) ++ [y.2.broadcast]).reverse ++ [y₁.2.broadcast] := by simp [Record.past, el]
  rw [past]
  exact Legible.map _ (this hj word)
theorem door_keyed (hG : G.Ok) {S key K} (ht : t = .batch S key K) (ok : t.Ok) {i} (hi : i ∈ t.signers) {κ x} (pool : ReadyBatch)
    (tied : Tied w t h e c m z) (valid : ∀ j ∈ t.signers \ G.corrupt, Valid w t h e j (x j))
    (done : (t.plan.party t i).after h.log.gots = .done κ) (len : h.log.rounds.length = lock t + 1) :
    ∃ o, (∀ j, o j .key = (Sessions.share (w.st j).1 t.afterCommit j).getD 0) ∧ Door w t o h.rid c none false h h.th pool (fun j => some <$> openMaskedKey t.afterCommit j key
      (h.log.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)) κ.revealed) x m z := by
  have hb : t.Batch := ⟨ok, S, key, K, ht⟩
  have big : 16 ≤ lock t := by unfold lock; split_ifs <;> omega
  obtain ⟨l, y, el⟩ := (List.eq_nil_or_concat' h.log.rounds).resolve_left fun u => by simp [u] at len
  have ll : l.length = lock t := by simpa [el] using len
  have drop : h.log.gots.dropLast = heardOf (l.map (·.2.broadcast)) := by simp [gots_heard, el, heardOf]
  rw [gots_heard, el, List.map_append, List.map_singleton] at done
  have step {j} (hj : j ∈ t.parties) := lock_step hG hb (by simpa using ll) hi done hj
  have lastEq : h.log.rounds.getLast? = some y := by simp [el]
  have atLock : h.log.rounds[lock t]? = some y := by simp [el, ← ll]
  have formed := tied.formed (lock t) y (by omega) atLock
  have tg : taggers t (lock t + 1) = t.signers := by
    unfold taggers lock; by_cases u : t.slots = 0
    · rw [if_pos u, if_neg (by omega)]; exact (signers_plain u).symm
    · rw [if_neg u, if_pos (by omega)]
  have head := tied.head
  obtain ⟨l', rfl⟩ : ∃ l', l = (fun _ => {}, {}) :: l' := by
    rcases l with _ | ⟨y₀, l⟩
    · simp at ll; omega
    · rw [el] at head; cases head; exact ⟨l, rfl⟩
  have past : h.past = y.2.broadcast :: (l'.map (·.2.broadcast)).reverse := by simp [Record.past, el]
  have ll' : l'.length + 1 = lock t := by simpa using ll
  let d : Transcript G := ⟨t, h.past ++ [({} : Broadcast G)]⟩
  have word : h.log.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word) = (d.afterCommit.reply 4).word := by
    have rev : d.past.reverse = h.log.rounds.map (·.2.broadcast) := by simp [d, past, el]
    have one (n : ℕ) : h.log.rounds[n]?.elim 0 (·.2.broadcast.word) = (d.reply (n + 1)).word := by
      rw [Transcript.reply, rev, List.getD_eq_getElem?_getD, List.getElem?_map, Nat.add_sub_cancel]
      cases h.log.rounds[n]? <;> rfl
    split_ifs with u
    · rw [show d.afterCommit = d from if_pos u]; exact one 3
    · rw [Packed.Name.after_reply_four u (by simp [d, past]; omega)]; exact one 6
  obtain ⟨K', ea⟩ : ∃ K' : Size, t.afterCommit = .batch t.signers key K' := by
    rw [ht]; rcases K with ⟨K, _ | k, u⟩
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  have dt : d.afterCommit.task = .batch t.signers key K' := (Transcript.after_t d).trans ea
  let heard (j : Party G) : PartyState G := ⟨(own w t h e j).streams, t.receives (lock t) (own w t h e j).received (y.2.priv j).received, (own w t h e j).dither⟩
  refine ⟨fun j => update (κ.out j (heard j) + Pi.single .pad (padOver j t.parties (heard j).streams .online)) .key
    ((Sessions.share (w.st j).1 t.afterCommit j).getD 0), fun _ => update_self .., fun j hj => ?_⟩
  obtain ⟨hs, hc⟩ := mem_sdiff.1 hj
  obtain ⟨held, a, pa, wa⟩ := tied.procs j (by rw [len, tg]; exact hj)
  obtain ⟨b, s, k, mb, pb, tb, ob, sb, wb, y', ey, lb⟩ := wa.batch
  cases lastEq.symm.trans ey
  obtain ⟨E, k', ej, sub, -, dj⟩ := step (signers_sub hs)
  rw [drop, ej] at sb
  cases sb
  obtain ⟨y', ey', tags, sum, list, ex, hl, hsum, hth, tagged⟩ := valid j hj
  cases lastEq.symm.trans ey'
  rw [len, Nat.add_sub_cancel] at hsum hth
  rw [if_neg (by omega)] at hsum
  have ap : a.past = (l'.map (·.2.broadcast)).reverse := by rw [wa.past, past]; rfl
  have dp : a.depth = lock t := by simp [Proc.depth, mb, ap, ll']
  refine ⟨held, a, pa, by simp [Before, ready, wa.phases], fun armed => .inr ?_⟩
  rw [ex]
  have key' := fun y₀ u => took_reply (w := w) (armed := armed) (j := j) (a := a) (r := y.2.broadcast) (handed := (y.2.priv j).received) (tags := tags) (list := list)
    (sum := sum) (th' := h.th) wa.live (by simp [Proc.waits, wa.phases, mb, wb]) hl (by rw [wa.task, dp, wa.th, if_neg (by omega)]; exact hsum) (by rw [formed.2.1])
    (by rw [wa.task, dp, wa.th]; exact hth.symm) (y := y₀) u
  rw [wa.th, show eval (wants w.o j (w.st j)) (a.coins j y.2.broadcast.sid) = 0 by unfold Proc.coins; rw [if_neg fun u => by omega]; rfl] at key'
  set n := Seen.needsAt w.o j (w.st j) a.rid e.old h.th with hn
  have go : Sessions.step (V := V) D.level j (w.st j).1 0 a.memory 0 (.inr (.reply y.2.broadcast (y.2.priv j).received tags)) =
      Sessions.replyBefore j (w.st j).1 0 a.memory b y.2.broadcast (y.2.priv j).received tags := by
    unfold Sessions.step; rw [mb]; dsimp only; rw [if_neg (by rw [formed.2.1]; exact fun u => u rfl), wa.phases]; rfl
  rcases hear_cases n b.transcript.task false b (r := y.2.broadcast) (handed := (y.2.priv j).received) (tags := tags) wb lb y.2.broadcast.list rfl nofun (fun i' u v => by
      rw [pb] at u
      have mi : i' ∈ t.parties := sub (mem_of_mem_erase u)
      obtain ⟨E', k₁, ei, -, self, -⟩ := step mi
      have body := tied.sent i' (mem_sdiff.2 ⟨mi, v⟩) (lock t) y _ k₁ (by omega) atLock (by
        rw [show h.log.gots.take (lock t) = h.log.gots.dropLast by rw [List.dropLast_eq_take]; simp [RoundLog.gots, len], drop]; exact ei)
      have tag := tagged i' (mem_sdiff.2 ⟨mi, v⟩) _ k₁ (by rw [drop]; exact ei) self (mem_erase.2 ⟨(mem_erase.1 u).1.symm, hs⟩)
      have entry : y.2.broadcast.list i' = (y.1 i').entry j := by
        rw [formed.1]; simp only [replyTo, mi, Bool.false_eq_true, not_false_eq_true, and_self, if_true, body]; rfl
      rw [hn, needs_check, entry, tag, decide_eq_true rfl]) with u | ⟨i', mi, u⟩
  · obtain ⟨s₁, k₁, e₁⟩ : ∃ s k, some <$> openMaskedKey t.afterCommit j key (d.afterCommit.reply 4).word κ.revealed = .send s k := ⟨_, _, rfl⟩
    let b' : Batch G := { b with transcript := d, own := heard j, wait := none }
    let p₀ : Phase G := ⟨j, d.afterCommit, update (κ.out j (heard j) + Pi.single .pad (padOver j t.parties (heard j).streams .online)) .key
      ((Sessions.share (w.st j).1 t.afterCommit j).getD 0), [], none, none⟩
    have inner : eval n (Sessions.replyBefore j (w.st j).1 0 a.memory b y.2.broadcast (y.2.priv j).received tags) =
        ((.sent (s₁.body p₀.own), if j ∈ s₁.echo then fun i => echoAt w.o w.K j i h.th ((s₁.body p₀.own).entry i) else 0),
          ⟨some b', update a.memory.phases 0 (some { p₀ with wait := some k₁, log := [(s₁, s₁.body p₀.own)] })⟩) := by
      unfold Sessions.replyBefore
      dsimp only
      rw [eval_bind, u, dj hs]
      dsimp only
      have eb : ({ b with
          transcript := ⟨b.transcript.task, y.2.broadcast :: b.transcript.past⟩
          own := ⟨b.own.streams, b.transcript.task.receives b.transcript.past.length b.own.received (y.2.priv j).received,
            if b.transcript.past.length = 1 ∧ j ∈ b.transcript.task.rounders ∧ b.transcript.task.attempts ≠ 0 then nth ((0 : Sessions.Coins G) j) else b.own.dither⟩
          wait := none } : Batch G) = b' := by
        have lb : b.transcript.past.length = lock t := by simp [tb, past, ll']
        rw [lb, if_neg (by omega), ob, tb]
        simp only [b', d, past, List.tail_cons, List.cons_append, heard]
      rw [eb]
      unfold Sessions.commit
      have dt' : b'.transcript.afterCommit.task = .batch t.signers key K' := dt
      dsimp only
      rw [dt']
      dsimp only
      rw [← ea, e₁, eval_bind]
      rw [hn, proceed_at]
      rfl
    rw [key' _ (go ▸ inner)]
    have nl : ¬ (j ∉ t.signers ∧ commits ⟨some b', update a.memory.phases 0 (some { p₀ with wait := some k₁, log := [(s₁, s₁.body p₀.own)] })⟩ = true) := fun v => v.1 hs
    refine ⟨_, _, rfl, .inr ?_⟩
    beta_reduce
    rw [word, e₁]
    refine ⟨{ p₀ with wait := some k₁, log := [(s₁, s₁.body p₀.own)] }, seeds w j a.source a.first, ⟨decide_eq_true (by rw [← wa.task] at nl; exact nl), wa.task, wa.rid, rfl, by simp [ap]; omega, ⟨_, rfl⟩,
      update_self 0 _ a.memory.phases, rfl, rfl, Transcript.after_t d⟩, by simp [ap, past], rfl, rfl, rfl, ?_⟩
    have dp' : Proc.depth ({ a with
        th := h.th
        past := y.2.broadcast :: a.past
        memory := ⟨some b', update a.memory.phases 0 (some { p₀ with wait := some k₁, log := [(s₁, s₁.body p₀.own)] })⟩ } : Proc G) = lock t + 1 := by
      simp [Proc.depth, ap, ll']
    dsimp only
    rw [dp', wa.task, tg, decide_eq_false nl]
    unfold Proc.bytes
    dsimp only
    rw [show y.2.broadcast :: a.past = h.past by rw [ap, past]]
    rfl
  · have inner : eval n (Sessions.replyBefore j (w.st j).1 0 a.memory b y.2.broadcast (y.2.priv j).received tags) =
        ((.complaint i', 0), { a.memory with batch := some { b with wait := none } }) := by
      unfold Sessions.replyBefore
      dsimp only
      rw [eval_bind, u]; rfl
    rw [key' _ (go ▸ inner)]
    rw [pb] at mi
    exact ⟨_, _, rfl, .inl ⟨⟨i', mem_inter.2 ⟨erase_subset_erase _ sub (mem_inter.1 mi).1, (mem_inter.1 mi).2⟩, rfl⟩, Bool.false_ne_true⟩⟩
theorem door_commit (hG : G.Ok) {S key K} (ht : t = .batch S key K) (ok : t.Ok) {i} (hi : i ∈ t.signers) {κ x} (pool : ReadyBatch)
    (tied : Tied w t h e c m z) (valid : ∀ j ∈ t.signers \ G.corrupt, Valid w t h e j (x j))
    (done : (t.plan.party t i).after h.log.gots = .done κ) (len : h.log.rounds.length = lock t + 1) :
    ∃ o, Door w t o h.rid c none false h h.th pool (fun j => some <$> openMaskedKey t.afterCommit j key
      (h.log.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)) κ.revealed) x m z :=
  (door_keyed hG ht ok hi pool tied valid done len).imp fun _ u => u.2
end MoulinMajority.Sealed.Identify.Sure
