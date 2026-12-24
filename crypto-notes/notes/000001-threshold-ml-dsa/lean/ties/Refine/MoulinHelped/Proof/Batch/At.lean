import Refine.MoulinHelped.Core.Proof.Field.Lift
import Refine.MoulinHelped.Proof.Batch.Keep
import Refine.MoulinHelped.Proof.Engine.CheckForms
open Common MoulinHelped
/-! # Where a plain batch stands, and the facts on its rounds that name the model alone -/
noncomputable section
namespace Refine.Helped.Plain
open Rust hiding le span_loop slice_eq array_eq Span nextOf
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts
variable {G : Setup} (X : Tables) (role : Role)

def plainBefore (s : ℕ) : ℕ := [0, 3136, 3488, 3861, 3936, 3966, 3981].getD s 0
def productsBefore (s : ℕ) : ℕ := [0, 3136, 6304, 9493, 9568, 9598, 9613].getD s 0
def addedAt (K : ℕ) (lv : ℕ → ℕ) (s : ℕ) : ℕ → Affine := if s = 1 then nonceMask K lv else 0
/-- The coins of a dealer before step s, with the signs before the first. -/
def CoinsAt (p : plain.Plain) (ev : Affine → Moulin.Fp) (sg : ℕ → Affine) (K : ℕ) (D : Data) (s : ℕ) : Prop :=
  if s = 0 then (∃ M, CoinsIs ev p.coins K (coinBits sg K) [] M 0) ∧ Fps (show alloc.vec.Vec U64 from p.signs).val (62716 * K) fun n => ev (sg n)
  else s ≤ 5 → CoinsIs ev p.coins K (coinBits sg K) D.L D.M (2 * K)
/-- The counts of masks and claims before step s. -/
structure Counts (K s : ℕ) (D : Data) (a : Bool → ℕ) (seen : List OpenedRelation) : Prop where
  segs : 1 ≤ s → Segs K s D.L
  plain : a false = (62716 + plainBefore s) * K
  kept : a true = 5632 * K + 2816 + if 3 ≤ s then 256 * K else 0
  seen : seen.length ≤ (62716 + 3200 * s) * K ∧ seenProducts seen = (62716 + productsBefore s) * K
/-- The batch waits for the values that step s opens. -/
structure Showing (p : plain.Plain) (H : Here G) (K s : ℕ) (D : Data) (a : Bool → ℕ) (seen : List OpenedRelation) : Prop where
  engine : EngineAt role p.engine H.l.task H.l.party H.own seen a
    (claimsAt H.l.task.row (signOf (H.reply 3)) K (candidateOf H.l.task (H.reply 3)) D s) (addedAt K (candidateOf H.l.task (H.reply 3)) s) [] true
  told : Told p K D (H.reply 4).word s
  coins : Deals role H.l.task H.l.party → CoinsAt p (fun x => x (ptsOf H.l.task H.l.party H.own)) (signOf (H.reply 3)) K D s
  counts : Counts K s D a seen
variable (CA : engine.Engine → Here G → ℕ → CheckRest G → Prop) (K : ℕ)
inductive Phase (p : plain.Plain) (H : Here G) : EarlyRest G → Prop
  | first (hn : H.l.n = 0) (h : Undealt p.engine H.l.task.plan) (hb : Blank p.outputs) : Phase p H fun _ _ => afterFirst H.l.task H.l.party
  | dealt (hn : H.l.n = 1) (h : Undealt p.engine H.l.task.plan) (ho : OwnsAt role p.engine H) (hb : Blank p.outputs) :
      Phase p H fun _ _ => H.l.task.plan.engine H.l.task H.l.party
  | squared (hn : H.l.n = 2) (h : EngineAt role p.engine H.l.task H.l.party H.own [] (startAt H.l.task.plan) (squareClaims H.l.task.plan) 0 [] true)
      (hb : Blank p.outputs) : Phase p H (afterSquares H.l.task H.l.party)
  | shows (s D a seen) (hs : s ≤ 6) (hn : H.l.n = 3 + s) (h : Showing role p H K s D a seen) :
      Phase p H (afterShows H.l.task H.l.party (H.reply 3) (claimsAt H.l.task.row (signOf (H.reply 3)) K (candidateOf H.l.task (H.reply 3)) D s)
        (restAt H.l.task.row (signOf (H.reply 3)) K (candidateOf H.l.task (H.reply 3)) D s) a seen (5 + s))
  | checks (j kc out) (hj : 1 ≤ j ∧ j ≤ 6) (hn : H.l.n = 9 + j) (h : CA p.engine H j kc)
      (ho : OutputsAre role p.outputs K H.l.task.macCount ((keptOf H.l.task (H.reply 3) out).out H.l.party H.own) (H.reply 4).word out.revealed) :
      Phase p H fun r l => kc r l >>= closing H.l.task (H.reply 3) out
def At (t : MoulinHelped.Task G) (p : plain.Plain) (H : Here G) (k : EarlyRest G) : Prop := H.l.task = t ∧ Phase role CA K p H k

variable {X role CA K} {H H' : Here G} {x : Cut G} {common : Bytes} {e : prepare.Early}
theorem sent_l (H : Here G) {s : Outgoing G (PartyState G)} (hs : s.step = .other) : (H.sent' s).l.task = H.l.task ∧ (H.sent' s).l.party = H.l.party ∧
    (H.sent' s).l.n = H.l.n ∧ (H.sent' s).l.picks = [] ∧ (H.sent' s).l.fields = H.l.fields ∧ (H.sent' s).own = H.own ∧
    (H.sent' s).l.audited = H.l.audited ∧ (H.sent' s).seeds = H.seeds ∧ ∀ n, (H.sent' s).reply n = H.reply n := by
  simp only [Here.sent', Here.sending, Here.staged, hs]
  exact ⟨trivial, trivial, trivial, trivial, rfl, rfl, trivial, trivial, fun _ => rfl⟩
theorem own_took (h : Took X H x common H') (hk : H.l.task.slots = 0) (h0 : H.l.n ≠ 0) (h1 : H.l.n ≠ 1) :
    H'.own.streams = H.own.streams ∧ H'.own.received = H.own.received := by
  refine ⟨by simp only [Here.own, (h.kept h0).1], ?_⟩
  show H'.handed = H.handed
  rw [h.handed, Task.receives, if_pos hk, if_neg h1]
theorem reply_took (h : Took X H x common H') (he : H'.past.length = H'.l.n) :
    (∀ m, m ≤ H.l.n → 0 < m → H'.reply m = H.reply m) ∧ H'.reply (H.l.n + 1) = (H.landingAt X x common).r := by
  have l : H.past.length = H.l.n := by rw [h.past, h.n] at he; simpa using he
  refine ⟨fun m hm h0 => ?_, ?_⟩ <;> simp only [Here.reply, Transcript.reply, h.past, List.reverse_cons]
  · rw [List.getD_append _ _ _ _ (by simp; omega)]
  · rw [List.getD_append_right _ _ _ _ (by simp [l])]; simp [l]
theorem party_old (he : EarlyIs X role e H) (hp : IsPlain H.l.task K) : H.l.party ∈ H.l.task.parties := by
  have := mem_partiesOf.1 he.ch.member; rw [hp.new] at this; simpa using this
theorem fields_at (he : EarlyIs X role e H) : H.l.fields = H.l.task.rounds.getD H.l.n [] := by rw [Link.fields, if_pos he.early.2.1]
theorem round_at (he : EarlyIs X role e H) : e.ch.round.val = H.l.n + 1 := by have := he.ch.round; have := he.early.1; omega
theorem not_last (he : EarlyIs X role e H) (hp : IsPlain H.l.task K) (hn : H.l.n ≤ 16) {s : Outgoing G (PartyState G)} (hs : s.step = .other) :
    ¬ (H.sent' s).IsLast := by
  obtain ⟨a, b, n', -, c, -⟩ := sent_l H hs
  have sh : (H.sent' s).l.fast = false := by simp only [Here.sent', Here.sending, Here.staged]; exact he.long
  have z : (H.sent' s).l.attempts = 0 := by simp only [Here.sent', Here.sending, Here.staged]; exact he.early.2.1
  have o := mem_olds.2 (party_old he hp)
  rw [Here.IsLast, c, a, b, z, sh, n', hp.new, fields_at he, hp.rounds]
  generalize H.l.n = n at hn
  interval_cases n <;> simp [checkRounds, o]
theorem goes_send {P : Type} {At : P → Here G → EarlyRest G → Prop} {outputs} {s : Outgoing G (PartyState G)} {k p m} (hs : s.step = .other)
    (hm : PartIs X role (H.sent' s) (s.body H.own) (programFields H.l) m) (h1 : s.spread = false) (h2 : ¬ (H.sent' s).IsLast)
    (h3 : role = .live → (H.sent' s).ReadsBack X) (h4 : ∀ f ∈ H.l.fields, isTagged f → ∀ j ∈ f.sources H.l.task H.l.party, j ∈ s.echo)
    (h5 : At p (H.sent' s) k) : Goes X role At outputs H (.send s k) (.Ok (some m), p) := by
  unfold Goes
  dsimp only
  rw [if_neg (by rw [hs]; simp)]
  exact ⟨m, rfl, hs, hm, h1, h2, h3, h4, h5⟩
theorem program_fields (h : H.l.n ≠ 1) : programFields H.l = H.l.fields := if_neg h
theorem kept_congr (t : MoulinHelped.Task G) (r out i) {o o' : PartyState G} (hk : o'.streams = o.streams) (hh : o'.received = o.received) :
    (keptOf t r out).out i o' = (keptOf t r out).out i o := by
  simp only [keptOf, Plan.eval, points_congr _ t i hk hh]
theorem counts_next (hK : 4 ≤ K ∧ K ≤ 32 ∧ K % 4 = 0) {s D a seen} (h : Counts K s D a seen) (h5 : s ≤ 5) (r sg lv z) (y : Broadcast G) :
    let c := claimsAt r sg K lv D s
    Counts K (s + 1) (nextData sg K D s z) (assign c a).2 (seen ++ (lessMasks c a).zip (shownBySum c.length y)) := by
  intro c
  obtain ⟨c1, c2, c3, c4⟩ := claim_counts r sg lv D hK (by omega) h.segs
  obtain ⟨s1, s2⟩ := seen_step seen c a y
  obtain ⟨g1, g2⟩ := h.seen
  refine ⟨fun _ => segs_next sg D h5 h.segs z, ?_, ?_, ?_, ?_⟩
  · rw [assign_snd, h.plain, c3, ← Nat.add_mul]; congr 1; interval_cases s <;> rfl
  · rw [assign_snd, h.kept, c4]; interval_cases s <;> simp [keptMasks]
  · rw [s1, c1]
    have : (leadCount s + coinCount s) * K ≤ 3200 * K := Nat.mul_le_mul_right _ (by interval_cases s <;> decide)
    nlinarith
  · rw [s2, g2, c2, ← Nat.add_mul]; congr 1; interval_cases s <;> rfl
end Refine.Helped.Plain
