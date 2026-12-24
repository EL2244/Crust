import MoulinHelped.Sealed.OnBytes.Proof.CoreLate
import MoulinHelped.Sealed.OnBytes.Proof.CoreQuick
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {g : Fix G} {z : GameState G} {u : Shelf G} {t : Task G} {j : Party G}

theorem padOver_zero (H : Finset (Party G)) (π : Table G) : ∑ j ∈ H, padOver j H (fun i => (π j i, π i j)) .online = 0 := by
  have e : ∑ j ∈ H, padOver j H (fun i => (π j i, π i j)) .online =
      ∑ j ∈ H, ∑ i ∈ H, ((if j < i then (nth (π j i .online) : Vals) else 0) - if i < j then nth (π i j .online) else 0) := sum_congr rfl fun j hj => by
    rw [padOver, if_pos hj, ← sum_erase H (a := j) (by simp)]
    refine sum_congr rfl fun i hi => ?_
    rcases lt_or_gt_of_ne (ne_of_mem_erase hi) with c | c
    · rw [if_neg c.not_gt, if_neg c.not_gt, if_pos c, zero_sub]
    · rw [if_pos c, if_pos c, if_neg c.not_gt, sub_zero]
  rw [e]; simp only [sum_sub_distrib]; rw [sum_comm (f := fun j i => if j < i then (nth (π j i .online) : Vals) else 0), sub_self]
/-- The first step of four rounds. -/
theorem quick_nil {o : Oracles} {a : Phase G} {p ts msg} (e : a.result = some (some p)) : quickAt o a ts msg [] = some
    ⟨a.party, ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩, a.own, [(sentW p.A ts (p.on ts), {})],
      some fun r _ => (fun _ => none) <$> shortGv a.transcript.task a.party p ts (Hop.eval o (Sessions.answered (.spend p.key p.A msg))) r.sum, none⟩ := by
  have : Hop.eval o (Sessions.asked ((fun _ => none) <$> fastSigning a.transcript.task a.party p ts msg : PostCommit G (Option ReadyBatch))) =
      .send (sentW p.A ts (p.on ts)) fun r _ => (fun _ => none) <$> shortGv a.transcript.task a.party p ts (Hop.eval o (Sessions.answered (.spend p.key p.A msg))) r.sum := by
    rw [short_eq]; exact (Hop.eval_bind ..).trans rfl
  simp only [quickAt, e, Option.join_some, Option.bind_some, this]
/-- What the move fastSign leaves. -/
structure Fasted (z z' : GameState G) (c : ℕ) (old new : OnlineRun G) (k : Broadcast G → (Party G → Vals) → PostCommit G Unit) (π : Party G → Vals) (y : Vals)
    (n : ℕ) : Prop where
  (good : Sessions.Good z') (early : z'.1 = z.1) (stored : z'.2.stored = z.2.stored) (tags : z'.2.tags = z.2.tags)
  (runs : z'.2.runs = z.2.runs.set c old ++ [new]) (met : z'.2.attemptsSpent = z.2.attemptsSpent + n)
  (pads : z'.2.fast.pads = (new.transcript, π) :: z.2.fast.pads) (marks : z'.2.fast.marks = ((new.party, new.transcript), y) :: z.2.fast.marks)
  (waits : z'.2.fast.waits = (z.2.runs.length, k) :: z.2.fast.waits)
  drawn : z.2.fast.pads.lookup new.transcript = some π ∨ z.2.fast.pads.lookup new.transcript = none ∧ ∑ i ∈ new.transcript.task.signers \ G.corrupt, π i = 0
theorem game_fast (hG : G.Ok) (gd : Sessions.Good z) {a : Phase G} {a' : OnlineRun G} {c spent ts msg r₁ pool} (hp : a.result = some (some pool))
    (rooted' : Sessions.Rooted a.transcript.past) (at' : z.2.runs[c]? = some a') (lt : Late r₁ (spend spent a) a') (sg : a.party ∈ a.transcript.task.signers)
    (ne : ts ≠ []) (up : ts.Pairwise (· < ·)) (free : ∀ n ∈ ts, ¬ spent n ∧ pool.image n ≠ none)
    (room : z.2.attemptsSpent + (if a.transcript.task.IsSpender a.party then ts.length else 0) ≤ G.maxAttempts) (x : Vals) :
    ∀ r ∈ (rights g (move (.online (.fastSign c ts msg x))) (z, u)).support, ∃ π old new, let f : Outgoing G OutputShares := sentW pool.A ts (pool.on ts)
      let y := (f.body (additiveShares a.transcript.task a.party a'.own.2)).sum + π a.party + x
      r.1 = .sent { sum := f.shown y } ∧ r.2.2 = u ∧ old.own = a'.own ∧ Late r₁ (spend (fun n => spent n ∨ n ∈ ts) a) old ∧ new.party = a.party ∧ new.own = a'.own ∧
      new.transcript = rooted r₁ ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩ ∧
      Fasted z r.2.1 c old new (fun r _ => shortGv a.transcript.task a.party pool ts (Hop.eval (ora g) (Sessions.answered (.spend pool.key pool.A msg))) r.sum) π y
        (if a.transcript.task.IsSpender a.party then ts.length else 0) := by
  have lt' := (List.getElem?_eq_some_iff.1 at').1
  let pool' : ReadyBatch := { pool with image := fun n => if spent n then none else pool.image n }
  have hk : a'.result = some (some pool') := by
    have := lt.kept
    simp only [spend, hp, Option.map_some, Option.join_some] at this
    rcases v : a'.result with _ | _ | _ <;> rw [v] at this <;> cases this; rfl
  have seat : a'.party = a.party := lt.seat
  have task : a'.transcript.task = a.transcript.task := by rw [lt.dg]; rfl
  let left : ReadyBatch := { pool' with image := fun n => if n ∈ ts then none else pool'.image n }
  let met := z.2.attemptsSpent + if a'.transcript.task.IsSpender a'.party then ts.length else 0
  have hm : met = z.2.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0 := by simp only [met, task, seat]
  let y₀ : OnlineRun G := ⟨a'.party, ⟨a'.transcript.task, { request := (ts, msg), fast := true } :: a'.transcript.past⟩, a'.own, [], none, none⟩
  have dg : y₀.transcript = rooted r₁ ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩ := by
    have := lt.dg; simp only [spend] at this; rw [rooted_cons rooted', ← this]
  let l₀ := z.2.runs.set c { a' with result := some (some left) }
  have len : l₀.length = z.2.runs.length := List.length_set
  let s₁ : State G := { z.2 with attemptsSpent := met, runs := l₀ ++ [y₀] }
  have here : (l₀ ++ [y₀])[z.2.runs.length]? = some y₀ := by rw [← len]; simp
  obtain ⟨ss, rp, sv⟩ := Sessions.serve_eq (ora g) s₁ y₀ (.spend pool.key pool.A msg) nofun
  intro r mr
  rw [rights_core (fun _ _ _ e => by cases e), PMF.mem_support_map_iff] at mr
  obtain ⟨⟨y, z'⟩, d, rfl⟩ := mr
  have gd' := (good_step hG (.online (.fastSign c ts msg x)) (.inl trivial) gd d).1
  rw [core_online, PMF.mem_support_map_iff] at d
  obtain ⟨⟨y', s'⟩, d, e⟩ := d
  cases e
  have run : State.answerProbed realHooks (.fastSign c ts msg x) z.2 =
      State.fastSettle realHooks z.2.runs.length x (fastSigning a.transcript.task a.party pool ts msg) s₁ := by
    show State.answer realHooks (.fastSign c ts msg x) z.2 = _
    simp only [State.answer, at', hk]
    rw [if_pos ⟨ne, up, fun n mn => by simpa [pool', (free n mn).1] using (free n mn).2, hm.trans_le room, by rw [task, seat]; exact sg⟩,
      ← quick_spend (fun n mn => (free n mn).1) hp, ← task, ← seat]
  rw [run, short_eq, State.fastSettle, show s₁.runs[z.2.runs.length]? = some y₀ from here, Option.elim_some] at d
  rw [show (realHooks (G := G)).lift (s₁.serve y₀ (.spend pool.key pool.A msg)) = s₁.serve y₀ (.spend pool.key pool.A msg) from rfl, fixed_bind, sv, PMF.pure_bind] at d
  dsimp only at d
  rw [State.fastSettle] at d
  dsimp only at d
  rw [here, Option.elim_some, fixed_map, PMF.mem_support_map_iff] at d
  obtain ⟨⟨v, s₂⟩, d, e⟩ := d
  cases e
  rw [show (realHooks (G := G)).pad = State.padded from rfl, State.padded, if_pos (show (sentW (G := G) pool.A ts (pool.on ts)).holds _ from trivial), fixed_bind,
    PMF.mem_support_bind_iff] at d
  obtain ⟨π, dπ, d⟩ := d
  obtain ⟨rfl, rfl⟩ : v = _ ∧ s₂ = _ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 d)
  let f : Outgoing G OutputShares := sentW pool.A ts (pool.on ts)
  let out : Message G := { sum := f.shown ((f.body (additiveShares y₀.transcript.task y₀.party y₀.own.2)).sum + π y₀.party + x) }
  refine ⟨π, { a' with result := some (some left) }, { y₀ with log := [(f, out)] }, by rw [← task, ← seat], rfl, rfl,
    ⟨lt.seat, lt.dg, lt.own, lt.head, lt.wait, ?_⟩, seat, rfl, dg, gd', rfl, rfl, rfl, ?_, hm, rfl, by rw [← task, ← seat], rfl, ?_⟩
  · simp only [spend, hp, Option.map_some, Option.join_some, left, pool']
    congr 2; funext n
    by_cases c₁ : spent n <;> by_cases c₂ : n ∈ ts <;> simp [c₁, c₂]
  · show (l₀ ++ [y₀]).set _ _ = _
    rw [← len, List.set_append_right _ _ le_rfl, Nat.sub_self]; rfl
  · show z.2.fast.pads.lookup y₀.transcript = _ ∨ z.2.fast.pads.lookup y₀.transcript = _ ∧ _
    change π ∈ (fixed _ ((z.2.fast.pads.lookup y₀.transcript).elim _ pure)).support at dπ
    rcases e : z.2.fast.pads.lookup y₀.transcript with _ | π' <;> rw [e] at dπ
    · rw [Option.elim_none, fixed_map, PMF.mem_support_map_iff] at dπ
      obtain ⟨T, -, rfl⟩ := dπ
      exact .inr ⟨rfl, padOver_zero ..⟩
    · exact .inl (congrArg some ((PMF.mem_support_pure_iff ..).1 dπ).symm)
end MoulinHelped.Sealed.OnBytes.Core
