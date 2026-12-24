import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreGameLate
import MoulinHelped.Sealed.OnBytes.Proof.CoreCloseGame
import MoulinHelped.Sealed.OnBytes.Proof.CorePhaseA
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf lastOf echoAt quickAt stepOf bodyAt Same ownOf Brief quick_brief
  Loaded padOver_zero quick_spend)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Approvals.Core (view)
variable {g : Fix G} {d : Dict G} {z : GameState G} {u : Shelf G} {us : Used G} {t : Task G} {i : Party G}
/-- What the deed fast leaves. -/
structure Fasted (d : Dict G) (z z' : GameState G) (c : ℕ) (old new : OnlineRun G) (k : Broadcast G → (Party G → Vals) → PostCommit G Unit) (π : Party G → Vals)
    (y : Vals) (n : ℕ) : Prop where
  (tidy : Tidy d z') (early : z'.1 = z.1) (stored : z'.2.stored = z.2.stored) (tags : z'.2.tags = z.2.tags)
  (runs : z'.2.runs = z.2.runs.set c old ++ [new]) (met : z'.2.attemptsSpent = z.2.attemptsSpent + n)
  (pads : z'.2.fast.pads = (new.transcript, π) :: z.2.fast.pads) (marks : z'.2.fast.marks = ((new.party, new.transcript), y) :: z.2.fast.marks)
  (waits : z'.2.fast.waits = (z.2.runs.length, k) :: z.2.fast.waits)
  drawn : z.2.fast.pads.lookup new.transcript = some π ∨ z.2.fast.pads.lookup new.transcript = none ∧ ∑ i ∈ new.transcript.task.signers \ G.corrupt, π i = 0
theorem mem_fast {c ts msg x r} (m : r ∈ (rights g (deed (.fast c ts msg x)) (d, z, u, us)).support) :
    ∃ q ∈ (fixed (ora g) (State.answer realHooks (.fastSign c ts msg x) z.2)).support, r = ((z.2.runs.length, q.1), d, (z.1, q.2), u, us) := by
  rw [rights_calls, show Step.translate true (.fast c ts msg x) d = lateRuns >>= fun n => move (.online (.fastSign c ts msg x)) >>= fun y => pure ((n, y), d) from rfl,
    calls_then _ calls_lateRuns, calls_bind, calls_probed, PMF.mem_support_map_iff] at m
  obtain ⟨r₁, m, rfl⟩ := m
  obtain ⟨r₂, m₂, e⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨q, m₃, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₂
  cases (PMF.mem_support_pure_iff ..).1 e
  exact ⟨q, m₃, rfl⟩
theorem game_fast (hG : G.Ok) (td : Tidy d z) {a : Phase G} {a' : OnlineRun G} {c spent ts msg r₁ pool} (ld : Loaded t i a) (hp : a.result = some (some pool))
    (rooted' : Sessions.Rooted a.transcript.past) (at' : z.2.runs[c]? = some a') (lt : OnBytes.Core.Late r₁ (spend spent a) a') (sg : a.party ∈ a.transcript.task.signers)
    (ne : ts ≠ []) (up : ts.Pairwise (· < ·)) (free : ∀ n ∈ ts, ¬ spent n ∧ pool.image n ≠ none)
    (room : z.2.attemptsSpent + (if a.transcript.task.IsSpender a.party then ts.length else 0) ≤ G.maxAttempts) (x : Vals) :
    ∀ r ∈ (rights g (deed (.fast c ts msg x)) (d, z, u, us)).support, ∃ π old new z', let f : Outgoing G OutputShares := sentW pool.A ts (pool.on ts)
      let y := (f.body (additiveShares a.transcript.task a.party a'.own.2)).sum + π a.party + x
      r.1 = (z.2.runs.length, .sent { sum := f.shown y }) ∧ r.2 = (d, z', u, us) ∧ old.own = a'.own ∧ OnBytes.Core.Late r₁ (spend (fun n => spent n ∨ n ∈ ts) a) old ∧
      new.party = a.party ∧ new.own = a'.own ∧ new.transcript = rooted r₁ ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩ ∧
      Fasted d z z' c old new (fun r _ => shortGv a.transcript.task a.party pool ts (Hop.eval (ora g) (Sessions.answered (.spend pool.key pool.A msg))) r.sum) π y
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
    have := lt.dg; simp only [spend] at this; rw [OnBytes.Core.rooted_cons rooted', ← this]
  let l₀ := z.2.runs.set c { a' with result := some (some left) }
  have len : l₀.length = z.2.runs.length := List.length_set
  let s₁ : State G := { z.2 with attemptsSpent := met, runs := l₀ ++ [y₀] }
  have here : (l₀ ++ [y₀])[z.2.runs.length]? = some y₀ := by rw [← len]; simp
  obtain ⟨ss, rp, sv⟩ := Sessions.serve_eq (ora g) s₁ y₀ (.spend pool.key pool.A msg) nofun
  intro r mr
  obtain ⟨⟨y', s'⟩, d₀, rfl⟩ := mem_fast mr
  have tidy (new : OnlineRun G) (e : s'.runs = l₀ ++ [new]) (st : s'.stored = z.2.stored) (nt : new.transcript.task = a'.transcript.task) (fl : Approvals.Flew y') :
      Tidy d (z.1, s') := by
    obtain ⟨-, j, S, key, n, past, mu, vw, -, en, ss'⟩ := (Approvals.Core.at_brief (ora g) td.ok td.briefs c ts msg x _ d₀).resolve_left fun v => v.1 fl
    have et : a'.transcript = ⟨.batch S key n, past⟩ := by simp only [view, List.getElem?_map, at', Option.map_some, Option.some.injEq, Prod.mk.injEq] at vw; exact vw.2
    refine ⟨td.unnamed, td.rids, td.tables, td.passed, td.tasks, by rw [show (z.1, s').2.stored = _ from st]; exact td.stored,
      by rw [show (z.1, s').2.stored = _ from st]; exact td.honest, fun y my => ?_, td.beyond, en.runs, fun c' => ?_, en.waits⟩
    · rw [show (z.1, s').2.sessions = _ from ss'] at my
      rcases List.mem_cons.1 my with rfl | my
      · exact ⟨S, key, n, ts, true, past, rfl, ne, rfl, by have := ld.2.2.1.after hG; rwa [← ld.2.1, ← task, et] at this⟩
      · exact td.waves y my
    rw [show (z.1, s').2.runs = _ from e]
    refine ⟨fun v => (td.late c').1 (by simp [len] at v; omega), fun x hx => ?_⟩
    by_cases v : c' < z.2.runs.length
    · rw [List.getElem?_append_left (len ▸ v)] at hx
      by_cases v' : c = c'
      · subst v'
        rw [List.getElem?_set_self lt'] at hx; cases hx; exact (td.late c).2 a' at'
      · rw [List.getElem?_set_ne v'] at hx; exact (td.late c').2 x hx
    · rw [List.getElem?_append_right (by omega)] at hx
      cases List.mem_singleton.1 (List.mem_of_getElem? hx)
      rw [(td.late c').1 (by omega)]
      exact ⟨fun nb => (nb (by rw [nt, et]; rfl)).elim, nofun⟩
  have run : State.answer realHooks (.fastSign c ts msg x) z.2 =
      State.fastSettle realHooks z.2.runs.length x (fastSigning a.transcript.task a.party pool ts msg) s₁ := by
    simp only [State.answer, at', hk]
    rw [if_pos ⟨ne, up, fun n mn => by simpa [pool', (free n mn).1] using (free n mn).2, hm.trans_le room, by rw [task, seat]; exact sg⟩,
      ← quick_spend (fun n mn => (free n mn).1) hp, ← task, ← seat]
  rw [run, short_eq, State.fastSettle, show s₁.runs[z.2.runs.length]? = some y₀ from here, Option.elim_some] at d₀
  rw [show (realHooks (G := G)).lift (s₁.serve y₀ (.spend pool.key pool.A msg)) = s₁.serve y₀ (.spend pool.key pool.A msg) from rfl, fixed_bind, sv, PMF.pure_bind] at d₀
  dsimp only at d₀
  rw [State.fastSettle] at d₀
  dsimp only at d₀
  rw [here, Option.elim_some, fixed_map, PMF.mem_support_map_iff] at d₀
  obtain ⟨⟨v, s₂⟩, d₀, e⟩ := d₀
  cases e
  rw [show (realHooks (G := G)).pad = State.padded from rfl, State.padded, if_pos (show (sentW (G := G) pool.A ts (pool.on ts)).holds _ from trivial), fixed_bind,
    PMF.mem_support_bind_iff] at d₀
  obtain ⟨π, dπ, d₀⟩ := d₀
  obtain ⟨rfl, rfl⟩ : v = _ ∧ s₂ = _ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 d₀)
  let f : Outgoing G OutputShares := sentW pool.A ts (pool.on ts)
  let out : Message G := { sum := f.shown ((f.body (additiveShares y₀.transcript.task y₀.party y₀.own.2)).sum + π y₀.party + x) }
  have runs' : (l₀ ++ [y₀]).set z.2.runs.length { y₀ with log := [(f, out)] } = l₀ ++ [{ y₀ with log := [(f, out)] }] := by
    rw [← len, List.set_append_right _ _ le_rfl, Nat.sub_self]; rfl
  refine ⟨π, { a' with result := some (some left) }, { y₀ with log := [(f, out)] }, _, by rw [← task, ← seat], rfl, rfl,
    ⟨lt.seat, lt.dg, lt.own, lt.head, lt.wait, ?_⟩, seat, rfl, dg, tidy _ runs' rfl rfl ⟨_, rfl⟩,
    rfl, rfl, rfl, runs', hm, rfl, by rw [← task, ← seat], rfl, ?_⟩
  · simp only [spend, hp, Option.map_some, Option.join_some, left, pool']
    congr 2; funext n
    by_cases c₁ : spent n <;> by_cases c₂ : n ∈ ts <;> simp [c₁, c₂]
  · show z.2.fast.pads.lookup y₀.transcript = _ ∨ z.2.fast.pads.lookup y₀.transcript = _ ∧ _
    change π ∈ (fixed _ ((z.2.fast.pads.lookup y₀.transcript).elim _ pure)).support at dπ
    rcases e : z.2.fast.pads.lookup y₀.transcript with _ | π' <;> rw [e] at dπ
    · rw [Option.elim_none, fixed_map, PMF.mem_support_map_iff] at dπ
      obtain ⟨T, -, rfl⟩ := dπ
      exact .inr ⟨rfl, padOver_zero ..⟩
    · exact .inl (congrArg some ((PMF.mem_support_pure_iff ..).1 dπ).symm)
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
