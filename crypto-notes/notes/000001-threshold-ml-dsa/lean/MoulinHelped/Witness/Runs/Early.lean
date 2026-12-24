import MoulinHelped.Witness.Runs.Pins
import MoulinHelped.Witness.Runs.Spec
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} (g : Oracles) (T : Table G) (δ : Row → ℕ → Pair)

abbrev pin : Mode G (Laws (later G g)) := (at' Task.plan g).pinned T δ

theorem Path.single {x : Move G} {z : Play G} {r : x.Reply} {y : Play G}
    (h : (r, y) ∈ (step Task.plan (at' Task.plan g) x z).support) : Path Task.plan g z [x] y :=
  .cons x z r y [] y h (.nil y)

theorem Path.append {z z' z'' : Play G} {xs ys : List (Move G)} (h : Path Task.plan g z xs z') (h' : Path Task.plan g z' ys z'') :
    Path Task.plan g z (xs ++ ys) z'' := by
  induction h with
  | nil => exact h'
  | cons x z r y xs z' hx _ ih => exact .cons x z r y _ _ hx (ih h')

theorem Path.pinned (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) (hP : Pins) {x : Move G}
    {z : Play G} {r : x.Reply} {y : Play G} (h : step Task.plan (pin g T δ) x z = PMF.pure (r, y)) : Path Task.plan g z [x] y :=
  Path.single g (hP G Task.plan (later G g) false World.ideal 0 T δ x z hδ (by
    change (r, y) ∈ (step Task.plan (pin g T δ) x z).support
    rw [h]; exact (PMF.mem_support_pure_iff _ _).2 rfl))

def fresh (t : Task G) (j : Party G) (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) : PrepRun G :=
  ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [({}, {})], some k, none⟩

theorem start_eq {ρ : Task G → Plan} {U : Above G} (stop : Bool) (aim : Aim G) (n₀ : ℕ) (w : World G) (s : U.σ) (j : Party G)
    (t : Task G) (ht : t.Ok) (hj : j ∈ (t.parties ∪ t.receivers) \ G.corrupt) (hn : w.runs.length < G.maxRuns) (hs : U.takes t j s = true)
    (hc : t.IsLeader j → w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} (hk : (ρ t).party t j = .send {} k) :
    step ρ ((mode' ρ U stop aim n₀).pinned T δ) (.start j t) (w, s) =
      PMF.pure (.sent {}, { w with runs := w.runs ++ [fresh t j k] }, s) := by
  simp only [step, answer, Mode.pinned, mode', StateT.run_bind]
  rw [show (StateT.run (fun s => pure (U.takes t j s, s) : Laws U Bool) s) = pure (U.takes t j s, s) from rfl, pure_bind]
  dsimp only
  rw [if_pos ⟨ht, hj, hn, hs, hc⟩, hk]
  simp only [World.settle, Run.send, StateT.run_pure, pmf_pure_eq, PMF.pure_map]
  congr
  simp [fresh, List.set_append_right]

def _root_.MoulinHelped.World.noted (w : World G) (d : Transcript G) (T : Table G) : World G := match d.sid with
  | some I => if (w.tables.lookup I).isSome then w else { w with tables := (I, T) :: w.tables }
  | none => w
def heard (a : PrepRun G) (r : Broadcast G) (p : Private G) (v : ℕ → Pair) : PrepRun G :=
  { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none, own := (⟨if a.transcript.past.length = 0 then fun j =>
      if j ∈ G.corrupt ∨ a.transcript.task matches .keygen _ ∨ j ∈ a.transcript.task.receivers ∨ a.party ∈ a.transcript.task.receivers then p.named j else none
      else a.own.1.named, a.transcript.task.receives a.transcript.past.length a.own.1.received p.received, ∅⟩, v) }
def dithAfter (a : PrepRun G) : ℕ → Pair :=
  if a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0 then δ a.transcript.task.roundingRow else a.own.2

theorem reply_eq {ρ : Task G → Plan} {U : Above G} (stop : Bool) (aim : Aim G) (n₀ : ℕ) (w : World G) (s : U.σ) (c : ℕ)
    (r : Broadcast G) (p : Private G) (a : PrepRun G) (hc : w.runs[c]? = some a) {k : PreCommit G (PrepResult G)}
    (hk : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some (.inr k))
    (hn : a.transcript.past.length = 0 → r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length) :
    step ρ ((mode' ρ U stop aim n₀).pinned T δ) (.reply c r p) (w, s) = PMF.map (fun r => (r.1.1, r.1.2, r.2))
      (((w.noted ⟨a.transcript.task, r :: a.transcript.past⟩ T).settle ((mode' ρ U stop aim n₀).pinned T δ) c (heard a r p (dithAfter δ a)) k).run s) := by
  simp only [step, answer, hc, hk]
  have hq : ¬ (a.transcript.past.length = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length)) :=
    fun h => h.2 (hn h.1)
  rw [if_neg hq]
  dsimp only
  unfold World.noted
  rcases hd : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
  · dsimp only
    simp only [dithAfter, heard, Mode.pinned, pure_bind]
    split_ifs <;> rfl
  · dsimp only
    split
    · simp only [dithAfter, heard, Mode.pinned, pure_bind]
      split_ifs <;> rfl
    · simp only [dithAfter, heard, Mode.pinned, pure_bind, map_pure]
      split_ifs <;> rfl

def bodyIn (w : World G) (c : ℕ) (a : PrepRun G) (m : Outgoing G (PartyState G)) : Message G := m.body ({ w with runs := w.runs.set c a }.own a)

theorem settle_fly {U : Above G} (μ : Mode G (Laws U)) (w : World G) (c : ℕ) (a : PrepRun G) (m : Outgoing G (PartyState G))
    (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (st : U.σ) :
    (w.settle μ c a (.send m k)).run st = PMF.pure ((.sent (bodyIn w c a m), { w with
      runs := w.runs.set c (a.send m (bodyIn w c a m) k w.tags).1, tags := (a.send m (bodyIn w c a m) k w.tags).2 }), st) := rfl
end MoulinHelped.Witness
