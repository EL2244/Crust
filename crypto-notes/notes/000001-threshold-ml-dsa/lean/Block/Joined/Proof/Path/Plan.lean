import Block.Engine.Proof.Witness.EnterRound
import Block.Joined.Witness.Told
/-! # A relay for a session that follows others, and the trace of its moves -/
open _root_.Common Common.Coin MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine.Witness
open Classical Finset Enter
variable {G : Setup} {F : Face G} {α β : Type}

/-- The starts and the `n` rounds of a session whose runs have the numbers from `o`. The relay passes all messages on. -/
def roundsAt (o : ℕ) (t : Task G) (L : Layout G) (n : ℕ) : Relay F (Party G → Seen G) := do
  let l := t.old.sort (· ≤ ·) ++ (t.new \ t.old).sort (· ≤ ·)
  let first ← roll l none fun _ j => Coin.call (Move.start j t)
  (List.range n).foldlM (init := first) fun r _ =>
    let m (j : Party G) : Body G := (r j).elim {} (·.1)
    let b : Common G := ⟨common t L m, fun i => if i ∈ l then .inl (o + l.idxOf i) else .inr 0, fun _ => [], 0⟩
    roll l none fun c j => Coin.call (Move.reply (o + c) b (held t L m j) 0)
structure Used (w : World G) (ts : Set (Task G)) (k : ℕ) : Prop where
  runs : ∀ a ∈ w.runs, a.dg.1 ∈ ts
  fours : ∀ x ∈ w.fours, x.1.1 ∈ ts
  passed : ∀ c ∈ w.passed, c < w.runs.length
  leads : w.runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) ≤ k
structure Tosses (H : Bytes → Out) (U : Upper F) (base : U.σ → Tossed G) (coins : U.σ → Tossed G → U.σ) : Prop where
  set : ∀ w c, base (coins w c) = c ∧ ∀ c', coins (coins w c) c' = coins w c'
  toss : ∀ ρ v w, distM H ((F.box none (.toss ρ v)).serve U.answer w) = if (base w).length < G.R then
    (Common.unif Coin).map fun g => (some g, coins w ((ρ, v, g) :: base w)) else .pure (none, w)
/-- What a start or a reply of this relay does to the list of runs. -/
def Step (o : ℕ) (t : Task G) : Move F → World G → World G → Prop
  | .start j t', w, w' => t' = t ∧ ∃ i b, w.runs.length = o + i ∧ (seats t)[i]? = some j ∧ w'.runs = w.runs ++ [b] ∧ b.dg.2 = []
  | .reply c .., w, w' => ∃ i a b, c = o + i ∧ w.runs[c]? = some a ∧ (seats t)[i]? = some a.party ∧ a.dg.1 = t ∧
      w'.runs = w.runs.set c b ∧ b.dg.2 ≠ []
  | _, _, _ => False
variable (H : Bytes → Out) (U : Upper F) (base : U.σ → Tossed G) (coins : U.σ → Tossed G → U.σ) (ρ : Rules G) (s : Crs G)
  (ok : Move F → World G → World G → Prop)
/-- A path of the relay, move by move. -/
inductive Trace : Relay F α → World G × Tossed G → α → World G × Tossed G → Prop
  | ret (a st) : Trace (.ret a) st a st
  | ask {x k st y st' a st''} : ok x st.1 st'.1 → Can H U base coins ρ s (Coin.call x) st y st' → Trace (k y) st' a st'' →
      Trace (.ask x k) st a st''
variable {H U base coins ρ s ok}
theorem Trace.bind {p : Relay F α} {f : α → Relay F β} {st a st' b st''} (h : Trace H U base coins ρ s ok p st a st')
    (h' : Trace H U base coins ρ s ok (f a) st' b st'') : Trace H U base coins ρ s ok (p >>= f) st b st'' := by
  induction h with
  | ret => exact h'
  | ask h1 h2 _ ih => exact .ask h1 h2 (ih h')
theorem Trace.call {x : Move F} {st y st'} (h : ok x st.1 st'.1) (h' : Can H U base coins ρ s (Coin.call x) st y st') :
    Trace H U base coins ρ s ok (Coin.call x) st y st' := .ask h h' (.ret ..)
/-- An honest run is a trace up to the final call, which then enters what the parties hold. In a session that deals nothing, the replies
of the first run and the value of toss 1 tell the public values. -/
def EntersAt : Prop := ∀ (G : Setup) (F : Face G) H (U : Upper F) base coins (ρ : Rules G) (s : Crs G) (t : Task G) n g k
  (a : Party G → Kept G) out (w₀ : World G) ts κ, G.Ok → t.Ok → Used w₀ ts κ → t ∉ ts → (t.to.isSome → κ < G.R) →
  w₀.runs.length + #(t.old ∪ t.new) ≤ ρ.nb → Disjoint (t.old ∪ t.new) G.C →
  Tosses H U base coins → (ρ.lay t).Fits t → Plain t (ρ.lay t) n → let D := scene ρ s t; let o := w₀.runs.length
  k ∈ (honestRun D g fun j => do D.party j (← drawn j D.L.block)).support → (∀ j ∈ t.old ∪ t.new, k j = some (a j)) →
  (∀ j ∈ t.old, (a j).out = some out) → ∃ e l w y b, Holds D a out e ∧ List.length l ≤ (if t.to.isSome then 1 else 0) ∧
    Used { w with passed := o :: w.passed } (insert t ts) (κ + if t.to.isSome then 1 else 0) ∧ w.runs.length = o + #(t.old ∪ t.new) ∧
    Trace H U base coins ρ s (Step o t) (roundsAt o t (ρ.lay t) (n + 7)) (w₀, []) y (w, l) ∧ w.runs[o]? = some b ∧ b.dg.1 = t ∧
    (t.to = none → w.Tagged .one b.dg.rid ∧ toldBy (ρ.lay t) (w.coin .one b.dg.rid).1.2 b.dg.2 = some e.told) ∧
    ∀ v z r z', (some r, z') ∈ (distM H (U.enter v e z)).support →
      ((some r, { w with passed := o :: w.passed }), z') ∈ (mid H U (answer ρ s (real ρ s) (.pass o v) w) z).support
end MoulinBlock.Engine.Witness
