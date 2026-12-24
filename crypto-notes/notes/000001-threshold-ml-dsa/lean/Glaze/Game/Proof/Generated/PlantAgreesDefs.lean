import Glaze.Game.Proof.Generated.PlantPlan
import Glaze.Game.Proof.Pool.Flat
import Common.Tools.Same
/-! # Calls in order: the machine with a flag, and the invariant

The machine `plain` is level 1 without its two repeated reads. It stops where they would draw. The host `watch` runs it and raises a flag
when the tables are no longer `Sound`. While the flag is down and at most `R` views have a number, `Good` holds between moves. -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ}

/-! ## Rules for results on all paths -/
section
variable {Q Q' α β σ : Type} {V : Q → Type} {V' : Q' → Type} {P P' : α → Prop} {S : β → Prop}
theorem lv_bind {c : Prog Q V α} {f : α → Prog Q V β} (h : Leaves P c) (hf : ∀ a, P a → Leaves S (f a)) : Leaves S (c >>= f) := by
  induction c with
  | ret a => exact hf a h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem lv_all (c : Prog Q V α) (h : ∀ a, P a) : Leaves P c := by
  induction c with
  | ret a => exact h a
  | draw p k ih => exact ih
  | ask x k ih => exact ih
theorem lv_seq (c : Prog Q V α) {f : α → Prog Q V β} (hf : ∀ a, Leaves S (f a)) : Leaves S (c >>= f) :=
  lv_bind (lv_all (P := fun _ => True) c fun _ => trivial) fun a _ => hf a
theorem lv_map {c : Prog Q V α} {f : α → β} (h : Leaves (fun a => S (f a)) c) : Leaves S (f <$> c) := lv_bind h fun _ a => a
theorem lv_mono {c : Prog Q V α} (h : Leaves P c) (i : ∀ a, P a → P' a) : Leaves P' c := by
  have := lv_bind (f := pure) (S := P') h i; rwa [bind_pure] at this
theorem lv_and {c : Prog Q V α} (h : Leaves P c) (h' : Leaves P' c) : Leaves (fun a => P a ∧ P' a) c := by
  induction c with
  | ret a => exact ⟨h, h'⟩
  | draw p k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)
theorem lv_pure {a : α} (h : P a) : Leaves P (pure a : Prog Q V α) := h
theorem lv_ite {c : Prop} [Decidable c] {a b : Prog Q V α} (ha : c → Leaves P a) (hb : ¬ c → Leaves P b) :
    Leaves P (if c then a else b) := by split; exacts [ha ‹_›, hb ‹_›]
theorem lv_via {c : Prog Q V α} (h : Leaves P c) (g : (x : Q) → Prog Q' V' (V x)) : Leaves P (c.via g) := by
  induction c with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact lv_seq (g x) fun r => ih r (h r)
theorem lv_serve {c : Prog Q V α} (h : Leaves P c) (g : (x : Q) → σ → Prog Q' V' (V x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (c.serve g s) := by
  induction c generalizing s with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact lv_seq (g x s) fun r => ih r.1 (h r.1) r.2
/-- What each answer keeps holds after the run. -/
theorem lv_keeps {I : σ → Prop} {g : (x : Q) → σ → Prog Q' V' (V x × σ)} (hg : ∀ x s, I s → Leaves (fun r => I r.2) (g x s))
    (c : Prog Q V α) {s : σ} (h : I s) : Leaves (fun r => I r.2) (c.serve g s) := by
  induction c generalizing s with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b h
  | ask x k ih => exact lv_bind (hg x s h) fun r hr => ih r.1 hr
end

variable (test : Pair → Prop) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr R₀ : ℕ) (X : Fin R → Full Γ)

/-! ## The machine without repeated reads -/
/-- The table holds salt and matrix of the coins that were fixed for the view. -/
def Found (m : Mach Γ R) (v : Entries Γ.ρ) (y : Dig × Rho × Mat) : Prop :=
  m.table (.salt v (m.coins v)) = some (y.1, y.2.1) ∧ m.table (.matrix y.2.1) = some y.2.2
def reply : (y : Inner Γ) → Mach Γ R → OnHash Γ (y.Ans × Mach Γ R)
  | .act i run (.commit t salt A), m => byCode test C 1 i run (t.step 1) (.commit t salt A)
      (if h : ∃ rho, Found m (t.step 1) (salt, rho, A) then { m with seed := update m.seed (t.step 1) (salt, h.choose, A) } else m.halt True)
  | y, m => answer test C 1 X y m
def plain (y : Inner Γ) (m : Mach Γ R) : OnHash Γ (y.Ans × Mach Γ R) :=
  (fun r => (r.1, r.2.after y r.1)) <$> reply test C X y ((m.halt (¬ m.Allows C n Qr R₀ y)).before C y)
/-- The call comes in order, and the two reads at a commitment are repeats. -/
def Fits (m : Mach Γ R) (y : Inner Γ) : Prop := m.Allows C n Qr R₀ y ∧
  ∀ i run t salt A, y = .act i run (.commit t salt A) → ∃ rho, Found m (t.step 1) (salt, rho, A)

/-- The digest that the table holds at a point. -/
def digestAt (T : (z : Ora₅ Γ.ρ) → Option z.Ans) : Ora₅ Γ.ρ → Option Dig
  | .coin l c => T (.coin l c) | .digest v U s => T (.digest v U s) | .commit l t x s => T (.commit l t x s) | _ => none
/-- No two digests meet, no corrupt commitment got a preimage late, and no party sent one digest of a coin in two runs. -/
structure Sound (m : Mach Γ R) : Prop where
  apart : ∀ z z' d, digestAt m.table z = some d → digestAt m.table z' = some d → z = z'
  coins : ∀ v l c, m.number v ≠ none → m.opened v l = none → m.table (.coin l c) = some (v l).digest → c = m.coins v l
  sums : ∀ v e (p : Party Γ.ρ → Part × B32), m.echo v = some e →
    (∀ l ∈ C, m.table (.commit l (e.1.take 4) (p l).1 (p l).2) = some (Trail.step e.1 5 l).digest) → e.2 = ∑ l ∈ C, trim Γ.ρ (p l).1
  runs : ∀ i run run' d, m.sent (i, run) = some d → m.sent (i, run') = some d → run = run'
def watch (y : Inner Γ) (u : Mach Γ R × Prop) : OnHash Γ (y.Ans × Mach Γ R × Prop) :=
  (fun r => (r.1, r.2, u.2 ∨ ¬ (r.2.stop ∨ Sound C r.2))) <$> plain test C n Qr R₀ X y u.1

/-! ## What a call in order does -/
/-- The table has grown, and signatures, notes and the set of loaded keys are as before. -/
def Frame (m m' : Mach Γ R) : Prop := (∀ z a, m.table z = some a → m'.table z = some a) ∧
  ∃ T b s k, b.signed = m.board.signed ∧ (∀ i x, k i x = none ↔ m.keys i x = none) ∧
    m' = { m with table := T, board := b, secrets := s, keys := k }
/-- The same with the table as before. -/
def Still (m m' : Mach Γ R) : Prop := Frame m m' ∧ m'.table = m.table
def signing (m : Mach Γ R) (i : Party Γ.ρ) (x : Item Γ.ρ) : Mach Γ R :=
  { m with board := { m.board with signed := update m.board.signed i (insert x (m.board.signed i)) } }
/-- `numbering` at level 1. -/
def numberAt (v : Entries Γ.ρ) (m : Mach Γ R) : Mach Γ R :=
  if h : (∀ l ∉ C, m.opened v l ≠ none) ∧ m.number v = none ∧ m.count < R then
    { m with
      count := m.count + 1, number := update m.number v (some ⟨m.count, h.2.2⟩)
      coins := update m.coins v fun l => (m.opened v l).elim ((anyOf fun c => m.table (.coin l c) = some (v l).digest).getD 0) (·.1) }
  else m
def Effect : (y : Inner Γ) → Mach Γ R → y.Ans → Mach Γ R → Prop
  | .ora z, m, a, m' => Frame m m' ∧ m'.table z = some a
  | .act _ _ (.ora z), m, a, m' => Frame m m' ∧ m'.table z = some a
  | .ask (some i) (.sign x), m, _, m' => m' = signing m i x
  | .act i _ (.sign x), m, _, m' => m' = signing m i x
  | .act _ _ (.check l x), m, a, m' => m' = m ∧ (a ↔ x ∈ m.board.signed l)
  | .act i run .toss, m, d, m' => ∃ m₁, Frame m m₁ ∧ m' = m₁.after (.act i run .toss) d
  | .act i run (.deal v), m, a, m' => ∃ m₁, Still m m₁ ∧ m' = m₁.after (.act i run (.deal v)) a
  | .act i run (.digests v), m, d, m' => ∃ m₁, Frame m m₁ ∧ m' = m₁.after (.act i run (.digests v)) d ∧
      ∀ d' ∈ d, ∀ U : PieceSet Γ.ρ, i ∉ U.1 → ∃ x, (m₁.secrets (i, run)).seeds U = some x ∧ m₁.table (.digest v U x) = some (d' U)
  | .act i _ (.coin v), m, c, m' => ∃ s, m' = numberAt C v { m with opened := update m.opened v (update (m.opened v) i (some (c, s))) }
  | .act i run (.commit t salt A), m, d, m' => ∃ rho m₁, Found m (t.step 1) (salt, rho, A) ∧
      Frame { m with seed := update m.seed (t.step 1) (salt, rho, A) } m₁ ∧ m' = m₁.after (.act i run (.commit t salt A)) d
  | .act i run (.open t), m, a, m' => m' = (m.before C (.act i run (.open t))).after (.act i run (.open t)) a
  | .act i run (.test x), m, a, m' => m' = m.after (.act i run (.test x)) a
  | .act i _ (.load x), m, _, m' =>
      ∃ z, m' = { m with keys := update m.keys i (update (m.keys i) x (some z)), loaded := insert (i, x) m.loaded }
  | .act i run (.session x y), m, o, m' => ∃ m₁, Still m m₁ ∧ m' = m₁.after (.act i run (.session x y)) o
  | _, m, _, m' => Still m m'

/-! ## The invariant -/
/-- The party has a run on the view, which has ended or holds the messages of `k` steps. -/
def Reached (owner : Entries Γ.ρ × Party Γ.ρ → Option ℕ) (st : Party Γ.ρ → ℕ → Option (Run Γ.ρ)) (v : Entries Γ.ρ) (l : Party Γ.ρ) (k : ℕ) : Prop :=
  ∃ run, owner (v, l) = some run ∧ ∀ r ∈ st l run, k ≤ r.trail.length
/-- Each message of the view was signed by its sender on the messages before it. -/
def Endorsed (signed : Party Γ.ρ → Set (Item Γ.ρ)) (t : Trail Γ.ρ) : Prop :=
  ∀ s < t.length, ∀ l, .inl (t.take s, t.step (s + 1) l) ∈ signed l
def Seeded (m : Mach Γ R) (v : Entries Γ.ρ) : Prop := m.number v ≠ none ∧ Found m v (m.seed v)
variable {test} in
/-- The parties that opened their coins, with the views. -/
def opening (w : Log (scheme₅ Γ test)) : List (Party Γ.ρ × Entries Γ.ρ) := w.events.filterMap fun
  | .step i _ _ (.signed (.inl (t, _))) _ => if t.length = 3 then some (i, t.step 1) else none | _ => none
def isMessage : Event (scheme₃ Γ) → Bool | .step _ _ (.inr _) _ _ => true | _ => false
variable {test} in
def isStart (i : Party Γ.ρ) : Event (scheme₅ Γ test) → Bool | .step l _ (.inl (.keygen ..)) _ _ => l = i | _ => false
variable {test} in
structure Good (w : Log (scheme₅ Γ test)) (st : Party Γ.ρ → ℕ → Option (Run Γ.ρ)) (m : Mach Γ R) : Prop where
  corrupt : ∀ i, w.Corrupt i ↔ i ∈ C
  tosses : ∀ i, m.tosses i ≤ w.events.countP (isStart i)
  started : ∀ i run, m.sent (i, run) ≠ none → ∃ t, w.Started i run t
  owner : ∀ v l run, m.owner (v, l) = some run → m.sent (l, run) = some (v l).digest ∧ ∀ r ∈ st l run, r.trail ≠ []
  first : ∀ i run, ∀ r ∈ st i run, r.trail = [] → m.sent (i, run) = some r.own.digest
  owned : ∀ i run, ∀ r ∈ st i run, r.trail ≠ [] → m.owner (r.trail.step 1, i) = some run
  endorsed : ∀ i run, ∀ r ∈ st i run, Endorsed m.board.signed r.trail
  dealt : ∀ i run, ∀ r ∈ st i run, r.dealt → r.trail.length = 1
  ident : ∀ i run, ∀ r ∈ st i run, ∀ x ∈ r.ident, x.first = r.trail.step 1 ∧ r.trail.length = 7
  said : ∀ l ∉ C, ∀ t b, .inl (t, b) ∈ m.board.signed l → t ≠ [] → Reached m.owner st (Trail.step t 1) l t.length
  once : ∀ l ∉ C, ∀ t b t' b', .inl (t, b) ∈ m.board.signed l → .inl (t', b') ∈ m.board.signed l → t.length = 5 → t'.length = 5 →
    Trail.step t 1 = Trail.step t' 1 → t = t'
  said₂ : ∀ l ∉ C, ∀ t b, .inl (t, b) ∈ m.board.signed l → t.length = 2 → ∃ s, m.got (Trail.step t 1, l) = some s ∧
    ∀ U : PieceSet Γ.ρ, l ∉ U.1 → ∃ x, s U = some x ∧ m.table (.digest (Trail.step t 1) U x) = some (b.digests U)
  said₃ : ∀ l ∉ C, ∀ t b, .inl (t, b) ∈ m.board.signed l → t.length = 3 → ∃ s, m.opened (Trail.step t 1) l = some (b.bytes, s)
  said₄ : ∀ l ∉ C, ∀ t b, .inl (t, b) ∈ m.board.signed l → t.length = 4 → m.made (Trail.step t 1, l) = some (t, b.digest)
  said₆ : ∀ l ∉ C, ∀ t b, .inl (t, b) ∈ m.board.signed l → t.length = 6 → m.shown (Trail.step t 1, l) = some b.part
  ids : ∀ l ∉ C, ∀ x, .inr x ∈ m.board.signed l → m.Settled C x ∧ Seeded m x.first ∧ (l, x) ∈ m.passed
  got : ∀ v l, m.got (v, l) ≠ none → Reached m.owner st v l 2
  opened : ∀ v l, m.opened v l ≠ none → l ∉ C ∧ Reached m.owner st v l 3 ∧ (l, v) ∈ opening w
  made : ∀ v l t d, m.made (v, l) = some (t, d) → Reached m.owner st v l 4 ∧ Seeded m v ∧ ∀ l', (t.step 4 l').bytes = m.coins v l'
  shown : ∀ v l, m.shown (v, l) ≠ none → Reached m.owner st v l 6 ∧ m.echo v ≠ none
  keys : ∀ l x, m.keys l x ≠ none → Reached m.owner st x.first l 8
  number : ∀ v, m.number v ≠ none → ∀ l ∉ C, ∃ s, m.opened v l = some (m.coins v l, s)
  count : ∃ s : Finset (Entries Γ.ρ), m.count ≤ #s ∧ ∀ v ∈ s, m.number v ≠ none
  full : ∀ v, ∀ i ∉ C, (∀ l ∉ C, m.opened v l ≠ none) → m.number v ≠ none
  echo : ∀ v e, m.echo v = some e → e.1.length = 5 ∧ Trail.step e.1 1 = v ∧ ∀ l ∉ C, ∃ b, .inl (e.1, b) ∈ m.board.signed l
  logs : ∀ x, (under x w).events = (m.logs x).filter isMessage
  approved : ∀ x i run t, (m.log x).Started i run t → ∃ q, t = .sign (plainRequest q) ∧ w.Started i run (.sign q)
/-- No call came out of order, and the tables are sound. -/
def Ok (m : Mach Γ R) : Prop := ¬ m.stop ∧ Sound C m
variable {test} in
/-- More than `R` views have a number, or all is in order. -/
def Kept (g : Top Γ test) (m : Mach Γ R) : Prop := R < #(numbered g.1) ∨ Ok C m ∧ Good C g.1 g.2 m
/-- Unless the flag goes up, result and machine meet `Post`. -/
def Runs {α : Type} (p : Prog (Inner Γ) Inner.Ans α) (m : Mach Γ R) (Post : α → Mach Γ R → Prop) : Prop :=
  Leaves (fun r => r.2.2 ∨ Post r.1 r.2.1) (p.serve (watch test C n Qr R₀ X) (m, False))

/-! ## The parts of the proof -/
/-- The caller with its last state. -/
def whole (A : Adversary (scheme₅ Γ test) (Result Γ)) : Prog (Inner Γ) Inner.Ans (Result Γ × Top Γ test) :=
  (A ((), fun i => if i ∈ C then some (fun _ => (none, {}), fun _ => none) else none)).serve (ruling test C n Qr R₀)
    (⟨(), C.toList.map .corrupt⟩, fun _ _ => none)
variable {test} in
/-- The verdict of the game, but for the signature. -/
def Wins (f : Result Γ) (g : Top Γ test) (m : Mach Γ R) : Prop := m.board.Certified f.1 ∧ #(numbered g.1) ≤ R ∧
  ∀ i run r, g.1.Started i run (.sign r) → (plainRequest r).share = holding f.1.k → r.msg ≠ f.2.1
abbrev valid (f : Result Γ) : OnHash Γ Prop := accepts (world₃ Γ).hash 55 f.1.k.pk f.2.1 f.2.2
/-- A call in order has its effect, and any other call stops the machine. -/
def Effects : Prop := ∀ (y : Inner Γ) (m : Mach Γ R),
  (¬ m.stop → Fits C n Qr R₀ m y → Leaves (fun r => ¬ r.2.stop ∧ Effect C y m r.1 r.2) (plain test C n Qr R₀ X y m)) ∧
  (m.stop ∨ ¬ Fits C n Qr R₀ m y → Leaves (fun r => r.2.stop) (plain test C n Qr R₀ X y m))
/-- The game is the caller over the machine. -/
def Rewritten : Prop := ∀ A, (aside Ora₅.law ((model₅ Γ test True R₀ n.Qa n.Qs Qr).game C (forged R) A)).Same do
  let r ← (whole test C n Qr R₀ A).serve (plain test C n Qr R₀ X) {}
  pure ((← valid r.1.1) ∧ Wins r.1.1 r.1.2 r.2)
/-- The flag is seldom up. -/
def Seldom : Prop := ∀ {α σ : Type} (D : Prog (Inner Γ) Inner.Ans α) (Q : ℕ) (h : (z : Hash₃ Γ) → σ → PMF (Hashes₃ Γ z × σ)) (s : σ),
  Hybrid.Paid cost D Q → mean (lawWith h (D.serve (watch test C n Qr R₀ X) ({}, False)) s) (fun r => ind r.1.2.2) ≤
    Q * (R₀ / 2 ^ 256 + 2 * Q / 2 ^ 512)
/-- Each move keeps the invariant. -/
def Keeps : Prop := ∀ x (g : Top Γ test) (m : Mach Γ R), Kept C g m → Runs test C n Qr R₀ X (ruling test C n Qr R₀ x g) m fun r m' => Kept C r.2 m'

end Glaze.Game.Generated.Plant.Order
