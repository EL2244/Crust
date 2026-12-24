import Graupel.Keygen.Program.Statement.Joined
import MoulinUnaided.Witness.EngineGame
import MoulinUnaided.Witness.EnginePlayed
/-! # The premises can be met, the games can be played, a leak breaks Lemma 1, and a true bit needs its test

The chances below are shown to be positive and no more. They are those of one path, on which all random cells hold -1. -/
noncomputable section
namespace Graupel.Keygen.Program.Witness
open Classical Finset Common Whole Layout
open Moulin (Fp)
open Moulin.Engine (Setup Rounds Results Scene scene)
open MoulinUnaided.Engine (Consistent)
open MoulinUnaided.EngineWire (Suite Wider Limits Asker Asks wholeChance)

/-- **Accounts exist** for each session of a whole committee, with any corrupt set below the threshold. -/
def Accounts : Prop := ∀ (G : Setup) (t : Moulin.Engine.Task G), G.Ok → t.Ok → t.new ⊆ t.old →
  ∃ coins a u out, a.t = t ∧ Consistent layout coins a u out
/-- A later protocol that keeps the rows of the last entry. It counts as won if these rows and the adversary's output sum to
all rows of a draw that the ideal engine can make. -/
def noted : Host Held := ⟨Option (Party → Held), Empty, Empty, Unit, Empty.elim, Empty.elim, fun x => x.elim, pure ((), none),
  fun x => x.elim, fun x _ => pure x, fun y s => pure (∃ x ∈ s, ∃ d ∈ Drawn.law.support, ∑ j, x j + y = d.whole)⟩
/-- **Control.** This test can fail. Nobody wins before rows have come, and true rows under a key other than 0 lose once an error
is added to their values. -/
def Refuses : Prop := (∀ y, noted.last y none = pure False) ∧ ∀ x y (d : Whole.Drawn) (e : Whole.Cell → Fp), d.key ≠ 0 → e ≠ 0 →
  ∑ j, x j + y = d.whole + (e, 0) → noted.last y (some x) = pure False
/-- **On ideal channels** a coordinator that relays all messages of N honest parties makes the task that deals nothing pass with
true rows. -/
def Hands : Prop := ∀ T N R n, Sized T N ∅ → 0 < R → N ≤ n → let t : Moulin.Engine.Task (setup T N ∅ R) := ⟨.batch univ 0 0 4⟩
  0 < (((rest noted T N ∅ R).after layout).real (rules T N ∅ R n)).chance fun _ =>
    (fun _ => 0) <$> ofCoins (MoulinUnaided.Engine.Witness.relays (F := (rest noted T N ∅ R).face) t (layout t) 21 ())
/-- The rows in the shares of the outputs that party j holds at the end of its code. -/
def rows {G : Setup} (D : Scene G) (j : Moulin.Engine.Party G) (a : Moulin.Engine.Kept G) : Held :=
  a.out.elim 0 fun out => held (unlisted (out.held.map (D.share j a.σ)))
/-- A relay that also plays the corrupt parties, and puts out the sum of their rows. -/
def relay {T N C R} {Γ : Suite (setup T N C R)} (Φ : Wider Γ) (n : ℕ) (t : Moulin.Engine.Task (setup T N C R)) :
    Asker (rest noted T N C R).face Γ Held := fun x =>
  (fun r => ∑ j, (r.2.1 j).elim 0 (rows (scene (rules T N C R n) x.2 t) j)) <$>
    MoulinUnaided.EngineWire.Played.session Φ t 0 x.2 (rules T N C R n) 21 fun _ => ()
/-- **On real messages** the relay makes a session pass with true rows, under any PRF, hash and encoding. It meets the caps of
OnWire at 22 N + 1 messages and N (21 N + 25) calls of G, once R allows these messages. -/
def Relayed : Prop := ∀ T N C R n (Γ : Suite (setup T N C R)) (Φ : Wider Γ) (L : Limits), Sized T N C → 0 < R → N ≤ n →
  L.first = 0 → 0 < L.tries → let A := relay Φ n ⟨.make 0⟩
  0 < wholeChance Φ (rules T N C R n) L ((rest noted T N C R).after layout) A ∧
    (22 * N + 1 ≤ R → Asks A (22 * N + 1) (N * (21 * N + 25)))

/-- The program with one more round, which opens the first coefficient of ok with no mask. -/
def leak {G : Setup} : Rounds G (Option Results) → Rounds G (Option Results)
  | .done none => .done none
  | .done (some out) => .step false false [out.held.getD (Fintype.equivFin Out (.inl (.inr (.inl 122880)))) 0] fun _ => .done (some out)
  | .step toss say v k => .step toss say v fun h => leak (k h)
def leaky {G : Setup} (t : Moulin.Engine.Task G) : Moulin.Engine.Layout G := { layout t with run := fun c g => leak ((layout t).run c g) }
/-- **Control.** This layout fits as well, and Lemma 1 fails on it. -/
def Leaks : Prop := (∀ (G : Setup) (t : Moulin.Engine.Task G), (leaky t).Fits t) ∧ ¬ GivesOn leaky
/-- **Control.** The test on the candidates is needed. On some values with true products and true openings that pass all other
tests, sk² is 0 and the norm bit is 0. -/
def Untested : Prop := ∃ τ V : ℕ → Fp, τ one = 1 ∧
  (∀ a b, (a / 16384, b / 16384) ∈ pairs → a % 16384 = b % 16384 → τ (prod a b) = τ a * τ b) ∧
  (∀ i f, (shown.map cell ++ forms V order)[i]? = some f → V i = f τ) ∧ Squares V ∧ (∀ n ≠ 10, Passes V n) ∧
  (∀ i < 61440, skSquare V i τ = 0) ∧ secret V 222784 τ = 0
end Graupel.Keygen.Program.Witness
