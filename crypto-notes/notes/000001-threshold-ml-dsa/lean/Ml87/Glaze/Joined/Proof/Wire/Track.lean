import Ml87.Glaze.Joined.Proof.Wire.Shift
-- A copy of `Glaze.Joined.Proof.Wire.Track` at the constants of ML-DSA-87.
/-! # The public record follows the runs -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Wire
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin.Engine (World Crs)
open MoulinUnaided.EngineWire (Suite)
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {Φ : Suite (setup Γ C)}
abbrev Channel (Γ : Setting) (C : Finset (Party Γ.ρ)) := MoulinUnaided.EngineWire.Desk (setup Γ C)
def Alive (a : Lane (setup Γ C)) : Prop := a.wait ≠ none ∨ a.kept ≠ none
/-- What the channel code keeps of nonces and listed values. -/
structure Noted (D : Channel Γ C) (w : World (setup Γ C)) : Prop where
  nonces : ∀ c ns, D.nonces c = some ns → (∃ a, w.runs[c]? = some a ∧ ns a.party = .inl c) ∧ ∀ j k, ns j = .inl k → k < w.runs.length
  begun : ∀ (c : ℕ) a, w.runs[c]? = some a → a.dg.2 ≠ [] → D.nonces c ≠ none
  listed : ∀ (c : ℕ) a k, w.runs[c]? = some a → a.dg.2 ≠ [] → a.wait = some (none, k) → D.listed c = []
/-- The record has the party and task of each run, and the digest of each run that lives. -/
structure Tracks (z : Record Φ) (D : Channel Γ C) (w : World (setup Γ C)) : Prop where
  length : z.runs.length = w.runs.length
  same : ∀ (c : ℕ) a y, w.runs[c]? = some a → z.runs[c]? = some y → y.1 = a.party ∧ y.2.1 = a.dg.1 ∧ (Alive a → y.2 = a.dg) ∧ (past y.2 = 7 → a.kept ≠ none) ∧ past y.2 ≤ past a.dg
  nonces : ∀ c ns, D.nonces c = some ns → z.nonces c = ns
/-- The reply as it enters the digest. -/
def entering (ns : Party Γ.ρ → ℕ ⊕ ℕ) (a : Lane (setup Γ C)) (x : Moulin.Engine.Common (setup Γ C)) : Moulin.Engine.Common (setup Γ C) :=
  { x with nonces := if a.dg.2 = [] then ns else x.nonces, handle := 0 }
variable (r : ℕ) (s : Crs (setup Γ C))
/-- What a move does to the channel code and the runs, on real messages and through the compiler alike. -/
def Did : (x : Act Φ) → x.Reply → Channel Γ C → World (setup Γ C) → Channel Γ C → World (setup Γ C) → Prop
  | .start j t, y, D, w, D', w' => Shift r s none w w' ∧ D'.nonces = D.nonces ∧ if y then ∃ b, w'.runs = w.runs ++ [b] ∧ b.party = j ∧ b.dg = (t, []) ∧ b.kept = none else w'.runs = w.runs
  | .begin c ns, y, D, w, D', w' => Shift r s none w w' ∧ w'.runs = w.runs ∧ D'.nonces = if y.isSome then update D.nonces c (some ns) else D.nonces
  | .reply c x _ _, y, D, w, D', w' => Shift r s (some c) w w' ∧ w'.runs.length = w.runs.length ∧ D'.nonces = D.nonces ∧ ∀ a, w.runs[c]? = some a → ∃ b, w'.runs[c]? = some b ∧
      (y = none → b = a ∨ ¬ Alive b) ∧ (y ≠ none → a.wait ≠ none ∧ Alive b ∧ ∃ ns, D.nonces c = some ns ∧ b.dg = (a.dg.1, entering ns a x :: a.dg.2)) ∧
      (x.aux a.party = [] → a.wait ≠ none → past a.dg ∈ Set.Icc 0 2 → b.dg = (a.dg.1, { x with handle := 0 } :: a.dg.2) ∧ (past a.dg ≤ 1 → b.wait ≠ none) ∧
        (past a.dg = 1 → ∀ σ, Stands (rules r) s σ a → y.map (·.body.vals) = some ((linking a.dg x.body.vals).map (portion a.dg.1 a.party σ))))
  | .pass .., _, D, w, D', w' | .G _, _, D, w, D', w' | .key .., _, D, w, D', w' => Shift r s none w w' ∧ w'.runs = w.runs ∧ D'.nonces = D.nonces
/-- What both kinds of game keep of runs and channel code. -/
structure Sound (D : Channel Γ C) (w : World (setup Γ C)) : Prop where
  (orderly : Orderly (rules r) s w) (timed : ∀ a ∈ w.runs, Timed a) (noted : Noted D w)
/-- A task with no dealing. -/
def Act.Batch : Act Φ → Prop | .start _ t => t.to = none | _ => True

/-! ## What each kind of game owes -/
/-- The runs on real messages, as a world with no log. -/
def sheet (h : MoulinUnaided.EngineWire.Parties (setup Γ C)) : World (setup Γ C) := ⟨h.runs, [], [], []⟩
/-- The session passed, and it is closed (`b`) or it is not. -/
def Act.Passed (b : Bool) : (x : Act Φ) → x.Reply → World (setup Γ C) → Prop
  | .pass c _, y, w => y.isSome ∧ ∃ a, w.runs[c]? = some a ∧ a.kept ≠ none ∧ (Shut w a ↔ b) | _, _, _ => False
def Act.Passes : (x : Act Φ) → x.Reply → Prop | .pass .., y => y.isSome | _, _ => False
/-- A move on real messages. Only a pass reads or changes the state above, and it enters the outputs of an ended run. -/
def Plays (Φ : Suite (setup Γ C)) : Prop := ∀ {L L' : Type} (enter : _ → L → PMF L) (enter' : _ → L' → PMF L') (V : L → L' → Prop) (x : Act Φ) (u : Lines Φ) (l : L) (l' : L'),
  x.Batch → Sound r s u.1 (sheet u.2.1) → V l l' →
  (∀ c tags, x = .pass c tags → ∀ a e, u.2.1.runs[c]? = some a → Shut (sheet u.2.1) a → (sheet u.2.1).entry (rules r) s a = some e → Tied V (enter e l) (enter' e l')) →
  Tied (fun b b' => b.1 = b'.1 ∧ b.2.1 = b'.2.1 ∧ Did r s x b.1 u.1 (sheet u.2.1) b.2.1.1 (sheet b.2.1.2.1) ∧ Sound r s b.2.1.1 (sheet b.2.1.2.1) ∧
    (V b.2.2 b'.2.2 ∧ (x.Passes b.1 → x.Passed true b.1 (sheet u.2.1)) ∨ x.Passed false b.1 (sheet u.2.1))) (playing r s enter x u l) (playing r s enter' x u l')
/-- The compiler marks the last echo of a run only after toss 3. -/
def Counts (n : ℕ → Option ℕ) (w : World (setup Γ C)) : Prop := ∀ (c : ℕ) a, w.runs[c]? = some a → a.wait ≠ none → (past a.dg < 5 → n c = none) ∧ (past a.dg = 5 → n c = some 1)
/-- A move through the compiler. Only a pass reads or changes the late session, and only at the gate. -/
def Nets (Φ : Suite (setup Γ C)) : Prop := ∀ (S : Crs (Names Γ C)) π f f' (V : Pools Γ → Pools Γ → Prop) (x : Act Φ) (u : Links Φ) (l l' : Pools Γ), let s := shown S
  x.Batch → Sound r s u.1.1 u.2.2 → Counts u.1.2.1 u.2.2 → V l l' →
  (∀ c tags, x = .pass c tags → ∀ a κ out, Gate u.2.2 c a → a.kept = some κ → κ.out = some out →
    Tied V (f (u.2.2.past (rules r) s a κ) (a.hid (rules r) s κ) out l) (f' (u.2.2.past (rules r) s a κ) (a.hid (rules r) s κ) out l')) →
  Tied (fun b b' => b.1 = b'.1 ∧ b.2.1 = b'.2.1 ∧ Did r s x b.1 u.1.1 u.2.2 b.2.1.1.1 b.2.1.2.2 ∧ Sound r s b.2.1.1.1 b.2.1.2.2 ∧ Counts b.2.1.1.2.1 b.2.1.2.2 ∧
    V b.2.2 b'.2.2 ∧ (x.Passes b.1 → x.Passed true b.1 u.2.2)) (netting r S π f x u l) (netting r S π f' x u l')

end Glaze.Game.Joined.OnEngine.Wire
