import MoulinUnaided.Requests.Statement.Joined
import MoulinUnaided.Proof.Joined.Drawn
import MoulinUnaided.Proof.Joined.Steps
/-! # The join: the parts of the proof -/
noncomputable section
namespace MoulinUnaided.Requests
open MoulinUnaided.Joined
open MoulinUnaided.Lists (τ' rounds' State lists model' protocol')
open Common Common.Threshold Common.Channels Moulin Finset Classical Function

variable (Q : Caps) (C : Finset ℕ)
abbrev Cfg := Config (lists Q)
variable {Q}
def Cfg.prep (g : Cfg Q) : Prep := g.shared.1.1
def Cfg.key (g : Cfg Q) : Pair := g.shared.1.2
def Cfg.setKey (g : Cfg Q) (s : Pair) : Cfg Q := { g with shared := ((g.prep, s), g.shared.2) }
/-- The session is named and drawn at once. -/
def Cfg.enter (g : Cfg Q) (sid : ℕ) (t : Task) (N : Named) (f : ℕ → Fetched) : Cfg Q :=
  { g with shared := (({ g.prep.name Q (· ∈ C) sid t N with drawn := update g.prep.drawn sid f }, g.key), g.shared.2) }
def Cfg.start (Q : Caps) (s : Pair) : Cfg Q := ⟨⟨(), C.toList.map .corrupt⟩, fun _ => (.init, fun _ => none), (.empty, s), .init _⟩
/-- A relation between states of the scheme's game (first) and of the joined game (second) that all moves keep. -/
structure Simulates (Q : Caps) (Rel : Lives → Cfg Q → Cfg Q → Prop) : Prop where
  start : ∀ s s', Rel (fun _ _ => False) (.start C Q s) (.start C Q s')
  key : ∀ {live g g'} s s', Rel live g g' → Rel live (g.setKey s) (g'.setKey s')
  log : ∀ {live g g'}, Rel live g g' → g'.log = g.log ∧ ∀ i, g.log.Corrupt i ↔ i ∈ C
  names : ∀ {live g g'}, Rel live g g' → g'.prep.count = g.prep.count ∧
    ∀ sid, (g'.prep.named sid = none ↔ g.prep.named sid = none) ∧ (g.prep.named sid ≠ none → g.prep.drawn sid ≠ none)
  step : ∀ {live g g'} x, Rel live g g' → Open Q live x → Lock (fun r r' => r'.1 = patch Q live x r.1 ∧ Rel live r.2 r'.2 ∧
    (Cfg.prep r'.2).named = g'.prep.named ∧ (Cfg.prep r'.2).count = g'.prep.count) ((model' Q).answer x g) ((model' Q).answer x g')
  enter : ∀ {live g g'} sid t N L f, Rel live g g' → Takes Q C g'.prep sid t →
    Rel (update live sid L) (g.enter C sid t N f) (g'.enter C sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ (kept C t L f))
def Steps : Prop := ∀ Q C, ∃ Rel, Simulates C Q Rel
/-! ## A party with lists names no session -/
abbrev Call := (IdealSigner.Oracle ⊕ Ask) ⊕ Act rounds' rounds'.V rounds'.D
def isName : Call → Bool | .inl (.inr (.name ..)) => true | _ => false
theorem noName (i n x) (s : State) : (Lists.step i n s x).Calls isName 0 := by
  have as (y) : (Lists.aside i n s y).Calls isName 0 := by
    refine .map (Prog.Calls.via (k := 1) (fun c => ?_) (Joined.noName i _ y s.1))
    rcases c with (_ | _ | _) | _ | _ | _ | _ | _ <;> exact ⟨le_rfl, fun _ => trivial⟩
  have ro (o y l) : (Lists.round i n s o y l).Calls isName 0 := by
    refine Prog.Calls.bind (a := 0 * 0) (b := 0) (Prog.Calls.via (o := fun _ => false) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)) fun r => ?_
    dsimp only
    split
    · trivial
    · cases Lists.follows r.1
      exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩]
  unfold Lists.step
  split
  · split_ifs; exacts [ro .., trivial]
  · rename_i c _; cases Lists.plain c; exacts [trivial, as _]
  · exact as _
  · cases s.2 n; exacts [trivial, ro ..]
end MoulinUnaided.Requests
