import Block.Requests.Joined.Proof.Quiet
import Block.Joined.Proof.Game.Top
/-! # The translator: the parts of the proof -/
noncomputable section
namespace Block.Listed
open Block.Joined
open Block.Requests (τ' rounds' State lists model' protocol' forgery' unlist)
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
variable [p : Params] (Q : Caps) (C : Finset ℕ)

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
  names : ∀ {live g g'}, Rel live g g' → g'.prep.count = g.prep.count ∧ g'.prep.coins = g.prep.coins ∧
    ∀ sid, g'.prep.named sid = none ↔ g.prep.named sid = none
  step : ∀ {live g g'} x, Rel live g g' → Open Q live x → Lock (fun r r' => r'.1 = patch Q live x r.1 ∧ Rel live r.2 r'.2 ∧
    (Cfg.prep r'.2).named = g'.prep.named ∧ (Cfg.prep r'.2).count = g'.prep.count ∧
      (Cfg.prep r'.2).coins = (heard Q g'.prep x r.1).coins) ((model' Q).answer x g) ((model' Q).answer x g')
  enter : ∀ {live g g'} sid t N L f, Rel live g g' → Enters Q C g'.prep sid t →
    Rel (update live sid L) (g.enter C sid t N f) (g'.enter C sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ (kept C t L f))
omit p in
def Steps : Prop := ∀ [Params] Q C, ∃ Rel, Simulates C Q Rel
end Block.Listed
