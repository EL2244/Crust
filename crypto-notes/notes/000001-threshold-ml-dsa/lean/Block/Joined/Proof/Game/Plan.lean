import Block.Joined.Statement.Joined
import MoulinUnaided.Proof.Joined.Top
import MoulinUnaided.Proof.Joined.Lock
/-! # The translator: the parts of the proof -/
noncomputable section
namespace Block.Joined
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
export MoulinUnaided.Joined (Lock Comm same_leaves comm_serve leaves_serve bind_support sample_seq map_sample)
variable [p : Params] (Q : Caps) (C : Finset ℕ)

/-- The resource takes the session by its own test. -/
def Enters (b : Prep) (sid : ℕ) (t : Task) : Prop :=
  b.named sid = none ∧ ((b.name Q (· ∈ C) sid t ⟨0, 0, 0, 0, 0, 0, 0⟩).named sid).isSome
theorem enrol_true (b : Prep) (sid t) : enrol Q true C b sid t = b.name Q (· ∈ C) sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ := by
  have e (b : Prep) : ({ b.name Q (· ∈ C) sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ with coins := b.coins } : Prep) =
      b.name Q (· ∈ C) sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ := by unfold Prep.name; dsimp only; split_ifs <;> rfl
  exact e b
theorem takes_true (b : Prep) (sid t) : Takes Q true C b sid t ↔ Enters Q C b sid t := by rw [Takes, enrol_true]; rfl
section
variable {bad : ℕ → Prop} (sid : ℕ) (z : Prep × Pair)
theorem ideal_join (c) : (protocol Q).ideal bad c (.join sid) z = pure ((), if ∃ i ∈ c, ¬ bad i then z.1.join sid else z.1, z.2) := rfl
theorem join_honest {i} (h : ¬ bad i) : (protocol Q).ideal bad (some i) (.join sid) z = pure ((), z.1.join sid, z.2) := by
  rw [ideal_join, if_pos ⟨i, rfl, h⟩]
theorem join_corrupt {c : Option ℕ} (h : ∀ i ∈ c, bad i) : (protocol Q).ideal bad c (.join sid) z = pure ((), z) := by
  rw [ideal_join, if_neg fun ⟨i, hi, h'⟩ => h' (h i hi)]
theorem ideal_coin (c) : (protocol Q).ideal bad c (.coin sid) z = if z.1.Tosses Q sid then
    (fun k => (some k, z.1.toss sid k, z.2)) <$> sample (unif kit.Pub) else pure (z.1.coins.lookup sid, z) := by
  obtain ⟨b, s⟩ := z
  rfl
end
abbrev Cfg := Config (scheme Q)
variable {Q}
def Cfg.prep (g : Cfg Q) : Prep := g.shared.1.1
def Cfg.key (g : Cfg Q) : Pair := g.shared.1.2
def Cfg.setKey (g : Cfg Q) (s : Pair) : Cfg Q := { g with shared := ((g.prep, s), g.shared.2) }
/-- The session is named and drawn at once. -/
def Cfg.enter (g : Cfg Q) (sid : ℕ) (t : Task) (N : Named) (f : ℕ → Fetched) : Cfg Q :=
  { g with shared := (({ g.prep.name Q (· ∈ C) sid t N with drawn := update g.prep.drawn sid f }, g.key), g.shared.2) }
def Cfg.start (Q : Caps) (s : Pair) : Cfg Q := ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩
/-- A relation between states of the scheme's game (first) and of the joined game (second) that all moves keep. -/
structure Simulates (Q : Caps) (Rel : Lives → Cfg Q → Cfg Q → Prop) : Prop where
  start : ∀ s s', Rel (fun _ _ => False) (.start C Q s) (.start C Q s')
  key : ∀ {live g g'} s s', Rel live g g' → Rel live (g.setKey s) (g'.setKey s')
  log : ∀ {live g g'}, Rel live g g' → g'.log = g.log ∧ ∀ i, g.log.Corrupt i ↔ i ∈ C
  names : ∀ {live g g'}, Rel live g g' → g'.prep.count = g.prep.count ∧ g'.prep.coins = g.prep.coins ∧
    ∀ sid, g'.prep.named sid = none ↔ g.prep.named sid = none
  step : ∀ {live g g'} x, Rel live g g' → Open Q live x → Lock (fun r r' => r'.1 = patch Q live x r.1 ∧ Rel live r.2 r'.2 ∧
    (Cfg.prep r'.2).named = g'.prep.named ∧ (Cfg.prep r'.2).count = g'.prep.count ∧
      (Cfg.prep r'.2).coins = (heard Q g'.prep x r.1).coins) ((model Q).answer x g) ((model Q).answer x g')
  enter : ∀ {live g g'} sid t N L f, Rel live g g' → Enters Q C g'.prep sid t →
    Rel (update live sid L) (g.enter C sid t N f) (g'.enter C sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ (kept C t L f))
omit p in
def Steps : Prop := ∀ [Params] Q C, ∃ Rel, Simulates C Q Rel
omit p in
/-- A party names no session and asks for no coin. -/
def NoName : Prop := ∀ [Params] i n x (m : Machine),
  (m.step i n x).Calls (fun | .inl (.inr (.name ..)) | .inl (.inr (.coin _)) => true | _ => false) 0
end Block.Joined
