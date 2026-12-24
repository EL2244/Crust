import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreHalf
import MoulinMajority.Sealed.Adaptive.Proof.Inner.Falls
/-! # A fall: the states after each of its parts -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V}

/-- The class for the parties of a list. -/
abbrev at' (F : List (Party G)) : Bad := Bad.of F.toFinset
/-- The game after the fall of j, and what the fall shows. -/
def gone (F : List (Party G)) (z : GameState G) (j : Party G) : GameState G := let y := (⟨F, z.1, z.2, []⟩ : Stand G).without j; (y.w, y.s)
def shows (z : GameState G) (j : Party G) : Shown G := (⟨[], z.1, z.2, []⟩ : Stand G).history j
/-- The records whose hash was not whole before the fall. -/
def shutIn (b : Books D) : List ((Label × Dig × Party G) × Formed G) :=
  b.formed.filter fun z => ¬ @Books.Whole G V D b (at' b.vault.fallen) z.1.1 z.1.2.1 (among z.2 z.1.1)
/-- Those of standing parties that are whole after it. -/
def ripeIn (b : Books D) (j : Party G) : List ((Label × Dig × Party G) × Formed G) :=
  (shutIn b).filter fun z => z.1.2.2 ∉ b.vault.fallen ++ [j] ∧ @Books.Whole G V D b (at' (b.vault.fallen ++ [j])) z.1.1 z.1.2.1 (among z.2 z.1.1)
/-- The first part: the shelf, the vault and the hashes of tags. -/
def stocking (j : Party G) (y : Shown G) : Deed D Unit := do
  let b ← get
  (@settling G V D b (at' b.vault.fallen) j y : Calls G _); (aid (.fall j) : Calls G _)
  let k ← (b.vault.fell cell j : Calls G _)
  let out ← ((b.fresh.filter fun z => z.2.1 = j ∨ z.2.2 = j).mapM fun z => (b.formed.find? (·.1.2 = (z.1, z.2.2))).elim (pure []) fun x =>
    (fun w => [(z.1, z.2.1, z.2.2, w)]) <$> b.mark x.1.1 z.2.1 z.2.2 z.1 : Calls G _)
  set { b with vault := k, left := out.flatten ++ b.left }
/-- The second part: the shut strings of j. -/
def telling (b : Books D) (j : Party G) (l : Shares G) : Deed D Unit :=
  for z in (shutIn b).filter (·.1.2.2 = j) do opening z.1.1 z.1.2.1 (among z.2 z.1.1) j (← (truth b j l z.2 z.1.1 : Calls G _))
/-- The third part: the runs of the sessions that fail now. -/
def closing (b : Books D) (j : Party G) : Deed D Unit :=
  for z in (ripeIn b j).filter (·.1.1 matches .failed) do @ending G V D (at' (b.vault.fallen ++ [j])) z.1.2.1 z.1.2.2
/-- The last part: the strings of standing parties that open now. -/
def ripening (b : Books D) (j : Party G) : Deed D Unit :=
  for z in ripeIn b j do opening z.1.1 z.1.2.1 (among z.2 z.1.1) z.1.2.2 (← match z.1.1 with
    | .view => plain z.1.2.2 z.2 | .failed => @shownBy G V D (at' (b.vault.fallen ++ [j])) z.1.2.2 z.2.1)
def sharesOf (b : Books D) (j : Party G) (y : Shown G) : Shares G := refill j b.kept ((y.stored.filter (·.1 ∈ b.log.pub.1)).map (·.2))
theorem refill_same (j : Party G) (l v) : refill j l v = Sealed.refill j l v := by
  induction l generalizing v with
  | nil => rfl
  | cons y l ih => simp only [refill, Sealed.refill, ih]
/-- All that follows the fall in the game. -/
def afterFall (j : Party G) (y : Shown G) : Deed D (Option (Store G)) := do
  let b ← get
  stocking j y; telling b j (sharesOf b j y); closing b j; ripening b j
  pure (some (sharesOf b j y, b.vault.ring j))

namespace Both
/-- The entries that the fall adds to the hashes of tags that have left. -/
def outs (w : Both D) (j : Party G) : List (Dig × Party G × Party G × Mark) :=
  ((w.B.fresh.filter fun z => z.2.1 = j ∨ z.2.2 = j).map fun z => (w.B.formed.find? (·.1.2 = (z.1, z.2.2))).elim [] fun x =>
    [(z.1, z.2.1, z.2.2, mark w.g w.K x.1.1 z.2.1 z.2.2 z.1)]).flatten
/-- Both sides after the fall of j, with the failed sessions fd, the early runs W and the shelf u. -/
def fell (w : Both D) (j : Party G) (fd : List ((Dig × Party G) × (Party G → PairStreams × PairStreams))) (W : World G) (u : Shelf G) : Both D := { w with
  S := { w.S with log := w.S.log.add (.corrupt j) }
  s := { w.s with vault := w.s.vault.fellAt w.g j }
  B := { w.B with log := w.B.log.add (.corrupt j), vault := w.s.vault.fellAt w.g j, left := w.outs j ++ w.B.left, failed := fd }
  z := (W, (gone w.s.vault.fallen w.z j).2)
  u := u }
/-- The view of party k on v opens at the fall of j. -/
def Ripe (w : Both D) (j : Party G) (v : Dig) (k : Party G) : Prop := ∃ f, ((.view, v, k), f) ∈ ripeIn w.B j
/-- What holds before the fall of j: the relation, no collision, and the budget after the fall. -/
structure Falls (w : Both D) (m : ℕ) (j : Party G) : Prop where
  (fit : G.Fit) (sound : Sound w.g) (inv : @Inv (at' w.s.vault.fallen) G V D w m) (apart : Apart w.s.seen) (new : j ∉ w.s.vault.fallen)
  budget : Budget (w.S.log.add (.corrupt j))
/-- The outcome of the third part. -/
structure Ended (w : Both D) (j : Party G) (fd : List ((Dig × Party G) × (Party G → PairStreams × PairStreams))) (W : World G) : Prop where
  good : @Sessions.Good G (at' (w.s.vault.fallen ++ [j])) (W, (gone w.s.vault.fallen w.z j).2)
  (len : W.runs.length = w.z.1.runs.length) (led : leads W ≤ leads w.z.1) (tags : w.z.1.tags ⊆ W.tags) (tables : W.tables = w.z.1.tables)
  old : ∀ c, (∀ f, ((Label.failed, c), f) ∉ ripeIn w.B j) → fd.lookup c = w.B.failed.lookup c
  new : ∀ rid k f, ((Label.failed, rid, k), f) ∈ ripeIn w.B j → ∃ κ, fd.lookup (rid, k) = some κ ∧ ∀ i ∈ f.1.t.parties, κ i = streams w.g w.K k rid i
  runs : ∀ e, W.runs[e]? = (gone w.s.vault.fallen w.z j).1.runs[e]? ∨
    ∃ c p f, ((Label.failed, c), f) ∈ ripeIn w.B j ∧ w.B.base.lookup c = some p ∧ p.no = e
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
