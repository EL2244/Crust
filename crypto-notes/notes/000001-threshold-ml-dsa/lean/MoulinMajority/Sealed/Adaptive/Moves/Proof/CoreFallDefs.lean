import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreHalf
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallAmong
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown gone shows)
variable {G : Setup} {α β : Type} {W : Gear G}

abbrev Entry (G : Setup) := (Label × Dig × Party G) × Formed G
/-- The records whose key was not out while the parties F had fallen. -/
def shutIn (F : List (Party G)) (b : Books W) : List (Entry G) := b.formed.filter fun z => ¬ @Books.Free G W b (OnBytes.Core.at' F) z
/-- Those of standing parties whose key is out now. -/
def ripeIn (F : List (Party G)) (b : Books W) : List (Entry G) :=
  (shutIn F b).filter fun z => z.1.2.2 ∉ b.chest.vault.fallen ∧ @Books.Free G W b (OnBytes.Core.at' b.chest.vault.fallen) z
/-- The first part: the shelf, the chest, the references and the hashes of tags. It gives the books before the last of these. -/
def stocking (j : Party G) (y : Held G) : Work W (Books W) := do
  let b ← get
  (@settling G W b (OnBytes.Core.at' b.chest.vault.fallen) j y : Deeds G _); (aid (.fall j) : Deeds G _)
  let refs ← ((b.chest.flowing j).mapM fun x => (fun r => [((x.1, j, x.2.1), r.1), ((x.1, x.2.1, j), r.2)]) <$> b.shown j y x.1 x.2.1 : Deeds G _)
  let s ← (b.chest.fell shelved extra true j (b.shown j y) (y.behind j) : Deeds G _)
  let b := { b with chest := s, refs := b.refs ++ refs.flatten }
  let out ← ((b.fresh.filter fun z => z.2.1 = j ∨ z.2.2 = j).mapM fun z => (b.formed.find? (·.1.2 = (z.1, z.2.2))).elim (pure []) fun x =>
    (fun w => [(z.1, z.2.1, z.2.2, w)]) <$> b.mark z.2.2 x.2.seat.ring x.1.1 z.2.1 false z.1 : Deeds G _)
  set { b with left := out.flatten ++ b.left }
  pure b
/-- The second part: the shut strings of j. -/
def telling (F : List (Party G)) (b : Books W) (j : Party G) (y : Held G) : Work W Unit :=
  for z in (shutIn F b).filter (·.1.2.2 = j) do opening z.1.1 z.1.2.1 (among z.2 z.1.1) j z.2.seat.ring (← (truth b j y z.2 z.1.1 : Deeds G _))
/-- The third part: the runs of the sessions that fail now. -/
def closing (F : List (Party G)) (b : Books W) : Work W Unit :=
  for z in (ripeIn F b).filter (·.1.1 matches .failed) do @ending G W (OnBytes.Core.at' b.chest.vault.fallen) z.1.2.1 z.1.2.2
/-- The last part: the strings of standing parties that open now. -/
def ripening (F : List (Party G)) (b : Books W) : Work W Unit :=
  for z in ripeIn F b do opening z.1.1 z.1.2.1 (among z.2 z.1.1) z.1.2.2 z.2.seat.ring (← match z.1.1 with
    | .view => @plain G W (OnBytes.Core.at' b.chest.vault.fallen) z.1.2.2 z.2 | .failed => @shownBy G W (OnBytes.Core.at' b.chest.vault.fallen) z.1.2.2 z.2.seat)
/-- All that follows the fall in the game. -/
def afterFall (j : Party G) (y : Held G) : Work W (Option (Store G)) := do
  let F := (← get).chest.vault.fallen
  let b ← stocking j y; telling F b j y; closing F b; ripening F b
  pure (some (b.chest.store W j))

namespace Both
variable (w : Both W) (j : Party G)
abbrev F : List (Party G) := w.s.vault.fallen
/-- What the fall of j shows, in the words of the scheme. -/
def held : Moves.Held G := w.d.held true j (shows w.z j)
/-- The service after the fall. -/
abbrev struck : Mid G := w.s.fellAt w.g true j
/-- The references that the fall sets. -/
def refs : List ((Dig × Party G × Party G) × PairStreams) := ((w.s.toChest.flowing j).map fun x =>
  [((x.1, j, x.2.1), extraAt w.g (.flow x.1 j x.2.1)), ((x.1, x.2.1, j), extraAt w.g (.flow x.1 x.2.1 j))]).flatten
/-- The books with the chest and the references after the fall. -/
def stocked : Books W := { w.B with chest := (w.struck j).toChest, refs := w.B.refs ++ w.refs j }
/-- The entries that the fall adds to the hashes of tags that have left. -/
def outs : List (Dig × Party G × Party G × Mark) :=
  ((w.B.fresh.filter fun z => z.2.1 = j ∨ z.2.2 = j).map fun z => (w.B.formed.find? (·.1.2 = (z.1, z.2.2))).elim [] fun x =>
    [(z.1, z.2.1, z.2.2, mark w.g w.K z.2.2 x.2.seat.ring x.1.1 z.2.1 false z.1)]).flatten
abbrev ripe : List (Entry G) := ripeIn w.F (w.stocked j)
/-- Both sides after the fall of j, with the failed sessions fd, the early runs V and the shelf u. -/
def fell (fd : List ((Dig × Party G) × Streams G)) (V : World G) (u : Shelf G) : Both W := { w with
  S := { w.S with log := w.S.log.add (.corrupt j) }
  s := w.struck j
  B := { w.stocked j with log := w.B.log.add (.corrupt j), left := w.outs j ++ w.B.left, failed := fd }
  z := (V, (gone w.F w.z j).2)
  u := u }
/-- The view of party k on v opens at the fall of j. -/
def Ripe (v : Dig) (k : Party G) : Prop := ∃ f, ((.view, v, k), f) ∈ w.ripe j
/-- What holds before the fall of j: the relation, no collision, and the budget, the caps, the log of run keys and the lens after the fall. -/
structure Falls (w : Both W) (m : ℕ) (j : Party G) : Prop where
  (fit : G.Fit) (sound : Sound w.g) (inv : @Inv (OnBytes.Core.at' w.F) G W w m) (apart : w.s.Good) (new : j ∉ w.F)
  (budget : Budget (w.S.log.add (.corrupt j))) (clean : (w.struck j).Clean) (fits : Fits W w.g (w.struck j) w.K) (calm : (w.struck j).clashed = false)
/-- The outcome of the third part. -/
structure Ended (fd : List ((Dig × Party G) × Streams G)) (V : World G) : Prop where
  tidy : @Tidy (OnBytes.Core.at' (w.F ++ [j])) G w.d (V, (gone w.F w.z j).2)
  (len : V.runs.length = w.z.1.runs.length) (led : ∀ k, leaders V k ≤ leaders w.z.1 k) (tags : w.z.1.tags ⊆ V.tags) (tables : V.tables = w.z.1.tables)
  old : ∀ c, (∀ f, ((Label.failed, c), f) ∉ w.ripe j) → fd.lookup c = w.B.failed.lookup c
  new : ∀ rid k f, ((Label.failed, rid, k), f) ∈ w.ripe j → ∃ κ, fd.lookup (rid, k) = some κ ∧
    ∀ o v H, @At (OnBytes.Core.at' w.F) G W w k o v H → o.x.rid = rid → ∀ i ∈ o.t.parties, κ i = streams w.g w.K o i
  runs : ∀ e, V.runs[e]? = (gone w.F w.z j).1.runs[e]? ∨ ∃ c p f, ((Label.failed, c), f) ∈ w.ripe j ∧ w.B.base.lookup c = some p ∧ p.no = e
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
