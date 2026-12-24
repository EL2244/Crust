import Refine.GlazeNamed.Statement.Carried
import Refine.GlazeNamed.Argument.Proof.Exact.Verdict
import Glaze.Centred.Game.Proof.Figures.Tables
/-! # The form of a statement -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Rust glaze Classical
open Common (Bytes Dig)
open Common.KeyOnly (Public)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
set_option maxRecDepth 20000

theorem shells : ((List.range 63).map fun t => (lowEnd t).toNat) = nats tables.LOW.val ∧
    ((List.range 63).map fun t => (highEnd t).toNat) = nats tables.HIGH.val := by
  have t : Glaze.Game.Tables := Glaze.Game.Qty.tables
  have l : nats tables.LOW.val = (List.range 63).map fun t => lowTable.getD t 0 := by unfold tables.LOW; decide
  have h : nats tables.HIGH.val = (List.range 63).map fun t => highTable.getD t 0 := by unfold tables.HIGH; decide
  rw [l, h]
  constructor <;> refine List.map_congr_left fun u hu => ?_
  · rw [(t u (List.mem_range.1 hu)).1]; simp
  · rw [(t u (List.mem_range.1 hu)).2]; simp

theorem sameForm' {G : Game} (Γ : Setting) (r : Root G) (s : FullClaim G) (d : Common.Seed) (more : Bytes) (x : Glaze.Game.Opened) (tree) (σ : Row) (K : ℕ)
    (e : G.row s.size = σ) (hl : Γ.low = nats tables.LOW.val) (hh : Γ.high = nats tables.HIGH.val) (hb : Γ.b = σ.b) (hm : Γ.m0 = σ.m₀) (h2 : Γ.halfB2 = σ.half)
    (hK : Γ.perBlock = K) : statement Γ r s (.ofFn d ++ more) (Argument.listed x Argument.leafPlaces) =
      { Argument.inputOf (Γ := G) ⟨(two ·), fun b => context (str b.1) b.2.1 b.2.2, tree⟩ (r.1, r.2.1, s.n / K) s.shown d x with block := .ofFn d ++ more } := by
  have f : ∀ y : Score, field y = y := fun y => by
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective y
    exact map_intCast _ z
  have f4 : ∀ y, four y = y := fun y => funext fun j => f _
  unfold statement Argument.inputOf FullClaim.shown
  dsimp only [Shown.size]
  rw [shells.1, shells.2, e, hl, hh, hb, hm, h2, hK, f, f4, f4, Int.toNat_natCast]
  rfl
/-- The text forms the statement of a claim on the row of its order as the argument reads it. -/
theorem sameForm {Y : Setup} (X : Outer) (k : Public) (B : Order Y.G) (r : Root Y.G) (s : FullClaim Y.G) (hs : s.size = B.row)
    (d : Common.Seed) (more : Bytes) (x : Glaze.Game.Opened) (tree) :
    statement (Y.numbers X k B) r s (.ofFn d ++ more) (leafList x) =
      { Argument.inputOf (Γ := Y.G) ⟨(two ·), named, tree⟩ (r.1, r.2.1, s.n / B.K) s.shown d x with block := .ofFn d ++ more } :=
  sameForm' _ r s d more x tree (Y.Δ.row B.row) B.K (by rw [hs]) (by simp only [Setup.numbers]) (by simp only [Setup.numbers]) (by simp only [Setup.numbers])
    (by simp only [Setup.numbers]) (by simp only [Setup.numbers]) rfl
/-- The same for a digest of 64 bytes, of which the argument reads 48. -/
theorem str_narrow (d : Dig) : str d = List.ofFn (narrow d) ++ (str d).drop 48 := by
  refine ((List.take_append_drop 48 (str d)).symm.trans ?_)
  refine congrArg (· ++ _) (List.ext_getElem (by rw [List.length_take, str, List.length_ofFn, List.length_ofFn]; rfl) fun n _ _ => ?_)
  rw [List.getElem_take, List.getElem_ofFn]
  exact List.getElem_ofFn ..
/-- The text of the crate's verifier accepts just where the rebuilt proof passes the game's check, on a table that reads its hash. -/
theorem accepts_text {Y : Setup} (ho : Y.Δ.OnRows) (g : Y.Tables) (H : Hash) (tree) (B : Order Y.G)
    (h : Argument.ReadsArgument (Γ := Y.G) H ⟨(two ·), named, tree⟩ B.row (argued g)) (X : Outer) (k : Public) (r : Root Y.G) (s : FullClaim Y.G)
    (d : Dig) (x : Glaze.Game.Opened) (π : Bytes) (hs : s.size = B.row) (hb : s.n / B.K < 2 ^ 16) (hn : s.n < 2 ^ 64)
    (hw : ∀ i j, |s.w.rounded i j| < 2 ^ 15) :
    Argument.accepts H Argument.level192 (statement (Y.numbers X k B) r s (str d) (leafList x)) π = some (decide (∃ p,
      Common.fixed (argued g) (Argument.rebuilt (r.1, r.2.1, s.n / B.K) s.shown (narrow d) x π) = .pure (some p) ∧
      Common.fixed (argued g) (p.check (r.1, r.2.1, s.n / B.K) s.shown (narrow d) x) = .pure True)) := by
  rw [str_narrow d, sameForm X k B r s hs _ _ x tree]
  exact Argument.verdict Y.G H _ (argued g) _ s.shown _ x _ π (ho _) (by rw [show Shown.size s.shown = B.row from hs]; exact h) hb hn hw

end Refine.Glaze.Play
