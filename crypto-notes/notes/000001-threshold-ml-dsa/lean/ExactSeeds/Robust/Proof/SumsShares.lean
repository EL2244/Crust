import ExactSeeds.Robust.Statement.Rounds
import ExactSeeds.SlotRuns.Proof.SumsShares
import RobustTools.Proof.WordsSpan
import RobustTools.Proof.Keys
/-! The degree of each form: if the stores of holders share a store of values with degree `f`, the forms share their values. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine
open SeedEngine (Points Sets Triple)
open SeedEngine.Points (Shares shares_fill shares_point fill_mem)
open RobustTools (Lies lies_point word wordPoint wordPiece Coeffs)
open Shares (Rg Seat Place Product Wire)
open Shares.Engine (mixed tableRow)
open SlotRuns.Proof (shares_scale shares_app shares_pick shares_fold SharedClaim)

variable {Γ : Profile} {G : Engine Γ}
/-- A sharing at the point `a` among all holders. -/
abbrev Sh {R : Type} [CommRing R] (π : Points G.H R) (a : R) (d : ℕ) (y : G.H → R) (v : R) : Prop := π.Shares a Set.univ d y v
/-- The embedding into the check field keeps a sharing. -/
theorem Sh.emb {c : Rg} {n : G.Sl} {d : ℕ} {y : G.H → G.P c} {v : G.P c} (h : Sh (G.pts c) ((G.slots c).a n) d y v) :
    Sh (G.ptsK c) ((G.slotsK c).a n) d (fun j => G.emb c (y j)) (G.emb c v) :=
  Shares.map_add (π' := G.ptsK c) (G.emb c).toAddMonoidHom (fun _ _ => map_mul (G.emb c) _ _) (fun _ => map_mul (G.emb c) _ _) h
/-- The hands of holders share a hand of values in the slot `n`. -/
structure Shared (n : G.Sl) (p : G.H → G.Hand) (v : G.Hand) : Prop where
  wire : ∀ c w, Sh (G.pts c) ((G.slots c).a n) Γ.f (fun j => (p j).wire c w) (v.wire c w)
  mask : ∀ x : G.Spot, Sh x.pts (x.slot n) Γ.f (fun j => (p j).mask x) (v.mask x)

namespace Shared
variable {n : G.Sl} {p : G.H → G.Hand} {v : G.Hand} (h : Shared n p v) (A : Mat) (s : G.Seen)
include h
theorem shifts : ∀ P k i, Sh G.ptsP (G.slotsP.a n) Γ.f (fun j => s.shifts (p j) P k i) (s.shifts v P k i)
  | .low, k, i => shares_pick (shares_scale (fun m => h.wire .short (.key₂ m)) s.c) 64 k i
  | .kept, k, i => shares_pick (y := fun j => keptOf (scale s.c fun m => (p j).wire .short (.key₁ m)))
      (fun _ => shares_scale (fun m => h.wire .short (.key₁ m)) s.c _) 32 k i
  | .fresh, k, i => shares_pick (y := fun j => freshOf (scale s.c fun m => (p j).wire .short (.key₁ m)))
      (fun _ => shares_scale (fun m => h.wire .short (.key₁ m)) s.c _) 32 k i
theorem fetched (x k) : Sh G.ptsP (G.slotsP.a n) Γ.f (fun j => s.fetched (p j) x k) (s.fetched v x k) :=
  Shares.add_const (h.mask (.plain .short (.fetch x k))) _
theorem markPair (x i) : Sh G.ptsE (G.slotsE.a n) Γ.f (fun j => (s.markPair (p j) x i).1) (s.markPair v x i).1 ∧
    Sh G.ptsE (G.slotsE.a n) Γ.f (fun j => (s.markPair (p j) x i).2) (s.markPair v x i).2 := by
  unfold Seen.markPair
  dsimp only
  cases (mixed (s.got (.plain .short (.shift x))))[i]? with
  | none => exact ⟨.zero .., .zero ..⟩
  | some k => exact ⟨h.wire .two _, Shares.sum (tableRow _ k) fun l _ => h.wire .two (.columns (s.owner x.1) x.1 x.2 l)⟩
theorem nonce (i) : Sh G.ptsQ (G.slotsQ.a n) Γ.f (fun j => s.nonce (p j) i) (s.nonce v i) := by
  unfold Seen.nonce
  split_ifs <;> exact h.wire .long _
theorem pair : ∀ c x i, Sh (G.pts c) ((G.slots c).a n) Γ.f (fun j => (s.pair (p j) c x i).1) (s.pair v c x i).1 ∧
    Sh (G.pts c) ((G.slots c).a n) Γ.f (fun j => (s.pair (p j) c x i).2) (s.pair v c x i).2
  | .two, .top .., _ => ⟨.zero .., .zero ..⟩
  | .two, .mark x, i => h.markPair s x i
  | .short, .fetch x k, i => ⟨h.wire .short _, h.shifts s ..⟩
  | .short, .shift x, i => ⟨h.wire .short _, by
      simp only [Seen.pair]
      split_ifs with k
      exacts [h.fetched s x ⟨i, k⟩, .zero ..]⟩
  | .long, _, _ => ⟨.zero .., .zero ..⟩
theorem cross (c x) : Sh (G.pts c) ((G.slots c).a n) (2 * Γ.f) (fun j => s.cross (p j) c x) (s.cross v c x) :=
  Shares.sum _ fun i _ => Shares.mul_two (h.pair s c x i).1 (h.pair s c x i).2
theorem products (cubic : Bool) (c x) : Sh (G.pts c) ((G.slots c).a n) (if cubic then 3 * Γ.f else 2 * Γ.f)
    (fun j => s.products (p j) cubic c x) (s.products v cubic c x) :=
  Shares.sum _ fun i _ => by
    have two := Shares.mul_two (h.pair s c x i).1 (h.pair s c x i).2
    cases Seen.inner c x i with
    | none => exact two.mono (by split_ifs <;> omega)
    | some y =>
      cases cubic
      · exact two
      · exact (Shares.mul (h.pair s c x i).1 (h.cross s c y)).mono (by simp; omega)
/-- The products of a place that is packed have degree `2f`. -/
theorem products_packs (cubic : Bool) : ∀ c x, Packs c x →
    Sh (G.pts c) ((G.slots c).a n) (2 * Γ.f) (fun j => s.products (p j) cubic c x) (s.products v cubic c x)
  | .two, .top .., _ => .zero ..
  | .short, .fetch x k, _ => h.cross s .short (.fetch x k)
  | .two, .mark _, e | .short, .shift _, e | .long, _, e => e.elim
theorem line : ∀ c x, Sh (G.pts c) ((G.slots c).a n) Γ.f (fun j => s.line A (p j) c x) (s.line A v c x)
  | .two, .top .. => h.wire .two _
  | .two, .mark _ => Shares.add (h.wire .two _) (Shares.sum _ fun _ _ => h.wire .two _)
  | .short, .fetch .. => .zero ..
  | .short, .shift _ => h.wire .short _
  | .long, .low k => Shares.add (Shares.add (Shares.mul_const (Shares.const_mul (-16) (shares_app (h.nonce s) A k)) _)
      (shares_scale (fun _ => h.wire .long _) _ _)) (h.wire .long _)
  | .long, .band _ => .ite _ (h.wire .long _) (.zero ..)
  | .long, .release i => Shares.add (h.nonce s i) (shares_scale (fun _ => h.wire .long _) _ _)
theorem masked : ∀ c x, Sh (G.pts c) ((G.slots c).a n) Γ.f (fun j => (p j).masked c x) (v.masked c x)
  | .two, _ => .zero ..
  | .short, .fetch x k => h.mask (.plain .short (.fetch x k))
  | .short, .shift _ => .zero ..
  | .long, _ => .zero ..
end Shared

/-- The stores of holders share the wires and the masks of a store of values, slot by slot. -/
structure Spread (p : G.H → G.Store) (v : G.Store) : Prop where
  wire : ∀ c w n, Sh (G.pts c) ((G.slots c).a n) Γ.f (fun j => (p j).wire c w n) (v.wire c w n)
  mask : ∀ tag (x : G.Spot) n, Sh x.pts (x.slot n) Γ.f (fun j => (p j).mask tag x n) (v.mask tag x n)
namespace Spread
variable {p : G.H → G.Store} {v : G.Store} (h : Spread p v) (A : Mat) (s : G.Seen)
include h
theorem hand (n) : Shared n (fun j => (p j).hand s n) (v.hand s n) := ⟨fun c w => h.wire c w n, fun x => h.mask s.tag x n⟩
theorem only (c x n) : Shared n (fun j => s.only (p j) c x n) (s.only v c x n) :=
  ⟨fun c' w => .ite _ (h.wire c' w n) (.zero ..), fun _ => .zero ..⟩
theorem less (c x e n) : Sh (G.pts c) ((G.slots c).a n) Γ.f (fun j => s.less A (p j) c x e n) (s.less A v c x e n) :=
  Shares.add ((h.only s c x n).line A s c x) (.ite _ (Shares.sub_const (Shares.sub (.const ..) ((h.hand s n).masked c x)) _) (.zero ..))
theorem part (cubic : Bool) (c x n) : Sh (G.pts c) ((G.slots c).a n) (if cubic then 3 * Γ.f else 2 * Γ.f)
    (fun j => s.part A (p j) cubic c x n) (s.part A v cubic c x n) :=
  Shares.add (.ite _ ((h.hand s n).products s cubic c x) (.zero ..)) (Shares.mono (h.less A s c x 0 n) (by split_ifs <;> omega))
theorem part_packs (cubic : Bool) {c x} (e : Packs c x) (n) : Sh (G.pts c) ((G.slots c).a n) (2 * Γ.f)
    (fun j => s.part A (p j) cubic c x n) (s.part A v cubic c x n) :=
  Shares.add (.ite _ ((h.hand s n).products_packs s cubic c x e) (.zero ..)) (Shares.mono (h.less A s c x 0 n) (by omega))
theorem part_long (cubic : Bool) (x n) : Sh (G.pts .long) ((G.slots .long).a n) Γ.f (fun j => s.part A (p j) cubic .long x n)
    (s.part A v cubic .long x n) := Shares.add (.ite _ (.zero ..) (.zero ..)) (h.less A s .long _ 0 n)
theorem rest (c x n) : Sh (G.pts c) ((G.slots c).a n) Γ.f (fun j => s.rest A (p j) c x n) (s.rest A v c x n) := h.less A s c x _ n
theorem row (c x n) : Sh (G.pts c) ((G.slots c).a n) (2 * Γ.f) (fun j => s.row A (p j) c x n) (s.row A v c x n) :=
  Shares.add (.ite _ ((h.hand s n).cross s c x) (.zero ..)) (Shares.mono (h.rest A s c x n) (by omega))
theorem row_long (x n) : Sh (G.pts .long) ((G.slots .long).a n) Γ.f (fun j => s.row A (p j) .long x n) (s.row A v .long x n) :=
  Shares.add (.ite _ (.zero ..) (.zero ..)) (h.rest A s .long x n)
variable (x : G.Test)
theorem factors (n i) : ∀ c t, Sh (G.ptsK c) ((G.slotsK c).a n) Γ.f (fun j => (x.factors (p j) n i c t).1) (x.factors v n i c t).1 ∧
    Sh (G.ptsK c) ((G.slotsK c).a n) Γ.f (fun j => (x.factors (p j) n i c t).2) (x.factors v n i c t).2
  | .two, (y, k) => ⟨Shares.const_mul _ (Sh.emb (c := .two) ((h.hand (x.seen i) n).markPair (x.seen i) y k).1),
      Sh.emb (c := .two) ((h.hand (x.seen i) n).markPair (x.seen i) y k).2⟩
  | .short, .inl ⟨T, k⟩ => ⟨Shares.sum ({j | (x.seen i).lay.1.short T j.val = n} : Finset (Fin (Γ.σ.count T))) fun j _ =>
      Shares.const_mul (G.left ((x.seen 0).wt .short) i ⟨T, j⟩) (Sh.emb (h.wire .short (.b ((x.seen i).owner T) T j k) n)),
      Shares.sum univ fun m _ => Shares.const_mul (G.right ((x.seen 0).wt .short) i T m)
        (Sh.emb (c := .short) ((h.hand (x.seen i) n).shifts (x.seen i) T m k))⟩
  | .short, .inr ⟨y, k⟩ => ⟨Shares.const_mul _ (Sh.emb (h.wire .short _ n)),
      Sh.emb (c := .short) ((h.hand (x.seen i) n).fetched (x.seen i) y k)⟩
theorem batch (c) : SharedClaim (G.ptsK c) (G.slotsK c).a Set.univ Γ.f (fun j => x.batch A (p j) c) (x.batch A v c) where
  X n _ := Shares.sum _ fun
    | none, _ => h.mask _ (.opened x.au c n) n
    | some t, _ => (h.factors x n t.1 c t.2).1
  Y n _ := Shares.sum _ fun
    | none, _ => .zero ..
    | some t, _ => (h.factors x n t.1 c t.2).2
  Z n := Shares.neg (Shares.sum _ fun i _ => Shares.sum _ fun y _ => Shares.const_mul _ (Sh.emb (h.rest A (x.seen i) c y n)))
theorem levelWire (c t m) : Sh (G.ptsK c) ((G.slotsK c).a 0) Γ.f (fun j => x.levelWire (p j) c t m) (x.levelWire v c t m) := by
  unfold Test.levelWire
  split_ifs with k
  · exact Shares.add_const (h.mask _ (.level x.au c ⟨t, k.1⟩ ⟨m - 1, k.2⟩) 0) _
  · exact .zero ..
theorem folded (c) : ∀ t, SharedClaim (G.ptsK c) (G.slotsK c).a Set.univ Γ.f (fun j => x.folded A (p j) c t) (x.folded A v c t)
  | 0 => h.batch A x c
  | t + 1 => (folded c t).next (h.levelWire x c t) ..
theorem atNode (c t m n k) : Sh (G.ptsK c) ((G.slotsK c).a n) Γ.f (fun j => (x.atNode A (p j) c t m n k).1) (x.atNode A v c t m n k).1 ∧
    Sh (G.ptsK c) ((G.slotsK c).a n) Γ.f (fun j => (x.atNode A (p j) c t m n k).2) (x.atNode A v c t m n k).2 :=
  ⟨shares_fold ((h.folded A x c t).X n) .., shares_fold ((h.folded A x c t).Y n) ..⟩
/-- The tested wires have degree `2f`. -/
theorem tested (w c i n) : Sh (G.ptsK c) ((G.slotsK c).a n) (2 * Γ.f) (fun j => x.tested A (p j) w c i n) (x.tested A v w c i n) :=
  .ite _ (Shares.mono ((h.folded A x c _).tested _ i n) (by omega)) (.ite _ (Shares.sum _ fun k _ => Shares.sum _ fun y _ =>
    Shares.const_mul _ (Sh.emb (h.row A (x.seen k) c y n))) (.zero ..))
/-- They have degree `f` where the test folds, modulo `q`, and in a ring with no row. -/
theorem tested_low (w) {c} (e : x.Folds c ∨ c = .long ∨ ¬ x.Uses c) (i n) :
    Sh (G.ptsK c) ((G.slotsK c).a n) Γ.f (fun j => x.tested A (p j) w c i n) (x.tested A v w c i n) := by
  unfold Test.tested
  by_cases b : x.Folds c
  · simp only [if_pos b]
    exact (h.folded A x c _).tested _ i n
  simp only [if_neg b]
  refine .ite _ (Shares.sum _ fun k _ => Shares.sum _ fun y hy => Shares.const_mul _ (Sh.emb ?_)) (.zero ..)
  obtain rfl | e := e.resolve_left b
  · exact h.row_long A _ y n
  · exact (e ⟨k, y, (mem_filter.1 hy).2⟩).elim
end Spread

/-! ## Stores from values, named points and streams -/

theorem spot_slot (n : G.Sl) : ∀ z : G.Spot, z.pts.Slot (z.slot n)
  | .plain c _ => (G.slots c).slot n
  | .level _ c .. | .opened _ c _ => (G.slotsK c).slot n
variable (val : (c : Rg) → Wire c → c.V) (named : G.H → G.Wires) (t : G.Streams)
theorem shares_wires (c w n) : Sh (G.pts c) ((G.slots c).a n) Γ.f (fun j => wires val named j c w n) (G.up c (val c w)) :=
  (shares_fill ((G.slots c).slot n) _ _ _ _).mono G.plus.2.le
/-- The stores of all holders share each store that holds the values and the sums of the pieces of the masks. -/
theorem spread_store {v : G.Store} (hw : ∀ c w n, v.wire c w n = G.up c (val c w))
    (hm : ∀ tag y n, v.mask tag y n = ∑ U, y.up (t.mask tag U y)) : Spread (fun j => store (wires val named j) t j) v :=
  ⟨fun c w n => hw c w n ▸ shares_wires val named c w n, fun tag y n => hm tag y n ▸ shares_point (spot_slot n y) _ _⟩
/-- A member of `C⁺` holds the named points. -/
theorem wires_mem {j : G.H} (h : j ∈ G.plus.1) : wires val named j = named j :=
  funext fun c => funext fun _ => funext fun n => fill_mem ((G.slots c).slot n) _ _ h
/-- Read at its own sender, the wire of a word gives the word. -/
theorem wordPoint_self {H R S : Type} [Fintype H] [CommRing R] {π : Points H R} (T : SeedEngine.Slots π S) {f : ℕ} (P : Finset H)
    (σ : Finset S) (r : Sets H f → Coeffs H R) (j : H) : wordPoint T P σ r j j = word T P σ r j :=
  sum_congr rfl fun U hU => by rw [π.phi_self (mem_filter.1 hU).2, mul_one]
theorem lies_emb {c : Rg} : ∀ (e : G.Elem c) {y : G.H → e.P}, Lies e.pts Set.univ Γ.f y → Lies (G.ptsK c) Set.univ Γ.f fun j => e.emb (y j)
  | .level .., _, h | .opened _, _, h => h
  | .packed _, _, h | .summed _, _, h | .bare _, _, h =>
    let ⟨_, k⟩ := Lies.shares h ((G.slots c).a 0); Lies.of_shares (Sh.emb k)
/-- All points at an address lie on one polynomial of degree `f`. -/
theorem lies_reads {ok ok' c F} (h : G.Reads ok ok' c F) : Lies (G.ptsK c) Set.univ Γ.f fun j => F (store (wires val named j) t j) := by
  cases h with
  | one => exact Lies.const _ _ _ 1
  | wire w s => exact Lies.of_shares (Sh.emb (shares_wires val named c w s))
  | mask x y s => exact Lies.of_shares (Sh.emb (shares_point ((G.slots c).slot s) _ _))
  | level x au n m s => exact lies_point (G.ptsK c) ((G.slotsK c).a s) _ fun U => t.mask x U (.level au c n m)
  | opened x au n s => exact lies_point (G.ptsK c) ((G.slotsK c).a s) _ fun U => t.mask x U (.opened au c n)
  | blind x i s => exact lies_point (G.ptsK c) ((G.slotsK c).a s) _ (t.blind x c i)
  | word r g e P σ j => exact lies_emb e (lies_point e.pts _ _ (wordPiece e.slots P σ (t.word r g c e) j))
  | tally g P j => exact lies_point (G.ptsK c) _ _ (wordPiece (G.slotsK c) P {0} (t.tally g c) j)
/-- So do the values of each form of degree one. -/
theorem lies_forms {ok ok' c F} (h : F ∈ G.forms ok ok' c) : Lies (G.ptsK c) Set.univ Γ.f fun j => F (store (wires val named j) t j) := by
  induction h using Submodule.span_induction with
  | mem F h => exact lies_reads val named t h
  | zero => exact Lies.const _ _ _ 0
  | add F F' _ _ h h' => exact Lies.add h h'
  | smul k F _ h => exact Lies.const_mul k h
/-- So do the points on the masks of accounts. -/
theorem lies_cells (c : Rg) : ∀ i : G.Cell, Lies (G.ptsK c) Set.univ Γ.f fun j => cells t j c i
  | (_, _, .inl _) => Lies.of_shares (Sh.emb (shares_point ((G.slots c).slot 0) _ _))
  | (j, g, .inr i) => lies_point (G.ptsK c) _ _ ((t.acct j g c).2 i)
end ExactSeeds.Robust.Proof
