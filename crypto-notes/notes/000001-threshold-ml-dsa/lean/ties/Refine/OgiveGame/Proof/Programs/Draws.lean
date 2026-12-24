import Refine.OgiveGame.Proof.Programs.Reading
import Refine.OgiveGame.Proof.Programs.Rows
import Refine.Ogive.Proof.Bytes.Lists
import Ogive.Proof.Integers.All
/-! # Pieces, nonces and noise -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Finset Function Common
open Rust (le fix number)
open Refine.Mldsa (read)
open Rime.Lemmas.Sampler (Blk blk bitsNat)
open _root_.Ogive (Lanes.draw Lanes.words Lanes.string Lanes.value Lanes.Tied)

/-! ## Lanes -/
theorem lanes_eq (L : ℕ) (X : ℕ → Bool) (g : ℕ) : Gauss.index L X g = Ogive.Lanes.idx L X g ∧
    Gauss.high L X g = Ogive.Lanes.hi L X g ∧ Gauss.low L X g = Ogive.Lanes.lo L X g :=
  ⟨congrArg (bitsNat X · 8) (funext fun _ => by ring), congrArg (bitsNat X · 36) (funext fun _ => by ring), rfl⟩
theorem tied_iff (L : ℕ) (X : ℕ → Bool) (B : Blk) (g : ℕ) : Gauss.tied L X B g ↔ Lanes.Tied L B X g := by
  rw [Gauss.tied, decide_eq_true_iff, Lanes.Tied, (lanes_eq ..).1, (lanes_eq ..).2.1, Int.fdiv_eq_ediv_of_nonneg _ (by positivity)]
theorem planes_eq (v l : ℕ) (x : Stream) : (planes v l (read x 0 (8 * Gauss.words (v, 1) l))).map (fun y (p : Fin (l * 256)) => y p) =
    Lanes.draw (blk v 1) l (cell x 8 ·) := by
  have X : (fun i y => decide (y < Gauss.words (v, 1) l) && (num (read x 0 (8 * Gauss.words (v, 1) l)) (8 * y) 8).testBit i) =
      Lanes.string fun m : Fin (Lanes.words (4 * l) (blk v 1)) => cell x 8 m := by
    funext i y
    unfold Lanes.string
    split
    · rename_i h
      have h : y < Gauss.words (v, 1) l := h
      rw [num_read x (by omega), decide_eq_true h, Bool.true_and]
    · rename_i h
      rw [decide_eq_false (show ¬ y < Gauss.words (v, 1) l from h), Bool.false_and]
  unfold planes Lanes.draw
  dsimp only
  rw [X]
  generalize Lanes.string _ = X
  have f : Gauss.fails l 0 X (blk v 1) (blk v 1) ↔ ∃ i < 64, 4 ≤ #{p ∈ range (4 * l) | Lanes.Tied (4 * l) (blk v 1) (X i) p} := by
    simp only [Gauss.fails, List.any_eq_true, List.mem_range, decide_eq_true_iff, ite_self, Nat.add_zero]
    refine exists_congr fun i => and_congr_right fun _ => ?_
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    exact iff_of_eq (congrArg (4 ≤ #·) (by ext p; simp [tied_iff]))
  split
  · rw [if_pos (f.1 ‹_›)]; rfl
  · rw [if_neg (mt f.2 ‹_›), Option.map_some]
    refine congrArg _ (funext fun p => ?_)
    dsimp only
    rw [Gauss.first, Gauss.lane, Lanes.value, Nat.add_zero, (lanes_eq ..).1, (lanes_eq ..).2.1, (lanes_eq ..).2.2,
      show p.val % 256 % 64 = p.val % 64 by omega, show 4 * (p.val / 256) + p.val % 256 / 64 = p.val / 64 by omega]
    congr 3
    funext r
    congr 1
    ring
theorem noise_eq (φ : Fns) (G : Link) (toss j) : noise φ G toss j = (_root_.Ogive.noise (cell (G.flow φ "score-pad" [toss, le 2 j]) 8 ·)
    (cell (G.flow φ "dither" [toss, le 2 j]) 8 0)).map fun e => ⟨e.1, e.2.1, e.2.2⟩ := by
  have w : 5320 = 8 * Gauss.words (2 ^ 31, 1) 1 := congrArg (8 * ·) Ogive.Ints.constants.2.2.2.2.2.2.2.symm
  rw [noise, _root_.Ogive.noise, Ogive.padTable, ← planes_eq, Link.H, w, Option.map_map, Option.map_map, le_cell]
  rfl

/-! ## Rounding to a grid -/
theorem mul_one' (a : ℕ) : mul a ONE = a := by
  have : a % 2 ^ 64 * 2 ^ 63 / 2 ^ 63 = a % 2 ^ 64 := Nat.mul_div_cancel _ (by positivity)
  rw [mul, show ONE / 2 ^ 64 = 2 ^ 63 from rfl, show ONE % 2 ^ 64 = 0 from rfl, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, this]
  omega
theorem exp_same : exp = Ogive.Exp := by
  have : INV = _root_.Ogive.INV := by funext k; rw [INV, _root_.Ogive.INV, ONE]
  funext x s n
  simp only [exp, Ogive.Exp, mul_same, this]
/-- The facts on a row with a grid. -/
structure Gridded (ρ : Row) : Prop where
  (L : ρ.L ≠ 0) (side : (model ρ).reach = ρ.side) (turn : ρ.m * ρ.D + 1 = q)
theorem gridded : ∀ ρ ∈ rows, ρ.L ≠ 0 → Gridded ρ := fun ρ h L =>
  have := (by decide +kernel : ∀ ρ ∈ rows, ρ.L ≠ 0 → (model ρ).reach = ρ.side ∧ ρ.m * ρ.D + 1 = q) ρ h L
  ⟨L, this.1, this.2⟩
theorem grid_eq {ρ : Row} (h : Gridded ρ) : (model ρ).grid = ⟨ρ.m, ρ.D, ρ.side, ρ.c, 2 ^ 155 / (2 * ρ.V)⟩ := by
  rw [_root_.Ogive.Row.grid, h.side, Row.m, if_neg h.L, show (model ρ).c = ρ.c from if_neg h.L]; rfl
theorem round_eq {ρ : Row} (h : Gridded ρ) {A : ℕ} (hA : A < q) (U : ℕ) : ρ.round A U = (model ρ).grid.round A U := by
  rw [grid_eq h]
  generalize e : (⟨ρ.m, ρ.D, ρ.side, ρ.c, 2 ^ 155 / (2 * ρ.V)⟩ : Ogive.Grid) = γ
  obtain ⟨N, D, H, C⟩ : γ.N = ρ.m ∧ γ.D = ρ.D ∧ γ.h = ρ.side ∧ γ.c = ρ.c := by subst e; exact ⟨rfl, rfl, rfl, rfl⟩
  have sc : γ.scale = ρ.scale := by subst e; rfl
  have gam : γ.gam = ρ.gam := by rw [Ogive.Grid.gam, Row.gam, sc, D, exp_same]
  have lam : γ.lam = ρ.lam := by rw [Ogive.Grid.lam, Row.lam, sc, D, exp_same]
  have c0 : γ.c0 = ρ.c0 := by rw [Ogive.Grid.c0, Row.c0, sc, D, C, exp_same, mul_same]
  have sd : γ.side = ρ.weights := by
    funext a b c d e f
    simp only [Ogive.Grid.side, Row.weights, upTo, gam, lam, H, ← mul_same, mul_one']
  have sg (X) : γ.signed X 5 4 5 = ρ.signed X := by rw [Ogive.Grid.signed, Row.signed, sc, exp_same]
  have up (Y : ℕ) : γ.signed (2 * Y + 1) 0 0 3 = exp (ρ.scale (2 * Y + 1)) 0 3 := by
    rw [Ogive.Grid.signed, if_neg (by omega), sc, exp_same, Nat.shiftRight_zero]; rfl
  have s : A - min (A / ρ.D) (ρ.m - 1) * ρ.D ≤ ρ.D := by
    have t := h.turn
    have d : 0 < ρ.D := Nat.pos_of_ne_zero fun z => by rw [z, Nat.mul_zero] at t; exact absurd t (by decide)
    rcases le_total (A / ρ.D) (ρ.m - 1) with c | c
    · have := Nat.mod_lt A d
      have := Nat.div_add_mod' A ρ.D
      rw [min_eq_left c]; omega
    · have m : 0 < ρ.m := Nat.pos_of_ne_zero fun z => by rw [z, Nat.zero_mul] at t; exact absurd t (by decide)
      rw [min_eq_right c, Nat.sub_mul]
      have := Nat.le_mul_of_pos_left ρ.D m
      omega
  unfold Row.round Ogive.Grid.round Ogive.Grid.weights Ogive.Grid.below
  simp only [N, D, H, sc, gam, lam, c0, sd, sg, ← exp_same, ← mul_same]
  generalize A - min (A / ρ.D) (ρ.m - 1) * ρ.D = s₀ at s ⊢
  generalize min (ρ.m - 1 - min (A / ρ.D) (ρ.m - 1)) ρ.side = cu
  generalize min (min (A / ρ.D) (ρ.m - 1) + 1) ρ.side = cd
  rw [show (if cu < ρ.side then (ρ.D : ℤ) - s₀ + cu * ρ.D else s₀ + cd * ρ.D) = (if cu < ρ.side then ρ.D + cu * ρ.D - s₀ else s₀ + cd * ρ.D : ℕ) by
    split
    · rw [Nat.cast_sub (by omega)]; push_cast; ring
    · push_cast; rfl, up]
theorem mapM_every {α β : Type} [Inhabited α] [Inhabited β] {n : ℕ} (f : ℕ → Option α) (F : Fin n → α → β) :
    ((List.range n).mapM f).map (fun k (p : Fin n) => F p k[p.val]!) = _root_.RimeCapped.every fun p => (f p).map (F p) := by
  unfold _root_.RimeCapped.every
  split
  · rename_i h
    rw [Refine.Ogive.Tools.mapM_some f (fun i => (f i).getD default) n fun i hi => by
      have := h ⟨i, hi⟩
      cases e : f i <;> simp_all, Option.map_some]
    refine congrArg _ (funext fun p => ?_)
    have := h p
    cases e : f p <;> simp_all [upTo]
  · rename_i h
    obtain ⟨p, hp⟩ := not_forall.1 h
    rw [Refine.Ogive.Tools.mapM_none f p.2 (by simpa using hp)]; rfl
variable (φ : Fns) {ρ : Row} (A : Mat) (G : Link) (toss : Bytes) (j : ℕ)
theorem onGrid_eq (hρ : ρ ∈ rows) (L : ρ.L ≠ 0) (r : ℕ) : (onGrid φ ρ A G toss j r).map (fun y => (y.y, fun p : Fin (6 * 256) => y.w p)) =
    ((model ρ).draw A ((cell (G.flow φ "first" ([toss, le 2 j] ++ [le 2 r])) 8 ·),
      fun p => cell (G.flow φ "round" ([toss, le 2 j] ++ [le 2 r, le 1 (p / 256)])) 14 (p % 256))).map
      fun y => (y, fun p => ((model ρ).value (image A y) p).val) := by
  have h := gridded ρ hρ L
  have lands := ((Ogive.Ints.grids _ (rows_same ▸ List.mem_map_of_mem hρ)).2 L).2.2.2
  unfold onGrid _root_.Ogive.Row.draw
  rw [_root_.Ogive.Row.firstTable, show (model ρ).V = ρ.V from rfl, ← planes_eq, Link.H, List.cons_append, List.cons_append, List.nil_append]
  cases planes _ _ _ with
  | none => rfl
  | some y =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    have im (x : Vec 6 ℤ) (p) : image A (fun p => y p.val, x) p = A.app (modq fun p => y p.val) p + (x p : ℤ) := rfl
    simp only [_root_.Ogive.Row.value, if_neg (show ¬ (model ρ).L = 0 from L)]
    generalize A.app (modq fun p => y p.val) = u at im ⊢
    have eu (p : Fin (6 * 256)) : entry u p = (u p).val := dif_pos p.2
    have pt : (model ρ).grid.point = ρ.point := by rw [grid_eq h]; rfl
    generalize hx : G.flow φ "round" = x
    have coin (p : ℕ) : num (G.H φ "round" [toss, le 2 j, le 2 r, le 1 (p / 256)] 3584) (14 * (p % 256)) 14 =
        Rime.le (cell (x [toss, le 2 j, le 2 r, le 1 (p / 256)]) 14 (p % 256)) := by rw [Link.H, hx, num_read _ (by omega)]
    simp only [coin]
    set f := fun p => ρ.round (entry u p) (Rime.le (cell (x [toss, le 2 j, le 2 r, le 1 (p / 256)]) 14 (p % 256))) with hf
    have at' (p : Fin (6 * 256)) : f p = (model ρ).grid.round (u p).val (Rime.le (cell (x [toss, le 2 j, le 2 r, le 1 (p / 256)]) 14 (p % 256))) := by
      rw [hf, ← round_eq h (ZMod.val_lt _), ← eu]
    have ev := mapM_every (n := 6 * 256) f fun p k => ρ.point k - (u p).val
    simp only [_root_.Ogive.Row.roundAt, pt, List.cons_append, List.nil_append, ← at', ← ev]
    cases e : (List.range 1536).mapM f with
    | none => rfl
    | some k =>
      simp only [Option.bind_some, Option.map_some, eu]
      refine congrArg _ (congrArg _ (funext fun p => ?_))
      have got : f p = some k[p.val]! := by
        have := mapM_every (n := 6 * 256) f fun _ k => k
        rw [show 6 * 256 = 1536 from rfl, e, _root_.RimeCapped.every] at this
        split at this
        · rename_i all
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (all p)
          have := congrFun (Option.some.inj this) p
          simp only [Option.map_id'] at hz this
          rw [hz] at this ⊢
          exact congrArg _ this.symm
        · cases this
      have := (lands _ _ _ (at' p ▸ got)).2.2
      have m : ρ.m = 16 * ρ.L := if_neg L
      have sp : (model ρ).span = 16 * ρ.L := if_neg L
      have lt := Int.emod_lt_of_pos k[p.val]! (show (0 : ℤ) < 16 * ρ.L by omega)
      rw [pt, show (model ρ).L = ρ.L from rfl] at this
      rw [im, show u p + ((ρ.point k[p.val]! - (u p).val : ℤ) : Fq) = (ρ.point k[p.val]! : ℤ) by simp, val_cast (by omega), m]
      rw [Nat.cast_mul, Nat.cast_ofNat, ← this, Int.toNat_natCast]
theorem some_range {α β γ : Type} (n : ℕ) {f : ℕ → Option α} {F : Fin n → Option β} {a : α → γ} {b : β → γ}
    (h : ∀ r : Fin n, (f r).map a = (F r).map b) : ((List.range n).findSome? f).map a = ((List.finRange n).findSome? F).map b := by
  rw [List.map_findSome?, List.map_findSome?, ← List.map_coe_finRange_eq_range, List.findSome?_map]
  exact congrArg (List.findSome? · _) (funext h)
theorem value_cells (L : ρ.L = 0) (w : Vec 6 Fq) (p : Fin (6 * 256)) : entry w p = ((model ρ).value w p).val := by
  have s : (model ρ).span = q := if_pos L
  rw [_root_.Ogive.Row.value, if_pos (show (model ρ).L = 0 from L), val_cast ((ZMod.val_lt _).trans_eq s.symm)]
  exact dif_pos p.2
theorem draws : Draws := fun φ ρ hρ => by
  refine ⟨fun τ seed sid U e => ?_, fun A G toss j => ⟨?_, noise_eq ..⟩⟩
  · subst e
    unfold piece model
    dsimp only
    split <;> rfl
  · unfold nonce
    dsimp only
    split
    · rename_i L
      simp only [onCells, Option.map_map, Function.comp_def, value_cells L, cell, List.append_nil]
    · exact some_range 1024 fun r => onGrid_eq φ A G toss j hρ ‹_› r
end Refine.Ogive.Play
