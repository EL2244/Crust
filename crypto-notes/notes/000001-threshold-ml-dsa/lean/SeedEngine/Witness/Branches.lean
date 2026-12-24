import SeedEngine.Proof.BranchFolds
import Mathlib.FieldTheory.Finite.GaloisField

/-! # The coins of a whole batch: witnesses and controls

The premise on the check can be met after any earlier rounds, with shapes that differ by name. The game can be won by a false row
and by false kept values, a true view is never a win, and the bound needs values that are fixed before the first call. -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Common Proof
open scoped ENNReal

/-! ## Rows of products -/

/-- One group for each row, with the scale 1, makes false rows show. -/
theorem alone_separates {Λ A B R : Type} [CommRing Λ] [Fintype R] {group : R → A × Option B} (h : Injective group) (row : R → Λ) :
    Separates group 1 row := fun a zero p e => by
  rwa [sum_eq_single_of_mem p (by simp [e]) fun p' hp ne => absurd (h ((mem_filter.1 hp).2.trans e.symm)) ne, Pi.one_apply,
    one_mul] at zero

section Products
variable (G : Rings) {Name Dg : Type} (earlier : Name → ℕ) (blocks : Name → G.Rg → List ℕ) (pos : G.R ↪ ℕ)
  (group : Name → G.Rg → G.R → G.A × Option G.B) (scale : Name → (c : G.Rg) → G.R → G.Λ c)
  (a b d : Name → Dg → List (((c : G.Rg) → ℕ → G.Λ c) × G.Coins) → ((c : G.Rg) → ℕ → G.Λ c) → (c : G.Rg) → G.R → G.Λ c)

/-- The check of rows `a_p b_p - d_p` that read all earlier rounds. Row `p` stands at the entry `pos p` of the first slot, and
a string holds its values by ring and position. -/
def productRows : Checking G Name Dg ((c : G.Rg) → ℕ → G.Λ c) where
  earlier := earlier
  height x := univ.sup fun c => (blocks x c).length
  folds _ _ := True
  blocks := blocks
  group := group
  scale := scale
  rows x g t e c p := a x g t e c p * b x g t e c p - d x g t e c p
  start x g t e c ω := ⟨fun s => if s = G.base then Function.extend pos (fun p => ω p * a x g t e c p) 0 else 0,
    fun _ => Function.extend pos (b x g t e c) 0, fun s => if s = G.base then ∑ p, ω p * d x g t e c p else 0⟩
  mask := 0
  kept _ c e := e c
  opened _ c e _ := e c 0

/-- **The premise can be met.** Rows of products meet the premise for any number of earlier rounds and any block counts under each
name that leave room for all rows, if false rows make their groups false. -/
theorem productRows_ok (hν : ∀ c, Nodes (G.node c)) (hb : ∀ x c, ∀ n ∈ blocks x c, 1 ≤ n ∧ n ≤ 8)
    (room : ∀ x c p, pos p < (blocks x c).prod)
    (sep : ∀ x c g t e, Separates (group x c) (scale x c) fun p => a x g t e c p * b x g t e c p - d x g t e c p) :
    (productRows G earlier blocks pos group scale a b d).Ok := by
  refine ⟨hν, fun x c => ⟨hb x c, le_sup (f := fun c => (blocks x c).length) (mem_univ c), fun g t e => ⟨sep x c g t e, fun _ ω => ?_⟩⟩⟩
  have inn : inner (blocks x c).prod (Function.extend pos (fun p => ω p * a x g t e c p) 0) (Function.extend pos (b x g t e c) 0) =
      ∑ p, ω p * a x g t e c p * b x g t e c p :=
    (sum_of_injOn pos pos.injective.injOn (fun p _ => mem_range.2 (room x c p))
      (fun i _ no => by rw [extend_apply' _ _ _ fun ⟨p, e⟩ => no ⟨p, by simp, e⟩, Pi.zero_apply, zero_mul])
      fun p _ => by rw [pos.injective.extend_apply, pos.injective.extend_apply]).symm
  rw [Triple.error, sum_eq_single G.base (fun s _ ne => by simp [productRows, ne, inner]) (by simp)]
  simp only [productRows, if_true, inn, mul_sub, sum_sub_distrib, mul_assoc]
end Products

/-- A check on strings `Str`, read on what the rounds hold. The map `read` may use expansions and the coins of trees. -/
def readAs {G : Rings} {Name Dg Str Str' : Type} (F : Checking G Name Dg Str) (read : Str' → Str) : Checking G Name Dg Str' :=
  { F with
    rows := fun x g t e => F.rows x g (t.map (Prod.map read id)) (read e)
    start := fun x g t e => F.start x g (t.map (Prod.map read id)) (read e)
    kept := fun x c e => F.kept x c (read e)
    opened := fun x c e => F.opened x c (read e) }

/-- **The premise carries over** to rows that read the replies, the expansions and the coins of the trees of a batch. -/
theorem readAs_ok {G : Rings} {Part Coin Str : Type} (S : Calling Part) (F : Checking G S.Name S.Dg Str) (ok : F.Ok)
    (read : S.Said Coin → Str) : (readAs F read).Ok :=
  ⟨ok.1, fun x c => ⟨(ok.2 x c).1, (ok.2 x c).2.1, fun g _ _ => (ok.2 x c).2.2 g _ _⟩⟩

/-- One ring and one slot. -/
@[reducible] def oneRing (Λ A B R : Type) [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] [Fintype A] [Fintype B] [Fintype R]
    (ν : ℕ → Λ) : Rings where
  Rg := Unit
  σ := Unit
  A := A
  B := B
  R := R
  Λ _ := Λ
  node _ := ν
  base := ()

/-- The check of products of values of `V` in `N` groups of `n` lanes along `θ`, with one weight for each group and `x` earlier
rounds under the name `x`. -/
def laneRows {V Λ Dg : Type} [CommRing V] [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] [Algebra V Λ] (ν : ℕ → Λ) (N : ℕ) {n : ℕ}
    (θ : Fin n → Λ) (blocks : ℕ → List ℕ) (a b d : ℕ → Dg → List ((Unit → ℕ → Λ) × (oneRing Λ (Fin N) Unit (Fin N × Fin n) ν).Coins) →
      (Unit → ℕ → Λ) → Fin N × Fin n → V) : Checking (oneRing Λ (Fin N) Unit (Fin N × Fin n) ν) ℕ Dg (Unit → ℕ → Λ) :=
  productRows (oneRing Λ (Fin N) Unit (Fin N × Fin n) ν) id (fun x _ => blocks x)
    (finProdFinEquiv.toEmbedding.trans Fin.valEmbedding) (fun _ _ p => (p.1, none)) (fun _ _ p => θ p.2)
    (fun x g t e _ p => algebraMap V Λ (a x g t e p)) (fun x g t e _ p => algebraMap V Λ (b x g t e p))
    fun x g t e _ p => algebraMap V Λ (d x g t e p)

/-- **Groups of lanes meet the premise,** if `θ` is independent over `V` and the blocks leave room for all rows. -/
theorem laneRows_ok {V Λ Dg : Type} [CommRing V] [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] [Algebra V Λ] {ν : ℕ → Λ} (hν : Nodes ν)
    (N : ℕ) {n : ℕ} {θ : Fin n → Λ} (free : LinearIndependent V θ) {blocks : ℕ → List ℕ} (hb : ∀ x, ∀ m ∈ blocks x, 1 ≤ m ∧ m ≤ 8)
    (room : ∀ x, N * n ≤ (blocks x).prod) (a b d) : (laneRows (V := V) (Dg := Dg) ν N θ blocks a b d).Ok :=
  productRows_ok _ _ _ _ _ _ _ _ _ (fun _ => hν) (fun x _ => hb x) (fun x _ p => (finProdFinEquiv p).is_lt.trans_le (room x))
    fun x _ g t e => lanes V _ _ _ _ _ θ free _ (fun p : Fin N × Fin n => some p.2) _
      (fun _ _ ne e => ⟨_, _, rfl, rfl, fun k => ne (Prod.ext (Prod.mk.inj e).1 k)⟩)
      fun p _ => ⟨a x g t e p * b x g t e p - d x g t e p, by simp⟩

local instance fieldFinite (p l : ℕ) [Fact p.Prime] : Fintype (GaloisField p l) := Fintype.ofFinite _

/-- **Groups of 256 bits at full size.** Take `2²⁰` rows of products of bits in the field of `2²⁵⁶` elements, in 4096 groups along a
basis. Under the name `x` there are seven levels or eight, as `x` is even or odd. For all bits, which may read the earlier
rounds, the premise holds. -/
theorem bitGroups_ok (Dg : Type) (ν : ℕ → GaloisField 2 256) (hν : Nodes ν) :
    ∃ θ : Module.Basis (Fin 256) (ZMod 2) (GaloisField 2 256), ∀ a b d, (laneRows (V := ZMod 2) (Dg := Dg) ν 4096 θ
      (fun x => if x % 2 = 0 then [8, 8, 8, 8, 8, 8, 5] else [8, 8, 8, 8, 8, 4, 4, 3]) a b d).Ok :=
  let θ := Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 256) (GaloisField.finrank 2 (n := 256) (by norm_num))
  ⟨θ, laneRows_ok hν _ θ.linearIndependent (fun x m hm => by split_ifs at hm <;> simp at hm <;> omega)
    fun x => by split_ifs <;> norm_num⟩

/-! ## The game can be won -/
namespace Seventeen

instance prime17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- The nodes 0 to 14 modulo 17. -/
def ν : ℕ → ZMod 17 := fun m => (m : ZMod 17)

theorem nodes : Nodes ν := fun m hm m' hm' ne =>
  (sub_ne_zero.2 fun e => ne (by have := (ZMod.natCast_eq_natCast_iff' ..).1 e; omega)).isUnit

private theorem inv_of {a b : ZMod 17} (h : a * b = 1) : Ring.inverse a = b := by
  rw [Ring.inverse_eq_inv]; exact inv_eq_of_mul_eq_one_right h

private theorem l0 : lag ν 3 0 16 = 3 := by
  rw [lag, show (range 3).erase 0 = {1, 2} by decide, prod_pair (by decide), inv_of (a := ν 0 - ν 1) (b := 16) (by decide),
    inv_of (a := ν 0 - ν 2) (b := 8) (by decide)]
  decide
private theorem l1 : lag ν 3 1 16 = 14 := by
  rw [lag, show (range 3).erase 1 = {0, 2} by decide, prod_pair (by decide), inv_of (a := ν 1 - ν 0) (b := 1) (by decide),
    inv_of (a := ν 1 - ν 2) (b := 16) (by decide)]
  decide
private theorem l2 : lag ν 3 2 16 = 1 := by
  rw [lag, show (range 3).erase 2 = {0, 1} by decide, prod_pair (by decide), inv_of (a := ν 2 - ν 0) (b := 9) (by decide),
    inv_of (a := ν 2 - ν 1) (b := 1) (by decide)]
  decide

/-- The integers modulo 17 as the one check ring. -/
abbrev ring : Rings := oneRing (ZMod 17) Unit Unit Unit ν

/-- One row with the value `r`, one level of two blocks, and as many earlier rounds as the name says. -/
def check (r : ZMod 17) : Checking ring ℕ Unit (ℕ → ZMod 17) where
  earlier := id
  height _ := 1
  folds _ _ := True
  blocks _ _ := [2]
  group _ _ _ := ((), none)
  scale := 1
  rows _ _ _ _ _ _ := r
  start _ _ _ _ _ ω := ⟨0, 0, fun _ => -(ω () * r)⟩
  mask := 0
  kept _ _ e := e
  opened _ _ e _ := e 0

theorem check_ok (r : ZMod 17) : (check r).Ok :=
  ⟨fun _ => nodes, fun _ _ => ⟨by simp [check], le_rfl, fun _ _ _ => ⟨alone_separates (fun _ _ _ => rfl) _, fun _ ω => by
    simp [check, Triple.error, inner]⟩⟩⟩

/-- The last three rounds: the weight 1, the kept values `k` with the coin 16, and Open with the reply 0. -/
def tail (k : ℕ → ZMod 17) : List ((ℕ → ZMod 17) × ring.Coins) :=
  [(0, fun _ => ((1, 1), 0)), (k, fun _ => ((0, 0), 16)), (0, 0)]

private theorem wins (r : ZMod 17) (k : ℕ → ZMod 17) (before) (false : r ≠ 0 ∨ k 1 ≠ 0)
    (zero : 3 * r + (3 * k 1 - (14 * k 1 + k 2)) = 0) : (check r).Fooled before.length () (before ++ tail k) := by
  refine ⟨before, 0, fun _ => ((1, 1), 0), [(k, fun _ => ((0, 0), 16)), (0, 0)], (), rfl, rfl, ?_⟩
  dsimp only
  rw [if_pos (show (check r).folds before.length () from trivial)]
  simp only [check]
  refine ⟨(0, 0), rfl, false.imp (fun h e => h (congrFun e ())) fun h => .inl ?_, fun i => ?_⟩
  · exact fun e => h (by simpa [Triple.part, inner, fold] using e.1 1 (by decide))
  · cases i with
    | some t => simp [Triple.levels, Triple.tested, Triple.next, fold]
    | none =>
      simp only [Triple.levels, Triple.tested, Triple.next, univ_unique, sum_singleton, if_true]
      norm_num [show Ico 1 3 = {1, 2} by decide, show Ico 1 2 = {1} by decide, l0, l1, l2, weigh]
      linear_combination zero
end Seventeen
open Seventeen

/-- **A false row can win after earlier rounds.** Modulo 17, after any earlier rounds, a view with a false row and a lucky coin
counts as a win of a check that meets the premise. -/
theorem falseRow_wins (before) : (check 1).Ok ∧ (check 1).Fooled before.length () (before ++ tail fun m => if m = 2 then 3 else 0) :=
  ⟨check_ok 1, wins 1 _ before (.inl one_ne_zero) (by decide)⟩

/-- **False kept values can win under true rows.** Modulo 17, after any earlier rounds, a view with a true row, the false kept
values -1 and -6 and a lucky coin counts as a win. -/
theorem falseKept_wins (before) :
    (check 0).Ok ∧ (check 0).Fooled before.length () (before ++ tail fun m => if m = 1 then -1 else -6) :=
  ⟨check_ok 0, wins 0 _ before (.inr (by decide)) (by decide)⟩

/-- **A false product can win.** With one layer, leaves 1 and the first claim 0, the part `(1, 0)` with the coin 0 counts as a
win, for each name, view and dealer. -/
theorem falseProduct_wins {Name Dg View D K : Type} [CommRing K] [Nontrivial K] (x : Name) (g : Dg) (t : View) (p : D) :
    (⟨1, 1, 0, 0⟩ : Proving Name Dg View D K).Fooled x g t p [((1, 0), 0)] := by
  refine ⟨by simp [parts], by simp, fun i hi _ => ?_, by simp [parts, Stage.after, Stage.step, Stage.Ends, extend]⟩
  obtain rfl : i = 0 := by simpa [parts] using hi
  simp [Stage.after]

/-- One dealer whose list is the part `a`, and one opened coin, in each round. -/
@[reducible] def oneList (Dg : Type) [Fintype Dg] [Nonempty Dg] {Part : Type} (a : Part) : Calling Part where
  Name := Unit
  Dg := Dg
  Str := Unit
  D := Unit
  O := Unit
  Wide := Bool
  opens _ _ _ := some ()
  lists _ _ _ _ := [a]
  most := 1
  short _ _ _ _ := le_rfl

/-- **Both tests see the calls of the round.** After two replies the test on trees sees the list of the second round behind one
earlier round, and the test on the chain sees an expansion and a list in each round. -/
theorem lists_reached (Dg Coins Coin : Type) [Fintype Dg] [Nonempty Dg] [Fintype Coins] [Nonempty Coins] [Fintype Coin]
    [Nonempty Coin] {Part : Type} (a : Part) :
    ((oneList Dg a).oracle Coins Coin).law (Calling.cheats (fun _ _ _ => False)
      (fun _ _ t _ l => t.length = 1 ∧ l.map Prod.fst = [a]) (pure ((), [(), ()]))) True = 1 ∧
    ((oneList Dg a).oracle Coins Coin).law (Calling.cheats
      (fun _ _ t => t.length = 2 ∧ ∀ r ∈ t, r.1.wide ≠ none ∧ (r.1.tree ()).map Prod.fst = [a]) (fun _ _ _ _ _ => False)
      (pure ((), [(), ()]))) True = 1 := by
  have one : (univ : Finset Unit).toList = [()] := by simp
  refine ⟨Chain.law_eq_one _ _ fun f b hb => ?_, Chain.law_eq_one _ _ fun f b hb => ?_⟩ <;>
    simp only [Calling.cheats, Calling.walk, one, Calling.trees, Calling.grow, Calling.expand, pure_bind, bind_assoc] at hb <;>
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb
  · exact .inr ⟨[_], _, [], (), rfl, rfl, by simp⟩
  · exact .inl ⟨rfl, by simp⟩

/-! ## True views -/

/-- **A true view is no win.** If in each ring the rows are zero, and the kept and opened values are true where the ring folds,
the view does not count as a win. -/
theorem trueView_no_win {G : Rings} {Name Dg Str : Type} (F : Checking G Name Dg Str) (x : Name) (g : Dg) (before e α rest)
    (len : before.length = F.earlier x) (h : ∀ c,
      let first := F.start x g before e c (weigh (F.group x c) (F.scale x c) (α c).1)
      let step (l : ℕ) := (rest[l]?.map fun r => (fun m => F.mask x g c l m + F.kept x c r.1 m, (r.2 c).2)).getD 0
      F.rows x g before e c = 0 ∧ (F.folds x c → first.Kept (G.node c) G.base (F.blocks x c) step ∧ ∀ last ∈ rest[F.height x]?,
        F.opened x c last.1 = fun s => (Triple.levels (G.node c) G.base (F.blocks x c) first step).X s 0)) :
    ¬ F.Fooled x g (before ++ (e, α) :: rest) := by
  rintro ⟨before', e', α', rest', c, k, len', win⟩
  obtain ⟨rfl, k'⟩ := List.append_inj k (len.trans len'.symm)
  cases k'
  obtain ⟨row, true⟩ := h c
  split_ifs at win with folds
  · obtain ⟨last, hl, false, -⟩ := win
    exact false.elim (· row) (·.elim (· (true folds).1) (· ((true folds).2 last hl)))
  · exact win.1 row

/-! ## Values fixed late -/
namespace Late
variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] (ν : ℕ → Λ) (Dg K : Type) [Fintype Dg] [Nonempty Dg]

/-- One name, one reply, no dealer and no opened coin. -/
@[reducible] def plain : Calling (K × K) where
  Name := Unit
  Dg := Dg
  Str := Unit
  D := Empty
  O := Empty
  Wide := Unit
  opens _ _ _ := none
  lists _ _ _ _ := []
  most := 0
  short _ _ _ _ := le_rfl

/-- Two rows with the values `r`, one weight for each, and no fold. -/
def check (r : Fin 2 → Λ) : Checking (oneRing Λ (Fin 2) Unit (Fin 2) ν) Unit Dg ((plain Dg K).Said K) where
  earlier := 0
  height := 0
  folds _ _ := False
  blocks _ _ := []
  group _ _ p := (p, none)
  scale := 1
  rows _ _ _ _ _ := r
  start _ _ _ _ _ _ := ⟨0, 0, 0⟩
  mask := 0
  kept := 0
  opened := 0

/-- False rows that the weights `α` cancel. -/
def pick (α : Fin 2 → Λ) : Fin 2 → Λ := if α = 0 then 1 else ![α 1, -α 0]

theorem pick_wins (g : Dg) (e) (a : (oneRing Λ (Fin 2) Unit (Fin 2) ν).Coins) :
    (check ν Dg K (pick (a ()).1.1)).Fooled () g [(e, a)] := by
  refine ⟨[], e, a, [], (), rfl, rfl, ?_⟩
  simp only [check, if_false, weigh, Fin.sum_univ_two, pick]
  split_ifs with k
  · simp [k]
  · refine ⟨fun h => k (funext fun i => ?_), by simp; ring⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    fin_cases i <;> simp_all

/-- The values of the rows are fixed after two calls, as seeds are if no fresh salt follows their choice. -/
def late : Prog (plain Dg K).Ask ((plain Dg K).Ans (oneRing Λ (Fin 2) Unit (Fin 2) ν).Coins K) Prop := do
  let g : Dg ← call (Calling.Ask.name ())
  let a : Dg × (oneRing Λ (Fin 2) Unit (Fin 2) ν).Coins ← call (Calling.Ask.chain 1 g ())
  Calling.cheats (check ν Dg K (pick (a.2 ()).1.1)).Fooled (fun _ _ _ _ _ => False) (pure ((), [()]))
end Late

/-- **Control.** The bound needs values that are fixed before the first call. Each check of two rows meets the premise, and rows
that are fixed after two calls win with chance one. -/
theorem late_wins {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] (ν : ℕ → Λ) (hν : Nodes ν) (Dg K : Type) [Fintype Dg]
    [Nonempty Dg] [Fintype K] [Nonempty K] :
    (∀ r, (Late.check ν Dg K r).Ok) ∧ ((Late.plain Dg K).oracle _ K).law (Late.late ν Dg K) True = 1 := by
  refine ⟨fun r => ⟨fun _ => hν, fun _ _ => ⟨by simp [Late.check], le_rfl, fun _ _ _ =>
    ⟨alone_separates (fun _ _ e => congrArg Prod.fst e) _, False.elim⟩⟩⟩, Chain.law_eq_one _ _ fun f b hb => ?_⟩
  have none : (univ : Finset Empty).toList = [] := by simp
  simp only [Late.late, Calling.cheats, Calling.walk, none, Calling.trees, pure_bind, bind_assoc] at hb
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb
  exact .inl (Late.pick_wins ..)

end SeedEngine.Witness
