import Stateless.Steps.Proof.Completes.Links
import Nunatak.Engine.Proof.Facts.Dealer
/-! # The values and messages of an honest session

On fixed answers, a session among three honest parties has one list of views, and so one set of streams, halves, shares,
proofs and messages. This file writes them out, and shows that the relations of the three proofs hold. -/
noncomputable section
namespace Stateless.Steps.Honest
open Classical Finset Function Common
open Nunatak.Adder (Bit)
open Nunatak.Engine (B32 B64 LevelVals FinalPair encodeTag Check.Holds)
open Nunatak.Engine.Check.Field (test)
open Stateless.Sessions (Item Poly Tag)

theorem place_cases (y : Place) : y = 0 ∨ y = 1 ∨ y = 2 := by revert y; decide
theorem evaluator_cases {y : Place} (h : y ≠ 0) : y = 1 ∨ y = 2 := by revert y; decide
theorem across_one : across 1 = 2 := rfl
theorem across_two : across 2 = 1 := rfl
theorem across_ne {y : Place} (h : y ≠ 0) : across y ≠ 0 ∧ across y ≠ y ∧ across (across y) = y := by revert y; decide

theorem at_lt (x : Planes) (k : Fin 64) (i : Fin 1536) {j : ℕ} (h : j < 256) : x.at k i j = x k i ⟨j, h⟩ := dif_pos h
theorem at_add (x x' : Planes) (k : Fin 64) (i : Fin 1536) (j : ℕ) : (x + x').at k i j = x.at k i j + x'.at k i j := by
  unfold Planes.at; split_ifs
  · rfl
  · exact (add_zero _).symm

theorem openerRel₂_congr {C : Circuit} (hO : C.Order) (one : Bit) (r : ℕ) {e e' : ℕ → Bit} (sent : ℕ → Bit)
    (h : ∀ j o, C.opens[j]? = some o → o.round ≤ C.E → e j = e' j) : C.openerRel₂ one r e sent = C.openerRel₂ one r e' sent := by
  refine List.map_congr_left fun o ho => ?_
  have := (hO.opens (List.mem_zipIdx_iff_getElem?.1 ho)).2.1
  rw [Circuit.before_congr fun j o' k hr => h j o' k (by omega)]

namespace Scene
variable {P : Setup} {Q : Type} {R : Q → Type} (w : Scene P Q R)

/-! ## The adder -/

/-- Streams A and B of round `m`. -/
def a (m : ℕ) : Planes := if m ≤ w.s.C.E + 1 then w.dr (.adder w.s.S.E₂ (w.V m)) else 0
def b (m : ℕ) : Planes := if m ≤ w.s.C.E + 1 then w.dr (.adder w.s.S.E₁ (w.V m)) else 0
/-- The inputs of the adder. -/
def iA (k : Fin 64) (i : Fin 1536) : ℕ := pieceIndex w.A w.s w.l w.h.pieces w.s.S.E₂ k i
def iB (k : Fin 64) (i : Fin 1536) : ℕ := pieceIndex w.A w.s w.l w.h.pieces w.s.S.E₁ k i
def r (k : Fin 64) (i : Fin 1536) : ℕ := publicPart w.A w.s w.l w.h.pieces w.g k i
/-- The halves of `E₁` and of `E₂`. -/
def h₁ (k : Fin 64) (i : Fin 1536) : List Bit := w.s.C.first (w.iA k i) fun n => (w.a n).at k i
def h₂ (k : Fin 64) (i : Fin 1536) : List Bit := w.s.C.dealt (w.h₁ k i) (w.iB k i) fun n => (w.b n).at k i
def half (y : Place) : Fin 64 → Fin 1536 → List Bit := if y = 1 then w.h₁ else w.h₂
/-- The opened values. -/
def e (k : Fin 64) (i : Fin 1536) : ℕ → Bit := w.s.C.opened (w.h₁ k i) (w.h₂ k i) (w.r k i) (w.s.C.E + 1)
/-- The share of an opening that the evaluator in place `y` sends. -/
def sh (y : Place) (k : Fin 64) (i : Fin 1536) (o : Opening) : Bit :=
  w.s.C.share (if y = 1 then 1 else 0) (w.half y k i) (w.r k i) (w.e k i) o
/-- The shares of round `n`, and those of the rounds before `n`. -/
def shares (y : Place) (n : ℕ) : Planes := fun k i j =>
  if w.s.Uses k i ∧ w.s.C.opensIn n j then (w.s.C.opens[(j : ℕ)]?).elim 0 (w.sh y k i) else 0
def upTo (y : Place) (n : ℕ) : Planes := fun k i j =>
  if w.s.Uses k i then (w.s.C.opens[(j : ℕ)]?).elim 0 fun o => if o.round < n then w.sh y k i o else 0 else 0
/-- The dealt halves of round `n`, and those of the rounds before `n`. -/
def dealtAt (n : ℕ) : Planes := fun k i j => if w.s.Uses k i ∧ w.s.C.dealtIn n j then (w.h₂ k i).getD j 0 else 0
def gotTo (n : ℕ) : Planes := fun k i j => if w.s.Uses k i ∧ ∃ m < n, w.s.C.dealtIn m j then (w.h₂ k i).getD j 0 else 0

theorem upTo_succ (y : Place) (n : ℕ) : w.upTo y n + w.shares y n = w.upTo y (n + 1) := by
  funext k i j
  simp only [Pi.add_apply, upTo, shares, Circuit.opensIn_iff]
  rcases w.s.C.opens[(j : ℕ)]? with _ | o
  · simp
  · by_cases hu : w.s.Uses k i
    · simp only [hu, if_true, Option.elim_some, true_and, Option.some.injEq, exists_eq_left']
      split_ifs <;> first | omega | simp
    · simp [hu]

theorem upTo_congr (y : Place) {n n' : ℕ} (h : ∀ m, 1 ≤ m → m ≤ w.s.C.E + 1 → (m < n ↔ m < n')) : w.upTo y n = w.upTo y n' := by
  funext k i j
  simp only [upTo]
  rcases e : w.s.C.opens[(j : ℕ)]? with _ | o
  · rfl
  · have := w.s.order.opens e
    simp only [Option.elim_some, h _ this.1 this.2.1]

theorem upTo_zero (y : Place) : w.upTo y 0 = 0 := by
  funext k i j
  simp only [upTo]
  rcases w.s.C.opens[(j : ℕ)]? with _ | o <;> simp

theorem gotTo_succ (n : ℕ) : w.gotTo n + w.dealtAt n = w.gotTo (n + 1) := by
  funext k i j
  simp only [Pi.add_apply, gotTo, dealtAt, Circuit.dealtIn_iff]
  rcases w.s.C.gates[(j : ℕ)]? with _ | ⟨m, g⟩
  · simp
  · cases g with
    | deal y z l =>
      by_cases hu : w.s.Uses k i
      · simp only [hu, Option.some.injEq, Prod.mk.injEq, Gate.deal.injEq, exists_and_left, exists_eq', and_true, true_and,
          exists_eq_right']
        split_ifs <;> first | omega | simp
      · simp [hu]
    | _ => simp

theorem gotTo_congr {n n' : ℕ} (h : ∀ m ≤ w.s.C.E, (m < n ↔ m < n')) : w.gotTo n = w.gotTo n' := by
  funext k i j
  have (m) (hm : w.s.C.dealtIn m j) : m ≤ w.s.C.E := by
    obtain ⟨y, z, l, e⟩ := Circuit.dealtIn_iff.1 hm; exact (w.s.order.deal e).1
  have e : (∃ m < n, w.s.C.dealtIn m j) ↔ ∃ m < n', w.s.C.dealtIn m j :=
    exists_congr fun m => and_congr_left fun hm => h m (this m hm)
  simp only [gotTo, e]

theorem gotTo_zero : w.gotTo 0 = 0 := by funext k i j; simp [gotTo]

variable {w} {k : Fin 64} {i : Fin 1536}
theorem upTo_at (hu : w.s.Uses k i) (y : Place) {n j : ℕ} {o : Opening} (e : w.s.C.opens[j]? = some o) (hn : o.round < n) :
    (w.upTo y n).at k i j = w.sh y k i o := by
  have := (List.getElem?_eq_some_iff.1 e).1
  have := w.s.order.opens_le
  rw [at_lt _ _ _ (by omega : j < 256)]
  simp only [upTo, hu, if_true, e, Option.elim_some, hn]

theorem seen_at (hu : w.s.Uses k i) {y : Place} (hy : y ≠ 0) {n n' j : ℕ} {o : Opening} (e : w.s.C.opens[j]? = some o)
    (hn : o.round < n) (hn' : o.round < n') : (w.upTo y n + w.upTo (across y) n').at k i j = w.e k i j := by
  rw [at_add, upTo_at hu _ e hn, upTo_at hu _ e hn', Scene.e, w.s.order.opened_eq _ _ _ e]
  obtain rfl | rfl := evaluator_cases hy
  · rfl
  · exact add_comm _ _

theorem gotTo_at (hu : w.s.Uses k i) {n m j : ℕ} (hm : m < n) (e : w.s.C.dealtIn m j) :
    (w.gotTo n).at k i j = (w.h₂ k i).getD j 0 := by
  obtain ⟨y, z, l, e'⟩ := Circuit.dealtIn_iff.1 e
  have := Circuit.lt_of_gate e'
  have := w.s.order.gates_le
  rw [at_lt _ _ _ (by omega : j < 256)]
  exact if_pos ⟨hu, m, hm, e⟩

/-! ## The proofs -/
variable (w)
/-- The key of the evaluators. -/
def pair : KeyName := .pair s(w.s.S.E₁, w.s.S.E₂)
/-- The keys, salt, view and tables of the proof of the party in place `x`. -/
def k₁ (x : Place) : KeyName := .seed (if x = 0 then w.s.S.E₂ else w.s.party (across x))
def k₂ (x : Place) : KeyName := if x = 0 then .seed w.s.S.E₁ else w.pair
def salt (x : Place) : B32 := w.dr (.salt (w.k₂ x) (w.V 0))
def VP (x : Place) : B64 :=
  w.ro (.prover x (w.V (w.s.C.E + 1)) (if x = 0 then none else some (w.salt x, w.shares x (w.s.C.E + 1))))
def T₁ (x : Place) : Side :=
  tables w.s fun k i => if x = 0 then w.s.C.dealerRel true (w.h₁ k i) else w.s.C.openerRel₁ (w.half x k i)
def T₂ (x : Place) : Side := tables w.s fun k i => if x = 0 then w.s.C.dealerRel false (w.h₂ k i) else
  w.s.C.openerRel₂ (if x = 1 then 1 else 0) (w.r k i) (w.e k i) ((w.upTo x (w.s.C.E + 2)).at k i)
/-- Its levels, coins and pairs. -/
def lv (x : Place) : Fin 5 → LevelVals P.F := w.levels (w.salt x) (w.k₁ x) (w.k₂ x) (w.VP x) (w.T₁ x) (w.T₂ x)
def cn (x : Place) : Coins P := w.coins (w.salt x) (w.k₁ x) (w.k₂ x) (w.VP x) (w.T₁ x) (w.T₂ x)
def p₁ (x : Place) : FinalPair P.F := w.pairOne (w.salt x) (w.k₁ x) (w.k₂ x) (w.VP x) (w.T₁ x) (w.T₂ x)
def p₂ (x : Place) : FinalPair P.F := w.pairTwo (w.salt x) (w.k₁ x) (w.k₂ x) (w.VP x) (w.T₁ x) (w.T₂ x)

theorem shape₁ (x : Place) (k : Fin 64) (i : Fin 1536) : (if x = 0 then w.s.C.dealerRel true (w.h₁ k i) else
    w.s.C.openerRel₁ (w.half x k i)).map (·.1.length) = w.s.relShape x := by
  split_ifs with h
  exacts [h ▸ w.s.shape_dealer _ _, w.s.shape_opener₁ h _]

theorem shape₂ (x : Place) (k : Fin 64) (i : Fin 1536) : (if x = 0 then w.s.C.dealerRel false (w.h₂ k i) else
    w.s.C.openerRel₂ (if x = 1 then 1 else 0) (w.r k i) (w.e k i) ((w.upTo x (w.s.C.E + 2)).at k i)).map (·.1.length) =
      w.s.relShape x := by
  by_cases h : x = 0
  · rw [if_pos h, h]; exact w.s.shape_dealer _ _
  · rw [if_neg h]; exact w.s.shape_opener₂ h ..

theorem T₁_sum (x : Place) : (w.T₁ x).1.sum = w.s.slots x := w.s.tables_sum (w.shape₁ x)

/-- Each of the three proofs passes its test. -/
theorem tested (x : Place) : test P.F (w.p₁ x) (w.p₂ x) := by
  refine w.passes _ _ _ _ _ _ ((w.s.tables_shape (w.shape₂ x)).trans (w.s.tables_shape (w.shape₁ x)).symm)
    ((w.T₁_sum x).trans_le (w.valid.slots_le x)) ((w.valid.tables_holds (w.shape₁ x) (w.shape₂ x)).2 fun k i hu => ?_)
  by_cases h : x = 0
  · rw [if_pos h, if_pos h, Circuit.hold_dealer]
    exact fun _ _ _ _ _ e => w.s.order.dealt _ _ _ e
  · rw [if_neg h, if_neg h, Circuit.hold_opener]
    exact fun j o e => upTo_at hu x e (by have := (w.s.order.opens e).2.1; omega)

/-! ## The messages -/

/-- An evaluator's halves of `η`, the dealer's MAC on them, and the dealer's tags for it. -/
def tops (y : Place) : Tops := topsOf w.s (w.half y)
def mac (y : Place) : P.F.E := P.mac (w.dr (.etaKey (w.s.party y) (w.V (w.s.C.E + 1)))) (w.tops y)
def tagsFor (y : Place) (k : Fin 64) : Poly → Tag := if w.s.kind = .attempts ∧ (k : ℕ) < w.s.list.length then
  w.tags w.l (w.s.party y) (w.s.party (across y)) (w.s.item k) else 0
def planes (y : Place) : Planes := fun k i j => if hj : (j : ℕ) < 4 then w.tops y k i ⟨j, hj⟩ else 0

/-- The plain message of reply `n` from place `x` to place `y`, for `n` up to `E + 3`. -/
def body (n : ℕ) (x y : Place) : Body P :=
  let E := w.s.C.E
  if n ≤ E then (if x = 0 then w.dealtAt n else w.shares x n, 0)
  else if n = E + 1 then
    if x = 0 then (0, w.lv 0, w.cn 0, 0, 0, w.mac y, fun k p => encodeTag (w.tagsFor y k p))
    else if y = 0 then (0, 0, w.cn x, w.VP x, 0) else (w.shares x n, w.lv x, 0)
  else if n = E + 2 then
    if x = 0 then (0, 0, 0, w.ro (.verdict (w.VP (across y)) (w.cn (across y))), w.p₁ (across y), 0, 0)
    else (0, 0, 0, w.ro (.used (w.cn 0)), if x = 1 then w.p₁ 0 else w.p₂ 0, 0, 0)
  else (w.planes x, 0, 0, 0, 0, w.mac x, 0)
/-- The message as its receiver reads it. -/
def read (n : ℕ) (x y : Place) : Body P := shape w.s n x y (w.body n x y)
/-- The messages of reply `n` on their links, and as they are read. -/
def sent (n : ℕ) (x y : Place) : Option (Wire P) :=
  if w.s.Due n x y then some (w.onLink n (w.V n) x y (w.body n x y)) else none
def inbox (n : ℕ) (y x : Place) : Option (Payload P) := if w.s.Due n x y then some (.sealed (w.read n x y)) else none

theorem ev_bodyFrom {n : ℕ} {x y : Place} (h : w.s.Due n x y) : ev w.o (bodyFrom (w.inbox n y) x) = some (w.read n x y) := by
  simp only [bodyFrom, inbox, if_pos h]; rfl

theorem read_dealt {n : ℕ} (hn : n ≤ w.s.C.E) : (w.read n 0 2).bits = w.dealtAt n := by
  funext k i j
  simp only [read, shape, Body.bits, body, if_pos hn, if_true, dealtAt]
  split_ifs <;> rfl

theorem read_shares {n : ℕ} (hn : n ≤ w.s.C.E + 1) {y : Place} (hy : y ≠ 0) :
    (w.read n (across y) y).bits = w.shares (across y) n := by
  have e : (w.body n (across y) y).1 = w.shares (across y) n := by
    simp only [body, if_neg (across_ne hy).1, if_neg hy]
    split_ifs <;> first | rfl | omega
  funext k i j
  simp only [read, shape, Body.bits, e, if_neg (across_ne hy).1, shares, decide_eq_true_eq]
  split_ifs <;> first | rfl | tauto

theorem lv_fit (x : Place) (j : Fin 5) (p : Fin 128) :
    (if (p : ℕ) < Nunatak.Engine.Check.count (w.s.slots x) j then w.lv x j p else 0) = w.lv x j p := by
  split_ifs with h
  · rfl
  · exact (w.levels_fit _ _ _ _ _ _ j p (by rwa [T₁_sum])).symm

theorem read_levels {y : Place} (hy : y ≠ 0) : (w.read (w.s.C.E + 1) (across y) y).levels = w.lv (across y) := by
  funext j p
  obtain rfl | rfl := evaluator_cases hy <;> simp [read, shape, body, across, lv_fit]

theorem read_levels_dealer : (w.read (w.s.C.E + 1) 0 2).levels = w.lv 0 := by
  funext j p
  simp [read, shape, body, lv_fit]

theorem read_coins_dealer : (w.read (w.s.C.E + 1) 0 1).coins = w.cn 0 := by simp [read, shape, body]

theorem read_mac_dealer (y : Place) : (w.read (w.s.C.E + 1) 0 y).mac = w.mac y := by simp [read, shape, body]

theorem read_tags (y : Place) (k : Fin 64) (p : Poly) :
    Nunatak.Engine.decodeTag ((w.read (w.s.C.E + 1) 0 y).tags k p) = some (w.tagsFor y k p) := by
  simp only [read, shape, Body.tags, body, true_and, if_true, Nat.add_one_le_iff, lt_self_iff_false, if_false]
  split_ifs with h
  · exact Nunatak.Engine.Facts.decode_encodeTag _
  · rw [tagsFor, if_neg h]; exact Nunatak.Engine.Facts.decode_zeroTag

theorem read_coins {y : Place} (hy : y ≠ 0) :
    (w.read (w.s.C.E + 1) y 0).coins = w.cn y ∧ (w.read (w.s.C.E + 1) y 0).hash = w.VP y := by
  simp [read, shape, body, hy]

theorem read_verdict (y : Place) : (w.read (w.s.C.E + 2) 0 y).hash = w.ro (.verdict (w.VP (across y)) (w.cn (across y))) ∧
    (w.read (w.s.C.E + 2) 0 y).pair = w.p₁ (across y) := by
  simp [read, shape, body]

theorem read_used {x : Place} (hx : x ≠ 0) (y : Place) : (w.read (w.s.C.E + 2) x y).hash = w.ro (.used (w.cn 0)) ∧
    (w.read (w.s.C.E + 2) x y).pair = if x = 1 then w.p₁ 0 else w.p₂ 0 := by
  simp [read, shape, body, hx]

theorem read_mac (x y : Place) : (w.read (w.s.C.E + 3) x y).mac = w.mac x := by simp [read, shape, body]

theorem read_planes {x y : Place} (hx : x ≠ 0) (hy : y ≠ 0) : (w.read (w.s.C.E + 3) x y).bits = w.planes x := by
  have e : (w.body (w.s.C.E + 3) x y).1 = w.planes x := by simp [body]
  funext k i j
  simp only [read, shape, Body.bits, e, if_neg hx, decide_eq_true_eq]
  split_ifs with h
  · rfl
  · simp only [planes, tops, topsOf]
    split_ifs with h1 h2
    · exact absurd ⟨h2.1, hy, .inr ⟨trivial, h2.2⟩⟩ h
    · rfl
    · rfl
end Scene
end Stateless.Steps.Honest
