import ExactSeeds.SlotRuns.Proof.Parts
import ExactSeeds.Shares.Witness.ControlsBase
import SeedEngine.Proof.Slots
import SeedEngine.Proof.CoversWords
/-! # Tools for the controls on slots

A control drops one rule of the parties and shows what the messages then give away. The controls read the definitions of the
statement on a fixed view. Corrupt parties run the honest code on their points, so the coordinator holds all messages of a place or of a
bundle. This file gives the degrees of forms in slots, the sums under pads and the sums of Verdict. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
open SeedEngine (Points Sets signed)
open SeedEngine.Points (Shares shares_fill shares_point)
export Shares.Witness (unif_of_shift)
variable {Γ : Profile} {G : Engine Γ}

instance : Add G.Blinds := inferInstance
/-- The streams plus the streams `δ`. -/
def shift (δ : G.Streams) : G.Streams ≃ G.Streams where
  toFun t := ⟨t.mask + δ.mask, t.blind + δ.blind, t.pad + δ.pad, t.verdict + δ.verdict, t.mac + δ.mac, t.cover + δ.cover⟩
  invFun t := ⟨t.mask - δ.mask, t.blind - δ.blind, t.pad - δ.pad, t.verdict - δ.verdict, t.mac - δ.mac, t.cover - δ.cover⟩
  left_inv t := by simp
  right_inv t := by simp

/-! ## Points -/

variable (G) in
/-- The values of all wires, and the points of `C⁺` in each slot. They fix the points of all holders. -/
structure Dealt where (val : (c : Rg) → Wire c → c.V) (named : G.H → G.Wires)
/-- The points of a holder, or the values. -/
def Dealt.at (d : Dealt G) : Option G.H → G.Wires := wires d.val d.named
/-- The hands of a holder, or of values, under the label `x`. -/
def Dealt.hand (d : Dealt G) (t : G.Streams) (x : G.Tag) (o : Option G.H) : G.Hands := Engine.hand (d.at o) t x o
/-- The one hand of values, which stands in all slots. -/
def Dealt.flat (d : Dealt G) (t : G.Streams) (x : G.Tag) : G.Hand := d.hand t x none G.base
theorem Dealt.hand_none (d : Dealt G) (t : G.Streams) (x : G.Tag) : d.hand t x none = fun _ => d.flat t x := rfl
/-- The points of the holders lie on a polynomial of degree at most `n`, whose value at `a` is the entry at `none`. -/
abbrev Lies {R : Type} [CommRing R] (π : Points G.H R) (a : R) (n : ℕ) (y : Option G.H → R) : Prop :=
  π.Shares a Set.univ n (fun j => y (some j)) (y none)
/-- The same in the slot `s`, for points of wires and in the check field. -/
abbrev LiesP (c : Rg) (s : G.Sl) (n : ℕ) (y : Option G.H → G.P c) : Prop := Lies (G.pts c) ((G.slots c).a s) n y
abbrev LiesK (c : Rg) (s : G.Sl) (n : ℕ) (y : Option G.H → G.K c) : Prop := Lies (G.ptsK c) (G.slotK c s) n y

theorem slotK (c : Rg) (s : G.Sl) : (G.ptsK c).Slot (G.slotK c s) := fun j => by
  simpa [ptsK, Engine.slotK] using ((G.slots c).slot s j).map (G.emb c)
theorem slot (s : G.Sl) : (x : G.Spot) → x.pts.Slot (x.slot s)
  | .plain c _ => (G.slots c).slot s
  | .level c .. | .opened c _ => slotK c s
theorem lies_drawn {R : Type} [CommRing R] {π : Points G.H R} {a : R} (h : π.Slot a) (p : Sets G.H Γ.f → R) :
    Lies π a Γ.f fun o => drawn π a o p := shares_point h _ p
theorem lies_emb {c : Rg} {s : G.Sl} {n : ℕ} {y : Option G.H → G.P c} (h : LiesP c s n y) : LiesK c s n fun o => G.emb c (y o) :=
  h.map_add (G.emb c).toAddMonoidHom (fun _ _ => map_mul (G.emb c) ..) fun _ => map_mul (G.emb c) ..
theorem lies_ringMul {R : Type} [CommRing R] {π : Points G.H R} {b : R} {n m : ℕ} {y : Option G.H → Vec m R}
    (h : ∀ i, Lies π b n (y · i)) (a j k) : Lies π b n fun o => ringMul a (y o) j k := Shares.sum _ fun _ _ => (h _).const_mul _

/-- Hands whose wires and masks lie on polynomials of degree `f` in the slot `n`. -/
structure Laid (n : G.Sl) (y : Option G.H → G.Hand) : Prop where
  wire : ∀ c w, LiesP c n Γ.f fun o => (y o).wire c w
  mask : ∀ x : G.Spot, Lies x.pts (x.slot n) Γ.f fun o => (y o).mask x
theorem laid (d : Dealt G) (t : G.Streams) (g : G.Tag) (n : G.Sl) : Laid n fun o => d.hand t g o n :=
  ⟨fun c _ => (shares_fill ((G.slots c).slot n) _ G.plus.1 _ _).mono G.plus.2.le, fun y => lies_drawn (slot n y) _⟩
namespace Laid
variable {n : G.Sl} {y : Option G.H → G.Hand} (l : Laid n y) (A : Mat) (s : G.Seen)
include l
theorem shifts (P h i) : LiesP .short n Γ.f fun o => s.shifts (y o) P h i := by
  have one {m} (e : Option G.H → Vec m Fp) (l : ∀ k, LiesP .short n Γ.f (e · k)) (w) : LiesP .short n Γ.f fun o => pick (e o) w h i := by
    unfold pick; split_ifs
    exacts [l _, .zero ..]
  have two (k) := lies_ringMul (fun k => l.wire .short (.key₂ k)) (fun e => (s.c e : Fp)) (Fin.divNat k) (Fin.modNat k)
  have one' (k) := lies_ringMul (fun k => l.wire .short (.key₁ k)) (fun e => (s.c e : Fp)) (Fin.divNat k) (Fin.modNat k)
  cases P
  exacts [one (fun o => scale s.c fun k => (y o).wire .short (.key₂ k)) two 64,
    one (fun o => keptOf (scale s.c fun k => (y o).wire .short (.key₁ k))) (fun _ => one' _) 32,
    one (fun o => freshOf (scale s.c fun k => (y o).wire .short (.key₁ k))) (fun _ => one' _) 32]
/-- The form of Fetch has degree `2f`. -/
theorem inner (x h) : LiesP .short n (2 * Γ.f) fun o => s.inner (y o) x h :=
  Shares.sum _ fun _ _ => (l.wire .short _).mul_two (l.shifts s ..)
theorem fetched (x h) : LiesP .short n Γ.f fun o => s.fetched (y o) x h := (l.mask (.plain .short (.fetch x h))).add_const _
theorem markPair (x i) : (LiesP .two n Γ.f fun o => (s.markPair (y o) x i).1) ∧ LiesP .two n Γ.f fun o => (s.markPair (y o) x i).2 := by
  simp only [Seen.markPair]
  cases (mixed _)[i.val]?
  exacts [⟨.zero .., .zero ..⟩, ⟨l.wire .two _, Shares.sum (tableRow _ _) fun i _ => l.wire .two (.columns _ _ _ i)⟩]
/-- The products of a row have degree `2f`. -/
theorem cross : ∀ c x, LiesP c n (2 * Γ.f) fun o => s.cross (y o) false c x
  | .two, .mark x => Shares.sum _ fun i _ => (l.markPair s x i).1.mul_two (l.markPair s x i).2
  | .short, .fetch x h => l.inner s x h
  | .short, .shift x => Shares.sum _ fun h _ => (l.wire .short _).mul_two (l.fetched s x h)
  | .two, .top .. | .long, .low _ | .long, .band _ | .long, .release _ => .zero ..
/-- The linear summands have degree `f`. -/
theorem line : ∀ c x, LiesP c n Γ.f fun o => s.line A (y o) c x
  | .two, .top .. => l.wire .two _
  | .two, .mark _ => (l.wire .two _).add (Shares.sum _ fun _ _ => l.wire .two _)
  | .short, .fetch .. => .zero ..
  | .short, .shift _ => l.wire .short _
  | .long, .low _ => ((((l.wire .long _).ite _ ((Shares.sum _ fun _ _ => lies_ringMul (fun _ => l.wire .long _) ..).const_mul (-16))).mul_const
      _).add (lies_ringMul (fun _ => l.wire .long _) ..)).add (l.wire .long _)
  | .long, .band _ => (l.wire .long _).ite _ (.zero ..)
  | .long, .release _ => (l.wire .long _).add (lies_ringMul (fun _ => l.wire .long _) ..)
theorem masked : ∀ c x, LiesP c n Γ.f fun o => (y o).masked c x
  | .short, .fetch x h => l.mask (.plain .short (.fetch x h))
  | .two, .top .. | .two, .mark _ | .short, .shift _ | .long, .low _ | .long, .band _ | .long, .release _ => .zero ..
end Laid
section Hands
variable {n : G.Sl} {y : Option G.H → G.Hands} (l : Laid n fun o => y o n) (A : Mat) (s : G.Seen)
include l
theorem laid_only (c x) : Laid n fun o => s.only (y o) c x n := ⟨fun c' w => (l.wire c' w).ite _ (.zero ..), fun _ => .zero ..⟩
theorem lies_less (c x e) : LiesP c n Γ.f fun o => s.less A (y o) c x e n :=
  ((laid_only l s c x).line A s c x).add ((((Shares.const ..).sub (l.masked c x)).sub_const _).ite _ (.zero ..))
/-- A row has degree `2f` in each slot. -/
theorem lies_row (c x) : LiesP c n (2 * Γ.f) fun o => s.row A (y o) c x n :=
  ((l.cross s c x).ite _ (.zero ..)).add ((lies_less l A s c x _).mono (by omega))
/-- So has the part of a place that may be packed. -/
theorem lies_part {c x} (p : Packable Γ c x) : LiesP c n (2 * Γ.f) fun o => s.part A (y o) c x n := by
  refine .add (.ite _ ?_ (.zero ..)) ((lies_less l A s c x _).mono (by omega))
  match c, x, p with
  | .short, .fetch x h, _ => exact l.inner s x h
  | .two, .top .., _ | .long, .low _, _ | .long, .release _, _ => exact .zero ..
/-- The parts and rows modulo `q`, and the part of Top, have degree `f`. -/
theorem lies_long (x) : LiesP .long n Γ.f fun o => s.part A (y o) .long x n :=
  .add (.ite _ (by cases x <;> exact .zero ..) (.zero ..)) (lies_less l A s _ x _)
theorem lies_row_long (x) : LiesP .long n Γ.f fun o => s.row A (y o) .long x n :=
  .add (.ite _ (by cases x <;> exact .zero ..) (.zero ..)) (lies_less l A s _ x _)
theorem lies_top (k i) : LiesP .two n Γ.f fun o => s.part A (y o) .two (.top k i) n :=
  .add (.ite _ (.zero ..) (.zero ..)) (lies_less l A s _ _ _)
end Hands
/-- A corrupt party has its points from the named points alone. -/
theorem at_known {j : G.H} (hj : j ∈ G.plus.1) (d : Dealt G) : d.at (some j) = d.named j :=
  funext fun c => funext₂ fun w s => Points.fill_mem ((G.slots c).slot s) _ (d.named · c w s) hj
/-- It has its hands from these and the known streams. -/
theorem hand_known {C : Finset G.H} {j : G.H} (hj : j ∈ G.plus.1) (w : G.Wires) (hid known : G.Streams) (g : G.Tag) :
    hand w (hid.mix C known) g (some j) = hand w known g (some j) :=
  funext fun _ => congrArg (Hand.mk _) (funext fun _ => Points.point_congr _ _ fun U hU => by
    simp only [Streams.mix, if_neg (show U ≠ G.plus from fun h => hU (h ▸ hj))])

/-! ## Sums of messages -/

section Sums
variable (A : Mat) (t₀ : Vec 6 Fq) (d : Dealt G) (t : G.Streams) (u : G.Sight)
/-- The message of `j` on the view `u`, from its own points. -/
def speech (j : G.H) : G.Sent := message A t₀ (d.at (some j)) t u j
/-- The sum of the messages of all senders at a place. -/
def heard (a : Fin G.most) (x : G.Spot) : x.V := ∑ j ∈ u.senders t₀ a x, (speech A t₀ d t u j).1 a x
/-- The term of a place in a slot, on the points of a holder or on values. -/
def termAt (a : ℕ) (x : G.Spot) (n : G.Sl) (o : Option G.H) : x.P := (u.seen a).term A (d.hand t (u.seen a).tag o) u.one x n
theorem sum_padding (a : Fin G.most) (x : G.Spot) : ∑ j ∈ u.senders t₀ a x, padding t₀ t u univ j a x = 0 := by
  simp only [padding, inter_univ]
  exact SeedEngine.Proof.Pad.sum_signed _ fun p => t.pad _ u.g p a x
variable {A t₀ d t u}
theorem sum_weighted {a : ℕ} {x : G.Spot} {k : ℕ} (h : ∀ n, Lies x.pts (x.slot n) k (termAt A d t u a x n))
    (l : k < #(u.senders t₀ a x)) :
    ∑ j ∈ u.senders t₀ a x, weighted A t₀ (d.at (some j)) t u j a x = x.pr (∑ n, termAt A d t u a x n none) := by
  simp only [weighted, ← map_sum]
  rw [sum_comm]
  exact congrArg _ (sum_congr rfl fun n _ => (h n).interpolate (Set.subset_univ _) l)
/-- The pads cancel, and the messages of enough senders on one view sum to the true reply. -/
theorem heard_eq {a : Fin G.most} {x : G.Spot} {k : ℕ} (p : ¬ x.Packed) (h : ∀ n, Lies x.pts (x.slot n) k (termAt A d t u a x n))
    (l : k < #(u.senders t₀ a x)) : heard A t₀ d t u a x = x.pr (∑ n, termAt A d t u a x n none) := by
  rw [← sum_weighted h l, ← add_zero (∑ j ∈ _, weighted ..), ← sum_padding t₀ t u a x, ← sum_add_distrib]
  exact sum_congr rfl fun j hj => if_pos ⟨hj, p⟩

variable (A t₀ d t u)
/-- The sum of the values of Verdict toward `v` over all online parties, with the value that `v` keeps. -/
def verdictAt (v : G.H) : G.Ver := ∑ j ∈ u.req.O, toward A t₀ (d.at (some j)) t u v j
/-- The sum of the values of Verdict that are sent toward `v`. -/
def heardBy (v : G.H) : G.Ver := ∑ j ∈ u.req.O.erase v, (speech A t₀ d t u j).2.1 v
/-- The test of Verdict at `v` on the sum `y`, as the parties make it. -/
def Passes (v : G.H) (y : G.Ver) : Prop := ∀ c, u.Tests t₀ c → y c + toward A t₀ (d.at (some v)) t u v v c = 0
/-- The part of a tested wire in a slot, on the points of a holder or on values. -/
def testedAt (k : Check) (a : ℕ) (c : Rg) (i : Option G.Sl) (n : G.Sl) (o : Option G.H) : G.K c :=
  (u.seen a).tested A (d.hand t (u.seen a).tag o) u.one k u.last c i n
variable {A t₀ d t u}
theorem heardBy_add {v : G.H} (h : v ∈ u.req.O) :
    heardBy A t₀ d t u v + toward A t₀ (d.at (some v)) t u v v = verdictAt A t₀ d t u v := by
  rw [verdictAt, ← sum_erase_add _ _ h]; congr 1
  exact sum_congr rfl fun j hj => if_pos (mem_erase.2 ⟨(ne_of_mem_erase hj).symm, h⟩)
/-- The pads of Verdict cancel. -/
theorem verdictAt_blinded {k a c} (q : u.check t₀ = some (k, a)) (w : u.Tests t₀ c) (v : G.H) :
    verdictAt A t₀ d t u v c = G.cut c (∑ j ∈ u.req.O, blinded A (d.at (some j)) t u k a v j c) := by
  simp only [verdictAt, Finset.sum_apply, toward, if_pos w, q, Option.map_some, Option.getD_some, sum_add_distrib, sealing, inter_univ]
  rw [SeedEngine.Proof.Pad.sum_signed _ fun p => t.verdict u.g v p c, add_zero, map_sum]
/-- Over enough parties the values of Verdict sum to the kept coordinates of the tested values times the blinds of the target. -/
theorem verdictAt_eq {k a c m} (q : u.check t₀ = some (k, a)) (w : u.Tests t₀ c)
    (h : ∀ i n, LiesK c n m (testedAt A d t u k a c i n)) (l : Γ.f + m < #u.req.O) (v : G.H) :
    verdictAt A t₀ d t u v c =
      G.cut c (∑ i, (∑ U, t.blind (u.seen a).tag U (position k) v c i) * ∑ n, testedAt A d t u k a c i n none) := by
  rw [verdictAt_blinded q w]
  simp only [blinded, mul_sum]
  simp only [← mul_sum]
  rw [sum_comm]
  simp only [mul_sum (s := (univ : Finset G.Sl))]
  rw [sum_comm (s := (univ : Finset (Option G.Sl)))]
  exact congrArg _ (sum_congr rfl fun n _ =>
    (Shares.sum univ fun i _ => (lies_drawn (slotK c n) _).mul (h i n)).interpolate (Set.subset_univ _) l)
/-- A check that does not fold tests one wire of degree `2f`, and of degree `f` modulo `q`. -/
theorem lies_tested {k c} (h : ¬ Folds Γ k c) (a i n) : LiesK c n (2 * Γ.f) (testedAt A d t u k a c i n) := by
  simp only [LiesK, Lies, testedAt, Seen.tested, if_neg h]
  exact .ite _ (Shares.sum _ fun x _ => (lies_emb (lies_row (laid d t _ n) A (u.seen a) c x)).const_mul _) (.zero ..)
theorem lies_tested_long (k a i n) : LiesK .long n Γ.f (testedAt A d t u k a .long i n) := by
  simp only [LiesK, Lies, testedAt, Seen.tested, if_neg (show ¬ Folds Γ k .long from fun h => h.2.2 rfl)]
  exact .ite _ (Shares.sum _ fun x _ => (lies_emb (lies_row_long (laid d t _ n) A (u.seen a) x)).const_mul _) (.zero ..)
/-- If all tested wires are zero, the honest sums pass at each online party. -/
theorem passes_of_zero {k a} (q : u.check t₀ = some (k, a)) (m : Rg → ℕ)
    (h : ∀ c, u.Tests t₀ c → Γ.f + m c < #u.req.O ∧ (∀ i n, LiesK c n (m c) (testedAt A d t u k a c i n)) ∧
      ∀ i, ∑ n, testedAt A d t u k a c i n none = 0) {v} (hv : v ∈ u.req.O) : Passes A t₀ d t u v (heardBy A t₀ d t u v) := fun c w => by
  refine (congrFun (heardBy_add hv) _).trans ((verdictAt_eq q w (h c w).2.1 (h c w).1 v).trans ?_)
  simp only [(h c w).2.2, mul_zero, sum_const_zero, map_zero]
end Sums
end ExactSeeds.SlotRuns.Witness
