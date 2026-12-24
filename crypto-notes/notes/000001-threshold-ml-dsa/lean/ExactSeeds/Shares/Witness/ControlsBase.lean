import ExactSeeds.Shares.Statement.Simulator
import SeedEngine.Proof.Pads
import SeedEngine.Proof.SharingTools
import Common.Tools.Ring
/-! # Tools for the controls on shares

A control drops one rule of the parties and shows what the messages then give away. The controls read the definitions of the
statement on a fixed view. Corrupt parties run the honest code on their points, so the coordinator can add all messages of a
place. This file gives these sums, and a test for uniform values. -/
noncomputable section
namespace ExactSeeds.Shares.Witness
open Classical Finset Function Common Engine
open SeedEngine (Points Sets signed)
open SeedEngine.Points (Shares shares_fill shares_point)
variable {Γ : Profile} {G : Engine Γ}

/-! ## Uniform values -/

/-- A function of a uniform draw is uniform if each shift of its value comes from a permutation of the draws. -/
theorem unif_of_shift {Ω Y : Type} [Fintype Ω] [Nonempty Ω] [AddCommGroup Y] [Fintype Y] (f : Ω → Y) (e : Y → Ω ≃ Ω)
    (h : ∀ y ω, f (e y ω) = f ω + y) : (unif Ω).map f = unif Y := by
  have a (y : Y) : ((unif Ω).map f).map (· + y) = (unif Ω).map f := by
    conv_rhs => rw [← unif_map_equiv (e y)]
    rw [PMF.map_comp, PMF.map_comp]; congr 1; funext ω; exact (h y ω).symm
  calc (unif Ω).map f = (unif Y).bind fun y => ((unif Ω).map f).map (· + y) := by simp only [a, PMF.bind_const]
    _ = ((unif Ω).map f).bind fun x => (unif Y).map (x + ·) := PMF.bind_comm ..
    _ = unif Y := by
      have b (x : Y) : (unif Y).map (x + ·) = unif Y := unif_map_equiv (Equiv.addLeft x)
      simp only [b, PMF.bind_const]
instance : Add G.Blinds := inferInstance
/-- The streams plus the streams `δ`. -/
def shift (δ : G.Streams) : G.Streams ≃ G.Streams where
  toFun t := ⟨t.mask + δ.mask, t.blind + δ.blind, t.pad + δ.pad, t.verdict + δ.verdict, t.mac + δ.mac⟩
  invFun t := ⟨t.mask - δ.mask, t.blind - δ.blind, t.pad - δ.pad, t.verdict - δ.verdict, t.mac - δ.mac⟩
  left_inv t := by simp
  right_inv t := by simp

/-! ## Points -/

variable (G) in
/-- The values of all wires, and the points of `C⁺`. They fix the points of all holders. -/
structure Dealt where (val : (c : Rg) → Wire c → c.V) (named : G.H → G.Wires)
/-- The points of a holder, or the values. -/
def Dealt.at (d : Dealt G) : Option G.H → G.Wires := wires d.val d.named
/-- The hand of a holder, or of values, under the label `x`. -/
def Dealt.hand (d : Dealt G) (t : G.Streams) (x : G.Tag) (o : Option G.H) : G.Hand := Engine.hand (d.at o) t x o
/-- The points of the holders lie on a polynomial of degree at most `n`, whose value is the entry at `none`. -/
abbrev Lies {R : Type} [CommRing R] (π : Points G.H R) (n : ℕ) (y : Option G.H → R) : Prop :=
  π.Shares 0 Set.univ n (fun j => y (some j)) (y none)

theorem slotK (V : G.Valid) (c : Rg) : (G.ptsK c).Slot 0 := fun j => by simpa [ptsK] using (V.zero c j).map (G.emb c)
theorem slot (V : G.Valid) : (x : G.Spot) → x.pts.Slot 0
  | .plain c _ => V.zero c
  | .level c .. | .opened c => slotK V c
theorem lies_drawn {R : Type} [CommRing R] {π : Points G.H R} (h : π.Slot 0) (p : Sets G.H Γ.f → R) :
    Lies π Γ.f fun o => drawn π o p := shares_point h _ p
theorem lies_emb {c : Rg} {n : ℕ} {y : Option G.H → G.P c} (h : Lies (G.pts c) n y) : Lies (G.ptsK c) n fun o => G.emb c (y o) :=
  h.map_add (G.emb c).toAddMonoidHom (fun _ _ => map_mul (G.emb c) ..) fun _ => by simp
theorem lies_ringMul {R : Type} [CommRing R] {π : Points G.H R} {n m : ℕ} {y : Option G.H → Vec m R} (h : ∀ i, Lies π n (y · i))
    (a j k) : Lies π n fun o => ringMul a (y o) j k := Shares.sum _ fun _ _ => (h _).const_mul _
section Hands
variable (V : G.Valid) (d : Dealt G) (t : G.Streams) (g : G.Tag) (A : Mat) (s : G.Seen)
include V
theorem lies_wire (c w) : Lies (G.pts c) Γ.f fun o => (d.hand t g o).wire c w :=
  (shares_fill (V.zero c) _ G.plus.1 _ _).mono G.plus.2.le
theorem lies_mask (y : G.Spot) : Lies y.pts Γ.f fun o => (d.hand t g o).mask y := lies_drawn (slot V y) _
theorem lies_shifts (P h i) : Lies G.ptsP Γ.f fun o => s.shifts (d.hand t g o) P h i := by
  have one {n} (e : Option G.H → Vec n Fp) (l : ∀ k, Lies G.ptsP Γ.f (e · k)) (w) : Lies G.ptsP Γ.f fun o => pick (e o) w h i := by
    unfold pick; split_ifs
    exacts [l _, .zero ..]
  have two (k) := lies_ringMul (fun k => lies_wire V d t g .short (.key₂ k)) (fun e => (s.c e : Fp)) (Fin.divNat k) (Fin.modNat k)
  have one' (k) := lies_ringMul (fun k => lies_wire V d t g .short (.key₁ k)) (fun e => (s.c e : Fp)) (Fin.divNat k) (Fin.modNat k)
  cases P
  exacts [one (fun o => scale s.c fun k => (d.hand t g o).wire .short (.key₂ k)) two 64,
    one (fun o => keptOf (scale s.c fun k => (d.hand t g o).wire .short (.key₁ k))) (fun _ => one' _) 32,
    one (fun o => freshOf (scale s.c fun k => (d.hand t g o).wire .short (.key₁ k))) (fun _ => one' _) 32]
/-- The form of Fetch has degree `2f`. -/
theorem lies_inner (x h) : Lies G.ptsP (2 * Γ.f) fun o => s.inner (d.hand t g o) x h :=
  Shares.sum _ fun _ _ => (lies_wire V d t g .short _).mul_two (lies_shifts V d t g s ..)
theorem lies_nonce (i) : Lies G.ptsQ Γ.f fun o => s.nonce (d.hand t g o) i := by
  simp only [Seen.nonce]; split_ifs <;> exact lies_wire V d t g .long _
/-- The forms modulo `q` have degree `f`. -/
theorem lies_long (x) : Lies G.ptsQ Γ.f fun o => s.line A (d.hand t g o) .long x := by
  rcases x with k | k | k <;> simp only [Seen.line]
  · exact ((((Shares.const _ _ _ _ _).sub ((Shares.sum _ fun _ _ => lies_ringMul (lies_nonce V d t g s) ..).const_mul 16)).sub_const
      _).mul_const _).add (lies_ringMul (fun _ => lies_wire V d t g .long _) ..) |>.add (lies_wire V d t g .long _)
  · split_ifs
    exacts [lies_wire V d t g .long _, .zero ..]
  · exact (lies_nonce V d t g s k).add (lies_ringMul (fun _ => lies_wire V d t g .long _) ..)
end Hands

/-! ## Sums of messages -/

section Sums
variable (A : Mat) (t₀ : Vec 6 Fq) (d : Dealt G) (t : G.Streams) (u : G.Sight)
/-- The message of `j` on the view `u`, from its own points. -/
def speech (j : G.H) : G.Sent := message A t₀ (d.at (some j)) t u j
/-- The sum of the messages of all senders at a place. -/
def heard (a : Fin G.most) (x : G.Spot) : x.V := ∑ j ∈ u.senders t₀ a x, (speech A t₀ d t u j).1 a x
/-- The term of a place, on the points of a holder or on values. -/
def termAt (a : ℕ) (x : G.Spot) (o : Option G.H) : x.P := (u.seen a).term A (d.hand t (u.seen a).tag o) u.one x
theorem sum_padding (a : Fin G.most) (x : G.Spot) : ∑ j ∈ u.senders t₀ a x, padding t₀ t u univ j a x = 0 := by
  simp only [padding, inter_univ]
  exact SeedEngine.Proof.Pad.sum_signed _ fun p => t.pad _ u.g p a x
variable {A t₀ d t u}
theorem sum_weighted {a : ℕ} {x : G.Spot} {n : ℕ} (h : Lies x.pts n (termAt A d t u a x)) (l : n < #(u.senders t₀ a x)) :
    ∑ j ∈ u.senders t₀ a x, weighted A t₀ (d.at (some j)) t u j a x = x.pr (termAt A d t u a x none) := by
  rw [← h.interpolate (Set.subset_univ _) l, map_sum]; rfl
/-- The pads cancel, and the messages of enough senders on one view sum to the true reply. -/
theorem heard_eq {a : Fin G.most} {x : G.Spot} {n : ℕ} (h : Lies x.pts n (termAt A d t u a x)) (l : n < #(u.senders t₀ a x)) :
    heard A t₀ d t u a x = x.pr (termAt A d t u a x none) := by
  rw [← sum_weighted h l, ← add_zero (∑ j ∈ _, weighted ..), ← sum_padding t₀ t u a x, ← sum_add_distrib]
  exact sum_congr rfl fun j hj => if_pos hj

variable (A t₀ d t u)
/-- The sum of the values of Verdict toward `v` over all online parties, with the value that `v` keeps. -/
def verdictAt (v : G.H) : G.Ver := ∑ j ∈ u.req.O, toward A t₀ (d.at (some j)) t u v j
/-- The sum of the values of Verdict that are sent toward `v`. -/
def heardBy (v : G.H) : G.Ver := ∑ j ∈ u.req.O.erase v, (speech A t₀ d t u j).2 v
/-- The test of Verdict at `v` on the sum `y`, as the parties make it. -/
def Passes (v : G.H) (y : G.Ver) : Prop := ∀ c, u.Tests t₀ c → y c + toward A t₀ (d.at (some v)) t u v v c = 0
/-- A tested wire, on the points of a holder or on values. -/
def testedAt (k : Check) (a : ℕ) (c : Rg) (i : Option Unit) (o : Option G.H) : G.K c :=
  (u.seen a).tested A (d.hand t (u.seen a).tag o) u.one k u.last c i
variable {A t₀ d t u}
theorem heardBy_add {v : G.H} (h : v ∈ u.req.O) :
    heardBy A t₀ d t u v + toward A t₀ (d.at (some v)) t u v v = verdictAt A t₀ d t u v := by
  rw [verdictAt, ← sum_erase_add _ _ h]; congr 1
  exact sum_congr rfl fun j hj => if_pos (mem_erase.2 ⟨(ne_of_mem_erase hj).symm, h⟩)
/-- The pads of Verdict cancel. -/
theorem verdictAt_blinded {k a c} (q : u.check t₀ = some (k, a)) (w : u.Tests t₀ c) (v : G.H) :
    verdictAt A t₀ d t u v c = ∑ j ∈ u.req.O, blinded A (d.at (some j)) t u k a v j c := by
  simp only [verdictAt, Finset.sum_apply, toward, if_pos w, q, Option.map_some, Option.getD_some, sum_add_distrib, sealing, inter_univ]
  rw [SeedEngine.Proof.Pad.sum_signed _ fun p => t.verdict u.g v p c, add_zero]
/-- Over enough parties the values of Verdict sum to the tested values times the blinds of the target. -/
theorem verdictAt_eq (V : G.Valid) {k a c n} (q : u.check t₀ = some (k, a)) (w : u.Tests t₀ c)
    (h : ∀ i, Lies (G.ptsK c) n (testedAt A d t u k a c i)) (l : Γ.f + n < #u.req.O) (v : G.H) :
    verdictAt A t₀ d t u v c = ∑ i, (∑ U, t.blind (u.seen a).tag U (position k) v c i) * testedAt A d t u k a c i none := by
  rw [verdictAt_blinded q w]
  exact (Shares.sum univ fun i _ => (lies_drawn (slotK V c) _).mul (h i)).interpolate (Set.subset_univ _) l
/-- A check that does not fold tests one wire of degree `f` modulo `q`. -/
theorem lies_tested (V : G.Valid) (k a i) : Lies (G.ptsK .long) Γ.f (testedAt A d t u k a .long i) := by
  simp only [Lies, testedAt, Seen.tested, if_neg (show ¬ Folds Γ k .long from fun h => h.2.2 rfl)]
  split_ifs
  · refine Shares.sum _ fun x _ => Shares.const_mul _ (lies_emb (c := .long) (y := fun o => (u.seen a).row A (d.hand t _ o) .long x) ?_)
    simp only [Seen.row, Seen.rest, Seen.cross, Hand.masked, zero_add, sub_zero]
    exact (lies_long V d t _ A (u.seen a) x).sub_const _
  · exact .zero ..
end Sums
end ExactSeeds.Shares.Witness
