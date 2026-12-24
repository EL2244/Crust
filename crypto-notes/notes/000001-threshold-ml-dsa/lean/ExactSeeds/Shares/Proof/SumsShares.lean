import ExactSeeds.Shares.Statement.Forms
import SeedEngine.Proof.SharingTools
/-! The degree of each form: if the hands of holders share a hand of values with degree `f`, the forms share their values. -/
noncomputable section
namespace ExactSeeds.Shares.Proof
open Classical Finset Function Common Engine
open SeedEngine (Points Sets Triple lag)
open SeedEngine.Points (Shares)

section Linear
variable {H R : Type} [CommRing R] {π : Points H R} {a : R} {S : Set H} {d n : ℕ}
theorem shares_ringMul {y : H → Vec n R} {v : Vec n R} (h : ∀ i, π.Shares a S d (y · i) (v i)) (b : Fin 256 → R) (j k) :
    π.Shares a S d (fun l => ringMul b (y l) j k) (ringMul b v j k) :=
  Shares.sum _ fun _ _ => (h _).const_mul _
theorem shares_scale {y : H → Vec n R} {v : Vec n R} (h : ∀ i, π.Shares a S d (y · i) (v i)) (c : Fin 256 → ℤ) (i) :
    π.Shares a S d (fun l => scale c (y l) i) (scale c v i) := shares_ringMul h _ _ _
theorem shares_app {π : Points H Fq} {a : Fq} {y : H → Vec 5 Fq} {v : Vec 5 Fq} (h : ∀ i, π.Shares a S d (y · i) (v i)) (A : Mat) (k) :
    π.Shares a S d (fun l => A.app (y l) k) (A.app v k) := Shares.sum _ fun _ _ => shares_ringMul h _ _ _
theorem shares_pick {π : Points H Fp} {a : Fp} {y : H → Vec n Fp} {v : Vec n Fp} (h : ∀ i, π.Shares a S d (y · i) (v i)) (w k i : ℕ) :
    π.Shares a S d (fun l => pick (y l) w k i) (pick v w k i) := by
  unfold pick
  split_ifs
  · exact h _
  · exact .zero ..

/-- All entries of the claims are shared. -/
structure SharedClaim (π : Points H R) (a : R) (S : Set H) (d : ℕ) (p : H → Triple Unit R) (v : Triple Unit R) : Prop where
  X : ∀ n, π.Shares a S d (fun j => (p j).X () n) (v.X () n)
  Y : ∀ n, π.Shares a S d (fun j => (p j).Y () n) (v.Y () n)
  Z : π.Shares a S d (fun j => (p j).Z ()) (v.Z ())
variable {p : H → Triple Unit R} {v : Triple Unit R}
theorem shares_fold {y : H → ℕ → R} {v : ℕ → R} (h : ∀ i, π.Shares a S d (y · i) (v i)) (ν : ℕ → R) (b B : ℕ) (z : R) (k : ℕ) :
    π.Shares a S d (fun j => SeedEngine.fold ν b B (y j) z k) (SeedEngine.fold ν b B v z k) :=
  Shares.sum _ fun _ _ => (h _).const_mul _
theorem SharedClaim.next (h : SharedClaim π a S d p v) {g : H → ℕ → R} {g₀ : ℕ → R} (k : ∀ m, π.Shares a S d (g · m) (g₀ m))
    (ν : ℕ → R) (b B : ℕ) (z : R) : SharedClaim π a S d (fun j => (p j).next ν b B () (g j) z) (v.next ν b B () g₀ z) where
  X := shares_fold h.X ν b B z
  Y := shares_fold h.Y ν b B z
  Z := by
    simp only [Triple.next, if_true]
    exact (h.Z.const_mul _).add ((Shares.sum _ fun _ _ => (k _).const_mul _).sub ((Shares.sum _ fun _ _ => k _).const_mul _))
theorem SharedClaim.part (h : SharedClaim π a S d p v) (ν : ℕ → R) (b B : ℕ) (z : R) :
    π.Shares a S (2 * d) (fun j => (p j).part ν b B z ()) (v.part ν b B z ()) :=
  Shares.sum (range B) fun i _ => (shares_fold h.X ν b B z i).mul_two (shares_fold h.Y ν b B z i)
theorem SharedClaim.tested (h : SharedClaim π a S d p v) (x : R) :
    ∀ i, π.Shares a S d (fun j => (p j).tested (fun _ => x) i ()) (v.tested (fun _ => x) i ())
  | some () => by simpa only [Triple.tested, if_true] using (h.X 0).sub_const x
  | none => ((h.Y 0).const_mul x).sub h.Z
end Linear

variable {Γ : Profile} {G : Engine Γ}
/-- A sharing at the slot 0 among all holders. -/
abbrev Sh {R : Type} [CommRing R] (π : Points G.H R) (d : ℕ) (y : G.H → R) (v : R) : Prop := π.Shares 0 Set.univ d y v
/-- The embedding into the check field keeps a sharing. -/
theorem Sh.emb {c : Rg} {d : ℕ} {y : G.H → G.P c} {v : G.P c} (h : Sh (G.pts c) d y v) :
    Sh (G.ptsK c) d (fun j => G.emb c (y j)) (G.emb c v) :=
  Shares.map_add (π' := G.ptsK c) (G.emb c).toAddMonoidHom (fun _ _ => map_mul (G.emb c) _ _) (fun _ => by simp) h
/-- The hands of holders share a hand of values. -/
structure Shared (p : G.H → G.Hand) (v : G.Hand) : Prop where
  wire : ∀ c w, Sh (G.pts c) Γ.f (fun j => (p j).wire c w) (v.wire c w)
  mask : ∀ x : G.Spot, Sh x.pts Γ.f (fun j => (p j).mask x) (v.mask x)

namespace Shared
variable {p : G.H → G.Hand} {v : G.Hand} (h : Shared p v) (A : Mat) (s : G.Seen)
include h
theorem shifts : ∀ P k i, Sh G.ptsP Γ.f (fun j => s.shifts (p j) P k i) (s.shifts v P k i)
  | .low, k, i => shares_pick (shares_scale (fun n => h.wire .short (.key₂ n)) s.c) 64 k i
  | .kept, k, i => shares_pick (y := fun j => keptOf (scale s.c fun n => (p j).wire .short (.key₁ n)))
      (fun _ => shares_scale (fun n => h.wire .short (.key₁ n)) s.c _) 32 k i
  | .fresh, k, i => shares_pick (y := fun j => freshOf (scale s.c fun n => (p j).wire .short (.key₁ n)))
      (fun _ => shares_scale (fun n => h.wire .short (.key₁ n)) s.c _) 32 k i
theorem inner (x k) : Sh G.ptsP (2 * Γ.f) (fun j => s.inner (p j) x k) (s.inner v x k) :=
  Shares.sum _ fun _ _ => Shares.mul_two (h.wire .short _) (h.shifts s ..)
theorem fetched (x k) : Sh G.ptsP Γ.f (fun j => s.fetched (p j) x k) (s.fetched v x k) :=
  Shares.add_const (h.mask (.plain .short (.fetch x k))) _
theorem markPair (x i) : Sh G.ptsE Γ.f (fun j => (s.markPair (p j) x i).1) (s.markPair v x i).1 ∧
    Sh G.ptsE Γ.f (fun j => (s.markPair (p j) x i).2) (s.markPair v x i).2 := by
  unfold Seen.markPair
  dsimp only
  cases (mixed (s.got (.plain .short (.shift x))))[i.val]? with
  | none => exact ⟨.zero .., .zero ..⟩
  | some k => exact ⟨h.wire .two _, Shares.sum (tableRow _ k) fun l _ => h.wire .two (.columns (s.owner x.1) x.1 x.2 l)⟩
theorem nonce (i) : Sh G.ptsQ Γ.f (fun j => s.nonce (p j) i) (s.nonce v i) := by
  unfold Seen.nonce
  split_ifs <;> exact h.wire .long _
theorem cross (early : Bool) : ∀ c x, Sh (G.pts c) (if early then 3 * Γ.f else 2 * Γ.f) (fun j => s.cross (p j) early c x)
    (s.cross v early c x)
  | .two, .top .. => .zero ..
  | .two, .mark x => Shares.mono (Shares.sum _ fun i _ => Shares.mul_two (h.markPair s x i).1 (h.markPair s x i).2)
      (by split_ifs <;> omega)
  | .short, .fetch x k => Shares.mono (h.inner s x k) (by split_ifs <;> omega)
  | .short, .shift x => Shares.sum _ fun k _ => by
      cases early
      · exact Shares.mul_two (h.wire .short _) (h.fetched s x k)
      · exact Shares.mono (Shares.mul (h.wire .short _) (h.inner s x k)) (by simp; omega)
  | .long, _ => .zero ..
theorem line : ∀ c x, Sh (G.pts c) Γ.f (fun j => s.line A (p j) c x) (s.line A v c x)
  | .two, .top .. => h.wire .two _
  | .two, .mark _ => Shares.add (h.wire .two _) (Shares.sum _ fun _ _ => h.wire .two _)
  | .short, .fetch .. => .zero ..
  | .short, .shift _ => h.wire .short _
  | .long, .low k => Shares.add (Shares.add (Shares.mul_const (Shares.sub_const (Shares.sub (.const ..)
      (Shares.const_mul 16 (shares_app (h.nonce s) A k))) _) _) (shares_scale (fun _ => h.wire .long _) _ _)) (h.wire .long _)
  | .long, .band _ => .ite _ (h.wire .long _) (.zero ..)
  | .long, .release i => Shares.add (h.nonce s i) (shares_scale (fun _ => h.wire .long _) _ _)
theorem masked : ∀ c x, Sh (G.pts c) Γ.f (fun j => (p j).masked c x) (v.masked c x)
  | .two, _ => .zero ..
  | .short, .fetch x k => h.mask (.plain .short (.fetch x k))
  | .short, .shift _ => .zero ..
  | .long, _ => .zero ..
theorem rest (c x) : Sh (G.pts c) Γ.f (fun j => s.rest A (p j) c x) (s.rest A v c x) :=
  Shares.sub_const (Shares.sub (h.line A s c x) (h.masked c x)) _
theorem row (c x) : Sh (G.pts c) (2 * Γ.f) (fun j => s.row A (p j) c x) (s.row A v c x) :=
  Shares.add (h.cross s false c x) (Shares.mono (h.rest A s c x) (by omega))
theorem row_long (x) : Sh (G.pts .long) Γ.f (fun j => s.row A (p j) .long x) (s.row A v .long x) :=
  Shares.add (.zero ..) (h.rest A s .long x)
theorem factors : ∀ c t, Sh (G.ptsK c) Γ.f (fun j => (s.factors (p j) c t).1) (s.factors v c t).1 ∧
    Sh (G.ptsK c) Γ.f (fun j => (s.factors (p j) c t).2) (s.factors v c t).2
  | .two, (x, i) => ⟨Shares.const_mul _ (Sh.emb (c := .two) (h.markPair s x i).1), Sh.emb (c := .two) (h.markPair s x i).2⟩
  | .short, .inl ⟨T, i⟩ => ⟨Shares.sum univ fun j _ => Shares.const_mul (G.left (s.wt .short) ⟨T, j⟩)
      (Sh.emb (h.wire .short (.b (s.owner T) T j i))),
      Shares.sum univ fun k _ => Shares.const_mul (G.right (s.wt .short) T k) (Sh.emb (c := .short) (h.shifts s T k i))⟩
  | .short, .inr ⟨x, k⟩ => ⟨Shares.const_mul _ (Sh.emb (h.wire .short _)), Sh.emb (c := .short) (h.fetched s x k)⟩
theorem batch (one c) : SharedClaim (G.ptsK c) 0 Set.univ Γ.f (fun j => s.batch A (p j) one c) (s.batch A v one c) where
  X _ := Shares.sum _ fun
    | none, _ => h.mask (.opened c)
    | some t, _ => (h.factors s c t).1
  Y _ := Shares.sum _ fun
    | none, _ => .zero ..
    | some t, _ => (h.factors s c t).2
  Z := Shares.neg (Shares.sum _ fun x _ => Shares.const_mul _ (Sh.emb (h.rest A s c x)))
theorem levelWire (c t m) : Sh (G.ptsK c) Γ.f (fun j => s.levelWire (p j) c t m) (s.levelWire v c t m) := by
  unfold Seen.levelWire
  split_ifs with k
  · exact Shares.add_const (h.mask (.level c ⟨t, k.1⟩ ⟨m - 1, k.2⟩)) _
  · exact .zero ..
theorem folded (one c) : ∀ t, SharedClaim (G.ptsK c) 0 Set.univ Γ.f (fun j => s.folded A (p j) one c t) (s.folded A v one c t)
  | 0 => h.batch A s one c
  | t + 1 => (folded one c t).next (h.levelWire s c t) ..
theorem term (one) : ∀ x : G.Spot, Sh x.pts (if Γ.fast then 3 * Γ.f else 2 * Γ.f) (fun j => s.term A (p j) one x) (s.term A v one x)
  | .plain c x => Shares.sub (Shares.add (h.cross s _ c x) (Shares.mono (h.line A s c x) (by split_ifs <;> omega)))
      (Shares.mono (h.masked c x) (by split_ifs <;> omega))
  | .level c t m => Shares.mono (Shares.sub ((h.folded A s one c t).part ..) (Shares.mono (h.mask (.level c t m)) (by omega)))
      (by split_ifs <;> omega)
  | .opened c => Shares.mono ((h.folded A s one c _).X 0) (by split_ifs <;> omega)
theorem term_top (one k i) : Sh (G.pts .two) Γ.f (fun j => s.term A (p j) one (.plain .two (.top k i)))
    (s.term A v one (.plain .two (.top k i))) := Shares.sub (Shares.add (.zero ..) (h.line A s .two _)) (h.masked .two _)
theorem term_long (one x) : Sh (G.pts .long) Γ.f (fun j => s.term A (p j) one (.plain .long x)) (s.term A v one (.plain .long x)) :=
  Shares.sub (Shares.add (.zero ..) (h.line A s .long _)) (h.masked .long _)
/-- The tested wires have degree `2f`, and degree `f` off the form for `3f + 1` parties. -/
theorem tested (one k w c i) (n : Γ.fast = false → k ≠ .early) :
    Sh (G.ptsK c) (if Γ.fast then 2 * Γ.f else Γ.f) (fun j => s.tested A (p j) one k w c i) (s.tested A v one k w c i) := by
  unfold Seen.tested
  by_cases b : Folds Γ k c
  · simp only [if_pos b]
    exact Shares.mono ((h.folded A s one c _).tested _ i) (by split_ifs <;> omega)
  simp only [if_neg b]
  refine .ite _ (Shares.sum _ fun x hx => Shares.const_mul _ (Sh.emb ?_)) (.zero ..)
  split_ifs with a
  · exact h.row A s c x
  have a : Γ.fast = false := by simpa using a
  have w := (mem_filter.1 hx).2
  rw [a] at w
  have f : c = .long ∨ k ≠ .first := by
    by_contra e
    exact b ⟨a, by tauto, by tauto⟩
  cases c with
  | long => exact h.row_long A s x
  | two => cases k <;> cases x <;> simp_all [Covers]
  | short => cases k <;> cases x <;> simp_all [Covers]
end Shared
end ExactSeeds.Shares.Proof
