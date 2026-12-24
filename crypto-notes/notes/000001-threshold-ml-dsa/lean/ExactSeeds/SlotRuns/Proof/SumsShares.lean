import ExactSeeds.SlotRuns.Statement.Forms
import SeedEngine.Proof.SharingTools
/-! The degree of each form: if the hands of holders share a hand of values with degree `f`, the forms share their values. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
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

/-- All entries of the claims are shared, each in its slot. -/
structure SharedClaim {σ : Type} (π : Points H R) (a : σ → R) (S : Set H) (d : ℕ) (p : H → Triple σ R) (v : Triple σ R) : Prop where
  X : ∀ s n, π.Shares (a s) S d (fun j => (p j).X s n) (v.X s n)
  Y : ∀ s n, π.Shares (a s) S d (fun j => (p j).Y s n) (v.Y s n)
  Z : ∀ s, π.Shares (a s) S d (fun j => (p j).Z s) (v.Z s)
theorem shares_fold {y : H → ℕ → R} {v : ℕ → R} (h : ∀ i, π.Shares a S d (y · i) (v i)) (ν : ℕ → R) (b B : ℕ) (z : R) (k : ℕ) :
    π.Shares a S d (fun j => SeedEngine.fold ν b B (y j) z k) (SeedEngine.fold ν b B v z k) :=
  Shares.sum _ fun _ _ => (h _).const_mul _
variable {σ : Type} {o : σ → R} {p : H → Triple σ R} {v : Triple σ R}
theorem SharedClaim.next (h : SharedClaim π o S d p v) {g : H → ℕ → R} {g₀ : ℕ → R} {s₀ : σ}
    (k : ∀ m, π.Shares (o s₀) S d (g · m) (g₀ m)) (ν : ℕ → R) (b B : ℕ) (z : R) :
    SharedClaim π o S d (fun j => (p j).next ν b B s₀ (g j) z) (v.next ν b B s₀ g₀ z) where
  X s := shares_fold (h.X s) ν b B z
  Y s := shares_fold (h.Y s) ν b B z
  Z s := by
    simp only [Triple.next]
    refine ((h.Z s).const_mul _).add ?_
    split_ifs with e
    · subst e
      exact (Shares.sum _ fun _ _ => (k _).const_mul _).sub ((Shares.sum _ fun _ _ => k _).const_mul _)
    · exact .zero ..
theorem SharedClaim.part (h : SharedClaim π o S d p v) (ν : ℕ → R) (b B : ℕ) (z : R) (s : σ) :
    π.Shares (o s) S (2 * d) (fun j => (p j).part ν b B z s) (v.part ν b B z s) :=
  Shares.sum (range B) fun i _ => (shares_fold (h.X s) ν b B z i).mul_two (shares_fold (h.Y s) ν b B z i)
theorem SharedClaim.tested (h : SharedClaim π o S d p v) (x : σ → R) :
    ∀ i s, π.Shares (o s) S d (fun j => (p j).tested x i s) (v.tested x i s)
  | some _, s => .ite _ ((h.X s 0).sub_const _) (.zero ..)
  | none, s => ((h.Y s 0).const_mul _).sub (h.Z s)
end Linear

variable {Γ : Profile} {G : Engine Γ}
/-- A sharing at the point `a` among all holders. -/
abbrev Sh {R : Type} [CommRing R] (π : Points G.H R) (a : R) (d : ℕ) (y : G.H → R) (v : R) : Prop := π.Shares a Set.univ d y v
/-- The embedding into the check field keeps a sharing. -/
theorem Sh.emb {c : Rg} {n : G.Sl} {d : ℕ} {y : G.H → G.P c} {v : G.P c} (h : Sh (G.pts c) ((G.slots c).a n) d y v) :
    Sh (G.ptsK c) (G.slotK c n) d (fun j => G.emb c (y j)) (G.emb c v) :=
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
theorem inner (x k) : Sh G.ptsP (G.slotsP.a n) (2 * Γ.f) (fun j => s.inner (p j) x k) (s.inner v x k) :=
  Shares.sum _ fun _ _ => Shares.mul_two (h.wire .short _) (h.shifts s ..)
theorem fetched (x k) : Sh G.ptsP (G.slotsP.a n) Γ.f (fun j => s.fetched (p j) x k) (s.fetched v x k) :=
  Shares.add_const (h.mask (.plain .short (.fetch x k))) _
theorem markPair (x i) : Sh G.ptsE (G.slotsE.a n) Γ.f (fun j => (s.markPair (p j) x i).1) (s.markPair v x i).1 ∧
    Sh G.ptsE (G.slotsE.a n) Γ.f (fun j => (s.markPair (p j) x i).2) (s.markPair v x i).2 := by
  unfold Seen.markPair
  dsimp only
  cases (mixed (s.got (.plain .short (.shift x))))[i.val]? with
  | none => exact ⟨.zero .., .zero ..⟩
  | some k => exact ⟨h.wire .two _, Shares.sum (tableRow _ k) fun l _ => h.wire .two (.columns (s.owner x.1) x.1 x.2 l)⟩
theorem nonce (i) : Sh G.ptsQ (G.slotsQ.a n) Γ.f (fun j => s.nonce (p j) i) (s.nonce v i) := h.wire .long _
theorem cross (early : Bool) : ∀ c x, Sh (G.pts c) ((G.slots c).a n) (if early then 3 * Γ.f else 2 * Γ.f)
    (fun j => s.cross (p j) early c x) (s.cross v early c x)
  | .two, .top .. => .zero ..
  | .two, .mark x => Shares.mono (Shares.sum _ fun i _ => Shares.mul_two (h.markPair s x i).1 (h.markPair s x i).2)
      (by split_ifs <;> omega)
  | .short, .fetch x k => Shares.mono (h.inner s x k) (by split_ifs <;> omega)
  | .short, .shift x => Shares.sum _ fun k _ => by
      cases early
      · exact Shares.mul_two (h.wire .short _) (h.fetched s x k)
      · exact Shares.mono (Shares.mul (h.wire .short _) (h.inner s x k)) (by simp; omega)
  | .long, _ => .zero ..
theorem line : ∀ c x, Sh (G.pts c) ((G.slots c).a n) Γ.f (fun j => s.line A (p j) c x) (s.line A v c x)
  | .two, .top .. => h.wire .two _
  | .two, .mark _ => Shares.add (h.wire .two _) (Shares.sum _ fun _ _ => h.wire .two _)
  | .short, .fetch .. => .zero ..
  | .short, .shift _ => h.wire .short _
  | .long, .low k => Shares.add (Shares.add (Shares.mul_const (.ite _ (h.wire .long _)
      (Shares.const_mul (-16) (shares_app (h.nonce s) A k))) _) (shares_scale (fun _ => h.wire .long _) _ _)) (h.wire .long _)
  | .long, .band _ => .ite _ (h.wire .long _) (.zero ..)
  | .long, .release i => Shares.add (h.nonce s i) (shares_scale (fun _ => h.wire .long _) _ _)
theorem masked : ∀ c x, Sh (G.pts c) ((G.slots c).a n) Γ.f (fun j => (p j).masked c x) (v.masked c x)
  | .two, _ => .zero ..
  | .short, .fetch x k => h.mask (.plain .short (.fetch x k))
  | .short, .shift _ => .zero ..
  | .long, _ => .zero ..
/-- The products of a place that may be packed have degree `2f`. -/
theorem cross_packable (early : Bool) : ∀ c x, Packable Γ c x →
    Sh (G.pts c) ((G.slots c).a n) (2 * Γ.f) (fun j => s.cross (p j) early c x) (s.cross v early c x)
  | .two, .top .., _ => .zero ..
  | .two, .mark _, e => e.elim
  | .short, .fetch x k, _ => h.inner s x k
  | .short, .shift _, e => e.elim
  | .long, _, _ => .zero ..
end Shared

/-- The hands of holders share the hands of values, slot by slot. -/
def Spread (p : G.H → G.Hands) (v : G.Hands) : Prop := ∀ n, Shared n (p · n) (v n)
namespace Spread
variable {p : G.H → G.Hands} {v : G.Hands} (h : Spread p v) (A : Mat) (s : G.Seen)
include h
theorem only (c x n) : Shared n (fun j => s.only (p j) c x n) (s.only v c x n) :=
  ⟨fun c' w => .ite _ ((h n).wire c' w) (.zero ..), fun _ => .zero ..⟩
theorem less (c x e n) : Sh (G.pts c) ((G.slots c).a n) Γ.f (fun j => s.less A (p j) c x e n) (s.less A v c x e n) :=
  Shares.add ((h.only s c x n).line A s c x) (.ite _ (Shares.sub_const (Shares.sub (.const ..) ((h n).masked c x)) _) (.zero ..))
theorem crossAt (early : Bool) (c x n) : Sh (G.pts c) ((G.slots c).a n) (if early then 3 * Γ.f else 2 * Γ.f)
    (fun j => s.crossAt (p j) early c x n) (s.crossAt v early c x n) := .ite _ ((h n).cross s early c x) (.zero ..)
theorem part (c x n) : Sh (G.pts c) ((G.slots c).a n) (if Γ.fast then 3 * Γ.f else 2 * Γ.f) (fun j => s.part A (p j) c x n)
    (s.part A v c x n) := Shares.add (h.crossAt s _ c x n) (Shares.mono (h.less A s c x 0 n) (by split_ifs <;> omega))
theorem part_packable {c x} (e : Packable Γ c x) (n) : Sh (G.pts c) ((G.slots c).a n) (2 * Γ.f) (fun j => s.part A (p j) c x n)
    (s.part A v c x n) :=
  Shares.add (.ite _ ((h n).cross_packable s _ c x e) (.zero ..)) (Shares.mono (h.less A s c x 0 n) (by omega))
theorem part_top (k i n) : Sh (G.pts .two) ((G.slots .two).a n) Γ.f (fun j => s.part A (p j) .two (.top k i) n)
    (s.part A v .two (.top k i) n) := Shares.add (.ite _ (.zero ..) (.zero ..)) (h.less A s .two _ 0 n)
theorem part_long (x n) : Sh (G.pts .long) ((G.slots .long).a n) Γ.f (fun j => s.part A (p j) .long x n) (s.part A v .long x n) :=
  Shares.add (.ite _ (.zero ..) (.zero ..)) (h.less A s .long _ 0 n)
theorem rest (c x n) : Sh (G.pts c) ((G.slots c).a n) Γ.f (fun j => s.rest A (p j) c x n) (s.rest A v c x n) := h.less A s c x _ n
theorem row (c x n) : Sh (G.pts c) ((G.slots c).a n) (2 * Γ.f) (fun j => s.row A (p j) c x n) (s.row A v c x n) :=
  Shares.add (h.crossAt s false c x n) (Shares.mono (h.rest A s c x n) (by omega))
theorem row_long (x n) : Sh (G.pts .long) ((G.slots .long).a n) Γ.f (fun j => s.row A (p j) .long x n) (s.row A v .long x n) :=
  Shares.add (.ite _ (.zero ..) (.zero ..)) (h.rest A s .long x n)
theorem factors (n) : ∀ c t, Sh (G.ptsK c) (G.slotK c n) Γ.f (fun j => (s.factors (p j) n c t).1) (s.factors v n c t).1 ∧
    Sh (G.ptsK c) (G.slotK c n) Γ.f (fun j => (s.factors (p j) n c t).2) (s.factors v n c t).2
  | .two, (x, i) => ⟨Shares.const_mul _ (Sh.emb (c := .two) ((h n).markPair s x i).1), Sh.emb (c := .two) ((h n).markPair s x i).2⟩
  | .short, .inl ⟨T, i⟩ => ⟨Shares.sum ({j | s.lay.1.short T j.val = n} : Finset (Fin (Γ.σ.count T))) fun j _ =>
      Shares.const_mul (G.left (s.wt .short) ⟨T, j⟩)
      (Sh.emb ((h n).wire .short (.b (s.owner T) T j i))),
      Shares.sum univ fun k _ => Shares.const_mul (G.right (s.wt .short) T k) (Sh.emb (c := .short) ((h n).shifts s T k i))⟩
  | .short, .inr ⟨x, k⟩ => ⟨Shares.const_mul _ (Sh.emb ((h n).wire .short _)), Sh.emb (c := .short) ((h n).fetched s x k)⟩
theorem batch (one c) : SharedClaim (G.ptsK c) (G.slotK c) Set.univ Γ.f (fun j => s.batch A (p j) one c) (s.batch A v one c) where
  X n _ := Shares.sum _ fun
    | none, _ => (h n).mask (.opened c n)
    | some t, _ => (h.factors s n c t).1
  Y n _ := Shares.sum _ fun
    | none, _ => .zero ..
    | some t, _ => (h.factors s n c t).2
  Z n := Shares.neg (Shares.sum _ fun x _ => Shares.const_mul _ (Sh.emb (h.rest A s c x n)))
theorem levelWire (c t m) : Sh (G.ptsK c) (G.slotK c G.base) Γ.f (fun j => s.levelWire (p j) c t m) (s.levelWire v c t m) := by
  unfold Seen.levelWire
  split_ifs with k
  · exact Shares.add_const ((h G.base).mask (.level c ⟨t, k.1⟩ ⟨m - 1, k.2⟩)) _
  · exact .zero ..
theorem folded (one c) :
    ∀ t, SharedClaim (G.ptsK c) (G.slotK c) Set.univ Γ.f (fun j => s.folded A (p j) one c t) (s.folded A v one c t)
  | 0 => h.batch A s one c
  | t + 1 => (folded one c t).next (h.levelWire s c t) ..
theorem term (one n) : ∀ x : G.Spot, Sh x.pts (x.slot n) (if Γ.fast then 3 * Γ.f else 2 * Γ.f) (fun j => s.term A (p j) one x n)
    (s.term A v one x n)
  | .plain c x => h.part A s c x n
  | .level c t m => Shares.mono (Shares.sub ((h.folded A s one c t).part ..)
      (Shares.mono (.ite _ ((h n).mask (.level c t m)) (.zero ..)) (by omega))) (by split_ifs <;> omega)
  | .opened c t => by
    simp only [Seen.term]
    by_cases e : n = t
    · subst e
      simp only [if_true]
      exact Shares.mono ((h.folded A s one c _).X n 0) (by split_ifs <;> omega)
    · simp only [if_neg e]
      exact .zero ..
/-- The tested wires have degree `2f`, and degree `f` off the form for `3f + 1` parties. -/
theorem tested (one k w c i n) (e : Γ.fast = false → k ≠ .early) : Sh (G.ptsK c) (G.slotK c n) (if Γ.fast then 2 * Γ.f else Γ.f)
    (fun j => s.tested A (p j) one k w c i n) (s.tested A v one k w c i n) := by
  unfold Seen.tested
  by_cases b : Folds Γ k c
  · simp only [if_pos b]
    exact Shares.mono ((h.folded A s one c _).tested _ i n) (by split_ifs <;> omega)
  simp only [if_neg b]
  refine .ite _ (Shares.sum _ fun x hx => Shares.const_mul _ (Sh.emb ?_)) (.zero ..)
  split_ifs with a
  · exact h.row A s c x n
  have a : Γ.fast = false := by simpa using a
  have w := (mem_filter.1 hx).2
  rw [a] at w
  have f : c = .long ∨ k ≠ .first := by
    by_contra e
    exact b ⟨a, by tauto, by tauto⟩
  cases c with
  | long => exact h.row_long A s x n
  | two => cases k <;> cases x <;> simp_all [Covers]
  | short => cases k <;> cases x <;> simp_all [Covers]
end Spread
end ExactSeeds.SlotRuns.Proof
