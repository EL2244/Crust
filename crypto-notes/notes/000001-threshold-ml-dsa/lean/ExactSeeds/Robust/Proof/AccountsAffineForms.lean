import ExactSeeds.Robust.Statement.Rounds
import RobustTools.Proof.FormsAffine
/-! Each factor and each rest of a form, of a row and of a test is of degree one in the points of a store. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Acc
open Classical Finset Function Common Engine
open SeedEngine (Triple)
open RobustTools.Proof.Form (mem_mul mem_add mem_sub mem_neg mem_sum)
open Shares (Rg Seat Place Product Wire)
open Shares.Engine (mixed tableRow pick)

section Spaces
variable {T S : Type} [CommRing S] {N : Submodule S (T → S)} {φ ψ : T → S} {n : ℕ}
theorem mem_zero : (fun _ => (0 : S)) ∈ N := N.zero_mem
theorem mem_ite (c : Prop) [Decidable c] (h : φ ∈ N) (h' : ψ ∈ N) : (fun u => if c then φ u else ψ u) ∈ N := by
  split <;> assumption
theorem mem_mul_const (k : S) (h : φ ∈ N) : (fun u => φ u * k) ∈ N := by simpa only [mul_comm] using mem_mul k h
theorem mem_scale {y : T → Vec n S} (h : ∀ i, (y · i) ∈ N) (c : Fin 256 → ℤ) (i) : (fun u => scale c (y u) i) ∈ N := by
  unfold scale ringMul
  exact mem_sum _ fun _ _ => mem_mul _ (h _)
theorem mem_app {N : Submodule Fq (T → Fq)} {y : T → Vec 5 Fq} (h : ∀ i, (y · i) ∈ N) (A : Mat) (i) : (fun u => A.app (y u) i) ∈ N := by
  unfold Mat.app ringMul
  exact mem_sum _ fun _ _ => mem_sum _ fun _ _ => mem_mul _ (h _)
theorem mem_pick {N : Submodule Fp (T → Fp)} {y : T → Vec n Fp} (h : ∀ i, (y · i) ∈ N) (w k i : ℕ) : (fun u => pick (y u) w k i) ∈ N := by
  unfold pick
  split_ifs
  exacts [h _, mem_zero]
theorem mem_fold {X : T → ℕ → S} (h : ∀ k, (X · k) ∈ N) (ν : ℕ → S) (b B : ℕ) (z : S) (k : ℕ) :
    (fun u => SeedEngine.fold ν b B (X u) z k) ∈ N := by
  unfold SeedEngine.fold
  exact mem_sum _ fun _ _ => mem_mul _ (h _)
/-- All entries of the claim lie in the space. -/
structure Within (N : Submodule S (T → S)) {σ : Type} (c : T → Triple σ S) : Prop where
  X : ∀ s k, (fun u => (c u).X s k) ∈ N
  Y : ∀ s k, (fun u => (c u).Y s k) ∈ N
  Z : ∀ s, (fun u => (c u).Z s) ∈ N
theorem Within.next {σ : Type} {c : T → Triple σ S} (h : Within N c) {g : T → ℕ → S} (hg : ∀ m, (g · m) ∈ N) (ν : ℕ → S) (b B : ℕ)
    (s₀ : σ) (z : S) : Within N fun u => (c u).next ν b B s₀ (g u) z :=
  ⟨fun s k => mem_fold (h.X s) ν b B z k, fun s k => mem_fold (h.Y s) ν b B z k, fun s => mem_add (mem_mul _ (h.Z s))
    (mem_ite _ (mem_sub (mem_sum _ fun m _ => mem_mul _ (hg m)) (mem_mul _ (mem_sum _ fun m _ => hg m))) mem_zero)⟩
theorem Within.tested {σ : Type} {c : T → Triple σ S} (h : Within N c) (one : ∀ k : S, (fun _ => k) ∈ N) (x : σ → S) :
    ∀ i s, (fun u => (c u).tested x i s) ∈ N
  | some _, s => mem_ite _ (mem_sub (h.X s 0) (one _)) mem_zero
  | none, s => mem_sub (mem_mul _ (h.Y s 0)) (h.Z s)
end Spaces

variable {Γ : Profile} (G : Engine Γ)
/-- All forms of degree one. -/
abbrev whole (c : Rg) : Submodule (G.K c) (G.Store → G.K c) := G.forms (fun _ _ => True) ⊤ c
/-- The functions into the ring of points whose images in the check field are such forms. -/
def small (c : Rg) : Submodule (G.P c) (G.Store → G.P c) where
  carrier := {φ | (fun h => G.emb c (φ h)) ∈ whole G c}
  zero_mem' := by simpa only [Set.mem_setOf_eq, Pi.zero_apply, map_zero] using mem_zero
  add_mem' h h' := by simpa only [Set.mem_setOf_eq, Pi.add_apply, map_add] using mem_add h h'
  smul_mem' k _ h := by simpa only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, map_mul] using mem_mul (G.emb c k) h
variable {G}
theorem of_reads {c F} (h : G.Reads (fun _ _ => True) ⊤ c F) : F ∈ whole G c := Submodule.subset_span h
theorem whole_const (c : Rg) (k : G.K c) : (fun _ => k) ∈ whole G c := by simpa only [Pi.one_apply, mul_one] using mem_mul k (of_reads .one)
theorem small_const (c : Rg) (k : G.P c) : (fun _ => k) ∈ small G c := whole_const c _

/-- The wires and masks of the hand are of degree one in the store. -/
structure Lines (p : G.Store → G.Hand) : Prop where
  wire : ∀ c w, (fun v => (p v).wire c w) ∈ small G c
  mask : ∀ c y, (fun v => (p v).mask (.plain c y)) ∈ small G c
namespace Lines
variable {p : G.Store → G.Hand} (h : Lines p) (A : Mat) (s : G.Seen)
include h
theorem shifts : ∀ P k i, (fun v => s.shifts (p v) P k i) ∈ small G .short
  | .low, k, i => mem_pick (mem_scale (fun m => h.wire .short (.key₂ m)) s.c) 64 k i
  | .kept, k, i => mem_pick (y := fun v => keptOf (scale s.c fun m => (p v).wire .short (.key₁ m)))
      (fun _ => mem_scale (fun m => h.wire .short (.key₁ m)) s.c _) 32 k i
  | .fresh, k, i => mem_pick (y := fun v => freshOf (scale s.c fun m => (p v).wire .short (.key₁ m)))
      (fun _ => mem_scale (fun m => h.wire .short (.key₁ m)) s.c _) 32 k i
theorem fetched (x k) : (fun v => s.fetched (p v) x k) ∈ small G .short :=
  mem_add (h.mask .short (.fetch x k)) (small_const .short _)
theorem markPair (x i) : (fun v => (s.markPair (p v) x i).1) ∈ small G .two ∧ (fun v => (s.markPair (p v) x i).2) ∈ small G .two := by
  unfold Seen.markPair
  dsimp only
  cases (mixed (s.got (.plain .short (.shift x))))[i]? with
  | none => exact ⟨mem_zero, mem_zero⟩
  | some k => exact ⟨h.wire .two _, mem_sum (tableRow _ k) fun l _ => h.wire .two (.columns (s.owner x.1) x.1 x.2 l)⟩
theorem nonce (i) : (fun v => s.nonce (p v) i) ∈ small G .long := by
  unfold Seen.nonce
  split_ifs <;> exact h.wire .long _
theorem pair : ∀ c x i, (fun v => (s.pair (p v) c x i).1) ∈ small G c ∧ (fun v => (s.pair (p v) c x i).2) ∈ small G c
  | .two, .top .., _ => ⟨mem_zero, mem_zero⟩
  | .two, .mark x, i => h.markPair s x i
  | .short, .fetch x k, i => ⟨h.wire .short _, h.shifts s _ _ _⟩
  | .short, .shift x, i => ⟨h.wire .short _, by
      simp only [Seen.pair]
      split_ifs with k
      exacts [h.fetched s x ⟨i, k⟩, mem_zero]⟩
  | .long, _, _ => ⟨mem_zero, mem_zero⟩
theorem line : ∀ c x, (fun v => s.line A (p v) c x) ∈ small G c
  | .two, .top .. => h.wire .two _
  | .two, .mark _ => mem_add (h.wire .two _) (mem_sum _ fun _ _ => h.wire .two _)
  | .short, .fetch .. => mem_zero
  | .short, .shift _ => h.wire .short _
  | .long, .low k => mem_add (mem_add (mem_mul_const _ (mem_mul (-16) (mem_app (h.nonce s) A k)))
      (mem_scale (fun _ => h.wire .long _) _ _)) (h.wire .long _)
  | .long, .band _ => mem_ite _ (h.wire .long _) mem_zero
  | .long, .release i => mem_add (h.nonce s i) (mem_scale (fun _ => h.wire .long _) _ _)
theorem masked : ∀ c x, (fun v => (p v).masked c x) ∈ small G c
  | .two, _ => mem_zero
  | .short, .fetch x k => h.mask .short (.fetch x k)
  | .short, .shift _ => mem_zero
  | .long, _ => mem_zero
end Lines

variable (A : Mat) (s : G.Seen)
theorem lines_hand (n) : Lines fun v : G.Store => v.hand s n :=
  ⟨fun _ w => of_reads (.wire w n trivial), fun _ y => of_reads (.mask s.tag y n trivial)⟩
theorem lines_only (c x n) : Lines fun v : G.Store => s.only v c x n :=
  ⟨fun c' w => mem_ite _ ((lines_hand s n).wire c' w) mem_zero, fun _ _ => mem_zero⟩
theorem less_small (c x e n) : (fun v => s.less A v c x e n) ∈ small G c :=
  mem_add ((lines_only s c x n).line A s c x)
    (mem_ite _ (mem_sub (mem_sub (small_const c _) ((lines_hand s n).masked c x)) (small_const c _)) mem_zero)
theorem rest_whole (c x n) : (fun v => G.emb c (s.rest A v c x n)) ∈ whole G c := less_small A s c x _ n
theorem row_long (x n) : (fun v => s.row A v .long x n) ∈ small G .long := mem_add (mem_ite _ mem_zero mem_zero) (less_small A s .long x _ n)
variable (x : G.Test)
theorem factors_whole (n i) : ∀ c t, (fun v => (x.factors v n i c t).1) ∈ whole G c ∧ (fun v => (x.factors v n i c t).2) ∈ whole G c
  | .two, (y, k) => ⟨mem_mul _ ((lines_hand (x.seen i) n).markPair (x.seen i) y k).1, ((lines_hand (x.seen i) n).markPair (x.seen i) y k).2⟩
  | .short, .inl ⟨T, k⟩ => ⟨mem_sum ({j | (x.seen i).lay.1.short T j.val = n} : Finset (Fin (Γ.σ.count T))) fun j _ =>
      mem_mul (G.left ((x.seen 0).wt .short) i ⟨T, j⟩) ((lines_hand (x.seen i) n).wire .short (.b ((x.seen i).owner T) T j k)),
      mem_sum univ fun m _ => mem_mul (G.right ((x.seen 0).wt .short) i T m) ((lines_hand (x.seen i) n).shifts (x.seen i) T m k)⟩
  | .short, .inr ⟨y, k⟩ => ⟨mem_mul _ ((lines_hand (x.seen i) n).wire .short _), (lines_hand (x.seen i) n).fetched (x.seen i) y k⟩
theorem batch_whole (c) : Within (whole G c) fun v => x.batch A v c where
  X n _ := mem_sum _ fun
    | none, _ => of_reads (.opened _ x.au n n trivial)
    | some t, _ => (factors_whole x n t.1 c t.2).1
  Y n _ := mem_sum _ fun
    | none, _ => mem_zero
    | some t, _ => (factors_whole x n t.1 c t.2).2
  Z n := mem_neg (mem_sum _ fun i _ => mem_sum _ fun y _ => mem_mul _ (rest_whole A (x.seen i) c y n))
theorem levelWire_whole (c t m) : (fun v => x.levelWire v c t m) ∈ whole G c := by
  unfold Test.levelWire
  split_ifs with k
  · exact mem_add (of_reads (.level _ x.au ⟨t, k.1⟩ ⟨m - 1, k.2⟩ 0 trivial)) (whole_const c _)
  · exact mem_zero
theorem folded_whole (c) : ∀ t, Within (whole G c) fun v => x.folded A v c t
  | 0 => batch_whole A x c
  | t + 1 => (folded_whole c t).next (levelWire_whole x c t) ..
theorem atNode_whole (c t m n k) : (fun v => (x.atNode A v c t m n k).1) ∈ whole G c ∧ (fun v => (x.atNode A v c t m n k).2) ∈ whole G c :=
  ⟨mem_fold ((folded_whole A x c t).X n) _ _ _ _ _, mem_fold ((folded_whole A x c t).Y n) _ _ _ _ _⟩
/-- A tested wire is of degree one, but for the weighted sum of rows with products. -/
theorem tested_whole (w) {c} {i} (e : x.Folds c ∨ c = .long ∨ ¬ x.Uses c ∨ i ≠ none) (n) : (fun v => x.tested A v w c i n) ∈ whole G c := by
  unfold Test.tested
  by_cases b : x.Folds c
  · simp only [if_pos b]
    exact (folded_whole A x c _).tested (whole_const c) _ i n
  simp only [if_neg b]
  by_cases o : i = none
  · simp only [if_pos o]
    refine mem_sum _ fun k _ => mem_sum _ fun y hy => mem_mul _ ?_
    obtain rfl | e | e := e.resolve_left b
    · exact row_long A _ y n
    · exact (e ⟨k, y, (mem_filter.1 hy).2⟩).elim
    · exact (e o).elim
  · simp only [if_neg o]
    exact mem_zero
end ExactSeeds.Robust.Proof.Acc
