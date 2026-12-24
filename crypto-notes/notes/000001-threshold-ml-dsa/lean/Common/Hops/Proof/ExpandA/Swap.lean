import Common.Hops.Main
import Common.Hops.Proof.ExpandA.Fill
import Common.Hops.Proof.ExpandA.Plan
import Common.Hops.Proof.ExpandA.SwapBase
import Common.Hops.Proof.ExpandA.Transform
import Common.Tools.Mean
/-! # Streams from matrices, or matrices from streams

The 30 streams and the matrix of one seed are packed into one cell. An involution on such cells exchanges the two ways to
read them. -/
noncomputable section
namespace Common.ExpandA.Swap
open Classical Function
open Hop (tables)
variable {O β : Type} {VO : O → Type}
section
variable {K C F M : Type}
def Bits (C F M : Type) : C ⊕ Unit → Type | .inl _ => F | .inr _ => M
instance [a : Fintype F] [b : Fintype M] : ∀ w, Fintype (Bits C F M w) | .inl _ => a | .inr _ => b
instance [a : Nonempty F] [b : Nonempty M] : ∀ w, Nonempty (Bits C F M w) | .inl _ => a | .inr _ => b
abbrev Cells (C F M : Type) (VO : O → Type) : K × C ⊕ K ⊕ O → Type := Two (fun _ => F) (Two (fun _ => M) VO)
def place : K × C ⊕ K ⊕ O → O ⊕ (_ : K) × (C ⊕ Unit)
  | .inl p => .inr ⟨p.1, .inl p.2⟩ | .inr (.inl rho) => .inr ⟨rho, .inr ()⟩ | .inr (.inr z) => .inl z
def same : (z : K × C ⊕ K ⊕ O) → Two VO (fun c : (_ : K) × (C ⊕ Unit) => Bits C F M c.2) (place z) → Cells C F M VO z
  | .inl _, v => v | .inr (.inl _), v => v | .inr (.inr _), v => v
theorem place_inj : Injective (place (O := O) (K := K) (C := C)) := by
  rintro (⟨a, b⟩ | a | a) (⟨c, d⟩ | c | c) h <;> simp_all [place]
def pack : (z : K × C ⊕ K ⊕ O) → Prog (O ⊕ K) (Two VO fun _ => (w : C ⊕ Unit) → Bits C F M w) (Cells C F M VO z)
  | .inl p => .ask (.inr p.1) fun f => .ret (f (.inl p.2))
  | .inr (.inl rho) => .ask (.inr rho) fun f => .ret (f (.inr ()))
  | .inr (.inr z) => .ask (.inl z) .ret
theorem packs [Fintype C] [Fintype F] [Nonempty F] [Fintype M] [Nonempty M] [Fintype ((w : C ⊕ Unit) → Bits C F M w)]
    (ν : (z : O) → PMF (VO z)) (q : Prog (K × C ⊕ K ⊕ O) (Cells C F M VO) β) :
    lazy (laws (fun _ : K × C => unif F) (laws (fun _ : K => unif M) ν)) q (fun _ => none) =
      lazy (laws ν fun _ : K => unif ((w : C ⊕ Unit) → Bits C F M w)) (q.via pack) fun _ => none := by
  rw [← tables.1 _ _ _ _ _ _ (laws ν fun c : (_ : K) × (C ⊕ Unit) => unif (Bits C F M c.2)) place same q place_inj
      (by rintro (p | rho | z) <;> exact PMF.map_id _),
    ← tables.2.1 O K β VO ν (fun _ => C ⊕ Unit) fun _ w => Bits C F M w, via_via]
  congr 2
  · funext _; congr 1; exact Subsingleton.elim _ _
  · funext z; rcases z with p | rho | z <;> rfl
end
abbrev Bundle := (w : (Fin 6 × Fin 5) ⊕ Unit) → Bits (Fin 6 × Fin 5) Full Mat w
@[irreducible] def finBundle : Fintype Bundle := inferInstance
attribute [local instance] finBundle
abbrev Packed (VO : O → Type) : O ⊕ Rho → Type := Two VO fun _ => Bundle
def turn (f : Bundle) : Bundle
  | .inl c => (⟨fill (ntt (f (.inr ()) c.1 c.2)) (f (.inl c)).1, by rw [taken_fill]; exact (f (.inl c)).2⟩ : Full)
  | .inr _ => (fun r s => intt (rej (f (.inl (r, s))).1) : Mat)
theorem turn_invol : Involutive turn := fun f => by
  funext w; rcases w with c | c
  · exact Subtype.ext (by simp only [turn]; rw [rightInverse]; exact (fills _ _).2.2)
  · funext r s; exact (congrArg intt (rej_fill _ (f (.inl (r, s))))).trans (leftInverse _)
def turned (P : Rho → Prop) : (z : O ⊕ Rho) → Packed VO z → Packed VO z
  | .inl _, v => v | .inr rho, f => if P rho then f else turn f
theorem sees_expand {Z : Type} {V : Z → Type} {c : Z} {v : V c} {read : Spot → Prog Z V Stream} {rho : Rho} {x : Fin 6 → Fin 5 → Stream}
    (h : ∀ r s, Sees c v (read (rho, r, s)) (x r s)) : Sees c v (expandA read rho) fun r s => intt (rej (x r s)) :=
  Sees.each fun r => Sees.each fun s => (h r s).bind rfl
theorem via_expand {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → Prog Z' V' (V z)) (read : Spot → Prog Z V Stream) (rho : Rho) :
    (expandA read rho).via g = expandA (fun p => (read p).via g) rho := by
  simp only [expandA, via_each, via_map]
theorem swaps : Swaps := fun O β VO ν P p => by
  intro μ
  rw [packs, packs, ← tables.1 _ _ _ _ _ _ (laws ν fun _ : Rho => unif Bundle) id (turned P) _ injective_id (by
    rintro (z | rho)
    · exact PMF.map_id _
    · show (unif Bundle).map (fun f => if P rho then f else turn f) = unif Bundle
      split_ifs
      · exact PMF.map_id _
      · exact unif_map_equiv turn_invol.toPerm), via_via, via_via, via_via]
  refine twins _ (fun z => ?_) p _
  rcases z with x | rho | z
  · refine ⟨.inr x.1, fun f => ?_⟩
    by_cases h : P x.1
    · exact ⟨(f (.inl x.2)).1, ⟨rfl, by show (turned P (.inr x.1) f (.inl x.2)).1 = _; simp [turned, h]⟩, by rw [byMatrix, if_pos h]; exact ⟨rfl, rfl⟩⟩
    · exact ⟨(turn f (.inl x.2)).1, ⟨rfl, by show (turned P (.inr x.1) f (.inl x.2)).1 = _; simp [turned, h]⟩,
        by rw [byMatrix, if_neg h]; exact ⟨rfl, rfl, rfl⟩⟩
  · refine ⟨.inr rho, fun f => ⟨f (.inr ()), ?_, rfl, rfl⟩⟩
    by_cases h : P rho
    · rw [byStreams, if_pos h]; exact ⟨rfl, by show turned P (.inr rho) f (.inr ()) = _; simp [turned, h]⟩
    · rw [byStreams, if_neg h, via_expand]
      have e : f (.inr ()) = fun r s => intt (rej (turn f (.inl (r, s))).1) := (congrFun (turn_invol f) (.inr ())).symm
      rw [e]
      exact sees_expand fun r s => ⟨rfl, by show (turned P (.inr rho) f (.inl (r, s))).1 = _; simp [turned, h]⟩
  · exact ⟨.inl z, fun v => ⟨v, ⟨rfl, rfl⟩, rfl, rfl⟩⟩
end Common.ExpandA.Swap
