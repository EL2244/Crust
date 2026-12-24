import MoulinUnaided.Proof.Whole.Channels.LateNetBase
import MoulinUnaided.Whole.Digest.Seeded
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Seeded
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open _root_.Common (Game Nothing)
variable {G : Setup} {It Pad Share Long I Q α β : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long} {S : Says G It} {nb : ℕ}
variable {Λ : Game I R α} {B : Stack G It Pad Share Long Λ.σ R} {Good : Λ.σ → Prop} {view : Λ.σ → View G It}
  {Has : Λ.σ → Party G → Digest G → Prop}

theorem law_atop (last) (x : Call B) (z : (Book G It × Λ.σ) × Tab Λ.V) : (atop A S nb Λ B last).law x z =
    (run Λ (layer A B S nb x z.1.1) (z.1.2, z.2)).map fun r => (r.1.1, (r.1.2, r.2.1), r.2.2) := by
  rw [run_eq, PMF.map_comp, Game.law]
  exact (congrArg (fun p => PMF.map _ (lazyT Λ.ν p z.2)) (Hop.raise_map _ _)).trans
    ((congrArg (PMF.map _) (lazyT_map _ _ _)).trans (PMF.map_comp _ _ _))
variable (A S nb view) in
def passing (x : Turn G It B.Other) (off : Dealt) (z : (Book G It × Λ.σ) × Tab Λ.V) :
    PMF ((Call.pass (B := B) x off).Reply × (Book G It × Λ.σ) × Tab Λ.V) :=
  (z.1.1.1.deed A B nb (view z.1.2) off x.bare).elim (.pure (((none, z.1.1), .nothing), z)) fun y =>
    (run Λ (B.act y) (z.1.2, z.2)).bind fun r => (unif Piece).map fun N =>
      let n := note A B S z.1.1 (view z.1.2) (view r.2.1) r.1 N x; (((r.1, n.2), n.1), (n.2, r.2.1), r.2.2)
variable (hB : B.Lawful Λ Good view Has) (last)
include hB
theorem law_pass (x off z) : (atop A S nb Λ B last).law (.pass x off) z = passing A S nb view x off z := by
  rw [law_atop, layer, run_bind, hB.look, PMF.pure_bind, passing]
  dsimp only
  cases z.1.1.1.deed A B nb (view z.1.2) off x.bare with
  | none => exact PMF.pure_map _ _
  | some y => simp only [run_bind, hB.look, PMF.pure_bind, run_unif, run_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map,
      Option.elim_some, Function.comp_def]; rfl
theorem law_book (z) : (atop A S nb Λ B last).law .book z = .pure ((z.1.1, view z.1.2), z) := by
  rw [law_atop, layer, run_map, hB.look, PMF.pure_map, PMF.pure_map]
theorem law_free (x z) : ∀ r ∈ ((atop A S nb Λ B last).law (.free x) z).support, r.2.1 = z.1 := by
  rw [law_atop, layer]
  split_ifs with h
  · simp only [run_map, run_call, PMF.map_comp, PMF.mem_support_map_iff]
    rintro _ ⟨r, hr, rfl⟩
    exact Prod.ext rfl (hB.free x _ h r hr)
  · simp only [run_pure, PMF.pure_map, PMF.mem_support_pure_iff]
    rintro _ rfl; rfl
omit hB in
theorem of_passing {x off z r} (h : r ∈ (passing (B := B) A S nb view x off z).support) :
    z.1.1.1.deed A B nb (view z.1.2) off x.bare = none ∧ r = (((none, z.1.1), .nothing), z) ∨
    ∃ y, z.1.1.1.deed A B nb (view z.1.2) off x.bare = some y ∧ ∃ o ∈ (run Λ (B.act y) (z.1.2, z.2)).support, ∃ N,
      let n := note A B S z.1.1 (view z.1.2) (view o.2.1) o.1 N x; r = (((o.1, n.2), n.1), (n.2, o.2.1), o.2.2) := by
  unfold passing at h
  cases hd : z.1.1.1.deed A B nb (view z.1.2) off x.bare with
  | none => rw [hd] at h; exact .inl ⟨rfl, (PMF.mem_support_pure_iff _ _).1 h⟩
  | some y =>
    rw [hd] at h
    obtain ⟨o, ho, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    obtain ⟨N, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    exact .inr ⟨y, rfl, o, ho, N, rfl⟩
end MoulinUnaided.Whole.DigestLayer.Seeded
