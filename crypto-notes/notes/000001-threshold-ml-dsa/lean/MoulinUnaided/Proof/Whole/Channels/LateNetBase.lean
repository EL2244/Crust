import Common.Hops.Proof.LawVia
import Moulin.Proof.Engine.BaseEach
import Moulin.Proof.Engine.BridgeLaw
import MoulinUnaided.Whole.Digest.Layer
open _root_.Common Common.Coin Common.Hop Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open _root_.Common (Game Nothing)
variable {G : Setup} {It Pad Share Long I Q α β : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long} {nb : ℕ}
variable {Λ : Game I R α} {B : Stack G It Pad Share Long Λ.σ R} {Good : Λ.σ → Prop} {view : Λ.σ → View G It}
  {Has : Λ.σ → Party G → Digest G → Prop}

theorem run_eq (p : Coin.Prog Q R β) (z : Λ.σ × Tab Λ.V) : run Λ p z =
    (lazyT Λ.ν (raise ((ofCoins p).serve Λ.host z.1)) z.2).map fun r => (r.1.1, r.1.2, r.2) := by
  induction p generalizing z with
  | ret b => exact (PMF.pure_map (fun r : (β × Λ.σ) × Tab Λ.V => (r.1.1, r.1.2, r.2)) ((b, z.1), z.2)).symm
  | coin n k ih => exact (congrArg (PMF.bind _) (funext fun i => ih i z)).trans (PMF.map_bind _ _ _).symm
  | ask x k ih =>
    have e : run Λ (.ask x k) z = (distM 0 (ofLaw (Λ.law x z))).bind fun r => run Λ (k r.1) r.2 := lawM_bind _ _ _
    have e' : raise ((ofCoins (.ask x k)).serve Λ.host z.1) = raise (Λ.host x z.1) >>= fun r =>
        raise ((ofCoins (k r.1)).serve Λ.host r.2) := raise_bind _ _
    rw [e, e', Bridge.lawM_ofLaw, lazyT_bind, Game.law, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih _ _)
theorem run_pure (b : β) (z) : run Λ (pure b) z = .pure (b, z) := rfl
theorem run_bind {γ : Type} (p : Coin.Prog Q R β) (f : β → Coin.Prog Q R γ) (z) : run Λ (p >>= f) z = (run Λ p z).bind fun r => run Λ (f r.1) r.2 := by
  rw [run, serve_bind, lawM_bind]; rfl
theorem run_map {γ : Type} (f : β → γ) (p : Coin.Prog Q R β) (z) : run Λ (f <$> p) z = (run Λ p z).map fun r => (f r.1, r.2) := by
  rw [run, serve_map, lawM_map]; rfl
theorem run_call (x : Q) (z) : run Λ (Coin.call x) z = Λ.law x z :=
  (lawM_bind _ _ _).trans ((PMF.bind_pure _).trans (Bridge.lawM_ofLaw _ _))
theorem run_unif [Fintype β] [Nonempty β] (z) : run Λ (Coin.unif β) z = (Common.unif β).map (·, z) := by
  rw [run, serve_unif, lawM_map, lawM_unif]
theorem law_atop (last) (x : Call B) (z : (Book G It × Λ.σ) × Tab Λ.V) : (atop A nb Λ B last).law x z =
    (run Λ (layer A B nb x z.1.1) (z.1.2, z.2)).map fun r => (r.1.1, (r.1.2, r.2.1), r.2.2) := by
  rw [run_eq, PMF.map_comp, Game.law]
  exact (congrArg (fun p => PMF.map _ (lazyT Λ.ν p z.2)) (raise_map _ _)).trans
    ((congrArg (PMF.map _) (lazyT_map _ _ _)).trans (PMF.map_comp _ _ _))
variable (A nb view) in
def passing (x : Turn G It B.Other) (off : Dealt) (z : (Book G It × Λ.σ) × Tab Λ.V) :
    PMF ((Call.pass (B := B) x off).Reply × (Book G It × Λ.σ) × Tab Λ.V) :=
  (z.1.1.deed A B nb (view z.1.2) off x).elim (.pure (((none, z.1.1), .nothing), z)) fun y =>
    (run Λ (B.act y) (z.1.2, z.2)).bind fun r => (Common.unif Piece).map fun N =>
      let n := z.1.1.note A B (view z.1.2) (view r.2.1) r.1 N x; (((r.1, n.2), n.1), (n.2, r.2.1), r.2.2)
variable (hB : B.Lawful Λ Good view Has) (last)
include hB
theorem law_pass (x off z) : (atop A nb Λ B last).law (.pass x off) z = passing A nb view x off z := by
  rw [law_atop, layer, run_bind, hB.look, PMF.pure_bind, passing]
  dsimp only
  cases z.1.1.deed A B nb (view z.1.2) off x with
  | none => exact PMF.pure_map _ _
  | some y => simp only [run_bind, hB.look, PMF.pure_bind, run_unif, run_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map,
      Option.elim_some, Function.comp_def]; rfl
theorem law_book (z) : (atop A nb Λ B last).law .book z = .pure ((z.1.1, view z.1.2), z) := by
  rw [law_atop, layer, run_map, hB.look, PMF.pure_map, PMF.pure_map]
theorem law_free (x z) : ∀ r ∈ ((atop A nb Λ B last).law (.free x) z).support, r.2.1 = z.1 := by
  rw [law_atop, layer]
  split_ifs with h
  · simp only [run_map, run_call, PMF.map_comp, PMF.mem_support_map_iff]
    rintro _ ⟨r, hr, rfl⟩
    exact Prod.ext rfl (hB.free x _ h r hr)
  · simp only [run_pure, PMF.pure_map, PMF.mem_support_pure_iff]
    rintro _ rfl; rfl
omit hB in
theorem of_passing {x off z r} (h : r ∈ (passing (B := B) A nb view x off z).support) :
    z.1.1.deed A B nb (view z.1.2) off x = none ∧ r = (((none, z.1.1), .nothing), z) ∨
    ∃ y, z.1.1.deed A B nb (view z.1.2) off x = some y ∧ ∃ o ∈ (run Λ (B.act y) (z.1.2, z.2)).support, ∃ N,
      let n := z.1.1.note A B (view z.1.2) (view o.2.1) o.1 N x; r = (((o.1, n.2), n.1), (n.2, o.2.1), o.2.2) := by
  unfold passing at h
  cases hd : z.1.1.deed A B nb (view z.1.2) off x with
  | none => rw [hd] at h; exact .inl ⟨rfl, (PMF.mem_support_pure_iff _ _).1 h⟩
  | some y =>
    rw [hd] at h
    obtain ⟨o, ho, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    obtain ⟨N, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    exact .inr ⟨y, rfl, o, ho, N, rfl⟩
end MoulinUnaided.Whole.DigestLayer
