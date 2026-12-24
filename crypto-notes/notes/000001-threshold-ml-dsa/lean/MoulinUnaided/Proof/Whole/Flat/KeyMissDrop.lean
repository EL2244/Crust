import MoulinUnaided.Proof.Shared.RareDrop
import MoulinUnaided.Proof.Whole.Flat.KeyMissBook
open Common
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth.Placed
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg)
open Common.Hop (val)
open Common.Hop (avg_le_avg)
open Shared.Gauss.Tool.Hyb (val_ret val_draw val_bind' avg_const avg_mono)
open MoulinUnaided.Whole.LatticeCommit (Reply)
open MoulinUnaided.Whole.SeedLayer (Taking)
open MoulinUnaided.Whole.KeyStore (Source Store mem_store keys_cells ring_cells fixed_bound numbers)
open MoulinUnaided.Whole.CrsLayer.Chain (Keyed inv_empty)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α : Type} {D : Finset (Fin 256)} {K : Taking F α} {ρ : Moulin.Engine.Rules G} {s : Store D G}
  {y : Moulin.Engine.Crs (naming D G).N} {π : Moulin.Engine.Trapdoor (naming D G).N} {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {gate : ℕ → ℕ} {x : Fin 256}

theorem total_dropped {m : Lead G} (hm : Safe x m) : Supply.total (dropped x s, y) m = Supply.total (s, y) m := by
  unfold Supply.total
  refine congrArg (m.y.1 + m.rest + ·) (sum_congr rfl fun i hi => ?_)
  rcases hm with ⟨a, n, e, hn⟩ | ⟨e, n, t, hn⟩ <;> rw [e]
  · simp only [Source.slot, dif_pos hn]; rfl
  · rw [t] at hi
    simp only [Source.slot, Store.ring, dropped]
    rw [Function.update_of_ne (hn i hi)]
def Clean (x : Fin 256) : Prog (Moulin.Engine.Act (upper F)) Reply α → Prop
  | .ret _ => True
  | .draw q k => ∀ b ∈ q.support, Clean x (k b)
  | .ask y k => (∀ j n, y = .move (.start j ⟨.make n⟩) → (Moulin.Engine.honest (G.on n)).head? = some j → Apart G x n) ∧ ∀ r, Clean x (k r)
theorem twin_dropped : Twin K ρ (s, y) π name x (plainH name K ρ (dropped x s, y) π) := by
  have e : step K ρ (dropped x s, y) π = step K ρ (s, y) π := by
    have r : run K ρ (dropped x s, y) π = run K ρ (s, y) π := by funext a z; rw [run, run, Fourth.keys_dropped]
    funext a z
    cases a <;> simp only [step, r]
  refine ⟨fun a z ha => ?_, fun m z hm => ?_⟩
  · rcases a with a | _ | _ | _ | _ | _ | _ | m
    rotate_right
    · exact absurd rfl (ha m)
    all_goals simp only [plainH, host, e, Fourth.keys_dropped]
  · have b : Supply.block (dropped x s, y) m = Supply.block (s, y) m := by
      funext b
      have : (Store.ring (dropped x s) (Source.string 0 m.n).slot).1 = (s.ring (Source.string 0 m.n).slot).1 :=
        congrFun (Fourth.keys_dropped (y := y)) _
      simp only [Supply.block, this]; rfl
    simp only [plainH, host, Land.write, Land.point, Supply.write, total_dropped hm, b]
variable (hG : G.Ok) (hk : Keyed 0 (s, y)) {bad : ℕ → Moulin.Engine.Points G → Set Moulin.Engine.Coin}
include hG hk
theorem run_dropped (B : Prog (Moulin.Engine.Act (upper F)) Reply α) {u z} (i : Held ρ (s, y) x u z) (one : Clean x B) :
    val (plainH name K ρ (s, y) π) (fun r z => if HitAt ρ bad x r.2 (strs (s, y)) z.1.1.1 then 1 else 0)
      (B.serve (CrsLayer.layer D name gate ρ.nb pledges) u) z ≤
    val (plainH name K ρ (dropped x s, y) π) (fun r z => if HitAt ρ bad x r.2 (strs (s, y)) z.1.1.1 then 1 else 0)
      (B.serve (CrsLayer.layer D name gate ρ.nb pledges) u) z := by
  induction B generalizing u z with
  | ret a => exact (val_ret ..).trans_le (Eq.ge (val_ret ..))
  | draw q f ih => exact (val_draw ..).trans_le ((avg_le_avg fun b hb => ih b i (one b hb)).trans_eq (val_draw ..).symm)
  | ask a f ih =>
    have b := (twin_dropped (K := K) (π := π) (name := name)).step (gate := gate) (nb := ρ.nb) hk hG pledges a i one.1
    refine (val_bind' _ _ (CrsLayer.layer D name gate ρ.nb pledges a u) _ z).trans_le
      (le_of_le_of_eq ?_ (val_bind' _ _ (CrsLayer.layer D name gate ρ.nb pledges a u) _ z).symm)
    rw [← b.1]
    exact avg_le_avg fun r hr => ih r.1.1 (b.2 r hr).1 (one.2 _)
omit hG hk in
theorem drops (hG : G.Ok) (hρ : ρ.Ok) {A} (one : ∀ i, Clean x (A i)) (hs : s ∈ (Moulin.Engine.distM 0 (KeyStore.withTrapdoors (G := G) D)).support) :
    atPlain name gate K ρ (s, y) π A (HitAt ρ bad x) ≤ atPlain name gate K ρ (dropped x s, y) π A (HitAt ρ bad x) := by
  have hk : Keyed 0 (s, y) := ⟨keys_cells (G := numbers D) (mem_store hs).1, ring_cells (fun _ => ⟨256, rfl⟩) hs, fun a ha => by
    rcases a with b | _
    exacts [fixed_bound hs b, absurd ha (Nat.not_lt_zero _)]⟩
  exact avg_mono _ fun a => run_dropped hG hk _ ⟨Chain.inv_empty hρ, sole_empty⟩ (one _)
end MoulinUnaided.Whole.CrsLayer.Fourth.Placed
