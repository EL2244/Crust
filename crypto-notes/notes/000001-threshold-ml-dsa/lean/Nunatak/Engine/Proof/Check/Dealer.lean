import Nunatak.Engine.Statement.CheckEngine
import Nunatak.Engine.Proof.Check.DealerTwin
import Nunatak.Engine.Proof.Check.DealerMask
/-! # The dealer's proof hides, under Fiat-Shamir

Along each sequence of answers the weights and the five points are fixed, and the mask of `ST₁` for them carries the
dealer's five levels onto the simulator's, since a level reads the points before it alone. It carries the first signer's
pair onto the simulator's too, since the honest run passes the test. -/
noncomputable section
namespace Nunatak.Engine
open Classical Function Common Nunatak.Protocol

theorem dealer_nodes_injOn (F : Field₂) : Set.InjOn (Check.Field.nodes F) (Set.Iio (2 ^ 16)) := by
  intro a ha b hb h
  simp only [Set.mem_Iio] at ha hb
  simp only [Check.Field.nodes, dif_pos ha, dif_pos hb] at h
  exact congrArg Fin.val (F.nd_inj h)

theorem dealer_point_not_node (F : Field₂) (z : F.Point) : ¬ Check.IsNode (Check.Field.nodes F) z.1 := by
  rintro ⟨k, hk, e⟩
  simp only [Check.Field.nodes, dif_pos hk] at e
  exact z.2 ⟨k, hk⟩ e.symm

/-- The levels that the simulator reads from its draws. -/
def simLevelVals (F : Field₂) (pr : List ℕ) (R : Stream F) : Fin 5 → LevelVals F := fun i p =>
  if (p : ℕ) < Check.count pr.sum i then
    Check.streamOf R (Check.offset pr.sum i + (if (i : ℕ) = 4 then 1 else 0) + p) else 0

/-- The dealer's level `i` reads the points before `i` alone. -/
theorem dealer_level_congr (F : Field₂) (pr : List ℕ) (u v l₁ l₂ : ℕ → ZMod 2) (w : ℕ → F.E) (st : Stream F) (pv : F.E)
    (pts pts' : Fin 5 → F.E) (i : Fin 5) (h : ∀ k : Fin 5, k < i → pts k = pts' k) :
    Check.Field.level F pr u v l₁ l₂ w st pv pts i = Check.Field.level F pr u v l₁ l₂ w st pv pts' i := by
  funext p
  unfold Check.Field.level
  rw [Check.levelReads _ _ pr u v l₁ l₂ w _ pv pts pts' i h]

/-- For fixed weights and points, a bijection of the stream carries the dealer's levels and the first signer's pair onto
the simulator's. -/
theorem dealer_mask (F : Field₂) (pr : List ℕ) (hfit : Check.Fits pr.sum) (hdr : Check.draws pr.sum ≤ 512)
    (hct : ∀ k < 5, Check.count pr.sum k ≤ 128) (u v l₁ l₂ : ℕ → ZMod 2) (hh : Check.Holds pr u v l₁ l₂) (w : ℕ → F.E)
    (pv : F.E) (pts : Fin 5 → F.E) (hz : ¬ Check.IsNode (Check.Field.nodes F) (pts 4)) :
    ∃ e : Stream F ≃ Stream F, ∀ st,
      simLevelVals F pr (e st) = Check.Field.level F pr u v l₁ l₂ w st pv pts ∧
      (Check.streamOf (e st) (Check.offset pr.sum 4),
        Check.streamOf (e st) (Check.offset pr.sum 4) *
          (Check.Field.pair₂ F pr v l₂ w (simLevelVals F pr (e st)) pv pts).1 -
          (Check.Field.pair₂ F pr v l₂ w (simLevelVals F pr (e st)) pv pts).2) =
        Check.Field.pair₁ F pr u l₁ w st pts := by
  obtain ⟨e, he⟩ := Check.exists_mask (Check.Field.ofBit F) (Check.Field.nodes F) (dealer_nodes_injOn F) pr hfit
    u v l₁ l₂ w pv pts hz hdr
  refine ⟨e, fun st => ?_⟩
  obtain ⟨h1, h2⟩ := he st
  have hm : simLevelVals F pr (e st) = Check.Field.level F pr u v l₁ l₂ w st pv pts := by
    funext i p
    exact congrFun (congrFun h1 i) p
  refine ⟨hm, ?_⟩
  have hv : (fun i => Check.Field.vals F (Check.Field.level F pr u v l₁ l₂ w st pv pts i)) =
      Check.level (Check.Field.ofBit F) (Check.Field.nodes F) pr u v l₁ l₂ w (Check.streamOf st) pv pts := by
    funext i p
    unfold Check.Field.vals
    split_ifs with hp
    · rfl
    · have := hct i i.isLt
      simp only [Check.level]
      rw [if_neg (by omega)]
  have ht := Check.complete (Check.Field.ofBit F) (Check.Field.nodes F) (dealer_nodes_injOn F) pr hfit u v l₁ l₂ hh w
    (Check.streamOf st) pv pts
  rw [hm, h2]
  unfold Check.Field.pair₂
  rw [hv]
  exact Prod.ext rfl (Check.snd_of_test ht).symm

theorem dealerHides : DealerHides := by
  intro F M pr hfit hdr hct u v l₁ l₂ hh pv salt s g0
  unfold fsReal fsSim
  refine Check.Twin.same ?_
  simp only [proveFS, chainFS, bind_assoc, pure_bind]
  refine Check.Twin.bind_const _ fun a0 => ?_
  refine Check.Twin.bind (α := B64) fun g1 => ?_
  refine Check.Twin.bind_const _ fun a1 => ?_
  refine Check.Twin.bind (α := B64) fun g2 => ?_
  refine Check.Twin.bind_const _ fun a2 => ?_
  refine Check.Twin.bind (α := B64) fun g3 => ?_
  refine Check.Twin.bind_const _ fun a3 => ?_
  refine Check.Twin.bind (α := B64) fun g4 => ?_
  refine Check.Twin.bind_const _ fun a4 => ?_
  refine Check.Twin.bind (α := B64) fun g5 => ?_
  refine Check.Twin.bind_const _ fun a5 => ?_
  set w : ℕ → F.E := fun j => if hj : j < relCap then a0.1 ⟨j, hj⟩ else 0
  set pts : Fin 5 → F.E :=
    update (update (update (update (update (fun _ => 0) 0 a1.2.1) 1 a2.2.1) 2 a3.2.1) 3 a4.2.1) 4 a5.2.1 with hpts
  obtain ⟨e, he⟩ := dealer_mask F pr hfit hdr hct u v l₁ l₂ hh w pv pts (dealer_point_not_node F a5.2)
  have hl : ∀ (st : Stream F) (i : Fin 5) (q : Fin 5 → F.E), (∀ k : Fin 5, k < i → pts k = q k) →
      simLevelVals F pr (e st) i = Check.Field.level F pr u v l₁ l₂ w st pv q i := fun st i q hq => by
    rw [(he st).1]; exact dealer_level_congr F pr u v l₁ l₂ w st pv pts q i hq
  have h0 := fun st => hl st 0 (fun _ => 0) fun k hk => absurd hk (by simp)
  have h1 := fun st => hl st 1 (update (fun _ => 0) 0 a1.2.1) fun k hk => by
    fin_cases k <;> first | rfl | exact absurd hk (by decide)
  have h2 := fun st => hl st 2 (update (update (fun _ => 0) 0 a1.2.1) 1 a2.2.1) fun k hk => by
    fin_cases k <;> first | rfl | exact absurd hk (by decide)
  have h3 := fun st => hl st 3 (update (update (update (fun _ => 0) 0 a1.2.1) 1 a2.2.1) 2 a3.2.1) fun k hk => by
    fin_cases k <;> first | rfl | exact absurd hk (by decide)
  have h4 := fun st => hl st 4 (update (update (update (update (fun _ => 0) 0 a1.2.1) 1 a2.2.1) 2 a3.2.1) 3 a4.2.1)
    fun k hk => by fin_cases k <;> first | rfl | exact absurd hk (by decide)
  refine Check.Twin.pure e ⟨⟨⟨⟨⟨trivial, fun st => ?_⟩, fun st => ?_⟩, fun st => ?_⟩, fun st => ?_⟩, fun st => ?_⟩
    fun st => ?_
  · exact congrArg (β := Ask F M B64) (fun x => ask' (.digest salt s (.level 0 x))) (h0 st)
  · exact congrArg (β := Ask F M B64) (fun x => ask' (.digest salt s (.level 1 x))) (h1 st)
  · exact congrArg (β := Ask F M B64) (fun x => ask' (.digest salt s (.level 2 x))) (h2 st)
  · exact congrArg (β := Ask F M B64) (fun x => ask' (.digest salt s (.level 3 x))) (h3 st)
  · exact congrArg (β := Ask F M B64) (fun x => ask' (.digest salt s (.level 4 x))) (h4 st)
  · refine Prod.ext (Prod.ext ?_ rfl) (he st).2
    show simLevelVals F pr (e st) = _
    funext i
    fin_cases i
    · exact h0 st
    · exact h1 st
    · exact h2 st
    · exact h3 st
    · exact h4 st

end Nunatak.Engine
