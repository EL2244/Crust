import MoulinUnaided.Statement.EngineWire
/-! # The real primitives fit together -/
noncomputable section
namespace MoulinUnaided.EngineWire.Witness
open Common Moulin.Engine Classical Finset Function

/-- **One digest.** If an old party filled in the handles of its replies, each tag reads what a new party reads. -/
def OneDigest : Prop := ∀ (G : Setup) (Γ : Suite G) (i j : Party G) (d : Digest G),
  d.2.map (fun r => Γ.fill d.1 (bare r)) = d.2 → Γ.marked i j (between i j d) = d.near
/-- **A true tag passes**, under any streams. -/
def TagPasses : Prop := ∀ (G : Setup) (Γ : Suite G) g e (i j : Party G) d x z, i ∉ G.C → j ∉ G.C →
  fixed g (primitives (Γ := Γ) (.tag e i j d x) z >>= fun r => primitives (.test e i j d x r.1) r.2) = .pure (True, z)
/-- **A receiver gets the sum of the points** from the sum of the ciphertexts, under any streams. -/
def PointsArrive : Prop := ∀ (G : Setup) (Γ : Suite G) g (s : Name G) (i : Party G) (m : Party G → Dealt) z, i ∉ G.C →
  Disjoint s.1.old G.C → fixed g (((s.1.old.erase i).sort (· ≤ ·)).mapM (fun j => (·.1) <$> primitives (Γ := Γ) (.encrypt s j i (m j)) z) >>=
    fun l => primitives (.receive s i l.sum) z) = .pure (∑ j ∈ s.1.old.erase i, m j, z)

theorem oneDigest : OneDigest := fun G Γ i j d h => by
  unfold between; split_ifs with o
  · rw [Suite.marked, if_pos o, List.map_map]; exact congrArg (fun l => Digest.near (d.1, l)) h
  · refine if_neg ?_
    have : d.near.1 = d.1 := by unfold Digest.near; split <;> rfl
    rwa [this]
theorem tagPasses : TagPasses := fun G Γ g e i j d x z hi hj => by
  simp only [primitives, stream, if_neg hi, if_neg hj]
  exact congrArg (fun p => PMF.pure (p, z)) (eq_self _)
theorem fixed_mapM {Z α β γ : Type} {V : Z → Type} (g : (z : Z) → V z) (f : α → Prog Z V β) (v : α → β) (k : List β → Prog Z V γ) :
    ∀ l : List α, (∀ a ∈ l, ∀ k : β → Prog Z V γ, fixed g (f a >>= k) = fixed g (k (v a))) → fixed g (l.mapM f >>= k) = fixed g (k (l.map v))
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, bind_assoc, h a (by simp), bind_assoc]
    exact fixed_mapM g f v _ l fun b m => h b (by simp [m])
theorem pointsArrive : PointsArrive := fun G Γ g s i m z hi hd => by
  have hc (j) (hj : j ∈ (s.1.old.erase i).sort (· ≤ ·)) : j ∉ G.C := disjoint_left.1 hd (mem_of_mem_erase ((mem_sort _).1 hj))
  let y (j : Party G) := (g (handle (.inr (s, j, i)), .inr (s, j, i))).2
  rw [fixed_mapM g _ (fun j => m j + y j) _ _ fun j _ k => by simp only [primitives, stream, if_neg hi]; rfl, primitives,
    ← bind_pure_comp, fixed_mapM g _ y _ _ fun j hj k => by simp only [stream, if_neg (hc j hj)]; rfl]
  refine congrArg (fun p => PMF.pure (p, z)) ?_
  rw [← List.sum_toFinset _ (sort_nodup ..), ← List.sum_toFinset _ (sort_nodup ..), sort_toFinset, sum_add_distrib, add_sub_cancel_right]
end MoulinUnaided.EngineWire.Witness
