import LargeTables.Proof.Join.Sim.DrawTools
import LargeTables.Proof.Join.Sim.Learn

/-! # The turns for a batch as tasks, and what each reads of the values -/
noncomputable section
namespace LargeTables.Run.Sim
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open LargeTables.Wire (Mine Named Stock)
open MoulinTables (Name Item Shares Row)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key} {f : F.setting.Func} {g : F.Dg}
  {o : F.Order} {m : ℕ} {j : p.Party} {w : Stock F.rings}

variable (F) in
/-- A draw (false) or a hold (true) of an item at an index. -/
abbrev Task := Bool × F.Index × Item
variable (F) in
abbrev three (g : F.Dg) (a : F.Index) : List Item := [Item.attempt (F.name g a), .coin (F.name g a), .kit (F.name g a)]
def pairs (g : F.Dg) : F.Order → List (F.Index × Item)
  | .attempts _ n => ((List.finRange F.most).filter (·.val < n)).flatMap fun a => [(a, .attempt (F.name g a)), (a, .coin (F.name g a))]
  | .kits _ n => ((List.finRange F.most).filter (·.val < n)).map fun a => (a, .kit (F.name g a))
  | _ => []
def held (g : F.Dg) (o : F.Order) : List (F.Index × Item) := (List.finRange F.most).flatMap fun a => ((o.items g).filter (· ∈ three F g a)).map (a, ·)
def tasks (g : F.Dg) (o : F.Order) : List (Task F) := (pairs g o).map (false, ·) ++ (held g o).map (true, ·)
def toTurn (f : F.setting.Func) (g : F.Dg) (o : F.Order) (m : ℕ) (j : p.Party) : Task F → Wire.Turn F.rings
  | (false, _, z) => .make z | (true, a, z) => .hold j (namedFor f g o m a z)
theorem pairs_snd : (pairs g o).map (·.2) = o.items g := by cases o <;> simp [pairs, Order.items, List.map_flatMap, Function.comp_def]
theorem pairs_three {y : F.Index × Item} (h : y ∈ pairs g o) : y.2 ∈ three F g y.1 := by
  cases o <;> simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h
  · obtain ⟨a, -, rfl | rfl⟩ := h <;> simp
  · obtain ⟨a, -, rfl⟩ := h; simp
theorem three_index {z : Item} {a a' : F.Index} (h : z ∈ three F g a) (h' : z ∈ three F g a') : a = a' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h h'
  rcases h with rfl | rfl | rfl <;> simp only [reduceCtorEq, false_or, or_false, Item.attempt.injEq, Item.coin.injEq, Item.kit.injEq] at h' <;>
    exact (name_inj h').2
theorem mem_held {y : F.Index × Item} : y ∈ held g o ↔ y.2 ∈ o.items g ∧ y.2 ∈ three F g y.1 := by
  simp only [held, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨_, _, h, e⟩ => e ▸ h, fun h => ⟨y.1, y.2, h, rfl⟩⟩
theorem mem_held_snd {z : Item} : z ∈ (held g o).map (·.2) ↔ z ∈ o.items g := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h; exact (mem_held.1 hy).1
  · obtain ⟨a, ha⟩ := under_items h; exact List.mem_map.2 ⟨(a, z), mem_held.2 ⟨h, ha⟩, rfl⟩
theorem held_apart : (held g o).Pairwise fun y y' => y.2 ≠ y'.2 := by
  have nd : (held g o).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun a _ => (items_nodup.filter _).map fun _ _ e => (Prod.mk.inj e).2, (List.nodup_finRange _).imp fun ne y h h' => ne ?_⟩
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 h
    obtain ⟨_, -, e⟩ := List.mem_map.1 h'
    exact (Prod.mk.inj e).1.symm
  refine List.Pairwise.imp_of_mem (fun h h' ne e => ne (Prod.ext (three_index (mem_held.1 h).2 (e ▸ (mem_held.1 h').2)) e)) nd
theorem turns_eq : turnsOf f g o m j = (tasks g o).map (toTurn f g o m j) := by
  simp only [turnsOf, tasks, held, List.map_append, List.map_map, List.map_flatMap, ← pairs_snd (g := g) (o := o)]
  rfl
/-- Draws come before holds, and no task comes twice. -/
def Ordered (t t' : Task F) : Prop := (t.1 → t'.1) ∧ (t.1 = t'.1 → t.2.2 ≠ t'.2.2)
theorem tasks_ordered : (tasks g o).Pairwise Ordered := by
  refine List.pairwise_append.2 ⟨List.pairwise_map.2 ?_, List.pairwise_map.2 (held_apart.imp fun h => ⟨id, fun _ => h⟩), fun a ha b hb => ?_⟩
  · have := items_nodup (g := g) (o := o)
    rw [← pairs_snd, List.Nodup, List.pairwise_map] at this
    exact this.imp fun h => ⟨id, fun _ => h⟩
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb
    exact ⟨fun _ => rfl, fun e => by cases e⟩
theorem tasks_mem {t : Task F} (h : t ∈ tasks g o) : t.2.2 ∈ o.items g ∧ t.2.2 ∈ three F g t.2.1 := by
  rcases List.mem_append.1 h with h | h <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
  · exact ⟨pairs_snd (g := g) (o := o) ▸ List.mem_map_of_mem hy, pairs_three hy⟩
  · exact mem_held.1 hy

/-! ## Parts -/
variable (F) in
abbrev One := (Pair × Vec 5 Fq × p.Toss × (Fin p.T → F.K)) × Kit × LinearMap.ker F.long.tr
variable (F) in
def oneLaw : PMF (One F) := both (both Row.three.table (both (unif _) (both (unif _) (unif _)))) (both Kit.law (unif _))
theorem itemsLaw_eq : itemsLaw F = each F.most fun _ => oneLaw F := by
  unfold itemsLaw; congr 1; funext _
  exact ext_mean fun φ => by simp [oneLaw, mean_both, mean_bind']
theorem mean_at (a : F.Index) (φ : One F → ENNReal) : mean (itemsLaw F) (fun d => φ (d a)) = mean (oneLaw F) φ := by
  rw [itemsLaw_eq, mean_each_update _ a]; simp only [update_self, mean_const]
/-- The part that a task reads comes from x, and the rest from y. -/
def pick : Bool → Item → One F → One F → One F
  | false, .attempt _, x, y => ((x.1.1, x.1.2.1, y.1.2.2.1, y.1.2.2.2), y.2.1, y.2.2)
  | false, .coin _, x, y => ((y.1.1, y.1.2.1, x.1.2.2.1, y.1.2.2.2), y.2.1, y.2.2)
  | false, .kit _, x, y => ((y.1.1, y.1.2.1, y.1.2.2.1, y.1.2.2.2), x.2.1, y.2.2)
  | true, .attempt _, x, y => ((y.1.1, y.1.2.1, y.1.2.2.1, x.1.2.2.2), y.2.1, y.2.2)
  | true, .kit _, x, y => ((y.1.1, y.1.2.1, y.1.2.2.1, y.1.2.2.2), y.2.1, x.2.2)
  | true, .coin _, _, y => y
theorem mixes_pick (b : Bool) (z : Item) : Mixes (oneLaw F) (pick b z) := by
  cases b <;> cases z
  · exact ((Mixes.left _).both ((Mixes.left _).both ((Mixes.right _).both (.right _)))).both ((Mixes.right _).both (.right _))
  · exact ((Mixes.right _).both ((Mixes.right _).both ((Mixes.right _).both (.right _)))).both ((Mixes.left _).both (.right _))
  · exact ((Mixes.right _).both ((Mixes.right _).both ((Mixes.left _).both (.right _)))).both ((Mixes.right _).both (.right _))
  · exact ((Mixes.right _).both ((Mixes.right _).both ((Mixes.right _).both (.left _)))).both ((Mixes.right _).both (.right _))
  · exact ((Mixes.right _).both ((Mixes.right _).both ((Mixes.right _).both (.right _)))).both ((Mixes.right _).both (.left _))
  · exact .right _
def setVault (V : Vault p) (x : One F) : Item → Vault p
  | .attempt a => { V with nonces := update V.nonces a x.1.1, masks := update V.masks a x.1.2.1 }
  | .kit κ => { V with kits := update V.kits κ x.2.1 }
  | .coin n => { V with coins := update V.coins n x.1.2.2.1 }
def drawnOf (x : One F) : Item → Named.Drawn F.rings | .attempt _ => (x.1.2.2.2, 0) | .kit _ => (0, x.2.2) | .coin _ => 0
variable (C' key f g o m j) in
/-- What a task does, on the values at its index. -/
def effect : Task F → One F → Stock F.rings → Stock F.rings
  | (false, _, z), x, w => afterMake w z (setVault w.vault x z)
  | (true, a, z), x, w => afterHold w j z ((namedFor f g o m a z).learn C' key.2 w.vault (drawnOf x z))
theorem effect_own (t : Task F) (x y : One F) : effect C' key f g o m j t (pick t.1 t.2.2 x y) = effect C' key f g o m j t x := by
  obtain ⟨_ | _, a, _ | _ | _⟩ := t <;> rfl
theorem effect_apart {t t' : Task F} (h : t.2.2 ∈ three F g t.2.1) (h' : t'.2.2 ∈ three F g t.2.1) (ne : Ordered t t') (x y : One F) :
    effect C' key f g o m j t' (pick t.1 t.2.2 x y) = effect C' key f g o m j t' y := by
  obtain ⟨b, a, z⟩ := t
  obtain ⟨b', a', z'⟩ := t'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h h'
  cases b <;> cases b' <;> rcases h with rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl <;> first | rfl | exact (ne.2 rfl rfl).elim
theorem coupled_make (V : Vault p) (a : F.Index) (z : Item) : Coupled (fun d V' => V' = setVault V (d a) z) 1 0 (itemsLaw F) (vaultLaw V z) := by
  have e : (itemsLaw F).map (fun d => setVault V (d a) z) = vaultLaw V z := ext_mean fun φ => by
    rw [mean_map, mean_at a fun x => φ (setVault V x z)]
    cases z <;> simp [oneLaw, vaultLaw, setVault, mean_both, mean_map, mean_const]
  have := MoulinCores.coupled_maps (Rel := fun d V' => V' = setVault V (d a) z) (itemsLaw F) (f := id) (g := fun d => setVault V (d a) z) fun _ _ => rfl
  rwa [e, PMF.map_id] at this
theorem coupled_hold (V : Vault p) (a : F.Index) (z : Item) : Coupled (fun d e => (namedFor f g o m a z).learn C' key.2 V e =
    (namedFor f g o m a z).learn C' key.2 V (drawnOf (d a) z)) 1 0 (itemsLaw F) (unif (Named.Drawn F.rings)) := by
  cases z with
  | attempt k =>
    have e : (itemsLaw F).map (fun d => (d a).1.2.2.2) = (unif (Named.Drawn F.rings)).map (·.1) := ext_mean fun φ => by
      rw [mean_map, mean_map, mean_at a fun x => φ x.1.2.2.2, mean_unif_prod]; simp [oneLaw, mean_both, mean_const]
    exact (Coupled.of_eq e).of_map.mono (fun d ⟨x, y⟩ h => by cases (show (d a).1.2.2.2 = x from h); rfl) le_rfl le_rfl
  | kit k =>
    have e : (itemsLaw F).map (fun d => (d a).2.2) = (unif (Named.Drawn F.rings)).map (·.2) := ext_mean fun φ => by
      rw [mean_map, mean_map, mean_at a fun x => φ x.2.2, mean_unif_prod]; simp [oneLaw, mean_both, mean_const]
    exact (Coupled.of_eq e).of_map.mono (fun d ⟨x, y⟩ h => by cases (show (d a).2.2 = y from h); rfl) le_rfl le_rfl
  | coin k => exact Coupled.of_forall _ fun _ _ _ => rfl

end LargeTables.Run.Sim
