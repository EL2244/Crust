import RobustTables.Proof.Batches.Over.Normal.Right

/-! # It suffices to compare the games under fixed oracles -/
noncomputable section
namespace RobustTables.Batch.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
namespace Norm
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} (ν : Shares → PMF Pair)

variable (Y E) in
/-- The common family: the oracles of the left side, and further cells. -/
abbrev All := (HZ E ⊕ Inner Y) ⊕ Y.firm.Early
abbrev All.Val : All Y E → Type := Two (Two HV Inner.Val) Early.Val
def All.law : (z : All Y E) → PMF z.Val := two (two lawH (Inner.law ν)) fun z => Own.law (E := E) (.inr z)
/-- The cell of the holders ahead of the message. -/
abbrev shared (z : Y.firm.Early) : All Y E := .inl (.inr (.inl (.inr (.inl z))))
/-- The names of the cells of the right side. Leaves and roots of the translator are those of the holders on the left side. -/
def rename : Cells Y ⊕ Own Y E → All Y E
  | .inl (.inl z) => .inl (.inr (.inl (.inl z)))
  | .inl (.inr (.inr a)) => .inl (.inr (.inl (.inr (.inr a))))
  | .inl (.inr (.inl (.leaf a j s m))) => .inr (.leaf a j s m)
  | .inl (.inr (.inl (.root b j l))) => .inr (.root b j l)
  | .inl (.inr (.inl (.noise a j η c))) => shared (.noise a j η c)
  | .inl (.inr (.inl (.pad a e k))) => shared (.pad a e k)
  | .inl (.inr (.inl (.blend a K s))) => shared (.blend a K s)
  | .inr (.inl z) => .inl (.inl z)
  | .inr (.inr (.leaf a j s m)) => shared (.leaf a j s m)
  | .inr (.inr (.root b j l)) => shared (.root b j l)
  | .inr (.inr (.noise a j η c)) => .inr (.noise a j η c)
  | .inr (.inr (.pad a e k)) => .inr (.pad a e k)
  | .inr (.inr (.blend a K s)) => .inr (.blend a K s)
def back : All Y E → Option (Cells Y ⊕ Own Y E)
  | .inl (.inl z) => some (.inr (.inl z))
  | .inl (.inr (.inr _)) => none
  | .inl (.inr (.inl (.inr (.inl (.leaf a j s m))))) => some (.inr (.inr (.leaf a j s m)))
  | .inl (.inr (.inl (.inr (.inl (.root b j l))))) => some (.inr (.inr (.root b j l)))
  | .inl (.inr (.inl z)) => some (.inl z)
  | .inr (.leaf a j s m) => some (.inl (.inr (.inl (.leaf a j s m))))
  | .inr (.root b j l) => some (.inl (.inr (.inl (.root b j l))))
  | .inr z => some (.inr (.inr z))
theorem back_rename (z : Cells Y ⊕ Own Y E) : back (rename z) = some z := by
  rcases z with (z | (_ | _ | _ | _ | _) | a) | z | (_ | _ | _ | _ | _) <;> rfl
theorem rename_inj : Injective (rename (Y := Y) (E := E)) := fun a b e =>
  Option.some.inj ((back_rename a).symm.trans ((congrArg back e).trans (back_rename b)))
/-- The value under the new name is the value. -/
def read : (z : Cells Y ⊕ Own Y E) → (rename z).Val → Two Cells.Val Own.Val z
  | .inl (.inl _), v | .inl (.inr (.inr _)), v | .inr (.inl _), v
  | .inl (.inr (.inl (.leaf ..))), v | .inl (.inr (.inl (.root ..))), v | .inl (.inr (.inl (.noise ..))), v | .inl (.inr (.inl (.pad ..))), v
  | .inl (.inr (.inl (.blend ..))), v
  | .inr (.inr (.leaf ..)), v | .inr (.inr (.root ..)), v | .inr (.inr (.noise ..)), v | .inr (.inr (.pad ..)), v | .inr (.inr (.blend ..)), v => v
theorem law_rename (z : Cells Y ⊕ Own Y E) : two (lawC ν) Own.law z = (All.law ν (rename z)).map (read z) := by
  rcases z with (((z | z) | z) | (_ | _ | _ | _ | _) | a) | (z | z) | (_ | _ | _ | _ | _) <;> exact (PMF.map_id _).symm
theorem countable_early (z : Y.firm.Early) : Countable z.Val := by
  cases z
  · exact inferInstanceAs (Countable Pair)
  all_goals exact Finite.to_countable
instance (z : All Y E) : Countable z.Val := by
  rcases z with ((z | z) | (((z | z) | z) | z | z) | z) | z
  · cases z <;> exact Finite.to_countable
  · exact Finite.to_countable
  · exact Finite.to_countable
  · rcases z with (_ | _) | (_ | _ | _) | _ | _ <;> exact Finite.to_countable
  · rcases z with (_ | _ | _ | (_ | _ | _)) | _ <;> exact Finite.to_countable
  · exact countable_early z
  · exact Finite.to_countable
  · exact Finite.to_countable
  · exact countable_early z
/-- The functions of both games, from those of the common family. -/
def split (G : (z : All Y E) → z.Val) : Fns Y E where
  hash z := G (.inl (.inl z))
  left z := G (.inl (.inr (.inl z)))
  right z := read (.inl z) (G (rename (.inl z)))
  hidden a := G (.inl (.inr (.inr a)))
  own z := read (.inr (.inr z)) (G (rename (.inr (.inr z))))
theorem shared_split (G : (z : All Y E) → z.Val) : Shared (split G) := ⟨fun z h => by
  rcases z with z | (_ | _ | _ | _ | _) | a <;> first | rfl | exact (h trivial).elim, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## The cells that are set first -/
variable (Y E) in
abbrev cellR (i : Place F) : HZ E ⊕ Inner Y := .inr (.inr (nameOf Y i))
variable (Y E) in
abbrev cellC (i : Place F) : Cells Y ⊕ Own Y E := .inl (.inl (.inl (.inr (.coinKeys (nameOf Y i)))))
variable (Y E) in
abbrev cellK (i : Place F) : Cells Y ⊕ Own Y E := .inl (.inl (.inl (.inr (.kitKeys (nameOf Y i)))))
variable (Y E) in
def tabL (ρ : Place F → Fin 256 → Short) : Tab (Two (HV (E := E)) (Inner.Val (Y := Y))) := laid (cellR Y E) (fun _ v => v) univ.toList ρ fun _ => none
variable (Y E) in
def tabC (a : Place F → CoinKeys F.R) : Tab (Two (Cells.Val (Y := Y)) (Own.Val (Y := Y) (E := E))) := laid (cellC Y E) (fun _ v => v) univ.toList a fun _ => none
variable (Y E) in
def tabR (τ : Place F → CoinKeys F.R × KitKeys F.R) : Tab (Two (Cells.Val (Y := Y)) (Own.Val (Y := Y) (E := E))) :=
  laid (cellK Y E) (fun _ v => v) univ.toList (fun i => (τ i).2) (tabC Y E fun i => (τ i).1)
variable (ok : Y.Ok)
include ok
theorem cellR_inj : Injective (cellR Y E) := fun _ _ e => nameOf_inj ok (by simpa using e)
theorem cellC_inj : Injective (cellC Y E) := fun _ _ e => nameOf_inj ok (by simpa using e)
theorem cellK_inj : Injective (cellK Y E) := fun _ _ e => nameOf_inj ok (by simpa using e)
omit ok in
theorem tabL_off (ρ) {z} (h : ∀ i, z ≠ cellR Y E i) : tabL Y E ρ z = none := laid_off (cell := cellR Y E) _ ρ _ fun i _ => h i
theorem tabL_at (ρ i) : tabL Y E ρ (cellR Y E i) = some (ρ i) := laid_at (cell := cellR Y E) _ (cellR_inj ok) ρ _ (by simp)
omit ok in
theorem tabC_off (a) {z} (h : ∀ i, z ≠ cellC Y E i) : tabC Y E a z = none := laid_off (cell := cellC Y E) _ a _ fun i _ => h i
omit ok in
theorem tabR_off (τ) {z} (h : ∀ i, z ≠ cellK Y E i) : tabR Y E τ z = tabC Y E (fun i => (τ i).1) z := laid_off (cell := cellK Y E) _ _ _ fun i _ => h i
theorem tabR_coin (τ i) : tabR Y E τ (cellC Y E i) = some (τ i).1 :=
  (tabR_off τ fun _ e => by simp at e).trans (laid_at (cell := cellC Y E) _ (cellC_inj ok) _ _ (by simp))
theorem tabR_kit (τ i) : tabR Y E τ (cellK Y E i) = some (τ i).2 := laid_at (cell := cellK Y E) _ (cellK_inj ok) _ _ (by simp)
theorem famL_lay (G : (z : All Y E) → z.Val) (ρ) : (fun z => (tabL Y E ρ z).getD (G (.inl z))) = famL ((split G).lay ρ) := by
  funext z
  rcases z with z | z | a
  · rw [tabL_off ρ fun i e => by simp at e]; rfl
  · rw [tabL_off ρ fun i e => by simp at e]; rfl
  · by_cases h : ∃ i, a = nameOf Y i
    · obtain ⟨i, rfl⟩ := h
      rw [tabL_at ok]
      exact (setAt_at (nameOf_inj ok) ρ _ i).symm
    · rw [tabL_off ρ fun i e => h ⟨i, by simpa using e⟩]
      exact (setAt_off ρ (split G).hidden fun i e => h ⟨i, e⟩).symm
theorem famR_keyed (G : (z : All Y E) → z.Val) (τ) : (fun z => (tabR Y E τ z).getD (read z (G (rename z)))) = famR ((split G).keyed τ) := by
  funext z
  have off (hc : ∀ i, z ≠ cellC Y E i) (hk : ∀ i, z ≠ cellK Y E i) : tabR Y E τ z = none := (tabR_off τ hk).trans (tabC_off _ hc)
  rcases z with (((z | (z | z | n | n)) | z) | z) | z | z
  case inl.inl.inl.inr.coinKeys =>
    by_cases h : ∃ i, n = nameOf Y i
    · obtain ⟨i, rfl⟩ := h
      rw [tabR_coin ok]
      exact (setAt_at (nameOf_inj ok) (fun i => (τ i).1) _ i).symm
    · rw [off (fun i e => h ⟨i, by simpa using e⟩) fun i e => by simp at e]
      exact (setAt_off (fun i => (τ i).1) (split G).right.coinKeys fun i e => h ⟨i, e⟩).symm
  case inl.inl.inl.inr.kitKeys =>
    by_cases h : ∃ i, n = nameOf Y i
    · obtain ⟨i, rfl⟩ := h
      rw [tabR_kit ok]
      exact (setAt_at (nameOf_inj ok) (fun i => (τ i).2) _ i).symm
    · rw [off (fun i e => by simp at e) fun i e => h ⟨i, by simpa using e⟩]
      exact (setAt_off (fun i => (τ i).2) (split G).right.kitKeys fun i e => h ⟨i, e⟩).symm
  all_goals rw [off (fun i e => by simp at e) fun i e => by simp at e]; rfl
omit ok in
theorem same_unif {β : Type} [Nonempty β] (i i' : Fintype β) : @unif β i _ = @unif β i' _ := Subsingleton.elim i i' ▸ rfl
theorem lazy_tabL (x : Prog (HZ E ⊕ Inner Y) (Two HV Inner.Val) Prop) : lazy (two lawH (Inner.law ν)) x (fun _ => none) =
    (unif (Place F → Fin 256 → Short)).bind fun ρ => lazy (two lawH (Inner.law ν)) x (tabL Y E ρ) := by
  have := lazy_laid (two lawH (Inner.law ν)) (cell := cellR Y E) (fun _ v => v) (cellR_inj ok) (fun _ => (PMF.map_id _).symm) x (fun _ => none)
    (fun _ => rfl) (nodup_toList univ)
  exact this.trans (congrArg₂ _ (same_unif _ _) rfl)
theorem lazy_tabR (x : Prog (Cells Y ⊕ Own Y E) (Two Cells.Val Own.Val) Prop) : lazy (two (lawC ν) Own.law) x (fun _ => none) =
    (unif (Place F → CoinKeys F.R × KitKeys F.R)).bind fun τ => lazy (two (lawC ν) Own.law) x (tabR Y E τ) := by
  rw [lazy_laid (two (lawC ν) Own.law) (cell := cellC Y E) (fun _ v => v) (cellC_inj ok) (fun _ => (PMF.map_id _).symm) x (fun _ => none)
    (fun _ => rfl) (nodup_toList univ)]
  have two' (a) := lazy_laid (two (lawC ν) Own.law) (cell := cellK Y E) (fun _ v => v) (cellK_inj ok) (fun _ => (PMF.map_id _).symm) x (tabC Y E a)
    (fun i => tabC_off a fun j e => by simp at e) (nodup_toList univ)
  refine ext_mean fun φ => ?_
  rw [← unif_map_equiv (Equiv.arrowProdEquivProdArrow (Place F) (fun _ => CoinKeys F.R) fun _ => KitKeys F.R).symm, mean_bind, mean_bind, mean_map, mean_unif_prod]
  refine congrArg₂ _ (same_unif _ _) (funext fun a => ?_)
  refine (congrArg (mean · φ) (two' a)).trans ((mean_bind ..).trans ?_)
  exact congrArg₂ _ (same_unif _ _) rfl
end Norm
open Norm

theorem normal : Normal := fun _ _ _ _ _ _ X N _ J ν P h => by
  rw [left_lazy, right_lazy]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (compare (All.law ν) Sum.inl_injective (d₁ := fun _ v => v) (fun _ => (PMF.map_id _).symm)
    rename_inj (law_rename ν) (lazy_tabL ν J.names _) (lazy_tabR ν J.names _) fun G => ?_)
  simp only [famL_lay J.names, famR_keyed J.names, left_fixed, right_fixed]
  exact h _ (shared_split G)

end RobustTables.Batch.Over
