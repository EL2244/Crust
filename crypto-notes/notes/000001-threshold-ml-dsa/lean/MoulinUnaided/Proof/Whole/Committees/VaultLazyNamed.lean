import MoulinUnaided.Proof.Whole.Committees.VaultLazyTable
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset Function
variable {G : Setup} {T : Kinds} {N : Hosts G} {X Y : Type} {V : X → Type} {W : Y → Type} {σ : Type}

theorem inner_lazily [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] (x : X) (F : (x : X) → Option (V x))
    (h : (y : Y) → σ → M (W y × σ)) (s : σ) : Over.inner (lazily x F : Over W _) h s = (·, s) <$> (lazily x F : M _) := by
  unfold lazily; cases F x <;> rfl
theorem inner_ask (y : Y) (h : (y : Y) → σ → M (W y × σ)) (s : σ) : Over.inner (Coin.call (With.ora y) : Over W _) h s = h y s :=
  bind_pure (h y s)
theorem lazily_table (H : Bytes → Out) (φ : ((y : Slot N × Input G T) → Option y.2.Val) → Table N T)
    (F : (y : Slot N × Input G T) → Option y.2.Val) (s : Slot N) (x : Input G T) (h0 : φ F (.table s x) = F (s, x))
    (h1 : ∀ v, φ (@update _ _ (fun _ _ => propDecidable _) F (s, x) (some v)) =
      @update _ _ (fun _ _ => propDecidable _) (φ F) (.table s x) (some v)) :
    distM H (lazily (Ora.table s x) (φ F)) = (distM H (lazily (s, x) F)).map fun r => (r.1, φ r.2) := by
  rw [lawM_lazily, lawM_lazily, h0]
  cases F (s, x) with
  | some v => simp only [Option.elim, PMF.pure_map]
  | none =>
    simp only [Option.elim, PMF.map_comp]
    congr 1
    funext v
    simp only [Function.comp_apply]
    exact congrArg (Prod.mk v) (h1 v).symm
def onTables (pk : Public N)
    (F : ((y : Slot N × Input G T) → Option y.2.Val) × ((y : Known G T × Public N × Input G T) → Option y.2.2.Val)) : Table N T
  | .table s x => F.1 (s, x)
  | .named k x => F.2 (k, pk, x)
  | _ => none
theorem onTables_table {d : DecidableEq (Slot N × Input G T)} {d' : DecidableEq (Ora N T)} (pk : Public N)
    (F : (y : Slot N × Input G T) → Option y.2.Val) (F' : (y : Known G T × Public N × Input G T) → Option y.2.2.Val)
    (s : Slot N) (x : Input G T) (v : x.Val) :
    onTables pk (update F (s, x) (some v), F') = update (onTables pk (F, F')) (Ora.table s x) (some v) := by
  funext y
  cases y with
  | table s' x' =>
    by_cases e : (s', x') = (s, x)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp only [onTables, update_self]
    · have e' : Ora.table (N := N) s' x' ≠ Ora.table s x := fun h => e (by cases h; rfl)
      simp only [onTables, update_of_ne e, update_of_ne e']
  | dec a c => simp only [onTables, update_of_ne (show Ora.dec (N := N) (T := T) a c ≠ Ora.table s x from nofun)]
  | named k x' => simp only [onTables, update_of_ne (show Ora.named (N := N) k x' ≠ Ora.table s x from nofun)]
theorem onTables_named {d : DecidableEq (Known G T × Public N × Input G T)} {d' : DecidableEq (Ora N T)} (pk : Public N)
    (F : (y : Slot N × Input G T) → Option y.2.Val) (F' : (y : Known G T × Public N × Input G T) → Option y.2.2.Val)
    (k : Known G T) (x : Input G T) (v : x.Val) :
    onTables pk (F, update F' (k, pk, x) (some v)) = update (onTables pk (F, F')) (Ora.named k x) (some v) := by
  funext y
  cases y with
  | named k' x' =>
    by_cases e : (k', pk, x') = (k, pk, x)
    · obtain ⟨rfl, e₂⟩ := Prod.mk.inj e
      obtain ⟨-, rfl⟩ := Prod.mk.inj e₂
      simp only [onTables, update_self]
    · have e' : Ora.named (N := N) k' x' ≠ Ora.named k x := fun h => e (by cases h; rfl)
      simp only [onTables, update_of_ne e, update_of_ne e']
  | dec a c => simp only [onTables, update_of_ne (show Ora.dec (N := N) (T := T) a c ≠ Ora.named k x from nofun)]
  | table s x' => simp only [onTables, update_of_ne (show Ora.table (T := T) s x' ≠ Ora.named k x from nofun)]
theorem only_true {Q β : Type} {R : Q → Type} (p : Coin.Prog Q R β) : Only (fun _ => True) p := by
  induction p with
  | ret b => trivial
  | coin n k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
variable (K : Kem) (f : Public N → Prf G T) (H : Bytes → Out) (D : Caller N T)
attribute [local irreducible] onStore opened in
theorem named_real : named K f H D =
    PrM H (Over.under (pairOn K f D) Coin.call (fun y T => (fun r => (joint N f r.1 y.2, r.2)) <$> lazily (V := fun _ => Block) y.1 T)
      fun _ => none) := by
  unfold named
  unfold PrM
  refine congrArg (fun p : PMF Bool => (p true).toReal) ?_
  unfold pairOn
  simp only [under_setup, lawM_bind]
  congr 1
  funext km
  rw [under_under', ← onTable_none, Over.under_hand, Over.under_hand, lawM_map, lawM_map]
  rw [serve_along H (fun _ => True) _ _ (fun w : ((y : Slot N × Input G T) → Option y.2.Val) × (Known G T → Option Block) =>
    (onTable w.1, w.2)) ?_ _ (only_true _) (fun _ => none, fun _ => none), PMF.map_comp]
  · rfl
  · rintro y ⟨F, U⟩ -
    cases y with
    | base a => simp only [Over.hand, lawM_map, PMF.map_comp]; rfl
    | ora y =>
      cases y with
      | dec a c =>
        show distM H (pure _) = (distM H (pure _)).map _
        simp only [lawM_pure, PMF.pure_map]
      | table s x =>
        simp only [Over.hand, lawM_map, inner_lazily, PMF.map_comp]
        rw [show random K (fun a => (km.1 a).2) (Ora.table s x) (onTable F) = lazily (Ora.table s x) (onTable F) from rfl,
          lazily_table H onTable F s x rfl (onTable_update F s x), PMF.map_comp]
        rfl
      | named k x =>
        simp only [Over.hand, lawM_map, inner_map, PMF.map_comp]
        erw [inner_ask]
        simp only [lawM_map, PMF.map_comp]
        rfl
attribute [local irreducible] onStore opened in
theorem lazy_ideal' : lazy K f H D 2 = PrM H (Over.under (pairOn K f D) Coin.call lazily fun _ => none) := by
  unfold lazy
  unfold PrM
  refine congrArg (fun p : PMF Bool => (p true).toReal) ?_
  unfold pairOn
  simp only [under_setup, lawM_bind]
  congr 1
  funext km
  let pk : Public N := fun a => (km.1 a).1
  have h0 : onTables (N := N) (T := T) pk (fun _ => none, fun _ => none) = fun _ => none := by funext y; cases y <;> rfl
  rw [under_under', ← h0, Over.under_hand, Over.under_hand, lawM_map, lawM_map]
  rw [serve_along H (fun _ => True) _ _ (onTables pk) ?_ _ (only_true _) (fun _ => none, fun _ => none), PMF.map_comp]
  · rfl
  · rintro y ⟨F, U⟩ -
    cases y with
    | base a => simp only [Over.hand, lawM_map, PMF.map_comp]; rfl
    | ora y =>
      cases y with
      | dec a c =>
        show distM H (pure _) = (distM H (pure _)).map _
        simp only [lawM_pure, PMF.pure_map]
      | table s x =>
        simp only [Over.hand, lawM_map, inner_lazily, PMF.map_comp]
        rw [show random K (fun a => (km.1 a).2) (Ora.table s x) (onTables pk (F, U)) = lazily (Ora.table s x) (onTables pk (F, U)) from rfl,
          lazily_table H (fun F => onTables pk (F, U)) F s x rfl (onTables_table pk F U s x)]
        rfl
      | named k x =>
        simp only [Over.hand, lawM_map, inner_map, PMF.map_comp]
        erw [inner_ask]
        rw [show random K (fun a => (km.1 a).2) (Ora.named k x) (onTables pk (F, U)) = lazily (Ora.named k x) (onTables pk (F, U)) from rfl,
          lawM_lazily, lawM_lazily, show onTables pk (F, U) (Ora.named k x) = U (k, pk, x) from rfl]
        cases U (k, pk, x) with
        | some v => simp only [Option.elim, PMF.pure_map]; rfl
        | none =>
          simp only [Option.elim, PMF.map_comp]
          congr 1
          funext v
          simp only [Function.comp_apply]
          exact congrArg (Prod.mk v) (onTables_named pk F U k x v).symm
theorem hopNamed : HopNamed := by
  intro G T N K f H D
  rw [named_real, lazy_ideal']
  unfold prfM
  linarith [le_abs_self (PrM H (Over.under (pairOn K f D) Coin.call (fun y T => (fun r => (joint N f r.1 y.2, r.2)) <$>
    lazily (V := fun _ => Block) y.1 T) fun _ => none) - PrM H (Over.under (pairOn K f D) Coin.call lazily fun _ => none))]
end MoulinUnaided.Whole.Pairwise.OnHosts
