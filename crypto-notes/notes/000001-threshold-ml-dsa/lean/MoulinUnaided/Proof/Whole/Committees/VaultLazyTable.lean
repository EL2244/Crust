import MoulinUnaided.Proof.Whole.Committees.VaultLazyOnly
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset Function
variable {G : Setup} {T : Kinds} {N : Hosts G} {X : Type} {V : X → Type} {β σ : Type}

theorem inner_setup (K : Kem) (h : (x : X) → σ → M (V x × σ)) (s : σ) :
    Over.inner (setup (N := N) K : Over V _) h s = (·, s) <$> (setup (N := N) K : M _) := rfl
theorem under_setup (K : Kem) (g : (Host N → Bytes × Bytes) × (Slot N → Block) → Over V β) (h : (x : X) → σ → M (V x × σ))
    (s : σ) : Over.under (setup (N := N) K >>= g) Coin.call h s = (setup (N := N) K : M _) >>= fun km => Over.under (g km) Coin.call h s := by
  rw [Over.under_eq, inner_bind, inner_setup]
  simp only [Shared.Circuit.map_def, LawfulMonad.bind_assoc, pure_bind, Over.under_eq]
def onTable (F : (y : Slot N × Input G T) → Option y.2.Val) : Table N T
  | .table s x => F (s, x)
  | _ => none
theorem onTable_update {d : DecidableEq (Slot N × Input G T)} {d' : DecidableEq (Ora N T)} (F : (y : Slot N × Input G T) → Option y.2.Val) (s : Slot N) (x : Input G T) (v : x.Val) :
    onTable (update F (s, x) (some v)) = update (onTable F) (Ora.table s x) (some v) := by
  funext y
  cases y with
  | table s' x' =>
    by_cases e : (s', x') = (s, x)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp only [onTable, update_self]
    · have e' : Ora.table (N := N) s' x' ≠ Ora.table s x := fun h => e (by cases h; rfl)
      simp only [onTable, update_of_ne e, update_of_ne e']
  | dec a c => simp only [onTable, update_of_ne (show Ora.dec (N := N) (T := T) a c ≠ Ora.table s x from nofun)]
  | named k x' => simp only [onTable, update_of_ne (show Ora.named (N := N) k x' ≠ Ora.table s x from nofun)]
def onTableAt (pk : Public N) (F : (y : Slot N × Public N × Input G T) → Option y.2.2.Val) : Table N T
  | .table s x => F (s, pk, x)
  | _ => none
theorem onTableAt_update {d : DecidableEq (Slot N × Public N × Input G T)} {d' : DecidableEq (Ora N T)} (pk : Public N)
    (F : (y : Slot N × Public N × Input G T) → Option y.2.2.Val) (s : Slot N) (x : Input G T) (v : x.Val) :
    onTableAt pk (update F (s, pk, x) (some v)) = update (onTableAt pk F) (Ora.table s x) (some v) := by
  funext y
  cases y with
  | table s' x' =>
    by_cases e : (s', pk, x') = (s, pk, x)
    · obtain ⟨rfl, e₂⟩ := Prod.mk.inj e
      obtain ⟨-, rfl⟩ := Prod.mk.inj e₂
      simp only [onTableAt, update_self]
    · have e' : Ora.table (N := N) s' x' ≠ Ora.table s x := fun h => e (by cases h; rfl)
      simp only [onTableAt, update_of_ne e, update_of_ne e']
  | dec a c => simp only [onTableAt, update_of_ne (show Ora.dec (N := N) (T := T) a c ≠ Ora.table s x from nofun)]
  | named k x' => simp only [onTableAt, update_of_ne (show Ora.named (N := N) k x' ≠ Ora.table s x from nofun)]
variable (K : Kem) (f : Public N → Prf G T) (H : Bytes → Out) (D : Caller N T)
theorem place_lt (s : Slot N) : place s < Fintype.card (Slot N) := (Fintype.equivFin _ s).isLt
attribute [local irreducible] onStore opened in
theorem mixed_real : mixed K f H D 1 (Fintype.card (Slot N)) =
    PrM H (Over.under (tableOn K f D) Coin.call (fun y T => (fun r => (joint N f r.1 y.2, r.2)) <$> lazily (V := fun _ => Block) y.1 T)
      fun _ => none) := by
  unfold mixed
  unfold PrM
  rw [eager_prf H (joint N f) (tableOn K f D)]
  refine congrArg (fun p : PMF Bool => (p true).toReal) ?_
  unfold tableOn
  simp only [under_setup, lawM_bind]
  conv_rhs => rw [PMF.bind_comm]
  congr 1
  funext km
  congr 1
  · convert lawM_unif H (Slot N → Block)
  funext u
  rw [under_under]
  congr 2
  funext y s
  cases y with
  | dec a c => rfl
  | table s' x => simp only [place_lt, if_true]; rfl
  | named k' x => rfl
theorem onTable_none : onTable (N := N) (T := T) (fun _ => none) = fun _ => none := by
  funext y; cases y <;> rfl
theorem onTableAt_none (pk : Public N) : onTableAt (N := N) (T := T) pk (fun _ => none) = fun _ => none := by
  funext y; cases y <;> rfl
theorem along_table (sk : Host N → Bytes) (pk : Public N)
    (h₁ : (y : Ora N T) → Over (fun y : Slot N × Public N × Input G T => y.2.2.Val) (y.Reply × Unit))
    (h1 : ∀ a c, h₁ (.dec a c) = pure (K.dec (sk a) c, ()))
    (h2 : ∀ s x, h₁ (.table s x) = (·, ()) <$> Coin.call (With.ora (s, pk, x))) (y : With (Ora N T))
    (s : (y : Slot N × Public N × Input G T) → Option y.2.2.Val) (hy : Unnamed y) :
    distM H (Over.hand Coin.call (random K sk) y (onTableAt pk s)) = (distM H (Over.hand Coin.call (fun y s =>
      (fun r => (r.1.1, r.2)) <$> Over.inner (h₁ y) lazily s) y s)).map fun r => (r.1, onTableAt pk r.2) := by
  cases y with
  | base a => simp only [Over.hand, lawM_map, PMF.map_comp]; rfl
  | ora y =>
    cases y with
    | dec a c =>
      simp only [Over.hand, h1, lawM_map]
      show distM H (pure _) = ((distM H (pure _)).map _).map _
      simp only [lawM_pure, PMF.pure_map]
    | table s' x =>
      simp only [Over.hand, h2, lawM_map, inner_map]
      have : Over.inner (Coin.call (With.ora (s', pk, x)) : Over (fun y : Slot N × Public N × Input G T => y.2.2.Val) _) lazily s =
          lazily (s', pk, x) s := bind_pure (lazily (s', pk, x) s : M _)
      rw [show random K sk (Ora.table s' x) (onTableAt pk s) = lazily (Ora.table s' x) (onTableAt pk s) from rfl, this,
        lawM_lazily, lawM_lazily, show onTableAt pk s (Ora.table s' x) = s (s', pk, x) from rfl]
      simp only [PMF.map_comp]
      cases hs : s (s', pk, x) with
      | some v => simp only [Option.elim, PMF.pure_map]; rfl
      | none =>
        simp only [Option.elim, PMF.map_comp]
        congr 1
        funext v
        simp only [Function.comp_apply]
        exact congrArg (Prod.mk v) (onTableAt_update pk s s' x v).symm
    | named k x => exact absurd hy id
theorem lazy_ideal : lazy K f H D 1 = PrM H (Over.under (tableOn K f D) Coin.call lazily fun _ => none) := by
  unfold lazy
  unfold PrM
  refine congrArg (fun p : PMF Bool => (p true).toReal) ?_
  unfold tableOn
  simp only [under_setup, lawM_bind]
  congr 1
  funext km
  rw [under_under]
  rw [← onTableAt_none fun a => (km.1 a).1, Over.under_hand, Over.under_hand, lawM_map, lawM_map]
  rw [serve_along H Unnamed _ _ (onTableAt fun a => (km.1 a).1) ?_ _ (only_onStore _ _ _) _, PMF.map_comp]
  · rfl
  · intro y s hy
    refine along_table K H _ _ _ ?_ ?_ y s hy <;> intros <;> rfl
theorem hopTable : HopTable := by
  intro G T N K f H D
  rw [mixed_real, lazy_ideal]
  unfold prfM
  linarith [le_abs_self (PrM H (Over.under (tableOn K f D) Coin.call (fun y T => (fun r => (joint N f r.1 y.2, r.2)) <$>
    lazily (V := fun _ => Block) y.1 T) fun _ => none) - PrM H (Over.under (tableOn K f D) Coin.call lazily fun _ => none))]
end MoulinUnaided.Whole.Pairwise.OnHosts
