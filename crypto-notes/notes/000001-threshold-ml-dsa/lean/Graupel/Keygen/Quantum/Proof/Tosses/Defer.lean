import Graupel.Keygen.Quantum.Proof.Tosses.Look
import Common.Tools.Mean
/-! # The two parts of a late commitment are drawn when they are first used -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses.Lifted.Halves
open Common Common.Hop Classical Function
open scoped ENNReal
variable {P : Plan} (Φ : Strings P)

abbrev Parts (P : Plan) : Lab P ⊕ Lab P → Type := Two (fun _ => P.Fp) fun _ => P.W
def partsLaw (P : Plan) : (z : Lab P ⊕ Lab P) → PMF (Parts P z) := laws (fun _ => unif _) fun _ => unif _
/-- Each part of a late commitment is read from a cell of its own. -/
def parted : Ops Φ (Two (Basic Φ) (Parts P)) where
  base p := .ask (.inl (.inr p)) .ret
  cell x := .ask (.inl (.inl x)) .ret
  first l := .ask (.inr (.inl l)) .ret
  opens s j _ _ _ := .draw (unif P.Rnd) fun r => .ask (.inr (.inr (s, j))) fun y => .ret (r, y)
instance countable_parts : (z : (Spot P ⊕ Pt P) ⊕ Lab P ⊕ Lab P) → Countable (Two (Basic Φ) (Parts P) z)
  | .inl _ | .inr (.inl _) | .inr (.inr _) => inferInstance
theorem unif_pair (β γ : Type) [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] :
    unif (β × γ) = (unif β).bind fun b => (unif γ).map (b, ·) :=
  ext_mean fun g => by simp only [mean_unif_prod, mean_bind, mean_map]
variable (A : Player P)
theorem owned_le : plain (ownedLaw Φ) (owned Φ) True A ≤ plain (laws (basicLaw Φ) (partsLaw P)) (parted Φ) True A := by
  have e : ownedLaw Φ = laws (basicLaw Φ) fun _ : Lab P => (unif P.Fp).bind fun y => (unif P.W).map (y, ·) :=
    congrArg (laws _) (funext fun _ => unif_pair ..)
  rw [e, plain_via (ν' := laws (basicLaw Φ) (partsLaw P)) halved (fun p => Hop.tables.2.2.1 _ _ _ _ _ _ _ _ _ p), plain_served]
  refine served_le _ (fun _ _ _ _ => True) (fun g => ?_) fun _ => trivial
  refine ⟨fun z _ _ _ => ⟨_, gives_look (B := fun p => g (.inl (.inr p))) (C := fun x => g (.inl (.inl x))) ?_ ?_ z, gives_look ?_ ?_ z⟩,
    fun _ _ _ _ _ _ _ _ _ _ => trivial, fun _ _ _ s j F F' _ _ _ e => ?_, fun _ _ _ s j _ _ F F' _ _ e => ?_⟩
  iterate 4 exact fun _ => PMF.pure_bind ..
  · have a : lawWith (onFixed g fun z _ => (·, ()) <$> halved z) ((owned Φ).first (s, j)) () = .pure (g (.inr (.inl (s, j))), ()) :=
      PMF.pure_bind ..
    have b : lawWith (onFixed g fun z _ => (·, ()) <$> call z) ((parted Φ).first (s, j)) () = .pure (g (.inr (.inl (s, j))), ()) :=
      PMF.pure_bind ..
    rw [a, b, avg_pure, avg_pure]
    exact e _ _ _ fun _ => trivial
  · refine (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun r _ => ?_) (avg_bind ..).symm)
    have a : lawWith (onFixed g fun z _ => (·, ()) <$> halved z) (.ask (.inr (s, j)) fun y => .ret (r, y.2) :
        Prog _ (Two (Basic Φ) (Pairs P (Lab P))) _) () = .pure ((r, g (.inr (.inr (s, j)))), ()) := PMF.pure_bind ..
    have b : lawWith (onFixed g fun z _ => (·, ()) <$> call z) (.ask (.inr (.inr (s, j))) fun y => .ret (r, y) :
        Prog _ (Two (Basic Φ) (Parts P)) _) () = .pure ((r, g (.inr (.inr (s, j)))), ()) := PMF.pure_bind ..
    exact (congrArg (avg · F) a).trans_le (le_of_le_of_eq ((avg_pure ..).trans_le ((e _ _ _ trivial).trans_eq (avg_pure ..).symm))
      (congrArg (avg · F') b).symm)
/-- No cell of a label is read before its use. -/
def Unread (z : State P) (T : Tab (Parts P)) : Prop := ∀ l, (z.vowed l = none → T (.inl l) = none) ∧
  ((∀ c r, z.vowed l ≠ some (c, some r)) → T (.inr l) = none)
theorem Unread.vow {z : State P} {T T' : Tab (Parts P)} (u : Unread z T) {z' : State P} {l c r} (e : z'.vowed = update z.vowed l (some (c, r)))
    (off : ∀ l' ≠ l, T' (.inl l') = T (.inl l') ∧ T' (.inr l') = T (.inr l')) (own : r = none → T' (.inr l) = none) : Unread z' T' := fun l' => by
  rw [e]
  by_cases h : l' = l
  · subst h
    rw [update_self]
    exact ⟨nofun, fun a => own (by cases r; exacts [rfl, absurd rfl (a _ _)])⟩
  · rw [update_of_ne h, (off l' h).1, (off l' h).2]; exact u l'
def put (T : Tab (Parts P)) (z) (y : Parts P z) : Tab (Parts P) := @update _ _ (fun _ _ => propDecidable _) T z (some y)
theorem put_ne {T : Tab (Parts P)} {z z' y} (h : z' ≠ z) : put T z y z' = T z' := @update_of_ne _ _ (_) _ _ h ..
theorem law_fresh (g : (z : Spot P ⊕ Pt P) → Basic Φ z) {T : Tab (Parts P)} {z} (h : T z = none) {β : Type} (f : Parts P z → β)
    (F : β × Tab (Parts P) → ℝ≥0∞) : avg (lawWith (onFixed g (keeps (partsLaw P))) (.ask (.inr z) fun y => .ret (f y) :
      Prog _ (Two (Basic Φ) (Parts P)) β) T) F = avg (partsLaw P z) fun y => F (f y, put T z y) := by
  have e : onFixed g (keeps (partsLaw P)) (.inr z) T = (partsLaw P z).bind fun y => .pure (y, put T z y) := by
    simp only [onFixed, keeps, h]; rfl
  refine (avg_bind ..).trans ?_
  rw [e]
  exact (avg_bind ..).trans (congrArg (avg _) (funext fun y => (avg_pure ..).trans (avg_pure ..)))
theorem parted_le : plain (laws (basicLaw Φ) (partsLaw P)) (parted Φ) True A ≤ plain (basicLaw Φ) (drawn Φ) True A := by
  rw [plain_keeps, plain_served]
  refine served_le _ (fun _ z T _ => Unread z T) (fun g => ?_) fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
  refine ⟨fun z _ _ _ => ⟨_, gives_look (B := fun p => g (.inr p)) (C := fun x => g (.inl x)) ?_ ?_ z, gives_look ?_ ?_ z⟩,
    fun z T _ s j c r u _ _ => u.vow rfl (fun _ _ => ⟨rfl, rfl⟩) nofun, fun z T _ s j F F' u _ v e => ?_, fun z T _ s j k c F F' u v e => ?_⟩
  iterate 4 exact fun _ => PMF.pure_bind ..
  · refine (law_fresh Φ g ((u _).1 v) id F).trans_le (le_of_le_of_eq (avg_le_avg fun f _ => e _ _ _ fun w => ?_) (avg_one ..).symm)
    refine u.vow rfl (fun l' h => ⟨put_ne (by simpa using h), put_ne Sum.inr_ne_inl⟩) fun _ => ?_
    exact (put_ne Sum.inr_ne_inl).trans ((u _).2 fun _ _ a => nomatch v.symm.trans a)
  · refine (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun r _ => ?_) (avg_two ..).symm)
    have none : T (.inr (s, j)) = none := (u _).2 fun _ _ a => nomatch v.symm.trans a
    refine (law_fresh Φ g none (r, ·) F).trans_le (avg_le_avg fun y _ => e _ _ _ ?_)
    exact u.vow rfl (fun l' h => ⟨put_ne Sum.inl_ne_inr, put_ne (by simpa using h)⟩) nofun
theorem _root_.MoulinUnaided.EngineWire.Tosses.Lifted.defers : Defers := fun _ Φ A => (owned_le Φ A).trans (parted_le Φ A)
end MoulinUnaided.EngineWire.Tosses.Lifted.Halves
