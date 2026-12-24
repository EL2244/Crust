import MoulinMajority.Sealed.OnBytes.Tables.Turns
import Common.Ladder.Proof.Merge
/-! # Cells that stand from the start -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Classical Function Common Common.Hop
open scoped ENNReal
variable {Z F Y α : Type} {V : Z → Type}

def put (g : (z : Z) → V z) (z₀ : Z) (c : V z₀) (z : Z) : V z := if h : z = z₀ then h ▸ c else g z
def pin (z₀ : Z) (c : V z₀) (z : Z) : Prog Z V (V z) := if h : z = z₀ then .ret (h ▸ c) else call z
theorem lazy_pin (ν : (z : Z) → PMF (V z)) (z₀ c) (p : Prog Z V α) (T) : lazy ν p (update T z₀ (some c)) = lazy ν (p.via (pin z₀ c)) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
  | ask z k ih =>
    show _ = lazy ν ((pin z₀ c z).bind fun y => (k y).via (pin z₀ c)) T
    by_cases e : z = z₀
    · subst e
      rw [pin, dif_pos rfl, lazy, update_self]; exact ih _ T
    · rw [pin, dif_neg e, lazy, update_of_ne e]
      show _ = lazy ν (.ask z fun y => (k y).via (pin z₀ c)) T
      rw [lazy]
      cases T z with
      | some v => exact ih v T
      | none => exact congrArg (ν z).bind (funext fun v => by rw [update_comm (Ne.symm e)]; exact ih v _)
variable (e : F → Z) (m : (f : F) → Y → V (e f))
/-- The table g, with the values c in the cells of the class. -/
def putAll (g : (z : Z) → V z) (c : F → Y) (z : Z) : V z := if h : ∃ f, e f = z then h.choose_spec ▸ m h.choose (c h.choose) else g z
/-- The cells of the class answer with the values c. -/
def pinAll (c : F → Y) (z : Z) : Prog Z V (V z) := if h : ∃ f, e f = z then .ret (h.choose_spec ▸ m h.choose (c h.choose)) else call z
variable {e m}
theorem chosen (he : Injective e) (c : F → Y) (f : F) (h : ∃ f', e f' = e f) : (h.choose_spec ▸ m h.choose (c h.choose) : V (e f)) = m f (c f) := by
  have k (f') (s : e f' = e f) : (s ▸ m f' (c f') : V (e f)) = m f (c f) := by cases he s; rfl
  exact k _ h.choose_spec
theorem putAll_in (he : Injective e) (g : (z : Z) → V z) (c : F → Y) (f) : putAll e m g c (e f) = m f (c f) := (dif_pos ⟨f, rfl⟩).trans (chosen he c f _)
theorem putAll_out (g : (z : Z) → V z) (c : F → Y) {z} (h : ¬ ∃ f, e f = z) : putAll e m g c z = g z := dif_neg h
theorem pinAll_in (he : Injective e) (c : F → Y) (f) : pinAll e m c (e f) = .ret (m f (c f)) := (dif_pos ⟨f, rfl⟩).trans (congrArg _ (chosen he c f _))
theorem pinAll_out (c : F → Y) {z} (h : ¬ ∃ f, e f = z) : pinAll e m c z = call z := dif_neg h
theorem fixed_pinAll (g : (z : Z) → V z) (c : F → Y) (p : Prog Z V α) : fixed g (p.via (pinAll e m c)) = fixed (putAll e m g c) p := by
  refine (Turn.fixed_via _ _ (fun z => ?_) _).trans (congrArg (fixed · p) (funext fun z => ?_))
  · unfold pinAll; split_ifs; exacts [trivial, noDraw_call _]
  · unfold pinAll putAll; split_ifs <;> rfl
/-- A finite class of cells may be drawn first. -/
theorem pin_class [Fintype F] [Fintype Y] [Nonempty Y] (ν : (z : Z) → PMF (V z)) (he : Injective e) (law : ∀ f, (unif Y).map (m f) = ν (e f)) (p : Prog Z V α) :
    lazy ν p (fun _ => none) = (unif (F → Y)).bind fun c => lazy ν (p.via (pinAll e m c)) fun _ => none := by
  let e' : Z → Z ⊕ (_ : Unit) × F := fun z => if h : ∃ f, e f = z then .inr ⟨(), h.choose⟩ else .inl z
  let W := Two V fun _ : (_ : Unit) × F => Y
  have cases' (z) : (∃ f, z = e f ∧ e' z = .inr ⟨(), f⟩) ∨ (¬ ∃ f, e f = z) ∧ e' z = .inl z := by
    by_cases h : ∃ f, e f = z
    exacts [.inl ⟨_, h.choose_spec.symm, dif_pos h⟩, .inr ⟨h, dif_neg h⟩]
  let back (z : Z) (x : Z ⊕ (_ : Unit) × F) : W x → V z := match x with
    | .inl z' => fun y => if h : z' = z then h ▸ y else (ν z).support_nonempty.some
    | .inr c => fun y => if h : e c.2 = z then h ▸ m c.2 y else (ν z).support_nonempty.some
  let ν₁ : (x : Z ⊕ (_ : Unit) × F) → PMF (W x) := laws ν fun _ => unif Y
  have one := Moment.tables.1 _ _ _ _ _ ν ν₁ e' (fun z => back z (e' z)) p (fun a b c => by
      obtain ⟨f, rfl, u⟩ | ⟨-, u⟩ := cases' a <;> obtain ⟨f', rfl, u'⟩ | ⟨-, u'⟩ := cases' b <;> rw [u, u'] at c <;> cases c <;> rfl) fun z => by
    obtain ⟨f, rfl, u⟩ | ⟨-, u⟩ := cases' z <;> rw [u]
    · exact (congrArg (PMF.map · _) (funext fun _ => dif_pos rfl)).trans (law f)
    · exact (congrArg (PMF.map · _) (funext fun _ => dif_pos rfl)).trans (PMF.map_id _)
  have two := Moment.tables.2.1 Z Unit α V ν (fun _ => F) (fun _ _ => Y) (p.via fun z => back z (e' z) <$> call (e' z))
  let ν₂ : (x : Z ⊕ Unit) → PMF (Two V (fun _ => F → Y) x) := laws ν fun _ => unif _
  rw [← one]
  refine two.symm.trans ((Ladder.lazy_early ν₂ _ _ (.inr ()) rfl).trans (congrArg _ (funext fun c => ?_)))
  rw [lazy_pin, ← Moment.tables.1 _ _ _ _ _ ν ν₂ Sum.inl (fun _ => id) (p.via (pinAll e m c)) Sum.inl_injective fun _ => PMF.map_id _,
    Common.via_via, Common.via_via, Common.via_via]
  refine congrArg (fun r => lazy ν₂ (p.via r) fun _ => none) (funext fun z => ?_)
  obtain ⟨f, rfl, u⟩ | ⟨n, u⟩ := cases' z <;> rw [u]
  · rw [pinAll_in he]
    show ((pin (V := Two V fun _ => F → Y) (.inr ()) c (.inr ())).bind _).bind _ = _
    rw [pin, dif_pos rfl]
    exact congrArg Prog.ret (dif_pos rfl)
  · rw [pinAll_out c n]
    show ((pin (V := Two V fun _ => F → Y) (.inr ()) c (.inl z)).bind _).bind _ = _
    rw [pin, dif_neg nofun]
    exact congrArg (Prog.ask _) (funext fun _ => congrArg Prog.ret (dif_pos rfl))
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
