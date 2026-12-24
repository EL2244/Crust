import Graupel.Adaptive.Keygen.Proof.Net.Transport.Names
import Moulin.Proof.Engine.BaseFlow
import Moulin.Proof.Engine.BaseEach
/-! # Rules for the relation between the code of a party in two setups -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net
open Classical Finset Function Common
open Moulin.Engine (Setup Got Sent PartyProg Coins Port Quiet lawD)
variable {G : Setup} {N : ℕ} {C : Finset Party} {α α' β β' ι ι' : Type}

/-! ## The law up to the next message -/
theorem ahead_bind (p : PartyProg G α) (f : α → PartyProg G β) : ahead (p >>= f) =
    (ahead p).bind (Sum.elim (fun a => ahead (f a)) fun y => .pure (.inr (y.1, fun r => y.2 r >>= f))) := by
  induction p with
  | ret a => rw [ahead, PMF.pure_bind]; rfl
  | coin n k ih => exact (congrArg (PMF.bind _) (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih =>
    cases x with
    | draw l => exact (congrArg (PMF.bind _) (funext ih)).trans (PMF.bind_bind ..).symm
    | send m => rw [ahead, PMF.pure_bind]; rfl
theorem ahead_quiet {p : PartyProg G α} (hp : Quiet p) : ahead p = (lawD false p).map .inl := by
  rw [Moulin.Engine.lawD_eq]
  induction p with
  | ret a => exact (PMF.pure_map _ a).symm
  | coin n k ih => exact (congrArg (PMF.bind _) (funext fun i => ih i (hp i))).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    cases x with
    | draw l => exact (congrArg (PMF.bind _) (funext fun i => ih i (hp.2 i))).trans (PMF.map_bind ..).symm
    | send m => exact absurd hp.1 (by simp)
theorem ahead_quiet_bind {p : PartyProg G α} (hp : Quiet p) (f : α → PartyProg G β) :
    ahead (p >>= f) = (lawD false p).bind fun a => ahead (f a) := by
  rw [ahead_bind, ahead_quiet hp, PMF.bind_map]; rfl
theorem aheadWith_bind (p : PartyProg (Base N) α) (f : α → PartyProg (Base N) β) : aheadWith (p >>= f) = (aheadWith p).bind fun u =>
    u.1.elim (fun a => aheadWith (f a)) fun y => .pure (.inr (y.1, fun r => y.2 r >>= f), u.2) := by
  rw [aheadWith, ahead_bind, aheadWith, PMF.bind_bind, PMF.bind_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [PMF.bind_map]
  rcases a with a | y
  · exact (PMF.bind_const ..).symm
  · exact PMF.pure_bind ..

/-! ## Programs -/
namespace Sim
variable {Rel : α → α' → Prop} {Rel' : β → β' → Prop}
theorem bind {p : PartyProg (Base N) α} {p' : PartyProg (setup N C) α'} {f : α → PartyProg (Base N) β}
    {f' : α' → PartyProg (setup N C) β'} (h : Sim Rel p p') (hf : ∀ a a', Rel a a' → Sim Rel' (f a) (f' a')) :
    Sim Rel' (p >>= f) (p' >>= f') := by
  induction h with
  | mk S law ends heads _ ih =>
    refine .of_law ?_
    rw [aheadWith_bind, ahead_bind]
    refine (law.bind (k₂ := 1) (ε₂ := 0) ?_).mono (fun _ _ => id) (one_mul _).le (add_zero _).le
    rintro ⟨a | ⟨m, k⟩, y⟩ b e
    · obtain ⟨a', rfl, r⟩ := ends a y b e; exact (hf a a' r).law
    · obtain ⟨m', k', rfl, r⟩ := heads m k y b e
      exact Coupled.pure ⟨r, ih m k y m' k' e⟩
/-- Two programs that send nothing. -/
theorem quiet {p : PartyProg (Base N) α} {p' : PartyProg (setup N C) α'} (f : α' → α) (hp : Quiet p) (hp' : Quiet p')
    (e : lawD false p = (lawD false p').map f) : Sim (fun a a' => a = f a') p p' := .of_law fun F F' _ h => by
  rw [aheadWith, ahead_quiet hp, ahead_quiet hp', e, one_mul, add_zero, mean_bind, mean_map, mean_map, mean_map]
  exact mean_mono _ fun a _ => (mean_map ..).trans_le (mean_le _ fun y _ => h _ _ rfl)
theorem same {p : PartyProg (Base N) α} {p' : PartyProg (setup N C) α} (hp : Quiet p) (hp' : Quiet p')
    (e : lawD false p = lawD false p') : Sim Eq p p' := quiet id hp hp' (e.trans (PMF.map_id _).symm)
theorem pure {a : α} {a' : α'} (r : Rel a a') : Sim (N := N) (C := C) Rel (pure a) (pure a') := .of_law fun F F' _ h => by
  rw [one_mul, add_zero]
  refine (mean_bind ..).trans_le ((mean_pure ..).trans_le ((mean_map ..).trans_le (le_trans ?_ (Eq.ge (mean_pure ..)))))
  exact mean_le _ fun y _ => h _ _ r
theorem mono {Rel₂ : α → α' → Prop} {p : PartyProg (Base N) α} {p' : PartyProg (setup N C) α'} (h : Sim Rel p p')
    (i : ∀ a a', Rel a a' → Rel₂ a a') : Sim Rel₂ p p' := by
  rw [← bind_pure p, ← bind_pure p']
  exact h.bind fun a a' r => .pure (i a a' r)
/-- One message with no echo. -/
theorem send {m : Sent (Base N)} {m' : Sent (setup N C)} (h : ∀ y, Heads m y m') :
    Sim Replies (Coin.call (Port.send m) : PartyProg _ _) (Coin.call (Port.send m') : PartyProg _ _) := .of_law fun F F' _ e => by
  rw [one_mul, add_zero]
  refine (mean_bind ..).trans_le ((mean_pure ..).trans_le ((mean_map ..).trans_le (le_trans ?_ (Eq.ge (mean_pure ..)))))
  exact mean_le _ fun y _ => e _ _ ⟨h y, fun _ _ r => .pure r⟩
/-- A uniform value and the message that carries it. What follows does not read the value. -/
theorem tossed {m : Coins (Base N) → Sent (Base N)} {m' : Coins (setup N C) → Sent (setup N C)}
    {k : Coins (Base N) → Got (Base N) → PartyProg (Base N) α} {k' : Coins (setup N C) → Got (setup N C) → PartyProg (setup N C) α'}
    (h : ∀ c x, Heads (m c) (coins x) (m' x)) (hk : ∀ c x r r', Replies r r' → Sim Rel (k c r) (k' x r')) :
    Sim Rel (Coin.unif _ >>= fun c => .ask (.send (m c)) (k c)) (Coin.unif _ >>= fun x => .ask (.send (m' x)) (k' x)) :=
  .of_law fun F F' _ e => by
    rw [aheadWith, ahead_quiet_bind (.unif _), ahead_quiet_bind (.unif _), Moulin.Engine.lawD_unif, Moulin.Engine.lawD_unif, one_mul,
      add_zero, mean_bind, mean_bind, mean_bind]
    refine mean_le _ fun c _ => (mean_pure ..).trans_le ((mean_map ..).trans_le ?_)
    rw [← unif_coins N C ∅, mean_map]
    exact mean_mono _ fun x _ => (e _ _ (show Steps Rel (.inr (m c, k c), coins x) (.inr (m' x, k' x)) from ⟨h c x, hk c x⟩)).trans
      (Eq.ge (mean_pure ..))
end Sim

/-! ## Programs that may stop -/
/-- Both programs stop, or their results meet Rel. -/
def Twin (Rel : α → α' → Prop) (p : Moulin.Engine.Steps (Base N) α) (p' : Moulin.Engine.Steps (setup N C) α') : Prop :=
  Sim (Option.Rel Rel) p.run p'.run
namespace Twin
variable {Rel : α → α' → Prop} {Rel' : β → β' → Prop}
theorem pure {a : α} {a' : α'} (r : Rel a a') : Twin (N := N) (C := C) Rel (pure a) (pure a') := Sim.pure (.some r)
theorem failure : Twin (N := N) (C := C) Rel failure failure := Sim.pure .none
theorem bind {p : Moulin.Engine.Steps (Base N) α} {p' : Moulin.Engine.Steps (setup N C) α'} {f : α → Moulin.Engine.Steps (Base N) β}
    {f' : α' → Moulin.Engine.Steps (setup N C) β'} (h : Twin Rel p p') (hf : ∀ a a', Rel a a' → Twin Rel' (f a) (f' a')) :
    Twin Rel' (p >>= f) (p' >>= f') := Sim.bind h fun _ _ r => by
  cases r with
  | some r => exact hf _ _ r
  | none => exact Sim.pure .none
theorem guard {P P' : Prop} {_ : Decidable P} {_ : Decidable P'} (e : P ↔ P') :
    Twin (N := N) (C := C) (fun _ _ => True) (guard P) (guard P') := by
  unfold _root_.guard
  by_cases h : P
  · rw [if_pos h, if_pos (e.1 h)]; exact .pure trivial
  · rw [if_neg h, if_neg (h ∘ e.2)]; exact .failure
theorem lift {p : PartyProg (Base N) α} {p' : PartyProg (setup N C) α'} (h : Sim Rel p p') :
    Twin Rel (OptionT.lift p) (OptionT.lift p') := h.bind fun _ _ r => Sim.pure (.some r)
end Twin

/-! ## Draws -/
/-- Two programs that send nothing and have one law. -/
def Level (p : PartyProg (Base N) α) (p' : PartyProg (setup N C) α) : Prop := Quiet p ∧ Quiet p' ∧ lawD false p = lawD false p'
namespace Level
open Moulin.Engine
theorem sim {p : PartyProg (Base N) α} {p' : PartyProg (setup N C) α} (h : Level p p') : Sim Eq p p' := .same h.1 h.2.1 h.2.2
theorem pure (a : α) : Level (N := N) (C := C) (pure a) (pure a) := ⟨.pure _, .pure _, by rw [lawD_pure, lawD_pure]⟩
theorem draw (l : Dist) : Level (N := N) (C := C) (draw l) (draw l) := ⟨.draw _, .draw _, by rw [lawD_draw, lawD_draw]⟩
theorem unif (β : Type) [Fintype β] [Nonempty β] : Level (N := N) (C := C) (Coin.unif β) (Coin.unif β) :=
  ⟨.unif _, .unif _, by rw [lawD_unif, lawD_unif]⟩
theorem below (n : ℕ) : Level (N := N) (C := C) (below n) (below n) := ⟨.below _, .below _, by rw [lawD_eq, lawD_eq]; rfl⟩
theorem map {p : PartyProg (Base N) α} {p' : PartyProg (setup N C) α} (h : Level p p') (f : α → β) : Level (f <$> p) (f <$> p') :=
  ⟨h.1.map f, h.2.1.map f, by rw [lawD_map, lawD_map, h.2.2]⟩
theorem interval (n : ℕ) : Level (N := N) (C := C) (interval n) (interval n) := (below _).map _
theorem bind {p : PartyProg (Base N) α} {p' : PartyProg (setup N C) α} {f : α → PartyProg (Base N) β}
    {f' : α → PartyProg (setup N C) β} (h : Level p p') (hf : ∀ a, Level (f a) (f' a)) : Level (p >>= f) (p' >>= f') :=
  ⟨h.1.bind fun a => (hf a).1, h.2.1.bind fun a => (hf a).2.1, by
    rw [lawD_bind, lawD_bind, h.2.2]; exact congrArg _ (funext fun a => (hf a).2.2)⟩
theorem elt (d : ℕ) {p : PartyProg (Base N) ℤ} {p' : PartyProg (setup N C) ℤ} (h : Level p p') : Level (elt d p) (elt d p') :=
  map ⟨.each fun _ => h.1, .each fun _ => h.2.1, by
    rw [lawD_eq, lawD_eq]; exact lawOf_each_congr _ _ fun _ => by rw [← lawD_eq, ← lawD_eq, h.2.2]⟩ _
theorem family [Fintype ι] {p : ι → PartyProg (Base N) α} {p' : ι → PartyProg (setup N C) α} (h : ∀ i, Level (p i) (p' i)) :
    Level (family p) (family p') := ⟨.family fun i => (h i).1, .family fun i => (h i).2.1, by
  rw [lawD_eq, lawD_eq]; exact lawOf_family_congr _ _ fun i => by rw [← lawD_eq, ← lawD_eq, (h i).2.2]⟩
/-- A family over two types of indices that an equivalence joins. -/
theorem across [Fintype ι] [Fintype ι'] (e : ι ≃ ι') {p : ι → PartyProg (Base N) α} {p' : ι' → PartyProg (setup N C) α}
    (h : ∀ i, Level (p i) (p' (e i))) : Sim (fun v v' => v = v' ∘ e) (Moulin.Engine.family p) (Moulin.Engine.family p') := by
  refine .quiet (· ∘ e) (.family fun i => (h i).1) (.family fun i => e.apply_symm_apply i ▸ (h (e.symm i)).2.1) ?_
  rw [(family h).2.2, lawD_eq, lawD_eq, lawOf_family_equiv _ e p', PMF.map_comp]
  refine (PMF.map_id _).symm.trans (congrArg (PMF.map · _) (funext fun v => funext fun i => ?_))
  simp only [id, comp_apply, Equiv.symm_apply_apply]
end Level
end Graupel.Adaptive.Keygen.Net
