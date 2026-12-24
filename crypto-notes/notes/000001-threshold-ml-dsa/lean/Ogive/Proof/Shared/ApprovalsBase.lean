import Common.Hops.Main
import Ogive.Proof.Shared.Countable
import Ogive.Statement.Keeper
/-! # Approvals: each answered List names T approvers of its set -/
noncomputable section
namespace Ogive
open Classical Finset Function Common Common.Hop
section General
variable {I Q Z α β σ : Type} {R : Q → Type} {V : Z → Type}
theorem mem_fixed_of_leaves {P : α → Prop} {p : Prog Z V α} (g : (z : Z) → V z) (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; rw [fixed, PMF.mem_support_pure_iff] at hb; exact hb ▸ h
  | draw q k ih => intro b hb; rw [fixed, PMF.mem_support_bind_iff] at hb; obtain ⟨c, -, hc⟩ := hb; exact ih c (h c) b hc
  | ask z k ih => exact ih _ (h _)
theorem leaves_weaken {P P' : α → Prop} {p : Prog Z V α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v => ih v (h v)
/-- Two last steps are compared on the states that an invariant covers. -/
theorem on_le_of_inv [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l l' : α → σ → Prog Z V Bool} (Inv : σ → Prop) (first : Leaves (fun r => Inv r.2) f)
    (step : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (last : ∀ g a s, Inv s → fixed g (l a s) true ≤ fixed g (l' a s) true)
    (A : I → Prog Q R α) : (Game.on ν f h l).chance A ≤ (Game.on ν f h l').chance A :=
  on_le ν (fun _ s t => s = t ∧ Inv s) (fun g _ _ e => avg_le_avg fun r hr => e _ _ _ ⟨rfl, mem_fixed_of_leaves g first r hr⟩)
    (fun g x s _ _ _ e k => e.1 ▸ avg_le_avg fun r hr => k _ _ _ ⟨rfl, mem_fixed_of_leaves g (step x s e.2) r hr⟩)
    (fun g a s _ e => e.1 ▸ last g a s e.2) A
/-- Each value that a step gives, if it does not refuse, meets P. -/
def Gives (P : α → Prop) (p : OptionT (Prog Z V) α) : Prop := Leaves (fun o => ∀ a ∈ o, P a) p.run
theorem Gives.true (p : OptionT (Prog Z V) α) : Gives (fun _ => True) p := leaves_weaken (leaves_true _) fun _ _ _ _ => trivial
theorem Gives.mono {P P' : α → Prop} {p : OptionT (Prog Z V) α} (h : Gives P p) (i : ∀ a, P a → P' a) : Gives P' p :=
  leaves_weaken h fun _ k a ha => i a (k a ha)
theorem Gives.bind {P : α → Prop} {P' : β → Prop} {p : OptionT (Prog Z V) α} {f : α → OptionT (Prog Z V) β} (h : Gives P p)
    (k : ∀ a, P a → Gives P' (f a)) : Gives P' (p >>= f) :=
  leaves_bind (p := p.run) h fun | some a, ha => k a (ha a rfl) | none, _ => fun _ ha => nomatch ha
theorem Gives.pure {P : α → Prop} {a : α} (h : P a) : Gives P (pure a : OptionT (Prog Z V) α) := fun _ e => Option.some.inj e ▸ h
theorem Gives.need (o : Option α) : Gives (· ∈ o) (need o : OptionT (Prog Z V) α) := fun _ e => e
theorem Gives.test (p : Prop) : Gives (fun _ => p) (test p : OptionT (Prog Z V) Unit) := fun _ e => by
  by_contra h; rw [if_neg h] at e; exact nomatch e
theorem Gives.orElse {P : σ → Prop} {s : σ} {p : OptionT (Prog Z V) (α × σ)} (hs : P s) (h : Gives (fun r => P r.2) p) :
    Leaves (fun r => P r.2) (orElse s p) := leaves_bind (p := p.run) h fun | some r, hr => hr r rfl | none, _ => hs
end General

variable {f : Form} {Γ : Setting} {X Y : Type}
/-- The request names T approvers of its set. -/
def Ask.Counted (r : Ask f Γ) : Prop := r.approvers ⊆ univ.image r.S ∧ #r.approvers = Γ.T
theorem gives_list (pk : PK) (k : Keeper f Γ X Y) (r : Ask f Γ) (ready : X → Prop) (start : Hash → Y) :
    Gives (fun _ => r.Counted) (list pk k r ready start) :=
  (Gives.true _).bind fun _ _ => (Gives.test _).bind fun _ h => (Gives.true _).mono fun _ _ => ⟨h.2.2.1 ▸ h.2.2.2.1, h.2.2.2.2.1⟩
theorem unopened_of_unapproved {log : List (Entry f Γ)} (h : ∀ e ∈ log, e.r.Counted) {msg : Bytes} (u : Unapproved log msg) : Unopened log msg := by
  rintro ⟨e, he, m, all⟩
  refine u.not_ge ((h e he).2.symm.trans_le (card_le_card fun i hi => ?_))
  obtain ⟨l, -, rfl⟩ := mem_image.1 ((h e he).1 hi)
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  by_cases c : e.r.S l = Γ.u
  · exact .inl c
  · exact .inr ⟨_, all l c, rfl, m, hi⟩
theorem wins_le {log : List (Entry f Γ)} (h : ∀ e ∈ log, e.r.Counted) (g : (z : Ora f Γ) → z.Ans) (pk : PK) (o : Forgery) :
    fixed g (wins Unapproved pk log o) true ≤ fixed g (wins Unopened pk log o) true := by
  simp only [wins, fixed_map, map_true]
  refine avg_le_avg fun ok _ => ?_
  by_cases c : ok ∧ Unapproved log o.1
  · simp [indB, c.1, c.2, unopened_of_unapproved h c.2]
  · simp only [indB, decide_eq_true_eq, if_neg c]; exact zero_le
end Ogive
