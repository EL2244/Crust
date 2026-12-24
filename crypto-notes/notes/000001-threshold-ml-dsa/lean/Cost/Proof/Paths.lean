import Cost.Proof.Judge
import Cost.Statement.Terms
/-! # Paths of a run

`Gives c v P` says that each call of `c` on `v` is a code and each result meets `P`. -/
noncomputable section
namespace Cost
open Classical Common Val
open Data (code)
variable {Q' α β : Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] {E : Library} {ρ D a g n n' m m' : ℕ}
  {c f f' b : Code} {v : Val}

/-! ## Paths -/
theorem ends_mono {P P' : α → ℕ → Prop} (H : ∀ r k, P r k → P' r k) :
    ∀ {p : Run α} {m}, Ends R' E ρ P p m → Ends R' E ρ P' p m
  | .ret _, _, h => H _ _ h
  | .draw _ _, _, h => fun b hb => ends_mono H (h b hb)
  | .ask (.inl _) _, _, h => ⟨h.1, fun x e r hr => ends_mono H (h.2 x e r hr)⟩
  | .ask (.inr _) _, _, h => fun r hr => ends_mono H (h r hr)
theorem ends_bind {P : β → ℕ → Prop} {q : α → Run β} : ∀ {p : Run α} {m},
    Ends R' E ρ P (p.bind q) m ↔ Ends R' E ρ (fun r k => Ends R' E ρ P (q r) k) p m
  | .ret _, _ => Iff.rfl
  | .draw _ _, _ => forall₂_congr fun _ _ => ends_bind
  | .ask (.inl _) _, _ => and_congr_right fun _ => forall₄_congr fun _ _ _ _ => ends_bind
  | .ask (.inr _) _, _ => forall₂_congr fun _ _ => ends_bind
theorem ends_and {P P' : α → ℕ → Prop} : ∀ {p : Run α} {m}, Ends R' E ρ P p m → Ends R' E ρ P' p m →
    Ends R' E ρ (fun r k => P r k ∧ P' r k) p m
  | .ret _, _, h, h' => ⟨h, h'⟩
  | .draw _ _, _, h, h' => fun b hb => ends_and (h b hb) (h' b hb)
  | .ask (.inl _) _, _, h, h' => ⟨h.1, fun x e r hr => ends_and (h.2 x e r hr) (h'.2 x e r hr)⟩
  | .ask (.inr _) _, _, h, h' => fun r hr => ends_and (h r hr) (h' r hr)
/-- The tolls only grow, and a claim on results does not read them. -/
theorem ends_any {P : α → Prop} : ∀ {p : Run α} {m}, Ends R' E ρ (fun r _ => P r) p m →
    ∀ m', Ends R' E ρ (fun r k => P r ∧ m' ≤ k) p m'
  | .ret _, _, h, _ => ⟨h, le_rfl⟩
  | .draw _ _, _, h, m' => fun b hb => ends_any (h b hb) m'
  | .ask (.inl _) _, _, h, _ => ⟨h.1, fun x e r hr => ends_mono (fun _ _ p => ⟨p.1, le_of_add_le_left p.2⟩) (ends_any (h.2 x e r hr) _)⟩
  | .ask (.inr _) _, _, h, _ => fun r hr => ends_mono (fun _ _ p => ⟨p.1, le_of_add_le_left p.2⟩) (ends_any (h r hr) _)
variable {P P' : Val → Prop}
theorem gives_at (m : ℕ) : Ends R' E ρ (fun r _ => P r.1) (run E c v) m ↔ Gives R' E ρ c v P :=
  ⟨fun h => ends_mono (fun _ _ => And.left) (ends_any h 0), fun h => ends_mono (fun _ _ => And.left) (ends_any h m)⟩
theorem Gives.mono (h : Gives R' E ρ c v P) (H : ∀ w, P w → P' w) : Gives R' E ρ c v P' := ends_mono (fun _ _ => H _) h
theorem Gives.and (h : Gives R' E ρ c v P) (h' : Gives R' E ρ c v P') : Gives R' E ρ c v fun w => P w ∧ P' w := ends_and h h'
theorem Gives.of_pays {k : ℕ} {S : Val → ℕ → Prop} (h : Pays R' E ρ c v k n S) : Gives R' E ρ c v fun w => ∃ j, S w j :=
  (gives_at k).1 (ends_mono (fun _ _ p => ⟨_, p.2⟩) h)
theorem Gives.ev {x : α} {r : Rep α} (h : Ev E v x r c n) : Gives R' E ρ c v (r x) := by
  obtain ⟨w, m, e, h, -⟩ := h.out; unfold Gives; rw [e]; exact h
theorem ends_congr {P P' : α → ℕ → Prop} {p : Run α} (h : ∀ r k, P r k ↔ P' r k) : Ends R' E ρ P p m ↔ Ends R' E ρ P' p m :=
  ⟨ends_mono fun r k => (h r k).1, ends_mono fun r k => (h r k).2⟩
theorem gives_pair : Gives R' E ρ (.pair f f') v P ↔ Gives R' E ρ f v fun x => Gives R' E ρ f' v fun y => P (pair x y) := by
  refine ends_bind.trans (ends_congr fun r k => ends_bind.trans ?_)
  exact gives_at (P := fun y => P (pair r.1 y)) k
theorem gives_comp : Gives R' E ρ (.comp f f') v P ↔ Gives R' E ρ f' v fun x => Gives R' E ρ f x P := by
  refine ends_bind.trans (ends_congr fun r k => ends_bind.trans ?_)
  exact gives_at k
theorem gives_ite : Gives R' E ρ (.ite b f f') v P ↔
    Gives R' E ρ b v fun x => if x = num 0 then Gives R' E ρ f' v P else Gives R' E ρ f v P := by
  refine ends_bind.trans (ends_congr fun r k => ends_bind.trans ?_)
  show Ends R' E ρ _ (if r.1 = num 0 then _ else _) k ↔ if r.1 = num 0 then _ else _
  split <;> exact gives_at k
theorem gives_ask [i : Inj Q'] {x : Q'} (h : ∀ r : R' x, (code r).size ≤ ρ → P (code r)) : Gives R' E ρ .ask (code x) P :=
  ⟨⟨x, rfl⟩, fun _ e => by obtain rfl := i.out e; exact h⟩

end Cost
