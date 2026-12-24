import GyreHelped.Links.Proof.Hide.OpensRel
/-! # The three steps of the links, on both sides -/
noncomputable section
namespace GyreHelped.Links.Hide
open Classical Finset Function Common Common.Channels Net
open scoped BigOperators ENNReal
variable [Slots] {N : Net} {κ : Capsule Key} {z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n)} {ρ : Ix N → Key} {b : Ends N κ × List N.R} {u : SBook N κ} {v : Val N}

/-- The public keys and the private seeds of the real service. -/
abbrev pubs (z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n)) (k : (N.Pair Slots.n)) : κ.EK := (z.keys k).1
abbrev owns (ρ : Ix N → Key) (r : N.R) (a : N.P) : Key × Key := (ρ (seedIx r false a), ρ (seedIx r true a))
abbrev Steps (z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n)) (ρ : Ix N → Key) (x : Ask N κ) (b : Ends N κ × List N.R) (u : SBook N κ) (v : Val N) : Prop :=
  Twin z ρ (real (pubs z) (owns ρ) x b) (sym z false x u) v fun y y' v' => y.1 = y'.1 ∧ Rel z ρ y.2 y'.2 v'

theorem step_first (h : Rel z ρ b u v) (r a keys) : Steps z ρ (.first r a keys) b u v := by
  obtain ⟨bk, l⟩ := u; obtain ⟨b, st⟩ := b
  obtain rfl : st = bk.started := h.1
  have hr := h.2 r a
  simp only [Steps, real, sym]
  dsimp only at hr
  generalize b r a = e at hr ⊢; generalize bk.ends r a = e' at hr ⊢
  cases hσ : N.slot Slots.n (N.enter bk.started r) r <;> cases e <;> cases e' <;> first | exact hr.elim | exact Twin.pure ⟨rfl, h⟩ | skip
  rename_i σ
  refine Twin.ite (fun ha => ?_) fun _ => Twin.pure ⟨rfl, h⟩
  refine (Twin.peers (W := fun _ _ => False) (P := (· = v)) (Q := fun p (c c' : κ.CT × Key) _ => c.1 = c'.1 ∧ c.2 = mineVal z (N.link σ false a p) c'.2)
    (fun p _ v' e => (twin_enclose _ _).mono fun _ _ _ q => ⟨⟨q.1, q.2.1⟩, fun _ _ => by rw [q.2.2]⟩)
    (fun _ _ _ e k => (funext fun x => k x id).trans e) (fun _ _ _ _ _ _ _ q _ => q) rfl).bind fun s s' v' q => ?_
  obtain ⟨q, rfl, -⟩ := q
  have e : ∀ p, (s p).map (·.1) = (s' p).map (·.1) := fun p => by
    rcases q p with ⟨-, c, c', e, e', q⟩ | ⟨-, e, e'⟩ <;> rw [e, e']
    exact congrArg some q.1
  refine Twin.pure ⟨by simp only [e], h.put rfl rfl (fun _ _ => slot_enter r) ⟨ha, e, σ, hσ, fun p hp => ?_⟩ fun _ _ => rfl⟩
  rcases q p with ⟨-, c, c', e, e', q⟩ | ⟨n, -⟩
  · rw [e, e']; exact q.2
  · exact (n hp).elim

variable (hρ : ∀ x, ρ (.inl x) = z.uniform x)
include hρ
theorem step_second (h : Rel z ρ b u v) (r a fresh cts) : Steps z ρ (.second r a fresh cts) b u v := by
  obtain ⟨bk, l⟩ := u; obtain ⟨b, st⟩ := b
  obtain rfl : st = bk.started := h.1
  have hr := h.2 r a
  simp only [Steps, real, sym]
  dsimp only at hr
  generalize b r a = e at hr ⊢; generalize bk.ends r a = e' at hr ⊢
  cases hσ : N.slot Slots.n bk.started r <;> cases e <;> cases e' <;> first | exact hr.elim | exact Twin.pure ⟨rfl, h⟩ | skip
  rename_i σ s s'
  obtain ⟨ha, h₁, σ', hσ', h₂⟩ := hr
  cases hσ.symm.trans hσ'
  refine (Twin.peers (W := fun p e => e = (r, false, a, p)) (P := fun _ => True)
    (Q := fun p (y y' : Key × (κ.CT × Key) × Key) v' => y.1 = (if p ∈ N.honest then v' (r, false, a, p) else y'.1) ∧ y.2.1.1 = y'.2.1.1 ∧
      y.2.1.2 = mineVal z (freshLink z σ a p (fresh p)) y'.2.1.2 ∧ y.2.2 = y'.2.2)
    (fun p hp v _ => ?_) (fun _ _ _ _ _ => trivial)
    (fun i j _ _ v v' ne q k => ⟨by rw [k _ (by simpa using ne.symm)]; exact q.1, q.2⟩) trivial).bind fun y y' v' q => ?_
  · refine Twin.kem ?_
    rw [h₂ p hp]
    refine (twin_key hρ false r σ a p _ _ (cts p) link_none).bind fun k k' v₁ q₁ => ?_
    refine (twin_enclose _ _).bind fun c c' v₂ q₂ => ?_
    obtain ⟨e₁, e₂, rfl⟩ := q₂
    obtain ⟨q₀, q₁⟩ := q₁
    rw [e₁]
    by_cases hh : p ∈ N.honest
    · rw [if_pos hh] at q₀; subst q₀
      simp only [hh, ↓reduceIte]
      refine Twin.bind (Q := fun (y y' : Key) v' => y = y' ∧ v' = v₂) ?_ fun τ τ' v₃ q₃ => ?_
      · exact Twin.link (.endKey (r, false, a, p)) r a p _ _ _ _
      obtain ⟨rfl, rfl⟩ := q₃; exact Twin.pure ⟨⟨rfl, e₁, e₂, rfl⟩, q₁⟩
    · rw [if_neg hh] at q₀; subst q₀
      simp only [hh, ↓reduceIte]
      refine (Twin.pub _ _).bind fun τ τ' v₃ q₃ => ?_
      obtain ⟨rfl, rfl⟩ := q₃; exact Twin.pure ⟨⟨rfl, e₁, e₂, rfl⟩, q₁⟩
  obtain ⟨q, -, k⟩ := q
  refine Twin.pure ⟨congrArg some (funext fun p => ?_), h.put rfl rfl (fun _ _ => id) ⟨ha, rfl, fun p hp => ?_, σ, hσ, fun p hp => ?_⟩
    fun x hx => k x fun p e => hx (by rw [e]; exact ⟨rfl, rfl⟩)⟩
  · rcases q p with ⟨-, c, c', e, e', q⟩ | ⟨-, e, e'⟩ <;> rw [e, e']
    exact congrArg some (Prod.ext q.2.1 q.2.2.2)
  · by_cases c : p = a
    · subst c; simp [keyVal, ha]
    rcases q p with ⟨-, c, c', e, e', q⟩ | ⟨n, -⟩
    · simp only [update_of_ne ‹¬ p = a›, e, e', keyVal, if_neg ‹¬ p = a›]; exact q.1
    · exact (n (mem_erase.2 ⟨c, hp⟩)).elim
  · rcases q p with ⟨-, c, c', e, e', q⟩ | ⟨n, -⟩
    · dsimp only; rw [e, e']; exact q.2.2.1
    · exact (n hp).elim
theorem step_third (h : Rel z ρ b u v) (r a cts tags) : Steps z ρ (.third r a cts tags) b u v := by
  obtain ⟨bk, l⟩ := u; obtain ⟨b, st⟩ := b
  obtain rfl : st = bk.started := h.1
  have hr := h.2 r a
  simp only [Steps, real, sym]
  dsimp only at hr
  generalize b r a = e at hr ⊢; generalize bk.ends r a = e' at hr ⊢
  cases hσ : N.slot Slots.n bk.started r <;> cases e <;> cases e' <;> first | exact hr.elim | exact Twin.pure ⟨rfl, h⟩ | skip
  rename_i σ la n f s la' n' f' s'
  obtain ⟨ha, rfl, h₁, σ', hσ', h₂⟩ := hr
  cases hσ.symm.trans hσ'
  refine (Twin.peers (W := fun _ _ => False) (P := (· = v)) (Q := fun _ (y y' : Prop) _ => y = y') (fun p hp v' e => ?_)
    (fun _ _ _ e k => (funext fun x => k x id).trans e) (fun _ _ _ _ _ _ _ q _ => q) rfl).bind fun ok ok' v' q => ?_
  · subst e
    rw [h₁ p (mem_of_mem_erase hp), keyVal, if_neg (ne_of_mem_erase hp)]
    by_cases hh : p ∈ N.honest
    · rw [if_pos hh, if_pos hh, tested, if_pos (Or.inr rfl), Functor.map_map]
      refine (Twin.link (.endKey (r, false, a, p)) r p a _ _ _ _).map fun τ τ' v₃ q₃ => ?_
      obtain ⟨rfl, rfl⟩ := q₃; exact ⟨by simp, fun _ _ => rfl⟩
    · rw [if_neg hh, if_neg hh]
      refine (Twin.pub _ _).map fun τ τ' v₃ q₃ => ?_
      obtain ⟨rfl, rfl⟩ := q₃; exact ⟨rfl, fun _ _ => rfl⟩
  obtain ⟨q, rfl, -⟩ := q
  obtain rfl : ok = ok' := funext fun p => by rcases q p with ⟨-, c, c', e, e', rfl⟩ | ⟨-, e, e'⟩ <;> rw [e, e']
  refine Twin.ite (fun _ => ?_) fun _ => Twin.pure ⟨rfl, h.put rfl rfl (fun _ _ => id) trivial fun _ _ => rfl⟩
  refine (Twin.peers (W := fun p e => e = (r, true, a, p)) (P := fun _ => True)
    (Q := fun p (k k' : Key) v' => k = (if p ∈ N.honest then v' (r, true, a, p) else k'))
    (fun p hp v _ => ?_) (fun _ _ _ _ _ => trivial)
    (fun i j _ _ v v' ne q k => by rw [k _ (by simpa using ne.symm)]; exact q) trivial).bind fun y y' v'' q => ?_
  · refine Twin.kem ?_
    rw [h₂ p hp]
    exact twin_key hρ true r σ a p _ _ (cts p) freshLink_none
  obtain ⟨q, -, k⟩ := q
  refine Twin.pure ⟨rfl, h.put rfl rfl (fun _ _ => id) ⟨ha, fun p hp => ⟨?_, ?_⟩⟩ fun x hx => k x fun p e => hx (by rw [e]; exact ⟨rfl, rfl⟩)⟩
  · rw [h₁ p hp, keyVal_congr (k _ fun _ => by simp)]
  · by_cases c : p = a
    · subst c; simp [keyVal, ha]
    rcases q p with ⟨-, c, c', e, e', q⟩ | ⟨n, -⟩
    · simp only [update_of_ne ‹¬ p = a›, e, e', keyVal, if_neg ‹¬ p = a›]; exact q
    · exact (n (mem_erase.2 ⟨c, hp⟩)).elim
end GyreHelped.Links.Hide
