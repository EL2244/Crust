import GyreHelped.Links.Proof.Hide.OpensBase
/-! # The ends of the real service and of the symbolic one -/
noncomputable section
namespace GyreHelped.Links.Hide
open Classical Finset Function Common Common.Channels Net
open scoped BigOperators ENNReal
variable [Slots] {N : Net} {κ : Capsule Key} (z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n)) (ρ : Ix N → Key)

/-- The secret that a party sent: that of the link, or its own. -/
def mineVal (x : Option (N.Link Slots.n)) (m : Key) : Key := x.elim m fun x => (kemAns z (.link x)).2
/-- The key of `a` with the member `p`, where `k` is what the symbolic end holds. -/
def keyVal (v : Val N) (r : N.R) (f : Bool) (a p : N.P) (k : Key) : Key :=
  if p ∈ N.honest then (if p = a then ρ (seedIx r f a) else v (r, f, a, p)) else k
/-- A real end and a symbolic one. -/
def EndRel (τ : N.R → Option (Fin Slots.n)) (v : Val N) (r : N.R) (a : N.P) : End N κ → End N κ → Prop
  | .idle, .idle | .failed, .failed => True
  | .first s, .first s' => a ∈ N.honest ∧ (∀ p, (s p).map (·.1) = (s' p).map (·.1)) ∧
      ∃ σ, τ r = some σ ∧ ∀ p ∈ N.members.erase a, ((s p).map (·.2)).getD 0 = mineVal z (N.link σ false a p) (((s' p).map (·.2)).getD 0)
  | .second l _ f s, .second l' _ f' s' => a ∈ N.honest ∧ f = f' ∧ (∀ p ∈ N.members, l p = keyVal ρ v r false a p (l' p)) ∧
      ∃ σ, τ r = some σ ∧ ∀ p ∈ N.members.erase a, s p = mineVal z (freshLink z σ a p (f p)) (s' p)
  | .linked l k, .linked l' k' => a ∈ N.honest ∧ ∀ p ∈ N.members, l p = keyVal ρ v r false a p (l' p) ∧ k p = keyVal ρ v r true a p (k' p)
  | _, _ => False
def Rel (b : Ends N κ × List N.R) (u : SBook N κ) (v : Val N) : Prop :=
  b.2 = u.1.started ∧ ∀ r a, EndRel z ρ (N.slot Slots.n u.1.started) v r a (b.1 r a) (u.1.ends r a)
variable {z ρ}
theorem keyVal_congr {v v' : Val N} {r f a p k} (h : v' (r, f, a, p) = v (r, f, a, p)) : keyVal ρ v' r f a p k = keyVal ρ v r f a p k := by
  simp only [keyVal, h]
theorem EndRel.congr {τ τ'} {v v' : Val N} {r a e e'} (h : EndRel z ρ τ v r a e e') (k : ∀ f p, v' (r, f, a, p) = v (r, f, a, p))
    (hτ : ∀ σ, τ r = some σ → τ' r = some σ) : EndRel z ρ τ' v' r a e e' := by
  cases e <;> cases e' <;> simp only [EndRel, keyVal_congr (k _ _)] at h ⊢ <;> first
    | exact h
    | exact ⟨h.1, h.2.1, h.2.2.imp fun σ c => ⟨hτ σ c.1, c.2⟩⟩
    | exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.imp fun σ c => ⟨hτ σ c.1, c.2⟩⟩
theorem Rel.put {b : Ends N κ} {l l'} {u : SBook N κ} {v v' : Val N} (h : Rel z ρ (b, l) u v) {r a e e'} {u' : SBook N κ}
    (hu : u'.1.ends = u.1.ends.put r a e') (hl : l' = u'.1.started)
    (hs : ∀ r σ, N.slot Slots.n u.1.started r = some σ → N.slot Slots.n u'.1.started r = some σ)
    (he : EndRel z ρ (N.slot Slots.n u'.1.started) v' r a e e') (k : ∀ x : EndIx N, ¬ (x.1 = r ∧ x.2.2.1 = a) → v' x = v x) :
    Rel z ρ (b.put r a e, l') u' v' := ⟨hl, fun r' a' => by
  rw [hu]
  by_cases c : r' = r ∧ a' = a
  · obtain ⟨rfl, rfl⟩ := c; simpa [Ends.put] using he
  have e₁ (b : Ends N κ) (e) : b.put r a e r' a' = b r' a' := by
    by_cases c' : r' = r
    · subst c'; simp only [Ends.put, update_self]; exact update_of_ne (fun e => c ⟨rfl, e⟩) ..
    · simp only [Ends.put, update_of_ne c']
  dsimp only
  rw [e₁, e₁]; exact (h.2 r' a').congr (fun f p => k _ c) (hs r')⟩
theorem Rel.same {b} {u u' : SBook N κ} {v : Val N} (h : Rel z ρ b u v) (hu : u'.1.ends = u.1.ends)
    (hs : u'.1.started = u.1.started := by rfl) : Rel z ρ b u' v := ⟨hs ▸ h.1, fun r a => hu ▸ hs ▸ h.2 r a⟩
/-- The key of a linked party, on both sides. -/
theorem Rel.key {b : Ends N κ × List N.R} {u : SBook N κ} {v : Val N} (h : Rel z ρ b u v) (r me p x) :
    (b.1.key r me p x = none ∧ u.1.ends.key r me p x = none) ∨ ∃ k', u.1.ends.key r me p x = some k' ∧
      b.1.key r me p x = some (if p ∈ N.honest then (keySym r me p x).eval ρ v else k') := by
  have := h.2 r me
  unfold Ends.key
  generalize b.1 r me = e at this ⊢; generalize u.1.ends r me = e' at this ⊢
  cases e <;> cases e' <;> simp only [EndRel] at this <;> try exact .inl ⟨rfl, rfl⟩
  by_cases m : p ∈ N.members
  swap; · simp [m]
  refine .inr ⟨_, if_pos m, ?_⟩
  dsimp only
  rw [if_pos m, (this.2 p m).1, (this.2 p m).2]
  cases hl : N.lasting x <;> simp only [keyVal, keySym, hl] <;> split_ifs <;> first | rfl | contradiction

variable (hρ : ∀ x, ρ (.inl x) = z.uniform x) {v : Val N}
theorem twin_enclose (x : Option (N.Link Slots.n)) (e : κ.EK) :
    Twin z ρ (encapsulate x e) (enclose z x e) v fun c c' v' => c.1 = c'.1 ∧ c.2 = mineVal z x c'.2 ∧ v' = v := by
  cases x with
  | none => exact (Twin.sample _).mono fun _ _ _ q => ⟨by rw [q.1], by rw [q.1]; rfl, q.2⟩
  | some x =>
    have : (encapsulate (some x) e : Code N κ Slots.n _) = kem (.link x) >>= pure := (bind_pure _).symm
    rw [this]; exact Twin.kem (Twin.pure ⟨rfl, rfl, rfl⟩)
include hρ in
theorem twin_key (f r σ a p) (x : Option (N.Link Slots.n)) (m c) (hx : p ∉ N.honest → x = none) :
    Twin z ρ (oracle (ordered f r a p (mineVal z x m) (kemAns z (.open (N.pair σ f a) c)))) (keyWith z f r σ a p x m c) v
      fun (k : Key) k' v' => k = (if p ∈ N.honest then v' (r, f, a, p) else k') ∧ ∀ e, ¬ e = (r, f, a, p) → v' e = v e := by
  have e₁ : mineVal z x m = (x.elim (.val m) (secSym z)).eval ρ v := by
    cases x with
    | none => rfl
    | some x => exact (hρ _).symm
  have e₂ : kemAns z (.open (N.pair σ f a) c) = (openSym z (N.pair σ f a) c).eval ρ v := by
    simp only [kemAns, openSym]
    cases Kem.owner N.host (ct z) (N.pair σ f a) c with
    | none => rfl
    | some x => exact (hρ _).symm
  unfold keyWith
  dsimp only
  split_ifs with h₁ h₂
  · rw [e₁, e₂]
    exact (Twin.read (.gk (r, f, a, p) _ _ _)).mapR fun k _ v' q => ⟨by rw [q.2]; simp [Read.set],
      fun e ne => by rw [q.2]; simp [Read.set, ne]⟩
  · rw [e₁, e₂]
    exact (Twin.read (.key (r, f, a, p) _ _)).mono fun k _ v' q => ⟨q.1.symm, fun e _ => by rw [q.2]; rfl⟩
  · have : kemAns z (.open (N.pair σ f a) c) = κ.decaps (z.keys (N.pair σ f a)).2 c := by
      simp only [kemAns]; rw [Option.not_isSome_iff_eq_none.1 h₂]; rfl
    rw [hx h₁, this]
    exact (Twin.pub _ _).mono fun k _ v' q => ⟨q.1, fun e _ => by rw [q.2]⟩
theorem link_none {r : Fin Slots.n} {f} {a p : N.P} (h : p ∉ N.honest) : N.link r f a p = none := dif_neg fun c => h c.2.1
theorem freshLink_none {r} {a p : N.P} {e} (h : p ∉ N.honest) : freshLink z r a p e = none := by
  unfold freshLink; split; exacts [link_none h, rfl]
end GyreHelped.Links.Hide
