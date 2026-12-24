import Refine.GlazeJoined.Proof.Rules.Moves
/-! # Histories of the text, and single use -/
noncomputable section
namespace Refine.GlazeJoined.Rules
open Aeneas Aeneas.Std Rust glaze_joined Classical
open Common (Bytes)
open Glaze (cshake)

variable (Γ : Setting) (κ : Key)
/-- The steps of the text from σ on, oldest first. -/
inductive Plays (σ : Signer) : List Event → Signer → Prop
  | nil : Plays σ [] σ
  | snoc {h σ₁ c r σ₂} : Plays σ h σ₁ → σ₁.step cshake Γ κ c = some (r, σ₂) → Plays σ (h ++ [(c, r)]) σ₂
variable {Γ κ}
theorem Plays.append {σ h σ₁ h' σ₂} (a : Plays Γ κ σ h σ₁) (b : Plays Γ κ σ₁ h' σ₂) : Plays Γ κ σ (h ++ h') σ₂ := by
  induction b with
  | nil => simpa using a
  | snoc _ s ih => rw [← List.append_assoc]; exact ih.snoc s
theorem Plays.split {σ h σ₂} (a : Plays Γ κ σ h σ₂) : ∀ h₁ h₂, h = h₁ ++ h₂ → ∃ σ₁, Plays Γ κ σ h₁ σ₁ ∧ Plays Γ κ σ₁ h₂ σ₂ := by
  induction a with
  | nil => intro h₁ h₂ e; obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e.symm; exact ⟨_, .nil, .nil⟩
  | @snoc h σ₁ c r σ₂ a s ih =>
    intro h₁ h₂ e
    rcases List.eq_nil_or_concat' h₂ with rfl | ⟨l, x, rfl⟩
    · rw [List.append_nil] at e; exact ⟨_, e ▸ a.snoc s, .nil⟩
    · rw [← List.append_assoc] at e
      obtain ⟨e1, e2⟩ := List.append_inj' e rfl
      obtain rfl := List.singleton_injective e2
      obtain ⟨m, b1, b2⟩ := ih _ _ e1
      exact ⟨m, b1, b2.snoc s⟩
theorem Plays.one {σ : Signer} {c r σ₂} (a : Plays Γ κ σ [(c, r)] σ₂) : σ.step cshake Γ κ c = some (r, σ₂) := by
  generalize e : [(c, r)] = h at a
  cases a with
  | nil => cases e
  | snoc a s =>
    obtain ⟨e1, e2⟩ := List.append_inj' (s₁ := []) e rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.singleton_injective e2)
    subst e1
    generalize e : ([] : List Event) = h at a
    cases a with
    | nil => exact s
    | snoc => simp at e

/-! ## From the code to the text -/
section
variable (signs : Signs) [Ext] {g A Φ K} (P : Premises g A Φ K)
include signs P
theorem step_of {h s a r s'} (hs : After g (setting g A Φ) K h s) (ok : a.Ok (setting g A Φ)) (e : Ask.run s a = .ok (r, s')) :
    (signerOf s).step cshake (setting g A Φ) (keyOf g A K) a.call = some (r, signerOf s') := by
  have := ((signs g A Φ K P).2 h s hs).2.2 a ok
  rw [e] at this
  rcases q : (signerOf s).step cshake (setting g A Φ) (keyOf g A K) a.call with _ | ⟨x, y⟩ <;> rw [q] at this
  · have q : (Result.ok (r, s') : Result _) = .div := this
    exact ((WP.spec_div (p := fun _ => True)).1 (q ▸ WP.spec.ret trivial)).elim
  · unfold Glaze.Runs at this
    obtain ⟨rfl, rfl⟩ := (WP.spec_ok _).1 this; rfl
theorem plays_after {h s} (hs : After g (setting g A Φ) K h s) : Plays (setting g A Φ) (keyOf g A K) ⟨none, none⟩ h (signerOf s) := by
  induction hs with
  | new e =>
    have := (signs g A Φ K P).1
    rw [e] at this
    rw [(WP.spec_ok _).1 this]; exact .nil
  | step hs ok e ih => exact ih.snoc (step_of signs P hs ok e)
theorem plays_goes {h₀ s h s'} (hs : After g (setting g A Φ) K h₀ s) (hg : Goes (setting g A Φ) s h s') :
    Plays (setting g A Φ) (keyOf g A K) (signerOf s) h (signerOf s') := by
  induction hg generalizing h₀ with
  | done => exact .nil
  | step ok e _ ih => exact (Plays.nil.snoc (step_of signs P hs ok e)).append (ih (hs.step ok e))
end

/-! ## One step that takes no pool -/
/-- The part of a pool that no step changes. -/
def core (r : Ready) : Ready := { r with seeds := [], caps := [], e := [], mu := [] }
def rank : Phase → ℕ | .fresh => 0 | .committed .. => 1 | .bound .. => 2 | .scored .. => 3 | .proved _ => 4 | .spent => 5
/-- The step on the pool p, for the calls that read one. -/
def onPool (Γ : Setting) (κ : Key) (p : Pool) : Call → Step Pool
  | .take _ => some (.error .key, p)
  | .retire b => some (if b < p.state.length then (.ok [], p.spend Γ b) else (.error .coordinator, p))
  | .commit m u => p.commit cshake Γ κ m u
  | .reveal m g set M => if g = κ.group ∧ set = κ.set then p.reveal cshake Γ m M else some (.error .key, p)
  | .score m u => p.score cshake Γ κ m u
  | .prove m u => p.prove cshake Γ κ m u
  | .answer m => p.answer cshake Γ κ m
theorem step_pool {σ σ' : Signer} {c r} (h : σ.step cshake Γ κ c = some (r, σ')) (t : ¬ Event.Takes (c, r)) :
    (σ.pool = none ∧ σ'.pool = none ∧ ∃ e, r = .error e) ∨ ∃ p p', σ.pool = some p ∧ σ'.pool = some p' ∧ onPool Γ κ p c = some (r, p') := by
  obtain ⟨_ | p, last⟩ := σ
  · cases c <;> simp only [Signer.step, Option.some.injEq] at h
    · split_ifs at h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · exact (t trivial).elim
      · exact .inl ⟨rfl, rfl, _, rfl⟩
    all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact .inl ⟨rfl, rfl, _, rfl⟩
  · refine .inr ?_
    cases c <;> simp only [Signer.step, Option.some.injEq, Option.map_eq_some_iff] at h
    · split_ifs at h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · exact (t trivial).elim
      · exact ⟨p, p, rfl, rfl, rfl⟩
    all_goals
      obtain ⟨⟨r', p'⟩, e, q⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
      first | exact ⟨p, p', rfl, rfl, e⟩ | exact ⟨p, p', rfl, rfl, congrArg some e⟩
theorem step_take {σ σ' : Signer} {r x} (h : σ.step cshake Γ κ (.take r) = some (.ok x, σ')) :
    σ'.pool = some ⟨r, r.set.idxOf κ.id, .replicate r.blocks .fresh⟩ := by
  simp only [Signer.step, Option.some.injEq] at h
  split_ifs at h <;> obtain ⟨a, rfl⟩ := Prod.mk.inj h
  · rfl
  · cases a

/-- The step leaves the phases, spends one block with no reply, or replies on one block and moves it one phase on. -/
def Shape (p : Pool) (e : Event) (p' : Pool) : Prop := core p'.ready = core p.ready ∧ p'.place = p.place ∧
  ((p'.state = p.state ∧ e.reply = none) ∨ (∃ b, p'.state = p.state.set b .spent ∧ e.reply = none) ∨
    ∃ b < p.state.length, ∃ x, p'.state = p.state.set b x ∧ e.reply = some (rank p.state[b]!, b) ∧ rank x = rank p.state[b]! + 1)
theorem shape {p c r p'} (h : onPool Γ κ p c = some (r, p')) : Shape p (c, r) p' := by
  have same (e) (c : Call) : Shape p (c, .error e) p := ⟨rfl, rfl, .inl ⟨rfl, by cases c <;> rfl⟩⟩
  have spend (e b) (c : Call) : Shape p (c, .error e) (p.spend Γ b) := ⟨rfl, rfl, .inr (.inl ⟨b, rfl, by cases c <;> rfl⟩)⟩
  cases c <;> simp only [onPool] at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact same _ _
  · split_ifs at h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    · exact ⟨rfl, rfl, .inr (.inl ⟨_, rfl, rfl⟩)⟩
    · exact same _ _
  · rcases r with e | out
    · rw [keep_error h]; exact same _ _
    · obtain ⟨b, hb, e, x, seed, -, -, rfl, -⟩ := commit_ok h
      obtain ⟨-, q, -, lt⟩ := block_ok hb
      exact ⟨rfl, rfl, .inr (.inr ⟨b, lt, _, rfl, by rw [e, q]; rfl, by rw [e]; rfl⟩)⟩
  · split_ifs at h
    · rcases r with e | out
      · rw [keep_error h]; exact same _ _
      · obtain ⟨b, hb, x, e, rfl⟩ := reveal_ok h
        obtain ⟨-, q, -, lt⟩ := block_ok hb
        exact ⟨rfl, rfl, .inr (.inr ⟨b, lt, _, rfl, by rw [e, q]; rfl, by rw [e]; rfl⟩)⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact same _ _
  · rcases score_cases h with ⟨e, rfl, -, rfl⟩ | ⟨b, hb, x, seed, bd, e, ⟨_, rfl, rfl⟩ | ⟨sc, -, rfl, rfl⟩⟩
    · exact same _ _
    · exact spend _ _ _
    · obtain ⟨-, q, -, lt⟩ := block_ok (blockOn_ok hb)
      exact ⟨rfl, rfl, .inr (.inr ⟨b, lt, _, rfl, by rw [e, q]; rfl, by rw [e]; rfl⟩)⟩
  · rcases prove_cases h with ⟨e, rfl, rfl, -⟩ | ⟨b, hb, k, _, _, _, _, -, -, x, seed, bd, sc, e, ⟨_, rfl, rfl⟩ | ⟨out, rfl, -, -, rfl⟩⟩
    · exact same _ _
    · exact spend _ _ _
    · obtain ⟨-, q, -, lt⟩ := block_ok (blockOn_ok hb)
      exact ⟨rfl, rfl, .inr (.inr ⟨b, lt, _, List.set_set .., by rw [e, q]; rfl, by rw [e]; rfl⟩)⟩
  · rcases answer_cases h with ⟨e, rfl, rfl, -⟩ | ⟨b, hb, c, e, rfl, -⟩
    · exact same _ _
    · obtain ⟨-, q, -, lt⟩ := block_ok hb
      rcases r with e' | out
      · exact ⟨rfl, rfl, .inr (.inl ⟨b, rfl, rfl⟩)⟩
      · exact ⟨rfl, rfl, .inr (.inr ⟨b, lt, _, rfl, by rw [e, q]; rfl, by rw [e]; rfl⟩)⟩
theorem get_set (l : List Phase) (b c : ℕ) (x : Phase) : (l.set b x)[c]! = if b = c ∧ c < l.length then x else l[c]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases e : b = c
  · subst e; by_cases lt : b < l.length <;> simp [lt]
  · simp [e]
theorem set_spent (l : List Phase) (b : ℕ) : (l.set b .spent)[b]! = .spent := by
  rw [get_set]; split_ifs with h
  · rfl
  · rw [getElem!_neg l b (by simpa using h)]; rfl

/-- An invariant of the pool and the events after a take. -/
theorem invariant {σ h σ'} (a : Plays Γ κ σ h σ') (t : ∀ x ∈ h, ¬ x.Takes) {p} (hp : σ.pool = some p) (I : List Event → Pool → Prop) (h0 : I [] p)
    (hs : ∀ h p c r p', I h p → onPool Γ κ p c = some (r, p') → I (h ++ [(c, r)]) p') : ∃ p', σ'.pool = some p' ∧ I h p' := by
  induction a with
  | nil => exact ⟨p, hp, h0⟩
  | snoc a s ih =>
    obtain ⟨q, hq, i⟩ := ih fun x hx => t x (List.mem_append_left _ hx)
    rcases step_pool s (t _ (by simp)) with ⟨e, -⟩ | ⟨q₁, q₂, e1, e2, e⟩
    · rw [hq] at e; cases e
    · obtain rfl := Option.some.inj (hq.symm.trans e1)
      exact ⟨q₂, e2, hs _ _ _ _ _ i e⟩

end Refine.GlazeJoined.Rules
