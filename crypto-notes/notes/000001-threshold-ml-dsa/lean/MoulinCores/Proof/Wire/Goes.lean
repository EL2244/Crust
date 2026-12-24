import MoulinCores.Proof.Wire.Invariant

/-! # Rules for `Goes`, and what the ideal steps that stay do to the vault -/
noncomputable section
namespace MoulinCores.Wire.Outer
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {α β : Type} {key : Key} {N : Counts} {V : Vault p}

namespace Goes
theorem mono {Φ Φ' : α → Vault p → Prop} (h' : ∀ a V, Φ a V → Φ' a V) {c : Code p α} (h : Goes key Φ c V) : Goes key Φ' c V := by
  induction c generalizing V with
  | ret a => exact h' _ _ h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    rcases x with x | x
    · exact fun r => ih r (h r)
    · rw [Goes] at h ⊢
      split_ifs at h ⊢
      · exact fun o ho => ih _ (h o ho)
      · exact ih _ h
theorem and {Φ Φ' : α → Vault p → Prop} {c : Code p α} (h : Goes key Φ c V) (h' : Goes key Φ' c V) :
    Goes key (fun a V => Φ a V ∧ Φ' a V) c V := by
  induction c generalizing V with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih =>
    rcases x with x | x
    · exact fun r => ih r (h r) (h' r)
    · rw [Goes] at h h' ⊢
      split_ifs at h h' ⊢
      · exact fun o ho => ih _ (h o ho) (h' o ho)
      · exact ih _ h h'
theorem of_keeps {P : α → Seen p → Prop} {c : Code p α} {s : Seen p} (h : Keeps N P c s) : Goes key (fun a _ => ∃ s, P a s) c V := by
  induction c generalizing V s with
  | ret a => exact ⟨s, h⟩
  | draw l k ih => exact fun b _ => ih b (h b)
  | ask x k ih =>
    rcases x with x | x
    · exact fun r => ih r (h r)
    · rw [Goes]
      split_ifs
      · exact fun o _ => ih _ (h.2 _)
      · exact ih _ (h.2 _)
theorem seq_iff {Φ : β → Vault p → Prop} (c : Code p α) (f : α → Code p β) (V : Vault p) :
    Goes key Φ (c >>= f) V ↔ Goes key (fun a V => Goes key Φ (f a) V) c V := by
  induction c generalizing V with
  | ret a => rfl
  | draw l k ih => exact forall₂_congr fun b _ => ih b V
  | ask x k ih =>
    rcases x with x | x
    · exact forall_congr' fun r => ih r V
    · show Goes key Φ (.ask (.inr x) fun r => k r >>= f) V ↔ _
      rw [Goes, Goes]
      split_ifs
      · exact forall₂_congr fun o _ => ih _ _
      · exact ih _ _
theorem map_iff {Φ : β → Vault p → Prop} (c : Code p α) (f : α → β) (V : Vault p) :
    Goes key Φ (f <$> c) V ↔ Goes key (fun a V => Φ (f a) V) c V := seq_iff c _ V
theorem pure_iff {Φ : α → Vault p → Prop} (a : α) (V : Vault p) : Goes key Φ (pure a) V ↔ Φ a V := Iff.rfl
theorem hash_iff {Φ : Out → Vault p → Prop} (x : Bytes) (V : Vault p) : Goes key Φ (hash x) V ↔ ∀ r, Φ r V := Iff.rfl
theorem ahead {x : Ask p} {Φ : x.Reply → Vault p → Prop} (hx : Ask.Ahead x = true) (h : ∀ o ∈ (Vault.answer key x V).support, Φ o.1 o.2) :
    Goes key Φ (vault x) V := by
  show Goes key Φ (.ask (.inr x) .ret) V
  rw [Goes, if_pos hx]; exact h
theorem late {x : Ask p} {Φ : x.Reply → Vault p → Prop} (hx : Ask.Ahead x = false) (h : Φ x.refuse V) : Goes key Φ (vault x) V := by
  show Goes key Φ (.ask (.inr x) .ret) V
  rw [Goes, if_neg (by simp [hx])]; exact h
theorem ite_iff {Φ : α → Vault p → Prop} (c : Prop) [Decidable c] (a b : Code p α) (V : Vault p) :
    Goes key Φ (if c then a else b) V ↔ (c → Goes key Φ a V) ∧ (¬ c → Goes key Φ b V) := by
  split_ifs with h <;> simp [h]
end Goes

theorem mem_bind {γ δ : Type} {l : PMF γ} {f : γ → PMF δ} {x : δ} (h : x ∈ (l >>= f).support) : ∃ a, x ∈ (f a).support :=
  let ⟨a, _, h⟩ := (PMF.mem_support_bind_iff ..).1 h; ⟨a, h⟩
theorem mem_pure {γ : Type} {a x : γ} (h : x ∈ (pure a : PMF γ).support) : x = a := (PMF.mem_support_pure_iff ..).1 h

theorem answer_key {o} (h : o ∈ (Vault.answer key .key V).support) : o.2 = V := by rw [mem_pure h]
theorem answer_nonce {n known o} (h : o ∈ (Vault.answer key (.nonce n known) V).support) :
    ∃ z, o.2 = { V with nonces := update V.nonces n z } := by
  obtain ⟨x, h⟩ := mem_bind h; obtain ⟨r, h⟩ := mem_bind h; exact ⟨_, by rw [mem_pure h]⟩
theorem answer_kit {n known o} (h : o ∈ (Vault.answer key (.kit n known) V).support) :
    ∃ z, o.2 = { V with kits := update V.kits n z } := by
  obtain ⟨x, h⟩ := mem_bind h; obtain ⟨r, h⟩ := mem_bind h; exact ⟨_, by rw [mem_pure h]⟩
theorem answer_block {b v o} (h : o ∈ (Vault.answer key (.block b v) V).support) :
    ∃ z, o.2 = { V with cores := update V.cores b z } := by
  obtain ⟨x, h⟩ := mem_bind h; obtain ⟨r, h⟩ := mem_bind h; exact ⟨_, by rw [mem_pure h]⟩
theorem answer_start {a π o} (h : o ∈ (Vault.answer key (.start a π) V).support) :
    ∃ U, o.2 = { V with tries := update V.tries a { plan := π, dither := U } } := by
  obtain ⟨x, h⟩ := mem_bind h; exact ⟨_, by rw [mem_pure h]⟩
theorem answer_enter {a j r u o} (h : o ∈ (Vault.answer key (.enter a j r u) V).support) : ∃ δ d, o.2 = { V with
    tries := update V.tries a { V.tries a with entered := insert j (V.tries a).entered, noise := (V.tries a).noise + δ, terms := d } } := by
  obtain ⟨x, h⟩ := mem_bind h
  split_ifs at h <;> obtain ⟨d, h⟩ := mem_bind h <;> exact ⟨x, _, by rw [mem_pure h]⟩
theorem answer_round {a J υ v o} (h : o ∈ (Vault.answer key (.round a J υ v) V).support) :
    ∃ x w, o.2 = { V with tries := update V.tries a { V.tries a with point := x, arc := w } } := ⟨_, _, by rw [mem_pure h]⟩
theorem answer_spoilBlock {b o} (h : o ∈ (Vault.answer key (.spoilBlock b) V).support) : o.2 = V := by rw [mem_pure h]
theorem answer_spoilDither {a o} (h : o ∈ (Vault.answer key (.spoilDither a) V).support) : o.2 = V := by rw [mem_pure h]

end MoulinCores.Wire.Outer
