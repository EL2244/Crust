import LargeFew.Proof.Wire.Outer

/-! # Posts that keep rules, with a claim at the end -/
noncomputable section
namespace LargeFew.Wire
open Common Finset Function Classical
variable {X X' ρ σ α β : Type} {Y : X → Type} {Y' : X' → Type}

/-- Rules on posts: what a post must meet, the replies that are followed, and the record after a post. -/
structure Rules (X : Type) (Y : X → Type) (ρ : Type) where (allows : ρ → X → Prop) (ok : (x : X) → Y x → Prop) (after : ρ → (x : X) → Y x → ρ)
/-- Fair, with the claim Φ on the result and the last record. -/
def Wp (L : Rules X Y ρ) (Φ : α → ρ → Prop) : Prog X Y α → ρ → Prop
  | .ret a, B => Φ a B
  | .draw l k, B => ∀ b ∈ l.support, Wp L Φ (k b) B
  | .ask x k, B => L.allows B x ∧ ∀ r, L.ok x r → Wp L Φ (k r) (L.after B x r)
namespace Wp
variable {L : Rules X Y ρ} {Φ Φ' : α → ρ → Prop} {c : Prog X Y α} {B : ρ}
theorem fair (h : Wp L Φ c B) : Fair L.allows L.ok L.after c B := by
  induction c generalizing B with
  | ret a => trivial
  | draw l k ih => exact fun b e => ih b (h b e)
  | ask x k ih => exact ⟨h.1, fun r e => ih r (h.2 r e)⟩
theorem mono (h : Wp L Φ c B) (e : ∀ a B, Φ a B → Φ' a B) : Wp L Φ' c B := by
  induction c generalizing B with
  | ret a => exact e _ _ h
  | draw l k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨h.1, fun r m => ih r (h.2 r m)⟩
theorem bind {Ψ : β → ρ → Prop} {f : α → Prog X Y β} (h : Wp L (fun a B => Wp L Ψ (f a) B) c B) : Wp L Ψ (c >>= f) B := by
  induction c generalizing B with
  | ret a => exact h
  | draw l k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨h.1, fun r m => ih r (h.2 r m)⟩
theorem map {Ψ : β → ρ → Prop} {f : α → β} (h : Wp L (fun a B => Ψ (f a) B) c B) : Wp L Ψ (f <$> c) B := bind h
theorem pure {a : α} (h : Φ a B) : Wp L Φ (pure a) B := h
theorem call {x : X} {Φ : Y x → ρ → Prop} (a : L.allows B x) (h : ∀ r, L.ok x r → Φ r (L.after B x r)) : Wp L Φ (call x) B := ⟨a, h⟩
theorem foldlM {ι : Type} (f : σ → ι → Prog X Y σ) (I : List ι → σ → ρ → Prop) (step : ∀ i l s B, I (i :: l) s B → Wp L (I l) (f s i) B) (l s B) (h : I l s B) :
    Wp L (I []) (l.foldlM f s) B := by
  induction l generalizing s B with
  | nil => exact h
  | cons i l ih => rw [List.foldlM_cons]; exact bind ((step i l s B h).mono fun s B h => ih s B h)
/-- A loop over the positions, with the number of those that are done. -/
theorem positions (f : σ → Fin 16 → Prog X Y σ) (I : ℕ → σ → ρ → Prop) (step : ∀ (i : Fin 16) s B, I i s B → Wp L (I (i + 1)) (f s i) B) (s B) (h : I 0 s B) :
    Wp L (I 16) ((List.finRange 16).foldlM f s) B :=
  (foldlM f (fun l s B => l.map Fin.val = List.range' (16 - l.length) l.length ∧ l.length ≤ 16 ∧ I (16 - l.length) s B) (fun i l s B ⟨a, b, c⟩ => by
    simp only [List.length_cons, List.map_cons, List.range'_succ, List.cons.injEq] at a b c
    have e : 16 - l.length = i + 1 := by omega
    exact (step i s B (a.1 ▸ c)).mono fun s B h => ⟨by rw [a.2]; congr 1; omega, by omega, e ▸ h⟩) _ s B ⟨by decide, by simp, by simpa using h⟩).mono fun _ _ h => h.2.2
theorem serve (o : X' → Bool) (h : (x : X') → σ → Prog X Y (Y' x × σ)) (I : σ → ρ → ℕ → Prop)
    (step : ∀ x s B n, I s B n → (o x).toNat ≤ n → Wp L (fun r B => I r.2 B (n - (o x).toNat)) (h x s) B) {A : Prog X' Y' α} {n} (calls : Law.Calls o A n) {s B}
    (i : I s B n) : Wp L (fun _ _ => True) (A.serve h s) B := by
  induction A generalizing n s B with
  | ret a => trivial
  | draw l k ih => exact fun b m => ih b (calls b m) i
  | ask x k ih => exact bind ((step x s B n i calls.1).mono fun r B i => ih r.1 (calls.2 r.1) i)
theorem sample {c : PMF α} (h : ∀ a ∈ c.support, Φ a B) : Wp L Φ (sample c) B := h
theorem any (c : PMF α) : Wp L (fun _ _ => True) (Common.sample c) B := fun _ _ => trivial
end Wp

/-- The code asks only calls that meet P, and ends in Φ on all replies. -/
def Only (P : X → Prop) (Φ : α → Prop) : Prog X Y α → Prop
  | .ret a => Φ a
  | .draw _ k => ∀ b, Only P Φ (k b)
  | .ask x k => P x ∧ ∀ r, Only P Φ (k r)
namespace Only
variable {P : X → Prop} {Φ Φ' : α → Prop} {c : Prog X Y α}
theorem mono (h : Only P Φ c) (e : ∀ a, Φ a → Φ' a) : Only P Φ' c := by
  induction c with
  | ret a => exact e _ h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem bind {Ψ : β → Prop} {f : α → Prog X Y β} (h : Only P (fun a => Only P Ψ (f a)) c) : Only P Ψ (c >>= f) := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem seq {Ψ : β → Prop} {f : α → Prog X Y β} (h : Only P (fun _ => True) c) (e : ∀ a, Only P Ψ (f a)) : Only P Ψ (c >>= f) := bind (h.mono fun a _ => e a)
theorem map {Ψ : β → Prop} {f : α → β} (h : Only P (fun _ => True) c) (e : ∀ a, Ψ (f a)) : Only P Ψ (f <$> c) := seq h e
theorem ite {p : Prop} [Decidable p] {c' : Prog X Y α} (h : p → Only P Φ c) (h' : ¬ p → Only P Φ c') : Only P Φ (if p then c else c') := by
  split_ifs with e; exacts [h e, h' e]
theorem each {n : ℕ} {f : Fin n → Prog X Y α} (h : ∀ i, Only P (fun _ => True) (f i)) : Only P (fun _ => True) (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact seq (h 0) fun _ => seq (ih fun i => h i.succ) fun _ => trivial
theorem mapM {ι : Type} {f : ι → Prog X Y α} (h : ∀ i, Only P (fun _ => True) (f i)) (l : List ι) : Only P (fun _ => True) (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.mapM_cons]; exact seq (h i) fun _ => seq ih fun _ => trivial
theorem via {P' : X' → Prop} {g : (x : X) → Prog X' Y' (Y x)} (h : Only P Φ c) (e : ∀ x, P x → Only P' (fun _ => True) (g x)) : Only P' Φ (c.via g) := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact seq (e x h.1) fun r => ih r (h.2 r)
/-- Such code keeps rules that allow these calls and leave the record. -/
theorem wp {L : Rules X Y ρ} {B : ρ} (h : Only P Φ c) (e : ∀ x, P x → L.allows B x ∧ ∀ r, L.after B x r = B) : Wp L (fun a B' => Φ a ∧ B' = B) c B := by
  induction c with
  | ret a => exact ⟨h, rfl⟩
  | draw l k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨(e x h.1).1, fun r _ => ((e x h.1).2 r).symm ▸ ih r (h.2 r)⟩
theorem calls {o : X → Bool} (h : Only (o · = false) Φ c) : Law.Calls o c 0 := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨by simp [show o x = false from h.1], fun r => by simpa using ih r (h.2 r)⟩
end Only
/-- A caller behind a host keeps the rules, if the host keeps them post by post. -/
theorem Wp.behind {L : Rules X Y ρ} {L' : Rules X' Y' ρ} (h : (x : X) → σ → Prog X' Y' (Y x × σ))
    (step : ∀ x s B, L.allows B x → Wp L' (fun r B' => L.ok x r.1 ∧ B' = L.after B x r.1) (h x s) B) {c : Prog X Y α} {Φ B} (w : Wp L Φ c B) (s) :
    Wp L' (fun _ _ => True) (c.serve h s) B := by
  induction c generalizing B s with
  | ret a => trivial
  | draw l k ih => exact fun b m => ih b (w b m) s
  | ask x k ih => exact Wp.bind ((step x s B w.1).mono fun r B' e => e.2 ▸ ih r.1 (w.2 r.1 e.1) r.2)

end LargeFew.Wire
