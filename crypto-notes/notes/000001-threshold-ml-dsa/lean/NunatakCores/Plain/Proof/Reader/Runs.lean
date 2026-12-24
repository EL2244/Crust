import NunatakCores.Plain.Statement.Signers
import NunatakCores.Plain.Proof.Late.Lazy
/-! # Code whose calls the rules allow -/
noncomputable section
namespace NunatakCores.Plain
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {α β σ : Type} (ω : Widths) (Q : ℕ) (g : Bytes → Out) (key : Key)

/-- The true answers. -/
abbrev truly : Answers p (Vault p) := answer ω g key fun _ => trueEntry ω key.1.2
/-- The rules allow the call, and a release comes on a pass of Test. -/
def Safe (x : Ask p) (s : Seen p) (V : Vault p) : Prop :=
  s.Allows ω Q x ∧ ∀ a, x = .release a → released ω key s a (s.draw V a) = some (s.draw V a).release
/-- Each call of the code is safe, and each result meets `Φ` with the last record and secrets. -/
def Runs (Φ : α → Seen p → Vault p → Prop) : Asker p α → Seen p → Vault p → Prop
  | .ret a, s, V => Φ a s V
  | .draw _ f, s, V => ∀ b, Runs Φ (f b) s V
  | .ask x f, s, V => Safe ω Q key x s V ∧ ∀ r ∈ (truly ω g key x s V).support, Runs Φ (f (some r.1)) (s.note x r.1) r.2

variable {ω Q g key}
namespace Runs
theorem mono {Φ Φ' : α → Seen p → Vault p → Prop} (h' : ∀ a s V, Φ a s V → Φ' a s V) {c : Asker p α} {s V}
    (h : Runs ω Q g key Φ c s V) : Runs ω Q g key Φ' c s V := by
  induction c generalizing s V with
  | ret a => exact h' _ _ _ h
  | draw q f ih => exact fun b => ih b (h b)
  | ask x f ih => exact ⟨h.1, fun r hr => ih _ (h.2 r hr)⟩
theorem seq_iff {Φ : β → Seen p → Vault p → Prop} (c : Asker p α) (f : α → Asker p β) (s V) :
    Runs ω Q g key Φ (c >>= f) s V ↔ Runs ω Q g key (fun a s V => Runs ω Q g key Φ (f a) s V) c s V := by
  induction c generalizing s V with
  | ret a => rfl
  | draw q k ih => exact forall_congr' fun b => ih b s V
  | ask x k ih => exact and_congr_right' (forall₂_congr fun r _ => ih _ _ _)
theorem map_iff {Φ : β → Seen p → Vault p → Prop} (c : Asker p α) (f : α → β) (s V) :
    Runs ω Q g key Φ (f <$> c) s V ↔ Runs ω Q g key (fun a s V => Φ (f a) s V) c s V := seq_iff c _ s V
theorem pure_iff {Φ : α → Seen p → Vault p → Prop} (a : α) (s V) : Runs ω Q g key Φ (pure a) s V ↔ Φ a s V := Iff.rfl
theorem ite_iff {Φ : α → Seen p → Vault p → Prop} (c : Prop) [Decidable c] (a b : Asker p α) (s V) :
    Runs ω Q g key Φ (if c then a else b) s V ↔ (c → Runs ω Q g key Φ a s V) ∧ (¬ c → Runs ω Q g key Φ b s V) := by
  split_ifs with h <;> simp [h]
theorem serve {Q' : Type} {R : Q' → Type} (I : σ → Seen p → Vault p → Prop) (h : (x : Q') → σ → Asker p (R x × σ))
    (step : ∀ x t s V, I t s V → Runs ω Q g key (fun o s V => I o.2 s V) (h x t) s V) (A : Prog Q' R α) (t : σ) (s V) (i : I t s V) :
    Runs ω Q g key (fun o s V => I o.2 s V) (A.serve h t) s V := by
  induction A generalizing t s V with
  | ret a => exact i
  | draw q k ih => exact fun b => ih b t s V i
  | ask x k ih => exact (seq_iff _ _ _ _).2 ((step x t s V i).mono fun o s V i => ih o.1 o.2 s V i)
/-- Such code runs beside the functionality with no rule as it runs under the rules. -/
theorem same {Φ : α → Seen p → Vault p → Prop} {c : Asker p α} {s V} (h : Runs ω Q g key Φ c s V) :
    lawWith (keeper ω g key) c (s, V) = lawWith (ruled ω Q (truly ω g key)) c (s, V) ∧
    ∀ r ∈ (lawWith (keeper ω g key) c (s, V)).support, Φ r.1 r.2.1 r.2.2 := by
  induction c generalizing s V with
  | ret a => exact ⟨rfl, fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h⟩
  | draw l k ih =>
    refine ⟨congrArg l.bind (funext fun b => (ih b (h b)).1), fun r hr => ?_⟩
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (ih b (h b)).2 r hb
  | ask x k ih =>
    have e : keeper ω g key x (s, V) = (truly ω g key x s V).map fun r => (some r.1, s.note x r.1, r.2) := by
      cases x with
      | release a => rw [truly, direct_release, PMF.pure_map, h.1.2 a rfl]; rfl
      | _ => rfl
    simp only [lawWith, e, ruled, if_pos h.1.1, PMF.bind_map]
    refine ⟨bind_congr_support _ fun r hr => (ih _ (h.2 r hr)).1, fun r hr => ?_⟩
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (ih _ (h.2 b hb)).2 r hr
end Runs

/-! ## What a true answer changes -/
theorem Seen.Takes.cases {s : Seen p} {y} (t : s.Takes y) : s.hold y = .free ∨ ∃ a, s.hold y = .held a := t
/-- An item that was read stays so. -/
theorem Seen.read_stays {s : Seen p} {x : Ask p} (h : s.Allows ω Q x) (r : x.Shows) {y a c} (e : s.hold y = .read a c) :
    (s.note x r).hold y = .read a c := (Seen.note_final h r (by simp [e]) (by simp [e]) (by simp [e])).trans e
/-- The secrets of an attempt that was entered stay as they are. -/
theorem draw_stays {s : Seen p} (w : s.Wf ω Q) {V : Vault p} (cp : ∀ a, V.copies a = none) {x : Ask p} (h : s.Allows ω Q x) {r}
    (hr : r ∈ (truly ω g key x s V).support) :
    r.2.copies = V.copies ∧ ∀ a, (s.tries a).number ≠ none → (s.note x r.1).draw r.2 a = s.draw V a := by
  have nonce {n} (e : s.hold (.nonce n) = .unborn) (y) {a} (ha : (s.tries a).number ≠ none) :
      update V.nonces n y (s.tries a).plan.nonce = V.nonces (s.tries a).plan.nonce :=
    update_of_ne (fun e' : (s.tries a).plan.nonce = n => (w.born a _ ha (.inl rfl)).1 (e' ▸ e)) ..
  cases x with
  | showNonce | showBlock | spoil | release => rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨rfl, fun _ _ => rfl⟩
  | low | resp => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ⟨rfl, fun _ _ => rfl⟩
  | arc n v U =>
    rw [truly, direct_arc, if_pos (cp _)] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨rfl, fun _ _ => rfl⟩
  | settle a₀ msg ρ =>
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
    refine ⟨rfl, fun a _ => ?_⟩
    by_cases e : a = a₀ <;> simp [Seen.draw, Seen.note, e]
  | nonce n =>
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨rfl, fun a e => by simp only [Seen.draw, Vault.items, Seen.note, Seen.mark, nonce h.1 x e]⟩
  | early n =>
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨rfl, fun a e => by simp only [Seen.draw, Vault.items, Seen.note, Seen.mark, nonce h x e]⟩
  | block n v =>
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine ⟨rfl, fun a e => ?_⟩
    have : ∀ z, (s.tries a).plan.block z ≠ n := fun z e' => (w.born a _ e (.inr ⟨z, rfl⟩)).1 (e' ▸ h)
    simp only [Seen.draw, Vault.items, Seen.note, Seen.mark, update_of_ne (this _)]
  | enter a₀ π =>
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine ⟨rfl, fun a e => ?_⟩
    have : a ≠ a₀ := by rintro rfl; exact e h.1
    simp only [Seen.draw, Vault.items, Vault.keep, Seen.note, update_of_ne this]
end NunatakCores.Plain
