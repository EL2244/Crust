import NunatakCores.Statement.Signers
import NunatakCores.Proof.Base
/-! # Code whose calls the rules allow, under a fixed function in place of the hash -/
noncomputable section
namespace NunatakCores
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {α β σ : Type} (Q : ℕ) (g : Bytes → Out) (key : Key)

/-- The true answers. -/
abbrev truly : Answers p (Vault p) := direct g key fun _ => trueEntry key.1.2
/-- The view of a settled attempt. -/
def Vault.settled (V : Vault p) (s : Seen p) (a : Name) : View :=
  (V.draw s a).view key.2 (s.tries a).setting (s.tries a).round ((s.tries a).chal.getD 0)
/-- The rules allow the call, and a release comes on a pass of Test. -/
def Safe (x : Ask p) (s : Seen p) (V : Vault p) : Prop := s.Allows Q x ∧ ∀ a, x = .release a → p.Test (V.settled key s a)
/-- Each call of the code is safe, and each result meets `Φ` with the last record and secrets. -/
def Runs (Φ : α → Seen p → Vault p → Prop) : Adversary p α → Seen p → Vault p → Prop
  | .ret a, s, V => Φ a s V
  | .draw _ f, s, V => ∀ b, Runs Φ (f b) s V
  | .ask (.inl x) f, s, V => Runs Φ (f (g x)) s V
  | .ask (.inr x) f, s, V => Safe Q key x s V ∧ ∀ r ∈ (truly g key x s V).support, Runs Φ (f (some r.1)) (s.note x r.1) r.2

variable {Q g key}
namespace Runs
theorem mono {Φ Φ' : α → Seen p → Vault p → Prop} (h' : ∀ a s V, Φ a s V → Φ' a s V) {c : Adversary p α} {s V}
    (h : Runs Q g key Φ c s V) : Runs Q g key Φ' c s V := by
  induction c generalizing s V with
  | ret a => exact h' _ _ _ h
  | draw q f ih => exact fun b => ih b (h b)
  | ask x f ih => cases x with
    | inl x => exact ih _ h
    | inr x => exact ⟨h.1, fun r hr => ih _ (h.2 r hr)⟩
theorem seq_iff {Φ : β → Seen p → Vault p → Prop} (c : Adversary p α) (f : α → Adversary p β) (s V) :
    Runs Q g key Φ (c >>= f) s V ↔ Runs Q g key (fun a s V => Runs Q g key Φ (f a) s V) c s V := by
  induction c generalizing s V with
  | ret a => rfl
  | draw q k ih => exact forall_congr' fun b => ih b s V
  | ask x k ih => cases x with
    | inl x => exact ih _ s V
    | inr x => exact and_congr_right' (forall₂_congr fun r _ => ih _ _ _)
theorem map_iff {Φ : β → Seen p → Vault p → Prop} (c : Adversary p α) (f : α → β) (s V) :
    Runs Q g key Φ (f <$> c) s V ↔ Runs Q g key (fun a s V => Φ (f a) s V) c s V := seq_iff c _ s V
theorem pure_iff {Φ : α → Seen p → Vault p → Prop} (a : α) (s V) : Runs Q g key Φ (pure a) s V ↔ Φ a s V := Iff.rfl
theorem hash_iff {Φ : Out → Seen p → Vault p → Prop} (x : Bytes) (s V) : Runs Q g key Φ (hash x) s V ↔ Φ (g x) s V := Iff.rfl
theorem vault_iff {x : Ask p} {Φ : x.Reply → Seen p → Vault p → Prop} (s V) : Runs Q g key Φ (vault x) s V ↔
    Safe Q key x s V ∧ ∀ r ∈ (truly g key x s V).support, Φ (some r.1) (s.note x r.1) r.2 := Iff.rfl
theorem ite_iff {Φ : α → Seen p → Vault p → Prop} (c : Prop) [Decidable c] (a b : Adversary p α) (s V) :
    Runs Q g key Φ (if c then a else b) s V ↔ (c → Runs Q g key Φ a s V) ∧ (¬ c → Runs Q g key Φ b s V) := by
  split_ifs with h <;> simp [h]
theorem serve {Q' : Type} {R : Q' → Type} (I : σ → Seen p → Vault p → Prop) (h : (x : Q') → σ → Adversary p (R x × σ))
    (step : ∀ x t s V, I t s V → Runs Q g key (fun o s V => I o.2 s V) (h x t) s V) (A : Prog Q' R α) (t : σ) (s V) (i : I t s V) :
    Runs Q g key (fun o s V => I o.2 s V) (A.serve h t) s V := by
  induction A generalizing t s V with
  | ret a => exact i
  | draw q k ih => exact fun b => ih b t s V i
  | ask x k ih => exact (seq_iff _ _ _ _).2 ((step x t s V i).mono fun o s V i => ih o.1 o.2 s V i)

/-- Such code runs beside the functionality with no rule as it runs under the rules. -/
theorem same {Φ : α → Seen p → Vault p → Prop} {c : Adversary p α} {s V} (h : Runs Q g key Φ c s V) :
    fixed (V := fun _ => Out) g (c.serve (keeper key) (s, V)) =
      fixed (V := fun _ => Out) g (c.serve (host Q key fun _ => trueEntry key.1.2) (s, V)) ∧
    ∀ r ∈ (fixed (V := fun _ => Out) g (c.serve (keeper key) (s, V))).support, Φ r.1 r.2.1 r.2.2 := by
  induction c generalizing s V with
  | ret a => exact ⟨rfl, fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h⟩
  | draw l k ih =>
    refine ⟨congrArg l.bind (funext fun b => (ih b (h b)).1), fun r hr => ?_⟩
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (ih b (h b)).2 r hb
  | ask x k ih =>
    rcases x with x | x
    · exact ih _ h
    have e : fixed (V := fun _ => Out) g (keeper key (.inr x) (s, V)) =
        (truly g key x s V).map fun r => (some r.1, s.note x r.1, r.2) := by
      cases x with
      | release a =>
        have := h.1.2 a rfl
        rw [Vault.settled] at this
        rw [truly, direct_release, PMF.pure_map, Draw.outcome, if_pos this]; rfl
      | _ => exact fixed_fmap g _ _
    have e' : fixed (V := fun _ => Out) g (host Q key (fun _ => trueEntry key.1.2) (.inr x) (s, V)) =
        (truly g key x s V).map fun r => (some r.1, s.note x r.1, r.2) := by
      rw [host, if_pos h.1.1]; exact fixed_fmap g _ _
    have k1 : fixed (V := fun _ => Out) g ((Prog.ask (.inr x) k : Adversary p α).serve (keeper key) (s, V)) = (truly g key x s V).bind fun r =>
        fixed (V := fun _ => Out) g ((k (some r.1)).serve (keeper key) (s.note x r.1, r.2)) :=
      (fixed_seq g _ _).trans (by rw [e, PMF.bind_map]; rfl)
    refine ⟨k1.trans (Eq.trans ?_ (fixed_seq g _ _).symm), fun r hr => ?_⟩
    · rw [e', PMF.bind_map]
      exact bind_congr_support _ fun r hr => (ih _ (h.2 r hr)).1
    · obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 (k1 ▸ hr)
      exact (ih _ (h.2 b hb)).2 r hr
end Runs

/-! ## What a true answer changes -/
theorem Seen.Takes.cases {s : Seen p} {y} (t : s.Takes y) : s.hold y = .free ∨ ∃ a, s.hold y = .held a :=
  t.imp_right fun ⟨a, h, _⟩ => ⟨a, h⟩
/-- An item that was read stays so. -/
theorem Seen.read_stays {s : Seen p} {x : Ask p} (h : s.Allows Q x) (r : x.Shows) {y a c} (e : s.hold y = .read a c) :
    (s.note x r).hold y = .read a c := by
  have no {P : Item p → Prop} {k} (n : ¬ P y) : (s.mark P k).hold y = .read a c := (if_neg n).trans e
  have takes : ¬ s.Takes y := fun t => by rcases t.cases with t | ⟨_, t⟩ <;> simp [e] at t
  cases x with
  | key | release | settle => exact e
  | nonce n => exact no (P := (· = .nonce n)) (k := .free) (by rintro rfl; simp [Seen.Allows, e] at h)
  | block n => exact no (P := (· = .block n)) (k := .free) (by rintro rfl; simp [Seen.Allows, e] at h)
  | enter a π R => exact no fun n => takes (h.2.2 y n)
  | showNonce | showBlock => exact no (by rintro rfl; exact takes h)
  | spoil a => exact no fun n => by simpa [e] using h.2 y n
  | low | resp => exact no (by rintro rfl; simpa [e] using h.2)
/-- The secrets of an attempt that was entered stay as they are. -/
theorem draw_stays {s : Seen p} (w : s.Wf Q) {V : Vault p} {x : Ask p} (h : s.Allows Q x) {r} (hr : r ∈ (truly g key x s V).support) :
    r.2.copies = V.copies ∧ ∀ a, (s.tries a).number ≠ none → r.2.draw (s.note x r.1) a = V.draw s a := by
  cases x with
  | key | showNonce | showBlock | spoil | release => rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨rfl, fun _ _ => rfl⟩
  | low | resp => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ⟨rfl, fun _ _ => rfl⟩
  | settle a₀ msg ρ =>
    rw [truly, direct_settle] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
    refine ⟨rfl, fun a _ => ?_⟩
    by_cases e : a = a₀ <;> simp [Vault.draw, Seen.note, e]
  | nonce n v rest =>
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine ⟨rfl, fun a e => ?_⟩
    have : (s.tries a).plan.nonce ≠ n := fun e' => (w.born a _ e (.inl rfl)).1 (e' ▸ h)
    simp only [Vault.draw, Vault.items, Seen.note, Seen.mark, update_of_ne this]
  | block n v =>
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine ⟨rfl, fun a e => ?_⟩
    have : ∀ z, (s.tries a).plan.block z ≠ n := fun z e' => (w.born a _ e (.inr ⟨z, rfl⟩)).1 (e' ▸ h)
    simp only [Vault.draw, Vault.items, Seen.note, Seen.mark, update_of_ne (this _)]
  | enter a₀ π R =>
    rw [truly, direct_enter] at hr
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine ⟨rfl, fun a e => ?_⟩
    have : a ≠ a₀ := by rintro rfl; exact e h.1
    simp only [Vault.draw, Vault.items, Vault.keep, Seen.note, update_of_ne this]
end NunatakCores
