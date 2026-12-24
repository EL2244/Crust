import Gyre.Records.Proof.Frame
import Common.Tools.Calls
/-! # Honest code on the ideal service and on any oracle that keeps its answers -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {τ α β : Type}

/-- The inputs whose values the invariant records. -/
def In.Kept : In p π → Prop | .mask .. | .kappa .. => True | _ => False
/-- What answers the parties' code. `Val t x v` says that the state `t` has fixed the value `v` for honest reads of `x`. -/
structure Reader (z : Seeds p.N π) (τ : Type) where
  g : (x : Service p.N π ⊕ In p π) → τ → PMF (Two Service.Reply In.Out x × τ)
  bk : τ → Book p.N π
  Val : τ → (x : In p π) → x.Out → Prop
  keeps : ∀ c t, ∀ r ∈ (g c t).support, ∀ x v, Val t x v → Val r.2 x v
  read : ∀ x t, ∀ r ∈ (g (.inr x) t).support, bk r.2 = bk t ∧
    (x.Kept → Val r.2 x r.1 ∧ ∀ v, Val t x v → r.1 = v)
  serve : ∀ x t, ∀ r ∈ (g (.inl x) t).support,
    (r.1, bk r.2) ∈ (Env.closed.law (service (Q := Empty) (R := Nil) p.C True True z x (bk t))).support
namespace Reader
variable {z : Seeds p.N π} (ρ : Reader z τ)
/-- `c` can end with the result `a` in the state `t'`. -/
def Runs (c : Code p π α) (t : τ) (a : α) (t' : τ) : Prop := (a, t') ∈ (lawWith ρ.g c t).support
def Signed (t : τ) (i : Party p) (m : Bytes) : Prop := (i, m) ∈ (ρ.bk t).signed
/-- Values, signed texts and shown slots stay. -/
structure Le (t t' : τ) : Prop where
  val : ∀ x v, ρ.Val t x v → ρ.Val t' x v
  signed : ∀ i m, ρ.Signed t i m → ρ.Signed t' i m
  shown : ∀ b ∈ (ρ.bk t).shown, b ∈ (ρ.bk t').shown
theorem Le.refl (t : τ) : ρ.Le t t := ⟨fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩
variable {ρ}
theorem Le.trans {a b c : τ} (h : ρ.Le a b) (h' : ρ.Le b c) : ρ.Le a c :=
  ⟨fun x v e => h'.1 x v (h.1 x v e), fun i m e => h'.2 i m (h.2 i m e), fun b e => h'.3 b (h.3 b e)⟩
theorem Runs.pure {a b : α} {t t'} (h : ρ.Runs (pure a) t b t') : b = a ∧ t' = t := by
  simpa [Runs] using mem_lawWith_pure.1 h
theorem Runs.bind {c : Code p π α} {f : α → Code p π β} {t b t'} (h : ρ.Runs (c >>= f) t b t') :
    ∃ a u, ρ.Runs c t a u ∧ ρ.Runs (f a) u b t' := by
  obtain ⟨x, h1, h2⟩ := mem_lawWith_seq.1 h
  exact ⟨x.1, x.2, h1, h2⟩
theorem Runs.map {c : Code p π α} {f : α → β} {t b t'} (h : ρ.Runs (f <$> c) t b t') : ∃ a, ρ.Runs c t a t' ∧ b = f a := by
  obtain ⟨x, h1, h2⟩ := mem_lawWith_map.1 h
  cases h2
  exact ⟨x.1, h1, rfl⟩
theorem Runs.ite {c : Prop} [Decidable c] {a b : Code p π α} {t r t'} (h : ρ.Runs (if c then a else b) t r t') :
    c ∧ ρ.Runs a t r t' ∨ ¬ c ∧ ρ.Runs b t r t' := by split at h; exacts [.inl ⟨‹_›, h⟩, .inr ⟨‹_›, h⟩]
theorem Runs.leaves {c : Code p π α} {P : α → Prop} (l : Leaves P c) {t a t'} (h : ρ.Runs c t a t') : P a :=
  lawWith_leaves l t _ h
theorem closed_support {c : Prog Empty Nil α} {P : α → Prop} (l : Leaves P c) {a} (h : a ∈ (Env.closed.law c).support) : P a := by
  simp only [Env.law, Env.closed, Env.fixed, PMF.pure_bind, PMF.support_map] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact lawWith_leaves l _ r hr
/-- The service signs nothing but at a call of `sign` for an honest party. -/
theorem service_signed (x : Service p.N π) (b : Book p.N π) : Leaves (fun r => r.2.signed = b.signed ∨
    ∃ i m, x = .sign i m ∧ i ∉ p.C ∧ r.2.signed = (i, m) :: b.signed) (service (Q := Empty) (R := Nil) p.C True True z x b) := by
  unfold service
  cases x <;> simp only [serveWith]
  · refine lv_pure (.inl ?_); dsimp only; split <;> rfl
  · exact lv_ite (fun _ => .inl rfl) fun h => lv_map _ fun _ => .inr ⟨_, _, rfl, h, rfl⟩
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · refine lv_ite (fun _ => .inl rfl) fun _ => ?_
    split; exacts [.inl rfl, lv_map _ fun _ => .inl rfl]
  · exact lv_map _ fun _ => .inl rfl
/-- The service shows a slot at a call of `key` alone. -/
theorem service_shown (x : Service p.N π) (b : Book p.N π) : Leaves (fun r => r.2.shown = b.shown ∨
    ∃ a, x = .key a ∧ r.2.shown = a :: b.shown) (service (Q := Empty) (R := Nil) p.C True True z x b) := by
  unfold service
  cases x <;> simp only [serveWith]
  · refine lv_pure (.inl ?_); dsimp only; split <;> rfl
  · exact lv_ite (fun _ => .inl rfl) fun h => lv_map _ fun _ => .inl rfl
  · exact .inl rfl
  · exact .inr ⟨_, rfl, rfl⟩
  · exact .inl rfl
  · refine lv_ite (fun _ => .inl rfl) fun _ => ?_
    split; exacts [.inl rfl, lv_map _ fun _ => .inl rfl]
  · exact lv_map _ fun _ => .inl rfl
def signs : Service p.N π ⊕ In p π → Bool | .inl (.sign ..) => true | _ => false
theorem step_signed (c) (t : τ) (r) (hr : r ∈ (ρ.g c t).support) : (ρ.bk r.2).signed = (ρ.bk t).signed ∨
    ∃ i m, c = .inl (.sign i m) ∧ i ∉ p.C ∧ (ρ.bk r.2).signed = (i, m) :: (ρ.bk t).signed := by
  cases c with
  | inr x => exact .inl (by rw [(ρ.read x t r hr).1])
  | inl x =>
    rcases closed_support (service_signed x _) (ρ.serve x t r hr) with h | ⟨i, m, rfl, hi, h⟩
    exacts [.inl h, .inr ⟨i, m, rfl, hi, h⟩]
theorem step_shown (c) (t : τ) (r) (hr : r ∈ (ρ.g c t).support) : ∀ b ∈ (ρ.bk t).shown, b ∈ (ρ.bk r.2).shown := by
  cases c with
  | inr x => rewrite [(ρ.read x t r hr).1]; exact fun _ h => h
  | inl x =>
    rcases closed_support (service_shown x _) (ρ.serve x t r hr) with h | ⟨a, -, h⟩ <;> dsimp only at h <;> rw [h]
    exacts [fun _ h => h, fun _ h => .tail _ h]
theorem Runs.le {c : Code p π α} {t a t'} (h : ρ.Runs c t a t') : ρ.Le t t' :=
  lawWith_inv (Inv := ρ.Le t) (fun c s hs r hr => hs.trans ⟨ρ.keeps c s r hr, fun i m e => by
    rcases step_signed c s r hr with h | ⟨_, _, _, _, h⟩ <;> simp_all [Signed], step_shown c s r hr⟩) c (Le.refl ρ t) _ h
/-- Code that does not sign leaves the signed texts as they are. -/
theorem Runs.quiet {c : Code p π α} (q : c.Calls signs 0) {t a t'} (h : ρ.Runs c t a t') : (ρ.bk t').signed = (ρ.bk t).signed := by
  induction c generalizing t with
  | ret b => rw [(Runs.pure h).2]
  | draw l k ih =>
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 h
    exact ih b (q b) hb
  | ask x k ih =>
    obtain ⟨r, hr, hb⟩ := (PMF.mem_support_bind_iff ..).1 h
    have := q.2 r.1
    rw [Nat.zero_sub] at this
    rw [ih r.1 this hb]
    rcases step_signed x t r hr with h | ⟨i, m, rfl, -, -⟩
    · exact h
    · simpa [signs] using q.1
theorem Runs.sign {i m t a t'} (h : ρ.Runs (use (.sign i m)) t a t') (j : Party p) (m' : Bytes) (s : ρ.Signed t' j m') :
    ρ.Signed t j m' ∨ (j = i ∧ m' = m) := by
  have hr : (a, t') ∈ (ρ.g (.inl (.sign i m)) t).support := by rwa [Runs, use, lawWith_call] at h
  rcases step_signed _ t _ hr with e | ⟨_, _, e', -, e⟩
  · exact .inl (by simpa [Signed, ← e] using s)
  · cases e'
    simp only [Signed] at s e ⊢
    rw [e] at s
    simpa [or_comm] using s
theorem Runs.use {x t a t'} (h : ρ.Runs (use x) t a t') {P : x.Reply × Book p.N π → Prop}
    (l : Leaves P (service (Q := Empty) (R := Nil) p.C True True z x (ρ.bk t))) : P (a, ρ.bk t') :=
  closed_support l (ρ.serve x t (a, t') (by rwa [Runs, Records.use, lawWith_call] at h))
theorem Runs.ask {x : In p π} (hx : x.Kept) {t a t'} (h : ρ.Runs (ask x) t a t') :
    ρ.Val t' x a ∧ ∀ v, ρ.Val t x v → a = v :=
  (ρ.read x t (a, t') (by rwa [Runs, Records.ask, lawWith_call] at h)).2 hx
theorem Runs.signedBy {enc : Text p π → Bytes} {i m s t a t'} (h : ρ.Runs (signedBy enc i m s) t a t') (ha : a) (hi : i ∉ p.C) :
    ρ.Signed t i (enc m) := by
  cases s with
  | none => exact ((Runs.pure h).1 ▸ ha).elim
  | some s =>
    refine h.use (P := fun r => r.1 → ρ.Signed t i (enc m)) ?_ ha
    simp only [service, serveWith, if_neg hi]
    exact fun e => e.2 trivial
/-- Each part of a loop runs from a later state, and its end lies before the end of the loop. -/
theorem Runs.each {n : ℕ} {f : Fin n → Code p π α} {t v t'} (h : ρ.Runs (each n f) t v t') (i : Fin n) :
    ∃ u u', ρ.Le t u ∧ ρ.Runs (f i) u (v i) u' ∧ ρ.Le u' t' := by
  induction n generalizing t with
  | zero => exact i.elim0
  | succ n ih =>
    rw [each_succ] at h
    obtain ⟨a, u, h1, h⟩ := h.bind
    obtain ⟨w, u', h2, h⟩ := h.bind
    obtain ⟨rfl, rfl⟩ := h.pure
    refine i.cases ⟨t, u, .refl ρ t, h1, h2.le⟩ fun i => ?_
    obtain ⟨x, y, e1, e2, e3⟩ := ih h2 i
    exact ⟨x, y, h1.le.trans e1, e2, e3⟩
/-- A property of new signatures that each part of a loop has. -/
theorem Runs.each_signed {n : ℕ} {f : Fin n → Code p π α} {P : Party p → Bytes → Prop}
    (hf : ∀ i u a u', ρ.Runs (f i) u a u' → ∀ j m, ρ.Signed u' j m → ρ.Signed u j m ∨ P j m) {t v t'}
    (h : ρ.Runs (Common.each n f) t v t') (j m) (s : ρ.Signed t' j m) : ρ.Signed t j m ∨ P j m := by
  induction n generalizing t with
  | zero => exact .inl ((Runs.pure h).2 ▸ s)
  | succ n ih =>
    rw [each_succ] at h
    obtain ⟨a, u, h1, h⟩ := h.bind
    obtain ⟨w, u', h2, h⟩ := h.bind
    obtain ⟨rfl, rfl⟩ := h.pure
    rcases ih (fun i => hf i.succ) h2 with e | e
    exacts [hf 0 _ _ _ h1 j m e, .inr e]
end Reader
end Gyre.Records
