import HelpersCores.Statement.Signers
import NunatakCores.Plain.Proof.Many
/-! # Code whose calls the rules allow -/
noncomputable section
namespace HelpersCores
open Classical Function Common Common.KeyOnly
open NunatakCores (Profile Parties Item Plan Vault Block)
open NunatakCores.Plain (Widths Ask Seen Safe Runs Asker truly ruled keeper vault)
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {L : Locks} {α β : Type} (ω : Widths) (Q : ℕ) (g : Bytes → Out) (key : Key)

abbrev noKey {ι : Type} := onCells (L := L) (ι := ι) fun _ => Cell.ideal
/-- Each call of the code is safe, and each result meets `Φ` with the last cells, record and secrets. -/
def Goes (Φ : α → Cells Γ L → Seen p → Vault p → Prop) : Code p Γ L α → Cells Γ L → Seen p → Vault p → Prop
  | .ret a, c, s, V => Φ a c s V
  | .draw _ f, c, s, V => ∀ b, Goes Φ (f b) c s V
  | .ask (.old x) f, c, s, V => Safe ω Q key x s V ∧ ∀ r ∈ (truly ω g key x s V).support, Goes Φ (f (some r.1)) c (s.note x r.1) r.2
  | .ask (.stored π κ) f, c, s, V => (∀ y, π.Names y → s.Takes y) ∧ Goes Φ (f (stored κ key.1.2 (V.items π))) c (s.mark π.Names .shown) V
  | .ask (.lock y) f, c, s, V => ∀ r ∈ (noKey y c).support, Goes Φ (f r.1) r.2 s V
/-- The functionality with no rule, beside the locks with no key. -/
def freeLaw : (y : Need p Γ L) → Cells Γ L × Seen p × Vault p → PMF (y.Reply × Cells Γ L × Seen p × Vault p)
  | .old x, u => (keeper ω g key x u.2).map fun r => (r.1, u.1, r.2)
  | .stored π κ, u => .pure (stored κ key.1.2 (u.2.2.items π), u.1, u.2.1.mark π.Names .shown, u.2.2)
  | .lock y, u => (noKey y u.1).map fun r => (r.1, r.2, u.2)
/-- The relay under the rules. -/
abbrev keptLaw := Common.under (ruled ω Q (truly ω g key)) (relay (p := p) (Γ := Γ) (L := L) key.1.2)

variable {ω Q g key}
theorem mark_mark (s : Seen p) (P P' : Item p → Prop) (h) : (s.mark P h).mark P' h = s.mark (fun y => P y ∨ P' y) h := by
  simp only [Seen.mark, Seen.mk.injEq, true_and, and_true]
  funext y; by_cases a : P y <;> by_cases b : P' y <;> simp [a, b]
theorem law_blocks {n : ℕ} (f : Fin n → Block p) (inj : Injective f) (s : Seen p) (V : Vault p) (h : ∀ b, s.Takes (.block (f b))) :
    lawWith (ruled ω Q (truly ω g key)) (each n fun b => vault (.showBlock (f b))) (s, V) =
      .pure (fun b => some (V.cores (f b)), s.mark (fun y => ∃ b, y = .block (f b)) .shown, V) := by
  induction n generalizing s with
  | zero => exact congrArg PMF.pure (Prod.ext (Subsingleton.elim ..) (by simp [Seen.mark]))
  | succ n ih =>
    have first : ruled ω Q (truly ω g key) (.showBlock (f 0)) (s, V) = .pure (some (V.cores (f 0)), s.mark (· = .block (f 0)) .shown, V) := by
      rw [ruled, if_pos (show s.Allows ω Q (.showBlock (f 0)) from h 0)]; exact PMF.pure_map ..
    have rest := ih (fun b => f b.succ) (inj.comp (Fin.succ_injective n)) (s.mark (· = .block (f 0)) .shown) fun b => by
      have : (s.mark (· = .block (f 0)) .shown).hold (.block (f b.succ)) = s.hold (.block (f b.succ)) :=
        if_neg fun e => Fin.succ_ne_zero b (inj (Item.block.inj e))
      rw [Seen.Takes, this]; exact h _
    rw [each_succ, vault, lawWith_call_seq, first, PMF.pure_bind, lawWith_seq, rest, PMF.pure_bind, mark_mark]
    refine congrArg PMF.pure (Prod.ext (funext fun b => Fin.cases rfl (fun _ => rfl) b) ?_)
    simp only [Fin.exists_fin_succ]
theorem kept_stored {π : Plan p} (κ) (c : Cells Γ L) {s : Seen p} (V : Vault p) (h : ∀ y, π.Names y → s.Takes y) :
    keptLaw ω Q g key (.stored π κ) (c, s, V) = freeLaw ω g key (.stored π κ) (c, s, V) := by
  have first : ruled ω Q (truly ω g key) (.showNonce π.nonce) (s, V) = .pure (some (V.nonces π.nonce), s.mark (· = .nonce π.nonce) .shown, V) := by
    rw [ruled, if_pos (show s.Allows ω Q (.showNonce π.nonce) from h _ (.inl rfl))]; exact PMF.pure_map ..
  have rest := law_blocks (ω := ω) (Q := Q) (g := g) (key := key) π.block (fun b b' e => congrArg Prod.snd e) (s.mark (· = .nonce π.nonce) .shown) V
    fun b => by
      have : (s.mark (· = .nonce π.nonce) .shown).hold (.block (π.block b)) = s.hold (.block (π.block b)) := if_neg nofun
      rw [Seen.Takes, this]; exact h _ (.inr ⟨b, rfl⟩)
  simp only [Common.under, relay, vault, lawWith_call_seq, first, PMF.pure_bind] at rest ⊢
  rw [lawWith_seq, rest, PMF.pure_bind, mark_mark]
  exact PMF.pure_map ..

namespace Goes
variable {Φ : α → Cells Γ L → Seen p → Vault p → Prop}
theorem mono {Φ' : α → Cells Γ L → Seen p → Vault p → Prop} (h' : ∀ a c s V, Φ a c s V → Φ' a c s V) {x : Code p Γ L α} {c s V}
    (h : Goes ω Q g key Φ x c s V) : Goes ω Q g key Φ' x c s V := by
  induction x generalizing c s V with
  | ret a => exact h' _ _ _ _ h
  | draw q f ih => exact fun b => ih b (h b)
  | ask y f ih => cases y with
    | old x => exact ⟨h.1, fun r hr => ih _ (h.2 r hr)⟩
    | stored π κ => exact ⟨h.1, ih _ h.2⟩
    | lock y => exact fun r hr => ih _ (h r hr)
theorem seq_iff {Φ : β → Cells Γ L → Seen p → Vault p → Prop} (x : Code p Γ L α) (f : α → Code p Γ L β) (c s V) :
    Goes ω Q g key Φ (x >>= f) c s V ↔ Goes ω Q g key (fun a c s V => Goes ω Q g key Φ (f a) c s V) x c s V := by
  induction x generalizing c s V with
  | ret a => rfl
  | draw q k ih => exact forall_congr' fun b => ih b c s V
  | ask y k ih => cases y with
    | old x => exact and_congr_right' (forall₂_congr fun r _ => ih _ _ _ _)
    | stored π κ => exact and_congr_right' (ih _ _ _ _)
    | lock y => exact forall₂_congr fun r _ => ih _ _ _ _
theorem map_iff {Φ : β → Cells Γ L → Seen p → Vault p → Prop} (x : Code p Γ L α) (f : α → β) (c s V) :
    Goes ω Q g key Φ (f <$> x) c s V ↔ Goes ω Q g key (fun a c s V => Φ (f a) c s V) x c s V := seq_iff x _ c s V
theorem pure_iff (a : α) (c s V) : Goes ω Q g key Φ (pure a) c s V ↔ Φ a c s V := Iff.rfl
theorem ite_iff (P : Prop) {_ : Decidable P} (a b : Code p Γ L α) (c s V) :
    Goes ω Q g key Φ (if P then a else b) c s V ↔ (P → Goes ω Q g key Φ a c s V) ∧ (¬ P → Goes ω Q g key Φ b c s V) := by
  split_ifs with h <;> simp [h]
theorem of_runs {x : Asker p α} {c s V} (h : Runs ω Q g key (fun a s V => Φ a c s V) x s V) :
    Goes ω Q g key Φ (x.via fun y => need (.old y)) c s V := by
  induction x generalizing s V with
  | ret a => exact h
  | draw q f ih => exact fun b => ih b (h b)
  | ask y f ih => exact ⟨h.1, fun r hr => ih _ (h.2 r hr)⟩
/-- Such code runs beside the functionality with no rule as it runs on the relay under the rules. -/
theorem same {x : Code p Γ L α} {c s V} (h : Goes ω Q g key Φ x c s V) :
    lawWith (freeLaw ω g key) x (c, s, V) = lawWith (keptLaw ω Q g key) x (c, s, V) ∧
    ∀ r ∈ (lawWith (freeLaw ω g key) x (c, s, V)).support, Φ r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  induction x generalizing c s V with
  | ret a => exact ⟨rfl, fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h⟩
  | draw l k ih =>
    refine ⟨congrArg l.bind (funext fun b => (ih b (h b)).1), fun r hr => ?_⟩
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (ih b (h b)).2 r hb
  | ask y k ih =>
    have : freeLaw ω g key y (c, s, V) = keptLaw ω Q g key y (c, s, V) ∧
        ∀ r ∈ (freeLaw ω g key y (c, s, V)).support, Goes ω Q g key Φ (k r.1) r.2.1 r.2.2.1 r.2.2.2 := by
      cases y with
      | old x =>
        have e := (Runs.same (Φ := fun o s' V' => Goes ω Q g key Φ (k o) c s' V') (c := call x) (s := s) (V := V) h)
        simp only [lawWith_call] at e
        refine ⟨by simp only [freeLaw, Common.under, relay, lawWith_map, lawWith_call, e.1, PMF.map_comp, comp_def], fun r hr => ?_⟩
        obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact e.2 u hu
      | stored π κ => exact ⟨(kept_stored κ c V h.1).symm, fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h.2⟩
      | lock y =>
        refine ⟨by simp only [freeLaw, Common.under, relay, lawWith_sample, PMF.map_comp, comp_def], fun r hr => ?_⟩
        obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact h u hu
    simp only [lawWith, ← this.1]
    refine ⟨bind_congr_support _ fun r hr => (ih _ (this.2 r hr)).1, fun r hr => ?_⟩
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (ih _ (this.2 b hb)).2 r hr
end Goes

/-- What holds after code of `NunatakCores/Plain`, if its calls were safe. -/
def After (ω : Widths) (Q : ℕ) (g : Bytes → Out) (key : Key) (Ψ : α → Seen p → Vault p → Prop) : Asker p α → Seen p → Vault p → Prop
  | .ret a, s, V => Ψ a s V
  | .draw _ f, s, V => ∀ b, After ω Q g key Ψ (f b) s V
  | .ask x f, s, V => Safe ω Q key x s V → ∀ r ∈ (truly ω g key x s V).support, After ω Q g key Ψ (f (some r.1)) (s.note x r.1) r.2
theorem After.and {Φ Ψ : α → Seen p → Vault p → Prop} {x : Asker p α} {s V} (h : Runs ω Q g key Φ x s V) (h' : After ω Q g key Ψ x s V) :
    Runs ω Q g key (fun a s V => Φ a s V ∧ Ψ a s V) x s V := by
  induction x generalizing s V with
  | ret a => exact ⟨h, h'⟩
  | draw q f ih => exact fun b => ih b (h b) (h' b)
  | ask y f ih => exact ⟨h.1, fun r hr => ih _ (h.2 r hr) (h' h.1 r hr)⟩
theorem After.ite_iff {Ψ : α → Seen p → Vault p → Prop} (P : Prop) [Decidable P] (a b : Asker p α) (s V) :
    After ω Q g key Ψ (if P then a else b) s V ↔ (P → After ω Q g key Ψ a s V) ∧ (¬ P → After ω Q g key Ψ b s V) := by
  split_ifs with h <;> simp [h]
end HelpersCores
