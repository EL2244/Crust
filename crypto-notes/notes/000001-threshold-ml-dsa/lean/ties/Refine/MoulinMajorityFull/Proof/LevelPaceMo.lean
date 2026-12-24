import Refine.MoulinMajorityFull.Proof.LandedMath
import Refine.MoulinMajorityFull.Proof.LevelPaceRun
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
variable {α β ι : Type} {c c' : ℕ}

def MC (p : Mo α) (c : ℕ) (Q : α → Prop := fun _ => True) : Prop :=
  ∀ n, Law.Spends (fun _ => true) p.run (n + c) fun r m => n ≤ m ∧ ∀ a, r = some a → Q a
theorem MC.mono {p : Mo α} {Q Q' : α → Prop} (h : MC p c Q) (l : c ≤ c') (u : ∀ a, Q a → Q' a := by intros; trivial) :
    MC p c' Q' := fun n => by
  rw [show n + c' = (n + (c' - c)) + c by omega]
  exact (h (n + (c' - c))).imp fun r m e => ⟨by omega, fun a ha => u a (e.2 a ha)⟩
theorem mc_pure {a : α} {Q : α → Prop} (h : Q a) : MC (pure a : Mo α) c Q := fun n => ⟨by omega, fun b e => by
  simp only [Option.some.injEq] at e; exact e ▸ h⟩
theorem mc_failure {Q : α → Prop} : MC (failure : Mo α) c Q := fun n => ⟨by omega, fun _ e => nomatch e⟩
theorem MC.bind {p : Mo α} {f : α → Mo β} {Q : α → Prop} {Q' : β → Prop} (h : MC p c Q) (u : ∀ x, Q x → MC (f x) c' Q') :
    MC (p >>= f) (c + c') Q' := fun n => by
  show Law.Spends _ (p.run.bind fun r => match r with | some a => (f a).run | none => pure none) _ _
  rw [Law.spends_bind, show n + (c + c') = (n + c') + c by omega]
  refine (h (n + c')).imp fun r m e => ?_
  cases r with
  | none => exact ⟨by omega, fun _ e' => nomatch e'⟩
  | some a =>
    have v := u a (e.2 a rfl) (m - c')
    rw [show m - c' + c' = m by omega] at v
    exact v.imp fun _ _ e' => ⟨by omega, e'.2⟩
theorem MC.next {p : Mo α} {f : α → Mo β} {Q' : β → Prop} {e : ℕ} (h : MC p c) (u : ∀ x, MC (f x) c' Q')
    (l : c + c' ≤ e := by omega) : MC (p >>= f) e Q' := (h.bind fun x _ => u x).mono l
theorem MC.map {p : Mo α} (g : α → β) (h : MC p c) : MC (g <$> p) c := by
  rw [← bind_pure_comp]; exact h.next (c' := 0) fun _ => mc_pure trivial
theorem MC.map_all {p : Mo α} (g : α → β) {Q : β → Prop} (h : MC p c) (hq : ∀ a, Q (g a)) : MC (g <$> p) c Q := by
  rw [← bind_pure_comp]; exact (h.next (c' := 0) fun a => mc_pure (hq a))
theorem MC.map_all' {p : Mo α} (g : α → β) {Q : α → Prop} {Q' : β → Prop} (h : MC p c Q) (hq : ∀ a, Q a → Q' (g a)) :
    MC (g <$> p) c Q' := by
  rw [← bind_pure_comp]; exact (h.bind (c' := 0) fun a e => mc_pure (hq a e)).mono (by omega) (fun _ e => e)
theorem mc_ite {q : Prop} [Decidable q] {p p' : Mo α} {Q : α → Prop} (h : MC p c Q) (u : MC p' c Q) :
    MC (if q then p else p') c Q := by split_ifs <;> assumption
theorem mc_lift {p : Orc α} (h : Law.Calls (fun _ => true) p c) : MC (OptionT.lift p) c := fun n => by
  show Law.Spends _ (p.bind fun a => pure (some a)) _ _
  rw [Law.spends_bind]
  exact Law.spends_of_calls h (by omega) fun a m hm => ⟨by omega, fun _ _ => trivial⟩
theorem mc_onTape {p : Prg α} {t : ℕ} {P : α → ℕ → ℕ → Prop} (h : PS t c p P) (tape : List Got) (ht : tape.length ≤ t) :
    MC (onTape p tape) c :=
  mc_lift (onLine_calls h _ (by simp only [List.length_map]; exact ht))
theorem mc_compute {p : Prg α} (h : Cost p c) : MC (compute p) c := by
  unfold compute
  refine (mc_onTape (h 0 0) [] le_rfl).next (c' := 0) (fun r => ?_) (by omega)
  split
  · exact mc_pure trivial
  · exact mc_failure
theorem mc_filterM {g : ι → Mo Bool} (h : ∀ x, MC (g x) c) (l : List ι) {m : ℕ} (hl : l.length ≤ m) :
    MC (l.filterM g) (m * c) := by
  have all (acc : List ι) : MC (List.filterAuxM g l acc) (l.length * c) := by
    clear hl
    induction l generalizing acc with
    | nil => exact mc_pure trivial
    | cons x l ih => rw [List.filterAuxM]; exact (h x).next (fun _ => ih _) (by simp [Nat.succ_mul, Nat.add_comm])
  unfold List.filterM
  exact (all _).next (c' := 0) (fun _ => mc_pure trivial) (Nat.mul_le_mul_right _ hl)
theorem mc_forIn {γ : Type} {g : ι → γ → Mo (ForInStep γ)} (h : ∀ x b, MC (g x b) c) (l : List ι) (b : γ) {m : ℕ}
    (hl : l.length ≤ m) : MC (forIn l b g) (m * c) := by
  refine MC.mono (Q := fun _ => True) (c := l.length * c) ?_ (Nat.mul_le_mul_right _ hl); clear hl
  induction l generalizing b with
  | nil => exact mc_pure trivial
  | cons x l ih =>
    rw [List.forIn_cons]
    refine (h x b).next (c' := l.length * c) (fun r => ?_) (by simp [Nat.succ_mul, Nat.add_comm])
    cases r
    exacts [mc_pure trivial, ih _]
theorem mc_foldlM_inv {γ : Type} {g : γ → ι → Mo γ} {J : γ → Prop} (h : ∀ b x, J b → MC (g b x) c J) (l : List ι) (b : γ)
    (hb : J b) {m : ℕ} (hl : l.length ≤ m) : MC (l.foldlM g b) (m * c) J := by
  refine MC.mono (c := l.length * c) ?_ (Nat.mul_le_mul_right _ hl); clear hl
  induction l generalizing b with
  | nil => exact mc_pure hb
  | cons x l ih =>
    rw [List.foldlM_cons]
    exact ((h b x hb).bind fun b' hb' => ih b' hb').mono (by simp [Nat.succ_mul, Nat.add_comm])
theorem mc_onTape' {p : Prg α} {t : ℕ} {P : α → ℕ → ℕ → Prop} (h : PS t c p P) (tape : List Got) (ht : tape.length ≤ t) :
    MC (onTape p tape) c fun r => ∀ a, r.1 = .ok (.ok a) → ∃ t' n', P a t' n' := fun n => by
  show Law.Spends _ ((onLine p.run _).bind fun a => pure (some a)) _ _
  rw [Law.spends_bind, Nat.add_comm n c]
  refine ((onLine_spends h _ ?_).add n).imp fun r m e => ?_
  · simpa using ht
  · obtain ⟨j, hj, rfl⟩ := e
    refine ⟨by omega, fun b hb a ha => ?_⟩
    cases hb
    obtain ⟨t', n', hP⟩ := hj _ ha
    exact ⟨t', n', hP⟩
end Refine.MoulinMajorityFull.Level
