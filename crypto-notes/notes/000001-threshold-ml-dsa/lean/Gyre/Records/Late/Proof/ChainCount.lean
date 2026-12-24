import Gyre.Records.Late.Statement.Claims
import Gyre.Engine.Proof.LuckCount
import Gyre.Engine.Proof.Core
/-! # Counts of calls in the late game -/
noncomputable section
namespace Gyre.Records.Late.Chain
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Engine (Within)
open Gyre.Engine.Luck (calls_foldlM_le calls_mapM_le)
variable {p : Setup} {κ : Kinds p} {Q σ α : Type} {R : Q → Type} (F : Format κ) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

/-- Challenges, and with `b` also data and hashed keys. -/
def mark (b : Bool) : Q ⊕ Datum κ ⊕ In κ → Bool
  | .inr (.inl _) | .inr (.inr (.kappa ..)) | .inr (.inr (.hash _)) => b | .inr (.inr (.challenge _)) => true | _ => false
def most (κ : Kinds p) (b : Bool) : ℕ := b.toNat * (Fintype.card κ.Slot + 3 * p.N + 3) + p.N + 1
variable (b : Bool)
theorem hash_calls (a : Datum κ) : (hash a : Act κ Q R _).Calls (mark b) b.toNat := .call _
theorem points_calls (ω s x sid M i k w) : (points ω s x sid M i k w : Act κ Q R _).Calls (mark b) (3 * b.toNat + 1) := by
  unfold points
  refine .ite ?_ trivial
  cases w with
  | none => trivial
  | some w =>
    exact (hash_calls b _).bind_le (b := 2 * b.toNat + 1) (fun _ => (Prog.Calls.call _).bind_le (b := b.toNat + 1) (fun _ =>
      (Prog.Calls.call _).bind_le (b := b.toNat + 1) (fun _ => (hash_calls b _).bind_le (b := 1) (fun _ =>
        (Prog.Calls.call _).bind_le (b := 0) (fun _ => trivial) le_rfl) le_rfl) (by simp [mark])) (by simp [mark]; omega)) (by omega)
theorem step_calls (hook : Hook κ Q R σ) (ω n x sid M mv s z) : (step F Γ H E hook ω n x sid M mv s z).Calls (mark b) (most κ b) := by
  have one : b.toNat ≤ most κ b := by unfold most; cases b <;> simp
  have up {β : Type} (c : Prog Q R β) : (c.via fun a => call (R := Two R (Two (fun _ => κ.Digest) (In.Out (κ := κ)))) (.inl a)).Calls (mark b) 0 :=
    Prog.Calls.via (k := 0) (m := 0) (o := fun _ => false) (fun a => Prog.Calls.call_zero (x := Sum.inl a) rfl _) (.none c 0)
  unfold step
  dsimp only
  generalize place Γ H E s x = c
  split
  · trivial
  · trivial
  · refine .ite trivial (Prog.Calls.bind_le (a := p.N * (3 * b.toNat + 1)) (b := b.toNat) (.each fun i => ?_)
      (fun _ => .ite (.map (hash_calls b _)) trivial) (by unfold most; cases b <;> (simp; try omega)))
    generalize Option.filter _ _ = o
    cases o
    exacts [trivial, points_calls b ..]
  · split
    · split
      · split
        · rename_i h
          refine .map (.mono (calls_mapM_le (k := b.toNat) _ (fun i => ?_) _) ?_)
          · split
            · refine .ite ((hash_calls b _).bind_le (b := 0) (fun _ => ?_) le_rfl) trivial
              exact (calls_foldlM_le (k := 0) _ (fun _ _ => .map (.call _)) _ _).mono (by simp)
            · trivial
          · have := card_le_card_of_injOn (s := range _) (t := univ) _ (fun _ _ => mem_univ _) (by simpa using h.2)
            rw [card_range, card_univ] at this
            unfold most; cases b <;> (simp; try omega)
        · trivial
      · exact .ite (.map (.map ((hash_calls b _).mono one))) trivial
      · exact (Prog.Calls.call _).bind_le (b := b.toNat) (fun _ => .map (.map (hash_calls b _))) (by unfold most; cases b <;> (simp [mark]; try omega))
      · trivial
      · exact .ite (.map (.map ((hash_calls b _).mono one))) trivial
      · exact .map (.map ((hash_calls b _).mono one))
      · exact (up _).bind_le (b := b.toNat) (fun _ => (hash_calls b _).bind_le (b := 0) (fun _ => trivial) le_rfl) (by omega)
      · split
        · exact (hash_calls b _).bind_le (b := b.toNat) (fun _ => (Prog.Calls.map (hash_calls b _)).bind_le (b := 0) (fun _ => trivial) le_rfl)
            (by unfold most; cases b <;> (simp; try omega))
        · exact (up _).bind_le (b := b.toNat + b.toNat) (fun _ => (hash_calls b _).bind_le (b := b.toNat) (fun _ =>
            (Prog.Calls.map (hash_calls b _)).bind_le (b := 0) (fun _ => trivial) le_rfl) le_rfl) (by unfold most; cases b <;> (simp; try omega))
      · refine Prog.Calls.bind_le (a := p.N * b.toNat) (b := b.toNat + b.toNat) (.each fun _ => hash_calls b _) (fun _ => .ite trivial ?_)
          (by unfold most; cases b <;> simp)
        refine (Prog.Calls.map (hash_calls b _)).bind_le (b := b.toNat) (fun _ => ?_) le_rfl
        split
        · exact (hash_calls b _).bind_le (b := 0) (fun _ => trivial) le_rfl
        · trivial
      · trivial
    · trivial
theorem drive_calls (hook : Hook κ Q R σ) (ω mv s z) : (drive F Γ H E hook ω mv s z).Calls (mark b) (most κ b) := by
  unfold drive
  split
  · trivial
  · split
    · split
      · exact .map (.map ((hash_calls b _).mono (by unfold most; cases b <;> simp)))
      · trivial
    · trivial
  · exact .ite ((hash_calls b _).bind_le (b := b.toNat + 1) (fun _ => (hash_calls b _).bind_le (b := 1) (fun _ =>
      (Prog.Calls.call _).bind_le (b := 0) (fun _ => trivial) le_rfl) le_rfl) (by unfold most; cases b <;> (simp; try omega))) trivial
  · rename_i x _ _ _
    generalize Face.batch _ = M
    cases M
    exacts [trivial, step_calls ..]
  · trivial

/-! ## The calls of the hook -/
section Hook
variable {I : σ → ℕ → Prop} {hook : Hook κ Q R σ}
abbrev left : Q ⊕ Datum κ ⊕ In κ → Bool := Sum.isLeft
theorem still {β γ : Type} {c : Act κ Q R β} (h : c.Calls left 0) {m : ℕ} {f : β → Act κ Q R γ} {P} (hf : ∀ a, Within left (f a) m P) :
    Within left (c >>= f) m P := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact fun a => ih a (h a)
  | ask x k ih =>
    have : left x = false := by simpa using h.1
    refine ⟨by simp [this], fun r => ?_⟩
    rw [this]; exact ih r (by simpa [this] using h.2 r)
theorem hash_left (a : Datum κ) : (hash a : Act κ Q R _).Calls left 0 := .call _
theorem look_left (a : In κ) : (look a : Act κ Q R _).Calls left 0 := .call _
theorem points_left (ω s x sid M i k w) : (points ω s x sid M i k w : Act κ Q R _).Calls left 0 := by
  unfold points
  refine .ite ?_ trivial
  cases w with
  | none => trivial
  | some w => exact (hash_left _).bind (b := 0) fun _ => (look_left _).bind (b := 0) fun _ => (look_left _).bind (b := 0) fun _ =>
      (hash_left _).bind (b := 0) fun _ => (look_left _).bind (b := 0) fun _ => trivial
theorem within_ite {β : Type} {a : Prop} [Decidable a] {c c' : Act κ Q R β} {m P} (h : Within left c m P) (h' : Within left c' m P) :
    Within left (if a then c else c') m P := by split <;> assumption
variable (hh : ∀ l s x sid V note v z m, I z m → Within (fun _ => true) (hook l s x sid V note v z) m fun y n => I y.2 n)
include hh
theorem step_within (ω n x sid M mv s) {z m} (hz : I z m) : Within left (step F Γ H E hook ω n x sid M mv s z) m fun y n => I y.2.2 n := by
  unfold step
  dsimp only
  generalize place Γ H E s x = c
  split
  · exact hz
  · split <;> exact hz
  · refine within_ite hz (still ((Prog.Calls.each (a := 0) fun i => ?_).mono (by simp)) fun _ => within_ite (still (hash_left _) fun _ => hz) hz)
    generalize Option.filter _ _ = o
    cases o
    exacts [trivial, points_left ..]
  · split
    · split
      · refine within_ite (still ((calls_mapM_le (k := 0) _ (fun i => ?_) _).mono (by simp)) fun _ => hz) hz
        split
        · exact .ite ((hash_left _).bind (b := 0) fun _ => (calls_foldlM_le (k := 0) _ (fun _ _ => .map (look_left _)) _ _).mono (by simp)) trivial
        · trivial
      · exact within_ite (still (.map (hash_left _)) fun _ => hz) hz
      · exact still (look_left _) fun _ => still (.map (hash_left _)) fun _ => hz
      · exact hz
      · exact within_ite (still (.map (hash_left _)) fun _ => hz) hz
      · exact still (.map (hash_left _)) fun _ => hz
      · exact (hh _ _ _ _ _ _ _ _ _ hz).up.bind fun _ _ h => still (hash_left _) fun _ => h
      · split
        · exact still (hash_left _) fun _ => still (.map (hash_left _)) fun _ => hz
        · exact (hh _ _ _ _ _ _ _ _ _ hz).up.bind fun _ _ h => still (hash_left _) fun _ => still (.map (hash_left _)) fun _ => h
      · refine still ((Prog.Calls.each (a := 0) fun i => hash_left _).mono (by simp)) fun _ => within_ite hz (still (.map (hash_left _)) fun _ => ?_)
        split
        · exact still (hash_left _) fun _ => hz
        · exact hz
      · exact hz
    · exact hz
theorem drive_within (ω mv s) {z m} (hz : I z m) : Within left (drive F Γ H E hook ω mv s z) m fun y n => I y.2.2 n := by
  unfold drive
  split
  · exact hz
  · split
    · split
      · exact still (.map (hash_left _)) fun _ => hz
      · exact hz
    · exact hz
  · exact within_ite (still (hash_left _) fun _ => still (hash_left _) fun _ => still (look_left _) fun _ => hz) hz
  · generalize Face.batch _ = M
    cases M
    exacts [hz, step_within F Γ H E hh _ _ _ _ _ _ _ hz]
  · exact hz
omit hh in
theorem within_resolve {β : Type} {c : Act κ Q R β} {m P} (h : Within left c m P) (l) :
    Within Sum.isLeft (c.serve (resolve F) l) m fun y n => P y.1 n := by
  induction c generalizing m l with
  | ret a => exact h
  | draw _ k ih => exact fun a => ih a (h a) l
  | ask x k ih =>
    rcases x with a | a | y
    · exact ⟨h.1, fun r => ih r (h.2 r) _⟩
    · rw [Prog.ask_eq, serve_seq, serve_call, resolve, bind_map_left]
      generalize F.code a = u
      induction u with
      | ret d => exact ih d (h.2 d) _
      | draw _ _ ih' => exact ih'
      | ask n _ ih' => exact ⟨Nat.zero_le _, ih'⟩
    · exact ⟨Nat.zero_le _, fun r => ih r (h.2 r) _⟩
theorem play_calls (𝒜 : Adversary κ) {z m} (hz : I z m) : (play F Γ H E hook z 𝒜).Calls (fun _ => true) m := by
  intro ω
  have all (c : Adversary κ) (s : State κ × σ) (m) (hs : I s.2 m) : (c.serve (answer F Γ H E hook ω) s).Calls Sum.isLeft m := by
    suffices Within Sum.isLeft (c.serve (answer F Γ H E hook ω) s) m fun _ _ => True from this.calls
    induction c generalizing s m with
    | ret a => trivial
    | draw l k ih => exact fun a => ih a s m hs
    | ask x k ih =>
      refine Within.bind (P := fun y n => I y.2.2 n) ?_ fun y n hy => ih y.1 y.2 n hy
      unfold answer
      split
      · split
        exacts [⟨Nat.zero_le _, fun _ => hs⟩, hs]
      · exact ⟨Nat.zero_le _, fun _ => hs⟩
      · exact (within_resolve F (drive_within F Γ H E hh _ _ _ hs) _).bind fun _ _ h => h
  refine Prog.Calls.map (Prog.Calls.map ?_)
  rw [← one_mul m]
  refine Prog.Calls.serve (o' := fun _ => true) (k := 1) (fun x T => ?_) (all 𝒜 _ m hz) _
  rcases x with x | a
  · exact (Prog.Calls.call _).map
  · simp only [keeps]
    cases T a
    · exact (Prog.Calls.sample _ _).map
    · trivial
end Hook
theorem calls_right {β : Type} {Z : Type} {R' : Empty ⊕ Z → Type} {c : Prog (Empty ⊕ Z) R' β} {m} (h : c.Calls (fun _ => true) m) :
    c.Calls Sum.isRight m := h.of_le fun _ _ => rfl
theorem within_attempts {X Y : Type} (f : X → Prog Q R Y) (hf : ∀ x m, 1 ≤ m → Within (fun _ => true) (f x) m fun _ n => n + 1 = m)
    (l : List X) {m : ℕ} (h : l.length ≤ m) : Within (fun _ => true) (l.mapM f) m fun _ n => n + l.length = m := by
  induction l generalizing m with
  | nil => exact rfl
  | cons x l ih =>
    simp only [List.mapM_cons, List.length_cons] at h ⊢
    refine (hf x m (by omega)).bind fun _ n hn => (ih (m := n) (by omega)).bind fun a k hk => ?_
    show k + (l.length + 1) = m
    omega
theorem starts_any {Z : Type} {R' : Empty ⊕ Z → Type} (Γ : Suite) (ask : List Fq × Bytes → Prog (Empty ⊕ Z) R' (List (List Fq)))
    (one : ∀ x m, 1 ≤ m → Within (fun _ => true) (ask x) m fun _ n => n + 1 = m) (𝒜 : Adversary κ) (N g : ℕ) (rho t) :
    (play F Γ H E (planted Γ H E g N rho t ask) ([], 0) 𝒜).Calls Sum.isRight N := by
  refine (calls_right (play_calls F Γ H E (I := fun z m => N ≤ z.2 + m) (fun l s x sid V note v z m hz => ?_) 𝒜 (by simp)))
  unfold planted
  split
  · exact hz
  split
  · exact hz
  · exact hz
  split
  · exact hz
  split
  · exact hz
  · rename_i h
    have h' : note.length ≤ m := by have := not_lt.1 fun x => h (.inr (.inr x)); omega
    rw [bind_map_left]
    refine (within_attempts _ one note h').bind fun a n hn => ?_
    show N ≤ z.2 + note.length + n
    omega
theorem starts (𝒜 : Adversary κ) (N g : ℕ) : Online.Starts (.plain H E) (toOnline F H E g N 𝒜) N := fun _ =>
  Prog.Calls.map (starts_any F H E gyre _ (fun _ m hm => by exact ⟨hm, fun _ => show m - 1 + 1 = m by omega⟩) 𝒜 N g _ _)
end Gyre.Records.Late.Chain
