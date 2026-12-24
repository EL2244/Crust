import Gyre.Records.Late.Statement.Claims
import Gyre.Late.Proof.ChainCount
import Gyre.Keyed.Quantum.Proof.Count
/-! # Calls in one move of the late game, and the attempts that the forger starts -/
noncomputable section
namespace Gyre.Records.Late.Load
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Suite gyre Within)
open Gyre.Engine.Luck (calls_mapM_le calls_foldlM_le)
variable {p : Setup} {κ : Kinds p} {Q σ α : Type} {R : Q → Type} (F : Format κ) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

/-- A move of parts names no group from place `B` on. -/
def Brief (B : ℕ) (mv : Move κ) : Prop := ∀ n g, mv = .parts n g → ∀ i, B ≤ i → g i = none
def whole (p : Setup) (B : ℕ) : ℕ := B * (p.N + 1) + 5 * p.N + 3
theorem calls_range {o : Q → Bool} {f : ℕ → Prog Q R α} {B k : ℕ} (h : ∀ i, (f i).Calls o k) (h' : ∀ i, B ≤ i → (f i).Calls o 0) (n : ℕ) :
    ((List.range n).mapM f).Calls o (B * k) := by
  suffices ((List.range n).mapM f).Calls o (min n B * k) from this.mono (Nat.mul_le_mul_right _ (min_le_right _ _))
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [List.range_succ, List.mapM_append]
    by_cases e : B ≤ n
    · exact ih.bind_le (b := 0) (fun _ => ((calls_mapM_le _ (l := [⟨n, e⟩]) (k := 0) (fun i : {i // B ≤ i} => h' i.1 i.2)).bind (b := 0) fun _ => trivial))
        (by rw [min_eq_right e, min_eq_right (by omega)]; omega)
    · exact ih.bind_le (b := k) (fun _ => ((calls_mapM_le _ h [n]).bind_le (b := 0) (fun _ => trivial) (by simp)))
        (by rw [min_eq_left (by omega), min_eq_left (by omega), Nat.succ_mul])
theorem hash_one (a : Datum κ) : (hash a : Act κ Q R _).Calls Sum.isRight 1 := .call _
theorem look_one (a : In κ) : (look a : Act κ Q R _).Calls Sum.isRight 1 := .call _
theorem step_whole {B : ℕ} (hook : Hook κ Q R σ) (ω n x sid M mv s z) (hB : Brief B mv) :
    (step F Γ H E hook ω n x sid M mv s z).Calls Sum.isRight (whole p B) := by
  have up {β : Type} (c : Prog Q R β) : (c.via fun a => call (R := Two R (Two (fun _ : Datum κ => κ.Digest) (In.Out (κ := κ)))) (.inl a)).Calls Sum.isRight 0 :=
    Prog.Calls.via (k := 0) (m := 0) (o := fun _ => false) (fun a => Prog.Calls.call_zero (x := Sum.inl a) rfl _) (.none c 0)
  have one : 1 ≤ whole p B := by unfold whole; omega
  unfold step
  dsimp only
  generalize place Γ H E s x = c
  split
  · trivial
  · trivial
  · refine .ite trivial (Prog.Calls.bind_le (a := p.N * 5) (b := 1) (.each fun i => ?_) (fun _ => .ite (.map (hash_one _)) trivial) (by unfold whole; omega))
    refine Gyre.Keyed.Typed.Lifted.Busy.elim _ fun _ => .ite (Gyre.Keyed.Typed.Lifted.Busy.elim _ fun _ => ?_) trivial
    exact (hash_one _).bind fun _ => (look_one _).bind fun _ => (look_one _).bind fun _ => (hash_one _).bind fun _ => (look_one _).bind fun _ => .pure _ 0
  · split
    · split
      · split
        · refine .map (.mono (calls_range (B := B) (k := p.N + 1) (fun i => ?_) (fun i hi => ?_) _) (by unfold whole; omega))
          · split
            · refine .ite ((hash_one _).bind_le (b := p.N) (fun _ => ?_) (by omega)) trivial
              refine (calls_foldlM_le (k := 1) _ (fun _ _ => .map (look_one _)) _ _).mono ?_
              rw [mul_one, length_toList]; exact (card_le_univ _).trans (by simp)
            · trivial
          · rw [hB _ _ rfl i hi]; trivial
        · trivial
      · exact .ite (.map (.map ((hash_one _).mono one))) trivial
      · exact (look_one _).bind_le (b := 1) (fun _ => .map (.map (hash_one _))) (by unfold whole; omega)
      · trivial
      · exact .ite (.map (.map ((hash_one _).mono one))) trivial
      · exact .map (.map ((hash_one _).mono one))
      · exact (up _).bind_le (b := 1) (fun _ => (hash_one _).bind_le (b := 0) (fun _ => trivial) le_rfl) (by omega)
      · split
        · exact (hash_one _).bind_le (b := 1) (fun _ => (Prog.Calls.map (hash_one _)).bind_le (b := 0) (fun _ => trivial) le_rfl) (by unfold whole; omega)
        · exact (up _).bind_le (b := 2) (fun _ => (hash_one _).bind_le (b := 1) (fun _ =>
            (Prog.Calls.map (hash_one _)).bind_le (b := 0) (fun _ => trivial) le_rfl) le_rfl) (by unfold whole; omega)
      · refine Prog.Calls.bind_le (a := p.N * 1) (b := 2) (.each fun _ => hash_one _) (fun _ => .ite trivial ?_) (by unfold whole; omega)
        refine (Prog.Calls.map (hash_one _)).bind_le (b := 1) (fun _ => ?_) le_rfl
        split
        · exact (hash_one _).bind_le (b := 0) (fun _ => trivial) le_rfl
        · trivial
      · trivial
    · trivial
theorem answer_whole {B c : ℕ} (hc : 1 ≤ c) (hF : ∀ a, (F.code a).Calls (fun _ => true) c) (hook : Hook κ Q R σ) (ω mv s) (hB : Brief B mv) :
    (answer F Γ H E hook ω (.inr mv) s).Calls Sum.isRight (c * whole p B) := by
  refine .map (Prog.Calls.serve (o := Sum.isRight) (k := c) ?_ ?_ _)
  · rintro (a | a | y) l
    · exact .map (.call_zero rfl _)
    · exact .map (by simpa using Prog.Calls.via (o' := Sum.isRight) (k := 1) (fun _ => .call_one _) (hF a))
    · exact .map ((Prog.Calls.call_one _).mono (by simpa using hc))
  · unfold drive
    split
    · trivial
    · split
      swap; · trivial
      split
      swap; · trivial
      exact .map (.map ((hash_one _).mono (by unfold whole; omega)))
    · exact .ite ((hash_one _).bind_le (fun _ => (hash_one _).bind fun _ => (look_one _).bind fun _ => .pure _ 0) (by unfold whole; omega)) trivial
    · generalize Face.batch _ = M
      cases M
      exacts [trivial, step_whole (hB := hB) ..]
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
    refine Gyre.Keyed.Typed.Lifted.Busy.elim _ fun _ => .ite (Gyre.Keyed.Typed.Lifted.Busy.elim _ fun _ => ?_) trivial
    exact (hash_left _).bind (b := 0) fun _ => (look_left _).bind (b := 0) fun _ => (look_left _).bind (b := 0) fun _ =>
      (hash_left _).bind (b := 0) fun _ => (look_left _).bind (b := 0) fun _ => trivial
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
    swap; · exact hz
    split
    swap; · exact hz
    exact still (.map (hash_left _)) fun _ => hz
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
/-- The planted hook makes at most `N` calls. -/
theorem starts_any {Z : Type} {R' : Empty ⊕ Z → Type} (ask : List Fq × Bytes → Prog (Empty ⊕ Z) R' (List (List Fq)))
    (one : ∀ x m, 1 ≤ m → Within (fun _ => true) (ask x) m fun _ n => n + 1 = m) (𝒜 : Adversary κ) (N g : ℕ) (rho t) :
    (play F Γ H E (planted Γ H E g N rho t ask) ([], 0) 𝒜).Calls Sum.isRight N := by
  refine Gyre.Late.Chain.calls_right (play_calls F Γ H E (I := fun z m => N ≤ z.2 + m) (fun l s x sid V note v z m hz => ?_) 𝒜 (by simp))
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
    refine (Gyre.Late.Chain.within_attempts _ one note h').bind fun a n hn => ?_
    show N ≤ z.2 + note.length + n
    omega
theorem starts (𝒜 : Adversary κ) (N g : ℕ) : Online.Starts (.plain H E) (toOnline F H E g N 𝒜) N := fun _ =>
  Prog.Calls.map (starts_any F gyre H E _ (fun _ m hm => by exact ⟨hm, fun _ => show m - 1 + 1 = m by omega⟩) 𝒜 N g _ _)
end Gyre.Records.Late.Load
