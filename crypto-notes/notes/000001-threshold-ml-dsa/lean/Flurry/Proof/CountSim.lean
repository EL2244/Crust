import Flurry.Proof.Base
import Common.Prog
import Common.Oracle
import Common.Basic
import Common.MLDSA
import Common.Hardness
import Common.Dist
/-! # How often the simulator calls the oracles below its own

o marks calls below. The simulator's own oracles are not marked, so only the parts of Core make marked calls. -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
variable {G : Setting} {Q Z σ α β : Type} {R : Q → Type} {V : Z → Type}
namespace Count

theorem bind0 {o : Q → Bool} {p : Act σ R α} {f : α → Act σ R β} {n : ℕ} (hp : ACalls o p 0) (hf : ∀ x, ACalls o (f x) n) :
    ACalls o (p >>= f) n := (hp.bind hf).mono (Nat.zero_add n).le
theorem bindLast {o : Q → Bool} {p : Act σ R α} {f : α → Act σ R β} {n : ℕ} (hp : ACalls o p n)
    (hf : ∀ x, ACalls o (f x) 0) : ACalls o (p >>= f) n := hp.bind hf
theorem each0 {o : Q → Bool} {n : ℕ} {f : Fin n → Act σ R α} (h : ∀ i, ACalls o (f i) 0) : ACalls o (each n f) 0 :=
  ACalls.each h
variable (o : Z → Bool)
/-- The marks of o, which leave the simulator's own oracles out. -/
abbrev below (G : Setting) : Z ⊕ Own G → Bool := Sum.elim o fun _ => false
theorem own_law (x : Own G) : Law.Calls (below o G) (own (V := V) x) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem own_calls (x : Own G) : ACalls (σ := σ) (below o G) (up (own (V := V) x)) 0 := .up (own_law o x)
theorem byPair_calls (m : Mem G) (i j x) : ACalls (σ := σ) (below o G) (byPair (V := V) m i j x) 0 := by
  refine .up ?_
  split_ifs <;> exact own_law o _
theorem turnsOf_calls (k : Key G) : ACalls (σ := σ) (below o G) (turnsOf (V := V) k) 0 := (own_calls o _).map _
theorem spinsOf_calls (ct : Request G) : ACalls (σ := σ) (below o G) (spinsOf (V := V) ct) 0 := (own_calls o _).map _
theorem baseOf_calls (m : Mem G) (k g sum) : ACalls (σ := σ) (below o G) (baseOf (V := V) m k g sum) 0 :=
  bind0 (each0 fun _ => .ite _ (byPair_calls o _ _ _ _) (.pure _)) fun _ => .pure _
theorem padsOf_calls (k : Key G) (ct) : ACalls (below o G) (padsOf (V := V) k ct) 0 :=
  each0 fun _ => .ite _ (own_calls o _) (bind0 .get fun _ => .pure _)
theorem readH_calls (x : GIn G) (K : Kept G) : Law.Calls (below o G) (readG (V := V) x K) 0 := by
  cases x with
  | commit st sd =>
    show Law.Calls _ ((K.cells (st, sd)).elim _ _) 0
    cases K.cells (st, sd)
    · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    · trivial
  | _ => exact own_law o _
theorem readF_calls {o : Q → Bool} {f : Bytes → Prog Q R Out} {n : ℕ} (h : ∀ y, Law.Calls o (f y) n) (y : Bytes) (K : Kept G) :
    Law.Calls o (readH f y K) n := by
  unfold readH
  cases K.set y
  · exact h y
  · trivial

/-- The counts of a code's parts: a for a call of H, k at Open, r at Reveal and none elsewhere. -/
structure Parts (o : Q → Bool) (c : Code G σ R) (a k r : ℕ) : Prop where
  h : ∀ x s, Law.Calls o (c.g x s) 0
  f : ∀ y s, Law.Calls o (c.h y s) a
  offer : ∀ m grp i, ACalls o (c.offer m grp i) 0
  «open» : ∀ m n y, ACalls o (c.open m n y) k
  keep : ∀ m κ y e g s, ACalls o (c.keep m κ y e g s) 0
  enter : ∀ m κ y e g s v, ACalls o (c.enter m κ y e g s v) 0
  commit : ∀ m y, ACalls o (c.commit m y) 0
  reveal : ∀ m τ y b ct, ACalls o (c.reveal m τ y b ct) r
  answer : ∀ m τ y b ct g e β, ACalls o (c.answer m τ y b ct g e β) 0
  give : ∀ m y j x, ACalls o (c.give m y j x) 0
  take : ∀ m y j x tag, ACalls o (c.take m y j x tag) 0
theorem Parts.guard {o : Q → Bool} {c : Code G σ R} {a k r : ℕ} (h : Parts o c a k r) : Parts o (guard c) a k r :=
  { h with
    «open» := fun m n y => bind0 (.test _) fun _ => h.open m n y
    enter := fun m κ y e g s v => bind0 (.test _) fun _ => bind0 (h.enter m κ y e g s v) fun _ =>
      bind0 (.test _) fun _ => .pure _
    reveal := fun m τ y b ct => bind0 (.test _) fun _ => h.reveal m τ y b ct
    take := fun m y j x tag => bind0 (h.take m y j x tag) fun _ => .pure _ }
theorem sim_parts (A : Mat) (core : Core G V) {a k r l : ℕ} (hf : ∀ y, Law.Calls (below o G) (core.h y) a)
    (hk : ∀ t K, Law.Calls (below o G) (core.key t K) k) (he : ∀ i K, Law.Calls (below o G) (core.early i K) r)
    (hl : ∀ τ i c K, Law.Calls (below o G) (core.last τ i c K) l) (hr : a + l ≤ r) : Parts (below o G) (sim A core) a k r where
  h := readH_calls o
  f := readF_calls hf
  offer _ _ _ :=
    bind0 (.sample _) fun _ => bind0 (each0 fun _ => .ite _ (byPair_calls o _ _ _ _) (.sample _)) fun _ =>
      bind0 (.modify _) fun _ => .pure _
  «open» _ _ _ :=
    bind0 (.sample _) fun _ => .ite _ (bind0 (turnsOf_calls o _) fun _ => bind0 .get fun _ =>
      bind0 (each0 fun _ => .ite _ (own_calls o _) (.pure _)) fun _ => bindLast (.act (hk _)) fun _ =>
      bind0 (.modify _) fun _ => .pure _) (.mono (bind0 (.sample _) fun _ => bind0 (.modify _) fun _ => .pure _) (Nat.zero_le _))
  keep _ _ _ _ _ _ := bind0 (baseOf_calls o _ _ _ _) fun _ => bind0 (.modify _) fun _ => byPair_calls o _ _ _ _
  enter _ _ _ _ _ _ _ :=
    bind0 (baseOf_calls o _ _ _ _) fun _ => bind0 .get fun _ => bind0 (byPair_calls o _ _ _ _) fun _ =>
      bind0 (.test _) fun _ => bind0 (.modify _) fun _ => .sample _
  commit _ _ := bind0 (.sample _) fun _ => bind0 (.modify _) fun _ => .pure _
  reveal _ _ _ _ _ :=
    bind0 (.sample _) fun _ => bind0 (spinsOf_calls o _) fun _ => .ite _ (.mono (bind0 (.test _) fun _ =>
      bind0 .get fun _ => bind0 (.need _) fun _ => bind0 (padsOf_calls o _ _) fun _ => bind0 (.sample _) fun _ =>
      bind0 .get fun _ => (ACalls.up (readF_calls hf _ _)).bind fun _ => bindLast (.act (hl _ _ _)) fun _ =>
      bind0 (.modify _) fun _ => bind0 (.need _) fun _ => bind0 (.modify _) fun _ => .pure _) hr)
      (bindLast (.act (he _)) fun _ => bind0 (.modify _) fun _ => .pure _)
  answer _ _ _ _ _ _ _ _ :=
    bind0 .get fun _ => bind0 (.test _) fun _ => bind0 (each0 fun _ => .ite _ (byPair_calls o _ _ _ _) (.pure _)) fun _ => bind0 (turnsOf_calls o _) fun _ =>
      bind0 .get fun _ => .ite _ (.pure _) (bind0 (.sample _) fun _ => bind0 (.set _) fun _ => .pure _)
  give _ _ _ _ := byPair_calls o _ _ _ _
  take _ _ _ _ _ := bind0 (byPair_calls o _ _ _ _) fun _ => .pure _
end Count
end Flurry
