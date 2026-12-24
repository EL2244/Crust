import Moulin.IdealSigner.Statement.Released
/-! # The ideal signer answers and shows what it says

The callers of `Witness/Statement` follow one path with one block. A bound survives each change that refuses a call off that path or
hides a reply that these callers do not read. The claims here hold on each state. -/
noncomputable section
namespace Moulin.IdealSigner.Witness.Moves
open Common Classical

/-- A run starts under each new number within the cap, a resharing on a kept key too, and shows `s₁` less a wide mask. Its sums show the
weighted `s₁` under a wide mask. -/
def Converts : Prop := ∀ (C : Caps) s (σ : State) n sid,
  (σ.runs.lookup n = none → σ.runs.length ≤ C.resharings → n = 0 ∨ σ.key.isSome →
    Prod.fst <$> answer C s (.mask n sid) σ = (fun m => some (s.1 - m)) <$> sample (wide _)) ∧
  ∀ sd, σ.runs.lookup n = some ⟨sid, some sd, false⟩ → Prod.fst <$> answer C s (.sums n) σ =
    call (Oracle.weights sid sd) >>= fun g => (fun m => some (weigh g s.1 + m)) <$> sample (wide _)
/-- A block is made under each new number within the cap, on the shares that the caller names, and shows the residues of its attempts. -/
def Blocks : Prop := ∀ (C : Caps) s (σ : State) no a, σ.key.isSome → σ.blocks.lookup no = none → σ.blocks.length < C.blocks →
  Leaves (fun y => ∃ τ : Fin 4 → Attempt, y.1 = some (fun j => (τ j).e) ∧ y.2.blocks = σ.blocks ++ [(no, τ)] ∧
    ∀ j, ∃ x E r d, τ j = .make no.2 x E r (a j) d) (answer C s (.block no a) σ)
/-- A fresh attempt opens on each message within the cap, an opened one is tested on each polynomial and shows `v`, and one that is
accepted on its pick shows the response. -/
def Attempts : Prop := ∀ (C : Caps) s (σ : State) no j τ, σ.attempt no j = some τ →
  (∀ k ∈ σ.key, τ.stage = .made → σ.log.length < C.attempts → ∀ msg rest pub,
    Leaves (·.1 = some (k.1.A.app τ.y.1 + τ.y.2)) (answer C s (.commit no j msg rest pub) σ)) ∧
  (∀ p, τ.stage = .opened p → ∀ c,
    Leaves (·.1 = some (linearForm c (cross no.2.row τ.x s) (gram no.2.row s) + τ.E + τ.r)) (answer C s (.test no j c) σ)) ∧
  ∀ p v, τ.stage = .tested (some p) p.c v → Accepts no.2.row v τ.r →
    Leaves (·.1 = some (some (τ.y.1 + scale p.c (modq s.1)))) (answer C s (.release no j) σ)
/-- Under fixed hashes a signature that the stock verifier accepts wins if its message, or its `μ`, is not on the list, whatever else is. -/
def Counts : Prop := ∀ (H : Bytes → Out) (σ : State) pk t msg sig mu new, σ.key = some (pk, t) →
  fixed (V := fun _ => Out) H (accepts call 55 pk msg sig) = .pure True → fixed (V := fun _ => Out) H (digest call pk msg) = .pure mu →
  (∀ e ∈ σ.log, e.1 ≠ msg ∧ e.2 ≠ mu) → fixed (V := fun _ => Out) H (wins call new ⟨some (msg, sig), []⟩ σ) = .pure true
/-- A key with both parts in `[-4, 4]` and the image `t` wins at each place of the list of guesses. -/
def Finds : Prop := ∀ (H : Bytes → Out) (σ : State) pk t g l new, σ.key = some (pk, t) → g ∈ l → (∀ i, |g.1 i| ≤ 4) → (∀ i, |g.2 i| ≤ 4) →
  image pk.A g = t → fixed (V := fun _ => Out) H (wins call new ⟨none, l⟩ σ) = .pure true

theorem fixed_bind {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw p k ih => exact (congrArg _ (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
theorem after {Z α β : Type} {V : Z → Type} {P : β → Prop} (p : Prog Z V α) {f : α → Prog Z V β} (h : ∀ a, Leaves P (f a)) :
    Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw p k ih => exact ih
  | ask x k ih => exact ih
theorem converts : Converts := fun C s σ n sid => by
  refine ⟨fun a b c => ?_, fun sd e => ?_⟩
  · simp only [answer]
    rw [if_pos ⟨a, b, c⟩]
    exact congrArg (Prog.draw _) (funext fun _ => congrArg Prog.ret (by simp))
  · simp only [answer, e]
    exact congrArg (Prog.ask _) (funext fun _ => congrArg (Prog.draw _) (funext fun _ => congrArg Prog.ret (by simp)))
theorem blocks : Blocks := fun C s σ no a k l b => by
  simp only [answer]
  rw [if_pos ⟨k, l, b⟩]
  exact fun x d => ⟨fun j => .make no.2 (x.1.nonce j) (x.2 j).1.E (x.2 j).2 (a j) (d j), by simp, by simp, fun j => ⟨_, _, _, _, rfl⟩⟩
theorem attempts : Attempts := fun C s σ no j τ e => by
  obtain ⟨x, E, r, a, w, y, stage⟩ := τ
  refine ⟨fun k hk h l msg rest pub => ?_, fun p h c => ?_, fun p v h u => ?_⟩ <;> obtain rfl : stage = _ := h
  · simp only [answer, e, Option.mem_def.1 hk, if_pos l]
    with_reducible refine after _ fun _ => after _ fun _ => ?_
    simp only [pure, Leaves]
  · simp only [answer, e]
    exact show _ = _ by simp
  · simp only [answer, e, if_pos u, if_true]
    exact show _ = _ by simp
theorem counts : Counts := fun H σ pk t msg sig mu new k a d l => by
  have : new.Holds σ.log msg mu := by cases new <;> simpa [Fresh.Holds] using by grind
  simp only [wins, k, Option.elim, fixed_bind, a, d, PMF.pure_bind]
  simp [fixed, pure, this]
theorem finds : Finds := fun H σ pk t g l new k m a b e => by
  have short {n} (v : Fin n → ℤ) (h : ∀ i, |v i| ≤ 4) : size v ≤ 4 := Finset.sup_le fun i _ => by have := abs_le.1 (h i); omega
  have : ∃ g ∈ l, ValidKey pk.A t g := ⟨g, m, ⟨short _ a, short _ b⟩, e⟩
  simp only [wins, k, Option.elim, fixed_bind, pure, fixed, PMF.pure_bind, this, or_true, decide_true]
end Moulin.IdealSigner.Witness.Moves
