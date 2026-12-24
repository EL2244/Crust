import MoulinProg.Refine
import MoulinProg.SRoom
import MoulinProg.KDef
import MoulinProg.PDef
import MoulinProg.SStaged
/-! Refinement, stated without the states of the engines. -/
namespace Threshold.Moulin
open E2E E2E.RO JPf Classical Lang
/-- The room of the engine in the public and in the secret part, and the longest message. -/
noncomputable def needs (R : Par) : Nat × Nat × Nat := if R.pk then (512, Pk.es R.task, Pk.mx R.task) else (384, esK R, mxK R)
/-- Stores with parts of a and b bytes serve the task hd. -/
def fits (U : Setup) (hd : E2E.Head) (a b : Nat) : Prop :=
  let R := U.par hd; let z := needs R
  643872 + z.1 + z.2.2 ≤ a ∧ a < 2 ^ 40 ∧ 395048 + outEnd R + z.2.1 + z.2.2 ≤ b ∧ b < 2 ^ 40
/-- Byte 0 of the public part and the words that Wiped reads, K and the number of holders follow the process: 0 without one, 2 or more once it has joined its
run, 3 or more past the commit point, 4 or more once a batch is ready, 5 or more once it has ended (or 4, for a holder that has sent the last message of its batch). -/
def Staged (U : Setup) (P : Option Spec.SP) (s : Lang.Store) : Prop :=
  let st := s.1.headD 0; let word := fun o => ((s.1.drop o).take 8).foldr (fun x a => x + 256 * a) 0
  match P with
  | none => st = 0
  | some P => let R := U.par P.hd
    1 ≤ st ∧ st ≤ 6 ∧ (P.rid.isSome → 2 ≤ st) ∧ (P.cs.isSome → 3 ≤ st) ∧ (P.dead = true → 5 ≤ st ∨ st = 4) ∧ (st = 4 → P.hd.kind = .batch ∧ P.i ∈ R.S ∧ P.round = R.k + 10) ∧
    (P.rid.isSome → P.cs = none → (P.t.dead P.i = true ∨ R.stop P.i ≤ (P.t.tr P.i).length) → 5 ≤ st ∨ P.dead = true) ∧
    (st ≤ 4 → word 6840 = outEnd R ∧ word 6848 = outEnd R + (needs R).2.1 ∧ s.1.getD 6565 0 = R.K ∧ s.1.getD 6567 0 = R.S.length) ∧
    (∀ cs, P.cs = some cs → P.hd.kind = .batch → cs.length = R.k + 9 → 4 ≤ st)
theorem needs_eq (R : Par) : (eng.ep R, eng.es R, eng.mx R) = needs R := by
  show (byKind _ _ _ _, byKind _ _ _ _, byKind _ _ _ _) = _
  unfold byKind needs
  split
  · rfl
  · split <;> rfl
theorem room_eq : room eng = fits := by
  funext U hd a b
  have e := needs_eq (U.par hd)
  simp only [room, fits, ← e]
  exact propext (by omega)
theorem le_cons (a : List Nat) : ∀ n x, Num.le a x (n + 1) = a.getD x 0 + 256 * Num.le a (x + 1) n
  | 0, x => by simp [Num.le]
  | n + 1, x => by
    rw [Num.le, le_cons a n x, Num.le, show x + (n + 1) = x + 1 + n by omega, Nat.pow_succ, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (_ * _) 256]
    omega
theorem fold_le (a : List Nat) : ∀ n x, ((a.drop x).take n).foldr (fun x a => x + 256 * a) 0 = Num.le a x n
  | 0, x => by simp [Num.le]
  | n + 1, x => by
    rw [le_cons, ← fold_le a n (x + 1)]
    by_cases h : x < a.length
    · rw [List.drop_eq_getElem_cons h, List.take_succ_cons, List.foldr_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
    · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
theorem wiped_of {W U o P s} (h : Rep eng W U o P s) : Wiped s := by
  obtain ⟨a, b⟩ := s
  have r0 : a.headD 0 = rd a.toArray 0 := by cases a <;> rfl
  have g : ∀ (b : List Nat) n, b.getD n 0 = rd b.toArray n := fun b n => by rw [← getD_toList]
  have w : ∀ x, ((a.drop x).take 8).foldr (fun x a => x + 256 * a) 0 = word a.toArray x := fun x => fold_le a 8 x
  cases P with
  | none =>
    have e : a.headD 0 = 0 := h.1
    exact ⟨fun c => by dsimp only at c; omega, fun c => by dsimp only at c; omega, fun _ => h.2⟩
  | some P =>
    have c : Clean a.toArray b.toArray := h.2
    have s : State0 eng W U o P a.toArray b.toArray := h.1
    have z : rd a.toArray 0 ≠ 0 := by
      rcases s with ⟨-, x, -⟩ | ⟨-, ⟨x, -⟩ | ⟨x, -⟩ | ⟨x, -⟩ | ⟨x, -⟩⟩ <;> omega
    unfold Wiped Zero
    simp only [r0, g, w]
    exact ⟨c.kem, fun x => ⟨(c.run x).1, (c.run x).2.1, (c.run x).2.2.1, fun n a _ => (c.run x).2.2.2 n a⟩, fun x n _ _ => c.all (x.resolve_left z) n⟩
theorem staged_of {W U o P s} (h : Rep eng W U o P s) : Staged U P s := by
  obtain ⟨a, b⟩ := s
  have r0 : a.headD 0 = rd a.toArray 0 := by cases a <;> rfl
  have w : ∀ x, ((a.drop x).take 8).foldr (fun x a => x + 256 * a) 0 = word a.toArray x := fun x => fold_le a 8 x
  cases P with
  | none => exact h.1
  | some P =>
    have g : ∀ n, a.getD n 0 = rd a.toArray n := fun n => by rw [← getD_toList]
    unfold Staged
    simp only [r0, w, g, ← needs_eq]
    exact staged eng W U o h.1
/-- **The programs refine the specification, and the stores are wiped.** -/
theorem refines : ∃ Rep, Refines JCode.entry fits Rep ∧ ∀ W U o P s, Rep W U o P s → Wiped s ∧ Staged U P s :=
  ⟨_, room_eq ▸ JPf.refines, fun _ _ _ _ _ h => ⟨wiped_of h, staged_of h⟩⟩
/-- Each task has stores that serve it. -/
theorem fits_exists (U : Setup) (t : E2E.Head) (ok : (U.par t).Ok) : ∃ a b, a < 2 ^ 31 ∧ b < 2 ^ 31 ∧ fits U t a b := room_eq ▸ room_exists U t ok
end Threshold.Moulin
