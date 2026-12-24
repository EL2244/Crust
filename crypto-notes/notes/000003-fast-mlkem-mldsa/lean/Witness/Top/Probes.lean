import Proof.Top.Depth
import Gen.Text.Units
/-! # The claim `depth` applies to every program and bounds the objects of the portable target -/
namespace PQ.Frames
open NistP.Edge

theorem short_names (c : Code) : ∃ n, ∀ g : String, n ≤ g.length → Top.names g c = false := by
  induction c with
  | fn f => exact ⟨f.length + 1, fun g h => by simp only [Top.names, beq_eq_false_iff_ne]; rintro rfl; omega⟩
  | set _ _ a | cast _ _ _ a | load _ _ a | alloca _ a | ret _ a => exact a
  | bin _ _ _ _ a b | step _ _ _ _ a b | narrow _ _ a b | store _ _ _ a b | scope _ _ _ _ a b | seq _ _ a b | loop _ _ a b | call _ _ a b | arg _ _ a b =>
    obtain ⟨i, a⟩ := a; obtain ⟨j, b⟩ := b
    exact ⟨i + j, fun g h => by simp only [Top.names, a g (by omega), b g (by omega), Bool.or_self]⟩
  | copy _ _ _ _ a b c | fill _ _ _ a b c | ite _ _ _ a b c =>
    obtain ⟨i, a⟩ := a; obtain ⟨j, b⟩ := b; obtain ⟨k, c⟩ := c
    exact ⟨i + j + k, fun g h => by simp only [Top.names, a g (by omega), b g (by omega), c g (by omega), Bool.or_self]⟩
  | apart _ _ _ _ a b c e =>
    obtain ⟨i, a⟩ := a; obtain ⟨j, b⟩ := b; obtain ⟨k, c⟩ := c; obtain ⟨l, e⟩ := e
    exact ⟨i + j + k + l, fun g h => by simp only [Top.names, a g (by omega), b g (by omega), c g (by omega), e g (by omega), Bool.or_self]⟩
  | _ => exact ⟨0, fun _ _ => rfl⟩

/-- Every program leaves a name for the probe. -/
theorem unused (P : Program) (f : String) : ∃ g, Unused g P ∧ f ≠ g := by
  have (l : List (String × Func)) : ∃ n, ∀ g : String, n ≤ g.length → ∀ e ∈ l, e.1 ≠ g ∧ Top.names g e.2.body = false := by
    induction l with
    | nil => exact ⟨0, fun _ _ => nofun⟩
    | cons e r ih =>
      obtain ⟨i, a⟩ := ih; obtain ⟨j, b⟩ := short_names e.2.body
      exact ⟨i + j + e.1.length + 1, fun g h => List.forall_mem_cons.2 ⟨⟨by rintro rfl; omega, b g (by omega)⟩, a g (by omega)⟩⟩
  obtain ⟨n, h⟩ := this P.funcs
  obtain ⟨g, l⟩ : ∃ g : String, g.length = n + f.length + 1 := ⟨.ofList (.replicate (n + f.length + 1) 'a'), by simp⟩
  exact ⟨g, h g (by omega), by rintro rfl; omega⟩

/-- The size of the object with which the function begins. -/
def first (P : Program) (f : String) : Option Nat := (P.funcs.lookup f).bind fun F => match F.body with
  | .scope _ (.num k) _ _ => some k
  | _ => none

theorem ev_still {P X Λ c v m e v' m' l} (k : (∃ f, c = .fn f) ∨ ∃ n, c = .num n) (h : Ev P X Λ (.code c) v m e v' m' l) : m' = m := by
  rcases k with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h with
  | op o a k => cases o; cases a; cases k; rfl
  | opJump o a => cases o; cases a
  | jump o => simp at o

theorem first_fits {g P X Λ outside n f k a v m e v' m' l} (u : Unused g P) (h : first P f = some k)
    (r : Ev (probed g P) (gauged g X outside n) Λ (.call f a) v m e v' m' l) : (sizes m).sum + k ≤ n := by
  obtain ⟨F, q, h⟩ := Option.bind_eq_some_iff.1 h
  have none : (probed g P).funcs.lookup g = none := by
    rw [lookup_probed, List.lookup_eq_none_iff.2 fun x hx => by simpa using (u x hx).1.symm]; rfl
  split at h <;> cases h
  rename_i x al b hb
  cases r with
  | outside z => simp [lookup_probed, q] at z
  | inside z _ _ r =>
    simp only [lookup_probed, q, Option.map_some, Option.some.injEq] at z
    subst z
    simp only [hb, probe] at r
    have call {v m e v' m' l} (r : Ev (probed g P) (gauged g X outside n) Λ (.code (.call (.fn g) .nil)) v m e v' m' l) : (sizes m).sum ≤ n := by
      cases r with
      | op o => cases o
      | opJump o => cases o
      | jump o r => rcases o with ⟨_, o⟩ | ⟨_, _, o⟩ | ⟨_, _, _, o⟩ | ⟨_, o⟩ <;> cases o; cases ev_fn r
      | callJump _ r => cases r
      | call s _ t _ r =>
        cases ev_fn s; cases ev_still (.inl ⟨_, rfl⟩) s; cases t
        cases r with
        | inside z => simp [none] at z
        | outside _ z => simp only [gauged, capped, ite_true] at z; split at z; omega; cases z
    cases r with
    | op o => cases o
    | opJump o => cases o
    | jump o r => rcases o with ⟨_, o⟩ | ⟨_, _, o⟩ | ⟨_, _, _, o⟩ | ⟨_, o⟩ <;> cases o; cases ev_num r
    | scope s _ r =>
      cases ev_num s; cases ev_still (.inr ⟨_, rfl⟩) s
      cases r with
      | op o => cases o
      | opJump o => cases o
      | jump o r => rcases o with ⟨_, o⟩ | ⟨_, _, o⟩ | ⟨_, _, _, o⟩ | ⟨_, o⟩ <;> cases o; simpa [sizes] using call r
      | seq r => simpa [sizes] using call r

/-- In portable key generation, the conclusion of `depth` fails for a bound below the size of the first object. -/
theorem keygen : ∀ x ∈ [("fastpq_mlkem768_keygen_portable", 6976), ("fastpq_mldsa65_keygen_portable", 15552)], ∀ g X Λ outside d a m e m' l,
    Unused g Port.library → Ev (probed g Port.library) (gauged g X outside ((sizes m).sum + d)) Λ (.call x.1 a) #[] m e #[] m' l → x.2 ≤ d := by
  intro x hx g X Λ outside d a m e m' l u r
  have : first Port.library x.1 = some x.2 := by clear r; revert x; decide +kernel
  have := first_fits u this r
  omega

end PQ.Frames
