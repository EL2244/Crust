import Gyre.Async.Quantum.HashedSeeded
import Gyre.Async.Quantum.Proof.Attackers.Wit
/-! # The seeded quantum claims compose, and their premises can be met -/
open Common Quantum Quantum.Wit
noncomputable section
namespace Gyre.Async.Quantum.Composed
open Gyre.Async Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Game Gyre.Async.Ordinary Classical
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]
theorem back_id {G β : Type} {RG : G → Type} (p : Prog G RG β) : back p = p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
/-- Short actions pass from an adversary to the program that stands for it. -/
theorem short_of_stands {I Q α : Type} {R : Q → Type} {A B : Attacker I Q R α} {o long : Q → Bool} {j q d h a η c}
    (st : A.Stands o j q d h a η B c) (apart : ∀ x, o x → long x = false)
    (s : A.Meets long (Law.Plain o · j) q d 0) (i : I) : (c i).Calls long 0 := by
  obtain ⟨s', t, rfl, keep⟩ := st.like
  have hB := keep _ _ _ _ _ s
  have := calls_shadow (j := 0) (hB.2 i) (fun f u => plain_apart u apart) s'
  rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_add] at this
  exact st.plays.calls this
def long (ℓ : ℕ) (x : Call₂ (V L) ⊕ Omega) : Bool := match x with | .inl (.old (.act b)) => !Lazy.short ℓ b | _ => false
/-- The parts of `Seeded.Whole` compose. A program c stands for the adversary A and meets the bound. The forger that the
bound names is one piece of code w around any program, and w is carried to A and to its twin B, with both counts. -/
theorem composes (W : Seeded.Whole L) (p : Game.Setup L) (H Ex) (A : Seeded.Foe L) (j q d h a passes ℓ : ℕ) (hp : p.Ok)
    (hB : Digests.Blind p) (hL : 6 ≤ passes) (n : Seeded.Counts A j q d h a)
    (s : A.Meets (long ℓ) (Law.Plain Solvers.calls · j) q d 0) (η : ℝ) (hη : 0 < η) :
    ∃ (B : Seeded.Foe L) (c : Claim.Adversary L), A.Stands Solvers.calls j q d h a η B c ∧
      Ideal.Holds p H Ex q d h a passes (Claim.seeded c) ∧ ∀ S i pk, ∃ w : Wrap (Solvers.keeps p S a fun x => pure (H x)) _ _ _,
        Carried w A B Solvers.calls (fun _ => true) j 1 q d η (fun c' => Gyre.Online.toStock (.plain H Ex) passes
          (forger H Ex (p.sim H S (Digests.wrap p (Claim.seeded c'))) i) pk) c ∧
        ((B.wrap w).tree ()).Live Sum.isRight B.start ((2 ^ 54 + 4 * ℓ + 2 * p.NC) * a + p.NG + 1 * h) ∧
        ((B.wrap w).tree ()).Live (Sum.elim (fun _ => true) fun _ => false) B.start (8 * (1792 + p.NC) * a + 0 + 1 * h) := by
  obtain ⟨-, lz, -, sa, bound⟩ := W
  obtain ⟨B, c, st, holds⟩ := bound p H Ex A j q d h a passes hp hB hL n η hη
  refine ⟨B, c, st, holds, fun S i pk => ?_⟩
  have caps : A.Caps Solvers.calls j q d h := n.1.weaken fun _ v => v.2
  have brief : Solvers.Brief a ℓ c := fun v => ⟨st.sends v, short_of_stands st (by
    rintro (((_ | _ | _ | _) | _ | _) | _) hx <;> first | rfl | cases hx) s v⟩
  obtain ⟨w, car, -, live⟩ := (sa _ _ _ _ _ _ _ A B _ j q d h a η c _ _ _ _ _ _ caps st).1 _
    (((lz p H Ex hp).2.2 passes).1 S (i, pk) a ℓ)
  exact ⟨w, by simpa only [back_id, Nat.mul_one] using car, (live brief).2, (live brief).1⟩
def longH (ℓ : ℕ) (x : Hashed.Call (V L) ⊕ Omega) : Bool := match x with | .inl (.act b _) => !Lazy.short ℓ b | _ => false
/-- The same with hashed digests. -/
theorem composesH (W : HashedSeeded.Whole L) (p : Game.Setup L) (H Ex) (A : HashedSeeded.Foe L) (j q d h a passes ℓ : ℕ) (hp : p.Ok)
    (hL : 6 ≤ passes) (n : HashedSeeded.Counts A j q d h a)
    (s : A.Meets (longH ℓ) (Law.Plain HashedSeeded.calls · j) q d 0) (η : ℝ) (hη : 0 < η) :
    ∃ (B : HashedSeeded.Foe L) (c : HashedSeeded.Adversary L), A.Stands HashedSeeded.calls j q d h a η B c ∧
      Real.Holds p H Ex q d h a passes (HashedSeeded.seeded c) ∧ ∀ S i pk,
      ∃ w : Wrap (HashedSeeded.keeps S a fun x => pure (H x)) _ _ _,
        Carried w A B HashedSeeded.calls (fun _ => true) j 1 q d η (fun c' => Gyre.Online.toStock (.plain H Ex) passes
          (forger H Ex (Hashed.sim p H S (HashedSeeded.seeded c')) i) pk) c ∧
        ((B.wrap w).tree ()).Live Sum.isRight B.start ((2 ^ 48 + 4 * ℓ + 2 * p.NC) * a + 1 * h) ∧
        ((B.wrap w).tree ()).Live (Sum.elim (fun _ => true) fun _ => false) B.start (8 * (1792 + p.NC) * a + 1 * h) := by
  obtain ⟨-, lz, -, sa, bound⟩ := W
  obtain ⟨B, c, st, holds⟩ := bound p H Ex A j q d h a passes hp hL n η hη
  refine ⟨B, c, st, holds, fun S i pk => ?_⟩
  have caps : A.Caps HashedSeeded.calls j q d h := n.1.weaken fun _ v => v.1.2
  have brief : HashedSeeded.Brief a ℓ c := fun v => ⟨st.sends v, short_of_stands st (by
    rintro ((_ | _ | _ | _) | _) hx <;> first | rfl | cases hx) s v⟩
  obtain ⟨w, car, -, live⟩ := (sa _ _ _ _ _ _ _ A B _ j q d h a η c _ _ _ _ _ _ caps st).1 _
    (((lz p H Ex hp).2 passes).1 S (i, pk) a ℓ)
  exact ⟨w, by simpa only [back_id, Nat.mul_one] using car, (live brief).2, (live brief).1⟩
def fS (i : Fin 2) : Prog (Call₂ (V K48) ⊕ Omega) Claim.Reply (ZMod 2) :=
  .ask (.inr fun _ => (i.val : Fq)) fun r => .ret (if r 0 = 0 then 1 else 0)
def foeS : Seeded.Foe K48 := parity fS (.inl (.old (.act (.stop 0)))) out
/-- A quantum adversary that calls the hash on ω at two points in superposition, and then acts once, meets the counts. -/
theorem livesS : Seeded.Counts foeS 1 1 1 0 1 := by
  have := Wit.parity_holds (Com × (Game.Rho → Arith.Mat)) (Call₂ (V K48) ⊕ Omega) Forgery Claim.Reply fS
    (.inl (.old (.act (.stop 0)))) out Solvers.calls (Stream Solvers.calls (Sum.map Rule.stem id) 1) rfl
    (fun i => ⟨⟨rfl, (if_neg List.not_mem_nil).mpr ⟨one_pos, fun _ => trivial⟩⟩, rfl, one_pos, fun _ => trivial⟩)
    (fun i => by unfold fS; exact fun _ => trivial)
  exact this.1
end Gyre.Async.Quantum.Composed
