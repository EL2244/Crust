import Potluck.Spec.Protocol
import Faest.Proof.ProbSim
import Faest.Proof.AvgReg
import Faest.Proof.GFField
/-! Execution under a fixed hash. -/
namespace Faest
open Prog hiding pure bind
namespace Thr
variable {m : Nat} {α β : Type} (H : Query → BitVec m)

/-- The program with its hash calls answered by `H`. -/
def under (p : Prog (RO m) α) : Prog Sig.empty α := p.lift (S := RO m) fun q => .pure (H q)

/-- Expectation under the fixed hash `H`. -/
def ex (p : Prog (RO m) α) (f : α → Rat) : Rat := (under H p).expect f

/-- The value of a program without coins. -/
def val : Prog (RO m) α → α
  | .pure a => a
  | .unif _ k => val (k 0)
  | .query q k => val (k (H q))

@[simp] theorem ex_pure (a : α) (f) : ex H (.pure a) f = f a := rfl
@[simp] theorem ex_bind (p : Prog (RO m) α) (g : α → Prog (RO m) β) (f) :
    ex H (p.bind g) f = ex H p fun a => ex H (g a) f := by
  simp only [ex, under, lift_bind, expect_bind]
@[simp] theorem ex_ask (q : Query) (f) : ex H (ask (S := RO m) q) f = f (H q) := rfl
theorem ex_unif (n) (k : Fin (n + 1) → Prog (RO m) α) (f) : ex H (.unif n k) f = avg fun i => ex H (k i) f := by
  simp only [ex, under, lift_unif, expect_unif]
theorem probWith_eq (p : Prog (RO m) Bool) : probWith H p = ex H p fun b => ind (b = true) := prob_eq _
theorem ex_val {p : Prog (RO m) α} (h : NoCoin p) (f) : ex H p f = f (val H p) := by
  induction p with
  | pure a => rfl
  | unif n k _ => exact h.elim
  | query q k ih => exact ih (H q) (h _)
@[simp] theorem val_pure (a : α) : val H (.pure a) = a := rfl
@[simp] theorem val_bind (p : Prog (RO m) α) (g : α → Prog (RO m) β) : val H (p.bind g) = val H (g (val H p)) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact ih 0
  | query q k ih => exact ih _

/-- Programs that only flip coins, in any interface. -/
structure Samples [Enum α] (p : (S : Sig) → Prog S α) : Prop where
  lift : ∀ {S S' : Sig} (g : (q : S.Q) → Prog S' (S.R q)), (p S).lift g = p S'
  simulate : ∀ {S S' : Sig} {σ : Type} (h : Handler S S' σ) (s : σ),
    (p S).simulate h s = (p S').bind fun a => .pure (a, s)
  unif : ∀ f, (p Sig.empty).expect f = avg f

theorem Samples.ex [Enum α] {p : (S : Sig) → Prog S α} (h : Samples p) (f) : ex H (p (RO m)) f = avg f := by
  unfold Thr.ex under; rw [h.lift, h.unif]

theorem samples_bits (n : Nat) : Samples fun S => (bits n : Prog S _) :=
  ⟨fun _ => lift_bits _ _, fun _ _ => simulate_bits _ _ _, expect_bits n⟩

theorem samples_random (n : Nat) : Samples fun S => (GF.random : Prog S (GF n)) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun f => by
    simp only [GF.random, expect_bind, expect_pure, expect_bits]; exact Reg.gf_mk f⟩

theorem Samples.vec [Enum α] {p : (S : Sig) → Prog S α} (h : Samples p) (k : Nat) : Samples fun S => vec (p S) k where
  lift g := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Prog.vec, lift_bind, ih, h.lift, lift_pure]
  simulate g s := simulate_vec (h.simulate g s) k
  unif := IsUnif.vec h.unif k

variable {G : Group}
open Group

def mkCoins (x : G.Ticket × Vector G.K 9 × G.K × G.Nodes) : Coins G :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
theorem mkCoins_inj (a b) (h : mkCoins (G := G) a = mkCoins b) : a = b :=
  congrArg (fun c : Coins G => (c.s, c.δ, c.β, c.pad)) h
theorem mkCoins_surj (c : Coins G) : ∃ a, mkCoins a = c := ⟨(c.s, c.δ, c.β, c.pad), rfl⟩
noncomputable instance : Enum (Coins G) := Enum.ofBij mkCoins mkCoins_inj mkCoins_surj
instance : Inhabited (Coins G) := ⟨⟨.replicate _ 0, .replicate _ 0, 0, .replicate _ 0⟩⟩

theorem samples_coins : Samples fun S => (G.randomCoins : Prog S _) where
  lift g := by
    simp only [randomCoins, bind_eq, pure_eq, lift_bind, lift_pure, ((samples_random _).vec _).lift,
      (samples_random _).lift]
  simulate g s := by
    simp only [randomCoins, bind_eq, pure_eq, simulate_bind, simulate_pure, ((samples_random _).vec _).simulate,
      (samples_random _).simulate, bind_assoc', pure_bind']
  unif f := by
    rw [← avg_bij mkCoins mkCoins_inj mkCoins_surj f]
    simp only [randomCoins, bind_eq, pure_eq, expect_bind, expect_pure, ((samples_random _).vec _).unif,
      (samples_random _).unif, avg_prod]
    rfl

theorem noCoin_digest (C : Ctx) (pk msg) : NoCoin (C.digest pk msg) := fun _ => trivial
theorem noCoin_grind (C : Ctx) (ch2 a mu) (n c : Nat) : NoCoin (C.grind' ch2 a mu n c) := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih =>
    unfold Ctx.grind'
    refine NoCoin.bind (fun _ => trivial) fun _ => ?_
    split
    · trivial
    · exact ih _
theorem noCoin_challenge (C : Ctx) (ch2 a mu) : NoCoin (C.challenge ch2 a mu) := noCoin_grind C _ _ _ _ _
theorem noCoin_finish (C : Ctx) (p mu) : NoCoin (C.finish p mu) :=
  NoCoin.bind (noCoin_challenge C _ _ _) fun _ => trivial

end Thr
end Faest
