import Selection.Proof.Seeds.Ideal
import Selection.Spec.Seeds.Hashed
/-! The log of the oracle, and the pairs that hidden leaves give. -/
namespace Selection.Seeds.Hashed
open Faest Selection.Ratio
open Faest.Prog hiding pure bind
variable {O : Sig} {lam s b w : Nat} {α β : Type}

abbrev Pair (lam s b w : Nat) := Input lam s b × Blocks lam w

def Holds (H : Table lam s b w) (G : List (Pair lam s b w)) : Prop := ∀ g ∈ G, H g.1 = g.2

noncomputable def weightO (H : Table lam s b w) (G : List (Pair lam s b w)) : Rat :=
  ind (Holds H G) * 2 ^ (lam * w * G.length)

/-- An input of `G` recurs in `G` or occurs in `M`. -/
def Known (G : List (Pair lam s b w)) (M : List (Input lam s b)) : Prop :=
  ¬(G.map (·.1)).Nodup ∨ ∃ g ∈ G, g.1 ∈ M

variable (R : OracleIn O lam s b w)

def seenFrom (p : Prog O α) (log : List (Input lam s b)) : Prog O (α × List (Input lam s b)) :=
  p.simulate (fun q log => .query q fun a => .pure (a, (R.hashes q).toList ++ log)) log

theorem seen_eq (p : Prog O α) : R.seen p = seenFrom R p [] := rfl

theorem seenFrom_bind (p : Prog O α) (k : α → Prog O β) (M) :
    seenFrom R (p.bind k) M = (seenFrom R p M).bind fun r => seenFrom R (k r.1) r.2 := simulate_bind ..

theorem seenFrom_pure (a : α) (M) : seenFrom R (.pure a) M = .pure (a, M) := rfl

theorem seenFrom_coinsOnly (p : P0 α) (M) : seenFrom R (coinsOnly p) M = (coinsOnly p).bind fun a => .pure (a, M) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q => exact nomatch q

theorem expect_seenFrom (f) (p : Prog O α) (M) (g : α → Rat) :
    (withFns f (seenFrom R p M)).expect (fun r => g r.1) = (withFns f p).expect g := by
  induction p generalizing M with
  | pure a => rfl
  | unif n k ih => simp only [seenFrom, simulate_unif, withFns_unif, expect_unif]; exact avg_congr fun i => ih i M
  | query q k ih => exact ih _ _

theorem expect_both (C : CipherIn O lam lam) (f) (p : Prog O α) (L M) (g : α × List (Input lam s b) → Rat) :
    (withFns f (seenFrom R (loggedFrom C p L) M)).expect (fun r => g (r.1.1, r.2)) =
      (withFns f (seenFrom R p M)).expect g := by
  induction p generalizing L M with
  | pure a => rfl
  | unif n k ih =>
    simp only [seenFrom, loggedFrom, simulate_unif, withFns_unif, expect_unif]; exact avg_congr fun i => ih i L M
  | query q k ih => exact ih _ _ _

end Selection.Seeds.Hashed
