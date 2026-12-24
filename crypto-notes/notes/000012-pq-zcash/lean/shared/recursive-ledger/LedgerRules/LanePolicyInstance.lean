import LedgerRules.LaneModel
/-! The hypotheses of opens_via hold together under a free hash, for a policy of two leaves: keys 21 and 22 together, or key 23 from height 50. -/
namespace Lane.PolicyExample
inductive T | num (n : Nat) | nil | cons (a b : T) | hash (t : Nat) (x : T) deriving DecidableEq
def enc : List T → T | [] => .nil | a :: r => .cons a (enc r)
theorem enc_inj : ∀ {x y}, enc x = enc y → x = y
  | [], [], _ => rfl
  | _ :: _, _ :: _, e => by rw [(T.cons.inj e).1, enc_inj (T.cons.inj e).2]
def H (t : Nat) (x : List T) : T := .hash t (enc x)
/-- the evidence of a key on a message is the pair; coinbase outputs wait one block -/
def P : Par T T := { h := fun t x => some (H t x), num := .num, vf := fun _ _ k m e => e == .cons k m, isLock := (· == 0), wait := 1, sub := fun _ => 0, must := fun _ => [], D := 1 }
theorem noCol : NoCol P := ⟨fun a b => by cases a; obtain ⟨rfl, e⟩ := T.hash.inj (Option.some.inj b); exact ⟨rfl, (enc_inj e).symm⟩, T.num.inj⟩
def two : HLeaf T := { th := 2, keys := .node (.leaf (1, .num 21)) (.leaf (1, .num 22)), abs := 0 }
def late : HLeaf T := { th := 1, keys := .leaf (1, .num 23), abs := 50 }
def pol : Tree (HLeaf T) := .node (.leaf two) (.leaf late)
def key (k : Nat) : T := H tKy [.num 1, .num k]
def kr : T := H tKn [key 21, key 22]
def lam : T := H tLf [.num 2, kr, .num 0]
def lam' : T := H tLf [.num 1, key 23, .num 50]
def rho : T := H tLn [lam, lam']
/-- a coinbase output of height 1 at the policy's address with tweak 3 -/
def ent : Ent T := ⟨.num 7, 100, .num 0, H tO [rho, .num 3], 1, true⟩
def mu : T := .num 5
def msg : T := H tMsg [mu, lam]
def both : In T T := ⟨.num 7, .num 3, ⟨2, kr, 0⟩, [(false, lam')],
  [⟨[(false, key 22)], 1, .num 21, .cons (.num 21) msg⟩, ⟨[(true, key 21)], 1, .num 22, .cons (.num 22) msg⟩]⟩
theorem opened : polRoot P pol = some rho ∧ P.h tO [rho, .num 3] = some ent.w ∧ keyOk P 2 mu ent both = true := by decide
/-- the input leaves through the first leaf, on the message of (mu, leaf) -/
theorem via : Via P pol 2 msg ent both two := by
  obtain ⟨-, l, m, ⟨x, a, b⟩, v⟩ := opens_via noCol opened.1 opened.2.1 (Bool.and_eq_true_iff.1 opened.2.2).1
  cases Option.some.inj v.mem; cases Option.some.inj a; cases Option.some.inj b; exact v
/-- the output has not waited at height 1, and the second leaf is closed before height 50 -/
theorem not_via (m i) : ¬ Via P pol 1 m ent i two ∧ ¬ Via P pol 49 m ent i late :=
  ⟨fun v => absurd (v.time.2 rfl) (by decide), fun v => absurd v.time.1 (by decide)⟩
end Lane.PolicyExample
#print axioms Lane.PolicyExample.via
