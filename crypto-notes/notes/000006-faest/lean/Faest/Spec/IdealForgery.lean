import Faest.Spec.IdealCipher
/-!
# Unforgeability with an ideal cipher in the PRG

The PRG of the scheme calls the ideal cipher. The one-way function and its constraints remain those of AES or Rijndael and
are independent of that cipher, although FAEST and FAEST-EM-128 use the same AES in both places. The forger's work on them
is not counted, so the inverter's advantage, averaged over the cipher, stays in the bound. Every other advantage is replaced
by a number.
-/
namespace Faest
namespace Ctx
variable (C : Ctx)

abbrev IForger := PK C.P → C.Adv C.WSig (Bits × Bits)

/-- At most `Q` queries to each hash, `qs` signing queries and `t` cipher calls. -/
def IBounded (A : C.IForger) (Q qs t : Nat) : Prop :=
  ∀ pk, (∀ g, (A pk).Asks (WQ.isRO g) Q) ∧ (A pk).Asks WQ.isSign qs ∧ (A pk).Calls t

variable (det strong : Bool) (A : C.IForger)

def advIdeal : Rat := icm fun E =>
  if strong then (C.withE E).advSUFWire det fun pk => (A pk).given E
  else (C.withE E).advEUFWire det fun pk => (A pk).given E

def owIdeal : Rat := icm fun E =>
  let F := (C.withE E).adapt det fun pk => (A pk).given E
  C.advOW (if strong then (C.withE E).sufInverterCapped F else (C.withE E).inverterCapped F)

/-- The statistical terms of `sufBoundCapped`. -/
def sufStatPart (Q qs : Nat) : Rat :=
  let h := C.qhatS (fun _ => Q) qs
  C.epsMult qs + (if C.P.em then (0 : Rat) else (C.P.tau * min (h .H0) (2 ^ 128) : Nat) / (2 : Rat) ^ (C.P.lam + 1))
    + C.epsSnd h + C.epsSim (C.qhat (fun _ => Q) qs) qs + C.epsCol h

end Ctx

def ForIdeal (P : ParamSet → (C : Ctx) → (det strong : Bool) → C.IForger → (Q qs t : Nat) → Prop) : Prop :=
  ForSets fun s C => C.TablesOK → ∀ det strong A Q qs t, C.IBounded A Q qs t → qs ≤ 2 ^ 64 → P s C det strong A Q qs t

/-- The bound, with the cipher calls of the reductions counted. -/
def ForgeryIdeal : Prop := ForIdeal fun _ C det strong A Q qs t =>
  C.advIdeal det strong A ≤ C.ideal.tree t qs + (1 + 1 / 2 ^ 10) *
    (C.owIdeal det strong A + (if C.P.em then C.ideal.inj (C.work t (qs + 1)) else 0) +
      if strong then C.ideal.spr (C.work t (3 * qs + 3)) qs + C.sufStatPart Q qs else C.statPart Q qs)

/-- The levels from A2*, if the inverter obeys the value for A0 that `Concrete` assumes. -/
def LevelsIdeal : Prop := ForIdeal fun s C det strong A Q qs t => t ≤ Q →
  s.Levels (fun m => m = .tree ∧ C.owIdeal det strong A ≤
    C.ideal.ow (C.work Q qs + (1 + Q + 7 * (Q + C.P.nmult * (qs + 1))))) Q qs (C.advIdeal det strong A)

/-- A forger that finds a key wins with `W` cipher calls, and the hypothesis of `LevelsIdeal` holds for some forger. -/
def ForgeryIdealSane : Prop := ForSets fun _ C => C.TablesOK → ∀ det strong,
  (∃ A, C.IBounded A (2 ^ 32) 0 C.W ∧ 1 - (1 - C.pAdm) ^ 2 ^ 32 ≤ C.advIdeal det strong A) ∧
  ∃ A, C.IBounded A 0 0 0 ∧ ∀ p, C.owIdeal det strong A ≤ C.ideal.ow p

end Faest
