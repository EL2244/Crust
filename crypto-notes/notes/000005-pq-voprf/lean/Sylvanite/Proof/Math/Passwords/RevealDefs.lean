import Sylvanite.Proof.Math.Passwords.Laws
/-! Keyed hashing with secrets that may be revealed. A string names at most one secret. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Uc
variable {O : Type} [Fintype O] [Nonempty O] (ef : Effect O) (blank : O)

/-- What an operation reads at a point: nothing, the oracle, or the secret `u` if it is revealed. -/
inductive Src (U : Type)
  | blank | orig | sec (u : U)

inductive KQ (U Rest : Type)
  /-- The hash keyed with the secret that `r` names. -/
  | hash (r : Rest)
  | reveal (V : U → Prop)
  /-- The secret if it is revealed. -/
  | read (u : U)

abbrev KQ.Ans (O : Type) {U Rest : Type} : KQ U Rest → Type
  | .hash _ => Block
  | .reveal _ => Unit
  | .read _ => O

variable {U Rest P α : Type} {RP : P → Type}

/-- Programs: operations with their view of the points, the oracle, keyed calls, private values. -/
abbrev KSig (U Rest P : Type) := ((ef.E × (Point → Src U)) ⊕ X) ⊕ (KQ U Rest ⊕ P)
abbrev KAns (RP : P → Type) : KSig ef U Rest P → Type :=
  SumR (SumR (fun e => ef.RE e.1) (RX O)) (SumR (KQ.Ans O) RP)
/-- The functions behind them: the oracle, the secrets, the ideal keyed hash, private values. -/
abbrev Base (U Rest P : Type) := X ⊕ U ⊕ Rest ⊕ P
abbrev BaseR (O : Type) (RP : P → Type) : Base U Rest P → Type :=
  SumR (RX O) (SumR (fun _ => O) (SumR (fun _ => Block) RP))

instance [∀ p, Fintype (RP p)] : ∀ q : Base U Rest P, Fintype (BaseR O RP q) := by
  rintro (q | q | q | q) <;> infer_instance
instance [∀ p, Nonempty (RP p)] : ∀ q : Base U Rest P, Nonempty (BaseR O RP q) := by
  rintro (q | q | q | q) <;> infer_instance

variable (ins : Rest → O → Bytes) (idx : Rest → U)

def secretOf (u : U) : Comp (Base U Rest P) (BaseR O RP) O := Comp.ask (R := BaseR O RP) (.inr (.inl u))
def idealOf (r : Rest) : Comp (Base U Rest P) (BaseR O RP) Block :=
  Comp.ask (R := BaseR O RP) (.inr (.inr (.inl r)))
def oracleAt (s : Bytes) : Comp (Base U Rest P) (BaseR O RP) Block := Comp.ask (R := BaseR O RP) (.inl (.inl s))

open Classical in
/-- The hash function as everyone but the keyed calls sees it. In the ideal world it agrees with the
keyed hash under the revealed secrets. -/
noncomputable def seenHash (ideal : Bool) (V : U → Prop) (s : Bytes) :
    Comp (Base U Rest P) (BaseR O RP) Block :=
  if h : ideal ∧ ∃ r, (∃ a, ins r a = s) ∧ V (idx r) then do
    let r := h.2.choose
    if ins r (← secretOf (idx r)) = s then idealOf r else oracleAt s
  else oracleAt s

open Classical in
noncomputable def seenAt (ideal : Bool) (V : U → Prop) (pt : Point → Src U) :
    ∀ q : X, Comp (Base U Rest P) (BaseR O RP) (RX O q)
  | .inl s => seenHash ins idx ideal V s
  | .inr p => match pt p with
    | .blank => pure blank
    | .orig => Comp.ask (R := BaseR O RP) (.inl (.inr p))
    | .sec u => if V u then secretOf u else pure blank

open Classical in
noncomputable def kstep (ideal : Bool) : ∀ q : KSig ef U Rest P, ef.τ × (U → Prop) →
    Comp (Base U Rest P) (BaseR O RP) (KAns ef RP q × ef.τ × (U → Prop))
  | .inl (.inl e), s => (fun o => (o.1, o.2, s.2)) <$>
      (ef.impl e.1 s.1).subst (seenAt blank ins idx ideal s.2 e.2)
  | .inl (.inr q), s => (·, s) <$> seenAt blank ins idx ideal s.2 (fun _ => .orig) q
  | .inr (.inl (.hash r)), s => (·, s) <$>
      if ideal then idealOf r else secretOf (idx r) >>= fun a => oracleAt (ins r a)
  | .inr (.inl (.reveal V)), s => pure ((), s.1, fun u => V u ∨ s.2 u)
  | .inr (.inl (.read u)), s => (·, s) <$> if s.2 u then secretOf u else pure blank
  | .inr (.inr p), s => (·, s) <$> Comp.ask (R := BaseR O RP) (.inr (.inr (.inr p)))

variable [DecidableEq U] [DecidableEq Rest] [DecidableEq P] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]

noncomputable def krun (ideal : Bool) (c : Comp (KSig ef U Rest P) (KAns ef RP) α) : PMF α :=
  ((c.sim (kstep ef blank ins idx ideal) (ef.t₀, fun _ => False)).run
    (ro (unif (BaseR O RP))) []).map fun o => o.1.1

/-- The law, with loss `loss T lam`: `T lam` classically, `2 T √lam` for quantum queries. -/
def KeysR (loss : ℕ → ℝ≥0∞ → ℝ≥0∞) : Prop :=
  ∀ {U Rest K P α : Type} {RP : P → Type} [DecidableEq U] [DecidableEq Rest] [DecidableEq P]
    [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)] (ins : Rest → O → Bytes) (idx : Rest → U)
    (π : O → K) (lam : ℝ≥0∞) (_ : ∀ r a r' a', ins r a = ins r' a' → r = r' ∧ π a = π a')
    (_ : ∀ k, Pr (PMF.uniformOfFintype O) (π · = k) ≤ lam)
    (c : Comp (KSig ef U Rest P) (KAns ef RP) α) (T : ℕ),
    c.Cost (Sum.elim (Sum.elim (fun e => ef.cost e.1) fun _ => 1) fun _ => 0) T →
    Close (loss T lam) (krun ef blank ins idx false c) (krun ef blank ins idx true c)

/-- Oracle queries, keyed hashes among them. -/
def kw {U Rest P : Type} : KSig ef U Rest P → ℕ :=
  Sum.elim (Sum.elim (fun e => ef.cost e.1) fun _ => 1)
    (Sum.elim (fun | .hash _ => 1 | _ => 0) fun _ => 0)

def kask {U Rest P : Type} {RP : P → Type} (q : KSig ef U Rest P) :
    Comp (KSig ef U Rest P) (KAns ef RP) (KAns ef RP q) := Comp.ask q
def kblk {U Rest P : Type} {RP : P → Type} (s : Bytes) : Comp (KSig ef U Rest P) (KAns ef RP) Block :=
  kask ef (.inl (.inr (.inl s)))

/-- `keyed` for these programs. -/
def kkeyed {U Rest U' R' A P : Type} {RP : P → Type} (ins' : R' → A → Bytes) :
    ∀ q : KSig ef U Rest ((U' × R') ⊕ P), Comp (KSig ef U Rest (U' ⊕ P)) (KAns ef (SumR (fun _ => A) RP))
      (KAns ef (SumR (fun _ => Block) RP) q)
  | .inl q => kask ef (RP := SumR (fun _ => A) RP) (.inl q)
  | .inr (.inl q) => kask ef (RP := SumR (fun _ => A) RP) (.inr (.inl q))
  | .inr (.inr (.inl (u, r))) => do
    let a : A ← kask ef (RP := SumR (fun _ => A) RP) (.inr (.inr (.inl u)))
    kblk ef (ins' r a)
  | .inr (.inr (.inr p)) => kask ef (RP := SumR (fun _ => A) RP) (.inr (.inr (.inr p)))

/-- An event of probability at most `a` with a private function has probability at most `f T lam a` with the
keyed hash. -/
def KeyOne (f : ℕ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : Prop :=
  ∀ {U Rest R' A K P α : Type} {RP : P → Type} [DecidableEq U] [DecidableEq Rest]
    [DecidableEq R'] [DecidableEq P] [Fintype A] [Nonempty A] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]
    (ins : Rest → O → Bytes) (idx : Rest → U) (ins' : R' → A → Bytes) (π : A → K) (lam : ℝ≥0∞)
    (_ : ∀ r a r' a', ins' r a = ins' r' a' → r = r' ∧ π a = π a')
    (_ : ∀ k, Pr (PMF.uniformOfFintype A) (π · = k) ≤ lam)
    (c : Comp (KSig ef U Rest ((Unit × R') ⊕ P)) (KAns ef (SumR (fun _ => Block) RP)) α) (T : ℕ)
    (E : α → Prop) (a : ℝ≥0∞), c.Cost (kw ef) T → Pr (krun ef blank ins idx false c) E ≤ a →
    Pr (krun ef blank ins idx false (c.subst (kkeyed ef ins'))) E ≤ f T lam a

/-- The laws of `Laws` for programs whose effects see revealed secrets, and the law with reveals. -/
structure VLaws (L : Loss) (lossR : ℕ → ℝ≥0∞ → ℝ≥0∞) : Prop where
  keysR : KeysR ef blank lossR
  one : KeyOne ef blank L.one
  keys : ∀ {U Rest U' R' A K P α : Type} {RP : P → Type} [DecidableEq U] [DecidableEq Rest] [DecidableEq U']
    [DecidableEq R'] [DecidableEq P] [Fintype A] [Nonempty A] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]
    (ins : Rest → O → Bytes) (idx : Rest → U) (ins' : R' → A → Bytes) (π : A → K) (lam : ℝ≥0∞)
    (_ : ∀ r a r' a', ins' r a = ins' r' a' → r = r' ∧ π a = π a')
    (_ : ∀ k, Pr (PMF.uniformOfFintype A) (π · = k) ≤ lam)
    (c : Comp (KSig ef U Rest ((U' × R') ⊕ P)) (KAns ef (SumR (fun _ => Block) RP)) α) (T N : ℕ),
    c.Cost (kw ef) T → c.Cost (fun | .inr (.inr (.inl _)) => 1 | _ => 0) N →
    Close (L.keys T N lam) (krun ef blank ins idx false (c.subst (kkeyed ef ins')))
      (krun ef blank ins idx false c)
  coll : ∀ {U Rest P : Type} {RP : P → Type} [DecidableEq U] [DecidableEq Rest] [DecidableEq P]
    [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)] (ins : Rest → O → Bytes) (idx : Rest → U)
    (c : Comp (KSig ef U Rest P) (KAns ef RP) (Bytes × Bytes)) (T : ℕ), c.Cost (kw ef) T →
    krun ef blank ins idx false (do
      let s ← c
      let b ← kblk ef s.1
      let b' ← kblk ef s.2
      pure (decide (s.1 ≠ s.2 ∧ first num(digestBytes) b = first num(digestBytes) b'))) true ≤ L.coll T
  /-- The target `tgt` is a private cell. -/
  search : ∀ {U Rest P : Type} {RP : P → Type} [DecidableEq U] [DecidableEq Rest] [DecidableEq P]
    [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)] (ins : Rest → O → Bytes) (idx : Rest → U) (tgt : P)
    (good : RP tgt → Bytes → Block → Prop) (lam : ℝ≥0∞)
    (_ : ∀ y s, Pr (PMF.uniformOfFintype Block) (good y s) ≤ lam)
    (c : Comp (KSig ef U Rest P) (KAns ef RP) Bytes) (T : ℕ), c.Cost (kw ef) T →
    Pr (krun ef blank ins idx false (do
      let s ← c
      let b ← kblk ef s
      let y ← kask ef (RP := RP) (.inr (.inr tgt))
      pure (y, s, b))) (fun o => good o.1 o.2.1 o.2.2) ≤ L.search T lam

end Sylvanite.Pw
