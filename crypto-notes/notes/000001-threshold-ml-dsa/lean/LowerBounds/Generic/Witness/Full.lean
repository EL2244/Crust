import LowerBounds.Generic.Proof.Assemble
/-! # Control: a coalition of `T` parties -/
noncomputable section
namespace LowerBounds.Generic.Full
open Classical Finset Common LowerBounds.Exact

/-- A scheme with no key, whose signer gives nothing and whose verifier accepts the bit 1. -/
def mark : Signer where
  Γ := ⟨Unit, Unit, Bool, pure ((), ()), fun _ _ => pure none, fun _ _ s => pure (s = true)⟩
  Coins := Unit
  rep _ msg := msg
  signMu _ _ _ := none
/-- One party, threshold 1 and no output bits. -/
def p1 : Params mark Unit := ⟨1, 1, 0, 0, fun _ => Fin.elim0, fun _ _ => (), ((), ())⟩
def e1 : FHE (mark.Γ.SK × Unit) mark.Γ.PK p1.m where
  n := 1
  P := 2
  Pub := Unit
  Ct := Unit
  keygen := PMF.pure ((), fun _ => 1)
  enc := fun _ _ => PMF.pure ()
  eval := fun _ _ _ _ _ _ => 0
def i0 : Fin p1.N := (0 : Fin 1)
def one : Fin e1.n → ZMod e1.P := fun _ => 1
def chk (o : Fin p1.N → Option (Fin e1.n → ZMod e1.P)) : Bool := decide (o i0 = some one)
/-- The forger holds the one party, and wins if its share is the key. -/
def all : Forger p1 e1 := ⟨univ, fun v => pure ([], chk v.2.2.2)⟩
def out (sh : Fin p1.N → Fin e1.n → ZMod e1.P) : Prop :=
  chk (fun j => if j ∈ all.corrupt then some (sh j) else none) = true ∧ ([] : Bytes) ∉ ([] : List Bytes)
theorem out_iff (sh) : out sh ↔ sh i0 = one := by
  have : i0 ∈ all.corrupt := mem_univ _
  simp [out, chk, this]
def tree : Game Prop := sample e1.keygen >>= fun kp => sample (e1.enc kp.1 p1.blank) >>= fun _ =>
  sample (unif (Fin p1.N → Fin e1.n → ZMod e1.P)) >>= fun sh => pure (out sh)

theorem wins : law (game p1 e1 all) = PMF.pure True := by
  have hd : ∀ k, deal p1 e1.n e1.P k = PMF.pure fun _ => k := fun k => by
    show (unif (Fin 0 → Fin e1.n → ZMod e1.P)).bind (fun c => PMF.pure fun (i : Fin 1) (l : Fin e1.n) =>
      k l + ∑ j : Fin 0, c j l * ((i.val + 1 : ℕ) : ZMod e1.P) ^ (j.val + 1)) = _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, PMF.bind_const]
    rfl
  have : game p1 e1 all = (sample (unif Unit) >>= fun key => sample e1.keygen >>= fun kp =>
      sample (e1.enc kp.1 ((), key)) >>= fun _ => sample (deal p1 e1.n e1.P kp.2) >>= fun sh => pure (out sh)) := rfl
  rw [this]
  have hk : e1.keygen = PMF.pure ((), one) := rfl
  simp only [law_bind, law_sample, law_pure, PMF.pure_bind, hd, PMF.bind_const, hk]
  erw [law_sample, PMF.pure_bind]
  exact congrArg PMF.pure (eq_true ((out_iff (fun _ => one)).2 rfl))
theorem no_loss : loss p1 e1 0 0 all = 0 := by
  have h1 : e1.cpa (toCpaA p1 e1) (toCpaD p1 e1 all) = 0 := by
    have : e1.cpaGame (toCpaA p1 e1) (toCpaD p1 e1 all) true = e1.cpaGame (toCpaA p1 e1) (toCpaD p1 e1 all) false := rfl
    simp [FHE.cpa, this]
  have h2 : prf Env.closed (fun k x => pure (p1.prf k x)) (toPrf p1 e1 all) = 0 := by
    show (law (sample (unif Unit) >>= fun _ => tree) True).toReal - (law tree True).toReal = 0
    simp [law_bind, law_sample, PMF.bind_const]
  simp [loss, h1, h2]
theorem half : mark.Γ.euf .closed (toSigner p1 e1 all) < 1 := by
  show (law tree True).toReal < 1
  have e : law tree = (unif (Fin p1.N → Fin e1.n → ZMod e1.P)).map out := by
    simp only [tree, law_bind, law_sample, law_pure, PMF.bind_const]
    exact PMF.bind_pure_comp _ _
  have hne : law tree True ≠ 1 := by
    intro h
    have hs := (PMF.apply_eq_one_iff _ _).1 h
    have : out 0 ∈ (law tree).support := by
      rw [e, PMF.mem_support_map_iff]; exact ⟨0, by simp, rfl⟩
    rw [hs, Set.mem_singleton_iff, eq_iff_iff, iff_true] at this
    exact absurd (congrFun ((out_iff 0).1 this) (0 : Fin 1)) (show ¬ ((0 : ZMod 2) = 1) by decide)
  have := (ENNReal.toReal_lt_toReal (PMF.apply_ne_top _ _) ENNReal.one_ne_top).2 (lt_of_le_of_ne (PMF.coe_le_one _ _) hne)
  simpa using this

/-- **Control.** With `T` corrupt parties in place of `T - 1` the bound is false. -/
theorem fails_at_T : ¬ ∀ (S : Signer) (K : Type) [Fintype K] [Nonempty K] (ρ : Params S K)
    (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m) (B' Q : ℕ) (B : Forger ρ E), S.Hedged →
    (CorrectOn ρ E B' ∧ E.P.Prime ∧ ρ.N < E.P ∧ B.corrupt.card = ρ.T ∧ Asks ρ E B Q) →
    (law (game ρ E B) True).toReal ≤ S.Γ.euf .closed (toSigner ρ E B) + loss ρ E B' Q B := by
  intro h
  have := h mark Unit p1 e1 0 0 all (fun _ _ _ => (law_pure _).trans (PMF.map_const _ _).symm)
    ⟨fun _ _ _ _ _ _ _ _ _ j => j.elim0, Nat.prime_two, by decide, rfl, fun _ => trivial⟩
  rw [wins, no_loss] at this
  have h2 := half
  simp at this
  linarith
end LowerBounds.Generic.Full
