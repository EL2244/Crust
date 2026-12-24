import Sylvanite.Spec.Leak.Extra
import Sylvanite.Spec.Sponge.Emul
/-!
The client games for some clients among others. The games count the errors and sessions of the target
clients only. The adversary also drives other honest clients, which have no limit and show their
outputs and leakage; each of their calls counts as a number of hash calls.
-/
open ENNReal
namespace Sylvanite.Final
open Model Scheme
section
variable {Q : Type} {R : Q → Type} {Leak : Type}

/-- The strings that a call of another client may hash. -/
def Cli.strings {I} : Cli I → ℕ | .load _ => 2 ^ 31 | .start .. => 2 ^ 38 | .finish .. => 2 ^ 5

/-- The model `M` in which the adversary can also call the other clients, who run `S`. -/
noncomputable def Model.among (M : Model Q R) (S : Scheme Q R Leak) : Model Q R where
  E := M.E ⊕ Cli (List Bytes)
  RE := SumR M.RE (Cli.Ans Leak)
  σ := S.Clients × M.σ
  init := M.init.map ({}, ·)
  step
    | .inl (.inl e), s => (M.step (.inl e) s.2).map fun o => (o.1, s.1, o.2)
    | .inl (.inr q), s => ((S.clients ⊤ q s.1).run (fun q => M.step (.inr q)) s.2).map
        fun o => (o.1.1, o.1.2, o.2)
    | .inr q, s => (M.step (.inr q) s.2).map fun o => (o.1, s.1, o.2)
  cost := Sum.elim M.cost Cli.strings

/-- The adversary runs the other clients itself, with the programs of `T`. -/
def Model.runs (M : Model Q R) (S T : Scheme Q R Leak) : Emul (M.among S) M where
  τ := T.Clients
  init := {}
  step
    | .inl e, s => (·, s) <$> Comp.ask (Q := M.E ⊕ Q) (R := SumR M.RE R) (.inl e)
    | .inr q, s => hon (T.clients ⊤ q s)

variable {M M' : Model Q R}

/-- The games of `f A`. -/
def Play.on (Γ : Play M' Leak) (f : ∀ {G RG α}, M.Adv G RG α → M'.Adv G RG α) : Play M Leak :=
  ⟨(Γ.servers <| f ·), (Γ.clients · <| f ·), (Γ.pw · · <| f ·), (Γ.verif · <| f ·),
    (Γ.uniq · <| f ·), (Γ.key <| f ·)⟩

/-- The mean `μ` of the games `Γ ω`. -/
def Play.avg {Ω} (μ : (Ω → ℝ≥0∞) → ℝ≥0∞) (Γ : Ω → Play M Leak) : Play M Leak :=
  ⟨fun A => μ fun ω => (Γ ω).servers A, fun l A => μ fun ω => (Γ ω).clients l A,
    fun g p A => μ fun ω => (Γ ω).pw g p A, fun l A => μ fun ω => (Γ ω).verif l A,
    fun l A => μ fun ω => (Γ ω).uniq l A, fun A => μ fun ω => (Γ ω).key A⟩
end

variable {Leak : Type} {M : Model Bytes (Bridge.RB Bytes Block)} (Γ : Play M Leak)
  (ideal : Bool → ℕ∞ → Env M Leak Bool → ℝ≥0∞)
  (ok : ∀ {G RG α}, M.Adv G RG α → (G → List (Cli Unit)) → Count → ℕ → Prop) (c : ℕ)
  (ε : ℕ → Count → ℕ → ℕ → ℝ≥0∞)

/-- The client fields of `SecureAt`. `ok A calls n N` bounds the calls of `A`, and `ε q n N T` is the
cost of `q` sessions. `ideal exact` is the world with simulated clients. -/
structure PrivateFor : Prop where
  priv : ∀ A n N T, ok A ([·.shape]) n N → (n.told c).work ≤ T →
    gap (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight false) A []))
      (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight true) A [])) ≤ 2 * ε n.start n N T
  sim : ∀ lim A n N T, ok A ([·.shape]) n N → (n.told c).work ≤ T →
    gap (Γ.clients lim A) (ideal false lim A) ≤ ε n.start n N T
  key : ∀ A n N T, ok A ([·.shape]) n N → (n.told c).work ≤ T → Γ.key A ≤ ε 0 n N T

/-- The fields of `VerifiableAt`, for `o` outputs per session; `δ R` is the gain from `R` errors. -/
structure VerifiableFor (o : ℕ) (δ : ℕ → ℝ≥0∞) : Prop where
  verif : ∀ (R : ℕ) A n N T, ok A ([·.shape]) n N → (n.told c).work + 2 ^ 14 * n.finish + R ≤ T →
    Γ.verif R A ≤ δ R + ε n.start n N T
  uniq : ∀ (R : ℕ) A n N T, ok A ([·.shape]) n N → (n.told c).work + 2 ^ 14 * n.finish + R ≤ T →
    Γ.uniq R A ≤ δ R + ε n.start n N T
  exact : ∀ (R : ℕ) A n N T, ok A ([·.shape]) n N → (n.told c).work + R ≤ T →
    gap (Γ.clients R A) (ideal true R A) ≤ δ R + ε n.start n N T
  popriv2 : ∀ (R : ℕ) A n N T, ok A Pop2.calls n N → (n.told c).work + R ≤ T →
    gap (Γ.clients R (Prod.fst <$> wrap (pairs false) A ([], fun _ => none)))
      (Γ.clients R (Prod.fst <$> wrap (pairs true) A ([], fun _ => none))) ≤ δ R + 2 * ε n.start n N T
  batch : ∀ (R m b b' : ℕ) A n N T, b < m → b' < m → ok A Batch.calls n N → (n.told c).work + R ≤ T →
    gap (Γ.clients R (Prod.fst <$> wrap (batch m b) A {}))
      (Γ.clients R (Prod.fst <$> wrap (batch m b') A {})) ≤ δ R + 2 * ε n.start n N T
  unlink : ∀ (R m : ℕ) (D : Head → PMF Bytes) (len : Head → ℕ) A n N T,
    (∀ h, ∀ x ∈ (D h).support, x.length = len h) → ok A Unlink.calls n N → (n.told c).work + R ≤ T →
    Γ.clients R ((fun o => decide (o.2.hidden = some o.1)) <$> wrap (unlink D o m) A {}) ≤
      (m : ℝ≥0∞)⁻¹ + (δ R + ε n.start n N T)

end Sylvanite.Final
