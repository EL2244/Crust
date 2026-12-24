import Sylvanite.Proof.Math.Uc.QREngGame
import Sylvanite.Proof.Math.Uc.QRStrWrap
import Sylvanite.Proof.Math.Uc.QMixFaithful
import Sylvanite.Proof.Math.Uc.QMixLayer
import Sylvanite.Proof.Math.Uc.QFreeIdeal
/-! The open engine under a tariff. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc
open Quantum Model Mix
open Sylvanite.Comp hiding pure
attribute [local instance] xrNe

section
variable {Q O Ω C N K Leak α β : Type} {R : Q → Type} {RΩ : Ω → Type} {RC : C → Type} [DecidableEq Q]
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}

/-- `A` for a query; classes and prices for calls. -/
abbrev tP {M' : Reg Ω} (cls : C → Option K) (A : ℕ) (w : C → ℕ) : Tariff (Op RΩ M' ⊕ C) K :=
  .of (Sum.elim (fun _ => none) cls) (weight A w)
/-- The same with further calls that are idle. -/
abbrev tI {M' : Reg Ω} {Y : Type} (cls : C → Option K) (A : ℕ) (w : C → ℕ) : Tariff (Op RΩ M' ⊕ (C ⊕ Y)) K :=
  tP (Sum.elim cls fun _ => none) A (Sum.elim w fun _ => 0)
abbrev tO {M' : Reg (Ω ⊕ (Q ⊕ Point))} (cls : C → Option K) (A : ℕ) (w : C → ℕ) :
    Tariff (Op (Wide RΩ R O) M' ⊕ (C ⊕ YQ Q)) K := tI cls A w

structure Open.Dues (V : Open R O RΩ RC M Leak) (t : Tariff Q K) (cls : C → Option K) (A : ℕ) (wC : C → ℕ)
    (Up : V.σ → Prop) (b : ℕ) (p : Prices) : Prop where
  unit : 1 ≤ p.hash
  first : ∀ s, Ran (tO cls A wC) (Up ·.2) (V.call (.inl (.inr (.key none))) s) b
  wake : ∀ s, Up s → Ran (tO cls A wC) Up (V.wake s) 0
  query : ∀ q s, Up s → Ran (tO cls A wC) Up (V.query q s) p.hash
  hash : ∀ q s, Up s → Fits t (tO cls A wC) p.hash q (V.call (.inl (.inl q)) s) ∧
    (V.call (.inl (.inl q)) s).Ends (Up ·.2)
  call : ∀ q s, Up s → Ran (tO cls A wC) (Up ·.2) (V.call (.inl (.inr q)) s) (p.of q)
  names : ∀ l s, Up s → Ran (tO cls A wC) (Up ·.2) (V.call (.inr (.names l)) s) 0
  note : ∀ pk s, Up s → Ran (tO cls A wC) (Up ·.2) (V.call (.inr (.accepted pk)) s) p.note

variable {V : Open R O RΩ RC M Leak} {t : Tariff Q K} {cls : C → Option K} {A : ℕ} {wC : C → ℕ}
  {Up : V.σ → Prop} {b : ℕ} {p : Prices}

theorem Open.Dues.comp {Ω' C' : Type} {RΩ' : Ω' → Type} {RC' : C' → Type} [∀ q, Nonempty (RΩ q)]
    [∀ q, Nonempty (RΩ' q)] [Nonempty O] [DecidableEq Ω'] (Ψ : Phys RΩ RΩ' V.reg.left C RC C' RC') {cls' wC'}
    (hq : ∀ q s, (Ψ.query q s).Cost (weight 1 wC') 1)
    (hc : ∀ x s, Fits (.of cls wC) (tP cls' 1 wC') 1 x (Ψ.call x s)) (h : V.Dues t cls 2 wC Up b p) :
    Open.Dues (V.comp (Ψ.beside (YQ Q) (YR R O)) : Open R O RΩ' RC' M Leak) t cls' 1 wC' (Up ·.1) b p := by
  have u := Nat.le_refl 1
  have up : ∀ {X β} {t : Tariff X K} {x} {p : Prog RΩ' Ψ.reg C' RC' β}, Fits t (tP cls' 1 wC') 1 x p →
      Fits t (tO cls' 1 wC') 1 x (Ψ.lift (RP := XR R O) (RG := YR R O) p) := fun h =>
    h.subst (t'' := tO cls' 1 wC') u (by rintro ((_ | _) | _) <;> exact Fits.ask rfl (one_mul _).ge)
  have st : ∀ x s, True → Fits (tO cls 2 wC) (tO cls' 1 wC') 1 x
      ((Ψ.beside (RP := XR R O) (YQ Q) (YR R O)).step x s) ∧
      ((Ψ.beside (RP := XR R O) (YQ Q) (YR R O)).step x s).Ends fun _ => True := by
    rintro ((I | q) | c | y) s - <;> refine ⟨?_, .triv _⟩
    · refine .map ?_ _; exact .ask (by rfl) (by exact le_rfl)
    · have := (up (t := .of (fun _ => none) fun _ => 1) (x := ())
        (.loud (.of_cost (hq q.first s)) le_rfl (fun e => nomatch e.1) rfl)).pay
      exact .loud (n := 1 * 1 + 1) (.map (this.bind fun _ => .map (.ask _ le_rfl) _) _) le_rfl
        (fun e => nomatch e.1) rfl
    · have := up (hc c s)
      exact ⟨this.pay, this.idle, this.cls⟩
    · refine .map ?_ _; exact .ask (by rfl) (by exact le_rfl)
  have one : ∀ {c n} s, Ran (tO cls 2 wC) Up c n → Ran (tO cls' 1 wC') (Up ·.1)
      (Comp.sim (Ψ.beside (RP := XR R O) (YQ Q) (YR R O)).step c s) n := fun s e =>
    ⟨(e.sim₁ (t' := tO cls' 1 wC') (Nat.le_refl 1) st trivial).1, e.2.sim_fst _ _⟩
  have two : ∀ x s n, Ran (tO cls 2 wC) (Up ·.2) (V.call x s.1) n → Ran (tO cls' 1 wC') (Up ·.2.1)
      ((V.comp (Ψ.beside (YQ Q) (YR R O)) : Open R O RΩ' RC' M Leak).call x s) n := fun x s n e =>
    (e.sim₁ (t' := tO cls' 1 wC') (Nat.le_refl 1) st trivial).map fun _ e => e.1
  refine ⟨h.unit, fun s => two _ _ _ (h.first _), fun s e => one _ (h.wake _ e), fun q s e => one _ (h.query q _ e),
    fun q s e => ⟨?_, (two _ _ _ ⟨(h.hash q _ e).1.pay, (h.hash q _ e).2⟩).2⟩, fun q s e => two _ _ _ (h.call q _ e),
    fun q s e => two _ _ _ (h.names q _ e), fun q s e => two _ _ _ (h.note q _ e)⟩
  have := (h.hash q _ e).1.sim (b := 1) (t'' := tO cls' 1 wC') (Nat.le_refl 1) st (s := s.2) trivial
  rw [one_mul] at this
  exact this.map _

variable [∀ c, Nonempty (RC c)] {bytes : O → Bytes} {blank : O} (o : ℕ)

theorem Open.Dues.rated (h : V.Dues t cls A wC Up b p) (ht : t.e = 1 ∧ ∀ q, t.w q = 1) :
    Rated (V.engine bytes blank N) t (Sum.elim (fun _ => none) (Sum.elim cls fun _ => none))
      (weight A (Sum.elim wC fun _ => o)) Up b p := by
  have em : ∀ x, Fits (tO cls A wC) (tA (W := wideWorld R RΩ (ROut RC N O) V.reg bytes blank)
      (Sum.elim (fun _ => none) (Sum.elim cls fun _ => none)) (weight A (Sum.elim wC fun _ => o))) 1 x
      (emitWide (R := R) (RΩ := RΩ) (RC := RC) (M' := V.reg) bytes blank N x) := by
    rintro ((_ | _) | _ | (_ | _) | _) <;> exact Fits.ask rfl (one_mul _).ge
  have u := Nat.le_refl 1
  refine ⟨?_, ⟨ht.1, fun q => (ht.2 q).le, h.unit⟩, fun s => (h.first s).subst u em,
    fun I s e => ((h.wake s e).subst u em).bind (m := 0)
    fun _ e => .ofMap (em (.inl (.act _))).pay fun _ => e, fun q s e => ((h.query q s e).subst u em).map fun _ e => e,
    fun q s e => ⟨(h.hash q s e).1.subst u em, (h.hash q s e).2.subst' _⟩, fun q s e => (h.call q s e).subst u em,
    fun q s e => ((h.names q s e).subst u em).map fun _ e => e, fun q s e => ((h.note q s e).subst u em).map fun _ e => e⟩
  rintro L ((_ | _) | _) <;> exact Fits.ask rfl (one_mul _).ge

theorem runs_toProg {M' : Reg (Ω ⊕ (Q ⊕ Point))} {w : C → ℕ} {c : (wideWorld R RΩ RC M' bytes blank).M.Prog α} {n}
    (h : Runs (tW (W := wideWorld R RΩ RC M' bytes blank) (Sum.elim (fun _ => none) cls) (weight A w)) none c n) :
    Runs (tI cls A w) none (toProg c) n :=
  ((Ran.of h).subst (t' := tI cls A w) (Nat.le_refl 1)
    (by rintro (((_ | _) | _) | _) <;> exact Fits.ask rfl (one_mul _).ge)).1
end

namespace Wrap
variable {Q O Q' C Kl Leak : Type} {R : Q → Type} {R' : Q' → Type} {RC : C → Type} {S : Scheme Q R Leak}
  [Fintype O] [Nonempty O] [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Nonempty (R' q)]
  [∀ c, Nonempty (RC c)] {M : Reg Q} (X : Final.QSim R R' M Leak)

abbrev tX {N : Reg (Q' ⊕ Triple)} (cy : Q' → Option Kl) : Tariff (Op (SimR R') N ⊕ (Q' ⊕ Triple)) Kl :=
  tI cy 1 fun _ => 1

/-- Hash calls keep their classes, `cy` being the classes of outer calls. -/
def Fares (t : Tariff Q Kl) (cy : Q' → Option Kl) (Up : X.σ → Prop) (a : ℕ) : Prop :=
  ∀ q s, Up s → Fits t (tX cy) a q (X.call (.inl q) s)

def clsE (cy : Q' → Option Kl) : (Q ⊕ Q') ⊕ C → Option Kl | .inl (.inr y) => cy y | _ => none

/-- A request costs `e` more than other calls. -/
def fee (c e : ℕ) : Final.SimQ → ℕ | .accept .. => c + e | _ => c

def rates (A a c e n cLoad cBlind cEval cFin d : ℕ) : Prices :=
  { prices A a c n cLoad cBlind cEval cFin d with accept := A * (cEval * a + c + e) }

variable {X} (K : Kit S O) (blank : O) (fgn : List Bytes → Q → Bool) (ld : Bytes → C) {t : Tariff Q Kl}
  {cy : Q' → Option Kl}

theorem opened_dues {Up b a c cB cA} (h : Tolls X Up b a cB)
    (hs₀ : ∀ q, Asked q → ∀ s, Up s → (X.call (.inr q) s).Cost wOuter (fee c cA q)) (hf : Fares X t cy Up a) (ht : t.e = 1 ∧ ∀ q, t.w q = 1)
    (h₀ : 1 ≤ a) (hn : ∀ l q, fgn l q → ¬ t.idle q ∧ t.cls q = none)
    {Cl : S.ClientSim} {c₁ c₂ c₃ c₄ c₅ c₆} (hc : S.Costs Cl c₁ c₂ c₃ c₄ c₅ c₆)
    (ha : ∀ pk t r x, (K.again pk t r x).QBound c₄) {d₁ d₂ d₃ d₄ d₅ d₆} (hp : S.Paces Cl t d₁ d₂ d₃ d₄ d₅ d₆)
    (ha' : ∀ pk a r x, Runs t none (K.again pk a r x) d₄) {A d}
    {wC : (Q ⊕ Q') ⊕ C → ℕ} (hA : 1 ≤ A) (h₁ : ∀ q, wC (.inl q) ≤ A) (h₂ : ∀ pk, wC (.inr (ld pk)) ≤ d) :
    (opened RC K X blank fgn ld).Dues t (clsE cy) A wC (Up ·.2.2.1) (A * b) (rates A a c cA S.nOut d₂ d₃ d₄ d₅ d) := by
  let τ := tA (W := WO RC K X blank) (Sum.elim (fun _ => none) (clsE cy)) (weight A wC)
  have re : ∀ x, Fits τ (tO (clsE cy) A wC) 1 x (openRegroup RC K X blank x) := by
    rintro ((((_ | _) | _) | _) | _) <;>
      exact Fits.ask (RX' := SumR OpR (SumR (RE R R' RC) (YR R O))) rfl (one_mul _).ge
  have sb : ∀ {α n P} {p : SimProg (WO RC K X blank) α}, Ran τ P p n →
      Ran (tO (clsE cy) A wC) P (p.subst (openRegroup RC K X blank)) n := fun e => e.subst (Nat.le_refl 1) re
  have one : ∀ x n, τ.w x ≤ n → Runs τ none (ask x : SimProg (WO RC K X blank) _) n := fun x n e => .ask x e
  have free : ∀ x, τ.idle x → Comp.Within τ none (ask x : SimProg (WO RC K X blank) _) := fun x e => .ask (.inl e)
  have op : ∀ cs x b, True → Fits (tX cy) τ A x (openOp RC K X blank cs x b) ∧
      (openOp RC K X blank cs x b).Ends fun _ => True := by
    rintro cs ((I | q) | q | p) b - <;> refine ⟨?_, .triv _⟩
    · exact .quiet ((free _ ⟨rfl, rfl⟩).map _)
    · refine .map ?_ _; exact .ask (by rfl) (by exact (mul_one A).ge)
    · refine .map ?_ _; exact .ask (by rfl) (by exact (h₁ _).trans (mul_one A).ge)
    refine .quiet ?_
    dsimp only [openOp]; unfold purchase; dsimp only
    repeat' first
      | exact (free _ ⟨rfl, rfl⟩).map _
      | exact .pure _
      | split
  have run : ∀ {α n} {c : X.σ → Prog (SimR R') X.reg (Q' ⊕ Triple) (SimR R') (α × X.σ)} (s : X.σ × Purse O),
      Paid wOuter (Up ·.2) (c s.1) n → Ran τ (Up ·.2.1) (openRun RC K X blank c s) (A * n) := fun s e =>
    ((Ran.paid (t := tX cy) e).sim (t' := τ) (hA.trans (mul_one A).ge) (op _) trivial).map fun _ e => e.1
  have hs : ∀ q (s : X.σ × Purse O), Up s.1 → Fits t τ (A * a) q (openRun RC K X blank (X.call (.inl q)) s) :=
    fun q s e => ((hf q _ e).sim (t'' := τ) (hA.trans (mul_one A).ge) (op _) trivial).map _
  have wk : ∀ s : X.σ × Purse O, Up s.1 → Ran τ (Up ·.1) (openWake RC K X blank s) 0 := fun s e =>
    (run (c := fun t => ((), ·) <$> X.wake t) s ((h.wake _ e).map fun _ e => e)).map fun _ e => e
  have cl : ∀ q, Asked q → ∀ s : X.σ × Purse O, Up s.1 → Ran τ (Up ·.2.1) (openEng RC K X blank (.inr q) s) (A * fee c cA q) :=
    fun q e s u => run s ⟨hs₀ q e _ u, (h.call q e _ u).2⟩
  have lo : ∀ q (s : X.σ × Purse O), Up s.1 → Ran τ (Up ·.2.1) (lowOn (S := S) (openEng RC K X blank) q s)
      (A * (wSpend (E := (qrom R M).E) (Q := Q) a c (.inr q) + mixLow 0 0 cA 0 q)) := fun q s e => by
    cases q <;> dsimp only [lowOn]
    any_goals first | exact cl _ (by trivial) _ e | exact Ran.map (cl _ (by trivial) _ e) fun _ e => by exact e | exact .pure e
    exact Ran.mono (n := A * c + (0 + A * c)) (Ran.bind (cl (.permit ..) trivial _ e) fun _ e =>
      Ran.bind (Ran.of (one (.inl (.inr (.inr _))) 0 le_rfl)) fun _ _ =>
      Ran.map (cl (.verdict ..) trivial _ e) fun _ e => by exact e) (by simp only [wSpend, fee, mixLow]; nlinarith)
  have co : ∀ q (s : Core S × X.σ × Purse O) n m m' l, Up s.2.1 → Reads t (core (M := qrom R M) K q s.1) n →
      (core (M := qrom R M) K q s.1).Cost (wSpend 0 c) m →
      (core (M := qrom R M) K q s.1).Cost (mix (qrom R M) 0 (mixLow 0 0 cA 0)) m' → a * n + (m + m') ≤ l →
      Ran τ (Up ·.2.2.1) (coreOn K (openEng RC K X blank) q s) (A * l) := fun q s n m m' l e k k' k'' hl => by
    let u := (qrom R M).tariff (G := Low) t fun _ => 0
    let u' : Tariff _ _ := ⟨u.cls, u.idle, fun x => a * u.w x + (wSpend 0 c x + mix (qrom R M) 0 (mixLow 0 0 cA 0) x), a * u.e⟩
    refine Ran.map (Ran.sim (t := u') (t' := τ) (I := (Up ·.1))
      (.of ((k.scale_add (t₂ := u') (a := a) (k'.add k'') rfl (fun _ e => e) (fun _ => le_rfl) le_rfl).mono hl))
      (show 1 ≤ A * (a * t.e) by simpa [ht.1] using Nat.mul_le_mul hA h₀) ?_ e) fun _ e => e.2
    have ld : ∀ {x β n P} {p : SimProg (WO RC K X blank) β}, Ran τ P p n → n ≤ A * u'.w x → ¬ u'.idle x →
        u'.cls x = none → Fits u' τ A x p ∧ p.Ends P := fun e a b c => ⟨.loud e.1 a b c, e.2⟩
    rintro (((I | q) | q) | q) s e
    · exact ld (Ran.bind (n := 0) (m := 0) (wk s e) fun _ e =>
        .ofMap (one (.inl (.inl (.inl (.act _)))) _ le_rfl) fun _ => by exact e) (Nat.zero_le _) id rfl
    · exact ld (run (c := fun t => ((), ·) <$> X.query q t) s ((h.query q _ e).map fun _ e => e))
        (Nat.mul_le_mul_left _ (Nat.le_add_right_of_le (mul_one a).ge)) id rfl
    · have := hs q s e
      exact ⟨⟨this.pay.mono ((mul_assoc ..).le.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))), this.idle, this.cls⟩, (run s (h.hash q _ e)).2⟩
    · exact ld (lo q s e) (Nat.mul_le_mul_left _ (by cases q <;> simp [u', u, tariff, wSpend])) id rfl
  have pe : ∀ i t l (s : X.σ × Purse O), Up s.1 → Ran τ (Up ·.1) (permitsOn (openEng RC K X blank) i t l s) (l.length * (A * c)) :=
    fun i t l => by
      induction l with
      | nil => exact fun _ e => .pure e
      | cons n l ih => exact fun _ e => ((cl (.permit ..) trivial _ e).bind fun _ e => ih _ e).mono (by simp [add_mul, fee]; omega)
  refine ⟨hA.trans (Nat.le_mul_of_pos_right _ a.succ_pos), fun s => sb ?_, fun s e => sb ((wk _ e).map fun _ e => e),
    fun q s e => sb (Ran.mono (Ran.bind (wk _ e) fun _ e =>
      Ran.bind (Ran.of (one (.inl (.inl (.inl (.query _)))) A le_rfl)) fun _ _ => Ran.map
      (run (c := fun t => ((), ·) <$> X.query _ t) _ ((h.query _ _ e).map fun _ e => e)) fun _ e => by exact e)
      (by simp [rates, prices, mul_add, add_comm])), fun q s e => ⟨.subst (t' := τ) ?_ (Nat.le_refl 1) re, Ends.subst' ?_ _⟩,
    fun q s e => sb ?_, fun l s e => .pure e, fun pk s e => sb (.ofMap (one _ _ (h₂ pk)) fun _ => e)⟩
  · refine Ran.map (P := (Up ·.2.2.1)) (Ran.map (P := (Up ·.2.1)) ?_ fun _ e => e) fun _ e => e
    erw [sim_map]
    refine Ran.map (P := (Up ·.2.1)) ?_ fun _ e => e
    erw [sim_ask]
    exact (run _ (h.first _)).map fun _ e => e
  · dsimp only [openCall]; split
    · rename_i g
      exact .loud ((one (.inl (.inl (.inr (.inl (.inl q))))) A (h₁ _)).map _) (by simp [rates, prices, mul_add, ht.2]) (hn _ _ g).1 (hn _ _ g).2
    · exact ((hs _ _ e).map _).mono (by simp [rates, prices, mul_add])
  · dsimp only [openCall]; split
    exacts [Ends.mapOf ((Ends.triv _).mono fun _ _ => e), ((run _ (h.hash q _ e)).map fun _ e => by exact e).2]
  · refine Ran.map (P := (Up ·.2.2.1)) ?_ fun _ e => e
    cases q
    any_goals exact Ran.map (cl _ (by trivial) _ e) fun _ e => by exact e
    case finish =>
      refine Ran.mono (Ran.bind (m := S.nOut * (A * c)) (co _ _ _ _ _ _ e (core_reads hp ha' ..) (cost_core hc ha _ _) (core_cost hc ha _ _) le_rfl)
        fun ⟨_, _⟩ e => ?_) (le_of_eq (by simp only [rates, prices, Prices.of, corePace, mixCore]; ring))
      dsimp only
      split
      exacts [Ran.mono (Ran.map (pe _ _ _ _ e) fun _ e => e) (Nat.mul_le_mul_right _ (List.length_take_le ..)),
        .pure e]
    all_goals exact co _ _ _ _ _ _ e (core_reads hp ha' ..) (cost_core hc ha _ _) (core_cost hc ha _ _) (le_of_eq (by simp only [corePace, callCost, Wrap.callCost, mixCore] <;> ring))
end Wrap

end Sylvanite.Final.Uc
