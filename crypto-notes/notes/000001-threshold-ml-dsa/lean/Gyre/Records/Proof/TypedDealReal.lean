import Gyre.Records.Proof.TypedDealTools
/-! # The deal below, in closed form -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Records.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Records.State p π.bare} {b₀ : Book p.N π.bare}

section Data
variable (g) (a : Below p π) (j : Party p) (L : Party p → Option (π.bare.kem.CT × Key)) (fl : Party p → Bool) (k : Party p → Key)
def dκ (l : Party p) : Digest := g.1 (.kappa (k l) a j l)
def dS (l : Party p) : Rows p Fq := spread a.rows (g.1 (.stream (k l) a j l))
def dC : Rows p (Poly p) := fun t => through a.1.com a.2 j (dS g a j k · t)
def dW : Wires p π.bare := fun l => (((a.2 l).filter fun _ => l ≠ j).bind fun _ => L l).map fun e =>
  ⟨fl l, e.1, k l + g.1 (.mask (fl l) e.2 e.1 a j l (dκ g a j k l)), dκ g a j k l, fun t => a.1.com.at (dC g a j k t) l - dS g a j k l t⟩
def dH : Records.Head p π.bare := ⟨dW g a j L fl k, (header a.rows (dC g a j k) (g.1 (.deal a j (dW g a j L fl k)))).sigma,
  g.1 (.deal a j (dW g a j L fl k))⟩
def Sized : Prop := (∀ i, (a.2 i).isSome → i ∈ a.1.com.members) ∧ a.1.com.T ≤ #{i | (a.2 i).isSome} ∧
  #{i | (a.2 i).isSome} ≤ a.1.com.T + a.1.com.f ∧ ∀ l, (a.2 l).isSome → (L l).isSome
/-- The encapsulations of a dealer below. -/
def dL (σ : Records.Drawn p π.bare) (y : Records.Proc p π.bare) (M₀ : Members p) (sp : Party p → π.bare.kem.EK) (coins : Party p → Key) :
    Records.Code p π.bare (Party p → Option (π.bare.kem.CT × Key)) :=
  each p.N fun l => if fl l then pure (some (π.bare.wrap (sp l) (coins l)))
    else if (M₀ l).isSome then Records.linkTo σ y.slot y.party y.job.purpose (y.job.record.keys l) else pure none
end Data
section Asks
variable (k : Key) (a : Below p π) (i l : Party p)
@[simp] theorem evR_kappa : evR g z b₀ (Records.ask (.kappa k a i l)) = g.1 (.kappa k a i l) := rfl
@[simp] theorem evR_stream : evR g z b₀ (Records.ask (.stream k a i l)) = g.1 (.stream k a i l) := rfl
@[simp] theorem evR_mask (f K ct κ) : evR g z b₀ (Records.ask (.mask f K ct a i l κ)) = g.1 (.mask f K ct a i l κ) := rfl
@[simp] theorem evR_deal (w) : evR g z b₀ (Records.ask (.deal a i w)) = g.1 (.deal a i w) := rfl
end Asks
theorem lawR_bind {c : Records.Code p π.bare α} {o} (h : Calm o c) (f : α → Records.Code p π.bare β) (u) :
    lawR g z (c >>= f) u = lawR g z (f (evR g z u c)) u := by rw [lawR, lawWith_seq, ← lawR, lawR_calm h, PMF.pure_bind]
theorem real_deal {σ n} {y : Records.Proc p π.bare} {M₀ : Members p} {sp} {fl : Party p → Bool} {ob₀ he : Sigs p π.bare} (hhe : ∀ i, he i = some ())
    (hj : y.party ∉ p.C) (hm : y.members = none) (hn : M₀ y.party = some n)
    (hh : ∀ i, ∀ m ∈ M₀ i, peek (lower z) b₀ (.verify i (enc₀ (.hello m y.job (sp i))) ()))
    (ho : ∀ l, ((ob₀ l).isSome ∧ peek (lower z) b₀ (.verify l (enc₀ (.objection (y.job.record.keys l) y.party)) ())) ↔ fl l) :
    lawR g z (Records.deal enc₀ σ n y M₀ sp he ob₀) b₀ =
      (unif ((Party p → Key) × (Party p → Key))).bind fun kc => (lawR g z (dL fl σ y M₀ sp kc.2) b₀).bind fun u =>
        if Sized (y.job, M₀) u.1 then
          let h := dH g (y.job, M₀) y.party u.1 fl kc.1
          .pure (({ head := some h, sigs := fun _ => some () },
            ({ y with members := some (M₀, sp), out := kc.1, coins := kc.2, own := some h, mine := fun t => y.job.com.at (dC g (y.job, M₀) y.party kc.1 t) y.party } : Records.Proc p π.bare)),
            { u.2 with signed := (y.party, enc₀ (.head (y.job, M₀) h)) :: u.2.signed })
        else .pure (({}, y), u.2) := by
  unfold Records.deal
  rw [lawR, lawWith_sample_seq]
  refine congrArg _ (funext fun kc => ?_)
  obtain ⟨k, coins⟩ := kc
  dsimp only
  rw [← lawR]
  have hok : ∀ i, evR g z b₀ ((M₀ i).elim (pure True) fun m => Records.signedBy enc₀ i (.hello m y.job (sp i)) (he i)) := fun i => by
    cases hi : M₀ i with
    | none => trivial
    | some m => rw [hhe i]; exact (evR_signedBy (g := g) i _ (some ())).mpr ⟨rfl, hh i m hi⟩
  have hobj : ∀ l, evR g z b₀ (Records.signedBy enc₀ l (.objection (y.job.record.keys l) y.party) (ob₀ l)) = (fl l = true) := fun l => by
    rw [evR_signedBy]; exact propext (ho l)
  have hA : lawR g z (Records.checkList enc₀ σ n y M₀ sp he ob₀ coins) b₀ = (lawR g z (dL fl σ y M₀ sp coins) b₀).bind fun u => .pure
      (if Sized (y.job, M₀) u.1 then some fun l => ((M₀ l).filter fun _ => l ≠ y.party).bind fun _ => (u.1 l).map (decide (fl l = true), ·)
        else none, u.2) := by
    unfold Records.checkList
    dsimp only
    rw [lawR_bind (o := false) (.each fun _ => .elim (.pure _) fun _ => calm_signedByR ..),
      lawR_bind (o := false) (.each fun _ => calm_signedByR ..), lawR, lawWith_seq]
    simp only [evR_each, hobj, hok, hm, hn, true_and, implies_true]
    refine congrArg₂ PMF.bind (congrArg (lawWith _ · b₀) (congrArg _ (funext fun l => if_congr Iff.rfl rfl rfl))) (funext fun u => ?_)
    exact congrArg (fun v => PMF.pure (v, u.2)) (if_congr Iff.rfl rfl rfl)
  rw [lawR, lawWith_seq, ← lawR, hA, PMF.bind_bind]
  refine congrArg _ (funext fun u => ?_)
  obtain ⟨L, b₁⟩ := u
  rw [PMF.pure_bind]
  dsimp only
  by_cases hs : Sized (y.job, M₀) L
  swap
  · rw [if_neg hs, if_neg hs]; rfl
  rw [if_pos hs, if_pos hs]
  dsimp only
  refine (lawR_bind (g := g) (z := z) (c := each p.N fun l => Records.ask (Records.In.kappa (k l) (y.job, M₀) y.party l)) (o := false)
    (.each fun l => calm_askR (Records.In.kappa (k l) (y.job, M₀) y.party l)) _ _).trans ?_
  refine (lawR_bind (g := g) (z := z) (o := false) (.each fun _ => .map _ (calm_askR _)) _ _).trans ?_
  simp only [evR_each, evR_map, evR_ask]
  unfold Records.publish
  refine (lawR_bind (g := g) (z := z) (o := false) (.each fun _ => .elim (.pure _) fun _ => .map _ (.map _ (calm_askR _))) _ _).trans ?_
  refine (lawR_bind (g := g) (z := z) (o := false) (calm_askR _) _ _).trans ?_
  refine (lawWith_seq _ _ _ _).trans ?_
  refine ((congrArg (PMF.bind · _) (lawR_sign (g := g) (z := z) hj _ b₁)).trans (PMF.pure_bind _ _)).trans ?_
  have hw : evR g z b₁ (each p.N fun l => ((fun l => ((M₀ l).filter fun _ => l ≠ y.party).bind fun _ =>
      (L l).map (decide (fl l = true), ·)) l).elim (pure none) fun e =>
      (fun m => some (⟨e.1, e.2.1, m, g.1 (.kappa (k l) (y.job, M₀) y.party l), fun t => y.job.com.at (through y.job.com M₀ y.party fun x =>
        spread (Records.Batch.rows (y.job, M₀)) (g.1 (.stream (k x) (y.job, M₀) y.party x)) t) l -
        spread (Records.Batch.rows (y.job, M₀)) (g.1 (.stream (k l) (y.job, M₀) y.party l)) t⟩ : Wire p π.bare)) <$>
      Records.masked e.1 e.2 (y.job, M₀) y.party l (g.1 (.kappa (k l) (y.job, M₀) y.party l)) (k l)) =
      dW g (y.job, M₀) y.party L fl k := by
    rw [evR_each]; funext l
    unfold dW
    cases hM : M₀ l <;> by_cases hl : l = y.party <;> cases hd : L l <;>
      simp [hM, hl, hd, Records.masked] <;> rfl
  unfold dH dC
  rw [← hw]
  rfl
end Gyre.Records.Typed
