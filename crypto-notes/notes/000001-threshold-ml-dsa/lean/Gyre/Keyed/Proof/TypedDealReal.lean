import Gyre.Keyed.Proof.TypedDealTools
/-! # The deal below, in closed form -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Keyed.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Keyed.State p π.bare} {b₀ : Book p.N π.bare}

section Data
variable (g) (z) (b₀) (a : Below p π) (j : Party p) (sp : Party p → π.bare.kem.EK) (fl : Party p → Bool) (k coins : Party p → Key)
def dκ (l : Party p) : Digest := g.1 (.kappa (k l) a j l)
def dS (l : Party p) : Rows p Fq := spread a.rows (g.1 (.stream (k l) a j l))
def dC : Rows p (Poly p) := fun t => through a.2 j (dS g a j k · t)
def dL (l : Party p) : Option (π.bare.kem.CT × Key) :=
  if fl l then some (π.bare.wrap (sp l) (coins l)) else peek (lower z) b₀ (.link j l)
def dW : Wires p π.bare := fun l => (((a.2 l).filter fun _ => l ≠ j).bind fun _ => dL z b₀ j sp fl coins l).map fun e =>
  ⟨fl l, e.1, k l + g.1 (.mask (fl l) e.2 e.1 a j l (dκ g a j k l)), dκ g a j k l, fun t => (dC g a j k t).at l - dS g a j k l t⟩
def dH : Keyed.Head p π.bare := ⟨dW g z b₀ a j sp fl k coins, (header a.rows (dC g a j k) (g.1 (.deal a j (dW g z b₀ a j sp fl k coins)))).sigma,
  g.1 (.deal a j (dW g z b₀ a j sp fl k coins))⟩
def Sized : Prop := p.T ≤ #{i | (a.2 i).isSome} ∧ #{i | (a.2 i).isSome} ≤ p.T + p.f ∧ ∀ l, (a.2 l).isSome → (dL z b₀ j sp fl coins l).isSome
end Data
section Asks
variable (k : Key) (a : Below p π) (i l : Party p)
@[simp] theorem evR_kappa : evR g z b₀ (Keyed.ask (.kappa k a i l)) = g.1 (.kappa k a i l) := rfl
@[simp] theorem evR_stream : evR g z b₀ (Keyed.ask (.stream k a i l)) = g.1 (.stream k a i l) := rfl
@[simp] theorem evR_mask (f K ct κ) : evR g z b₀ (Keyed.ask (.mask f K ct a i l κ)) = g.1 (.mask f K ct a i l κ) := rfl
@[simp] theorem evR_deal (w) : evR g z b₀ (Keyed.ask (.deal a i w)) = g.1 (.deal a i w) := rfl
end Asks
theorem lawR_bind {c : Keyed.Code p π.bare α} {o} (h : Calm o c) (f : α → Keyed.Code p π.bare β) (u) :
    lawR g z (c >>= f) u = lawR g z (f (evR g z u c)) u := by rw [lawR, lawWith_seq, ← lawR, lawR_calm h, PMF.pure_bind]
theorem calm_checkList (n y M sp he ob coins) : Calm true (Keyed.checkList (p := p) (π := π.bare) enc₀ n y M sp he ob coins) :=
  Calm.bind (.each fun _ => .elim (.pure _) fun _ => calm_signedByR ..) fun _ => Calm.bind (.each fun _ => calm_signedByR ..) fun _ =>
    Calm.bind (.each fun _ => .ite (.pure _) (show Calm true (Keyed.use _) from ⟨rfl, fun _ => trivial⟩)) fun _ => .pure _
theorem real_deal {n} {y : Keyed.Proc p π.bare} {M₀ : Members p} {sp} {fl : Party p → Bool} {ob₀ he : Sigs p π.bare} (hhe : ∀ i, he i = some ()) (hj : y.party ∉ p.C)
    (hm : y.members = none) (hn : M₀ y.party = some n)
    (hh : ∀ i, ∀ m ∈ M₀ i, peek (lower z) b₀ (.verify i (enc₀ (.hello m y.job (sp i))) ()))
    (ho : ∀ l, ((ob₀ l).isSome ∧ peek (lower z) b₀ (.verify l (enc₀ (.objection y.party)) ())) ↔ fl l) :
    lawR g z (Keyed.deal enc₀ n y M₀ sp he ob₀) b₀ =
      (unif ((Party p → Key) × (Party p → Key))).bind fun kc =>
        if Sized z b₀ (y.job, M₀) y.party sp fl kc.2 then
          let h := dH g z b₀ (y.job, M₀) y.party sp fl kc.1 kc.2
          .pure (({ head := some h, sigs := fun _ => some () },
            ({ y with members := some (M₀, sp), out := kc.1, coins := kc.2, own := some h, mine := fun t => (dC g (y.job, M₀) y.party kc.1 t).at y.party } : Keyed.Proc p π.bare)),
            { b₀ with signed := (y.party, enc₀ (.head (y.job, M₀) h)) :: b₀.signed })
        else .pure (({}, y), b₀) := by
  unfold Keyed.deal
  rw [lawR, lawWith_sample_seq]
  refine congrArg _ (funext fun kc => ?_)
  obtain ⟨k, coins⟩ := kc
  dsimp only
  rw [← lawR]
  have hok : ∀ i, evR g z b₀ ((M₀ i).elim (pure True) fun m => Keyed.signedBy enc₀ i (.hello m y.job (sp i)) (he i)) := fun i => by
    cases hi : M₀ i with
    | none => trivial
    | some m => rw [hhe i]; exact (evR_signedBy (g := g) i _ (some ())).mpr ⟨rfl, hh i m hi⟩
  have hobj : ∀ l, evR g z b₀ (Keyed.signedBy enc₀ l (.objection y.party) (ob₀ l)) = (fl l = true) := fun l => by
    rw [evR_signedBy]; exact propext (ho l)
  have hA : evR g z b₀ (Keyed.checkList enc₀ n y M₀ sp he ob₀ coins) =
      if Sized z b₀ (y.job, M₀) y.party sp fl coins then
        some fun l => ((M₀ l).filter fun _ => l ≠ y.party).bind fun _ => (dL z b₀ y.party sp fl coins l).map (decide (fl l = true), ·)
      else none := by
    unfold Keyed.checkList
    simp only [evR_bind, evR_each, evR_pure, hobj, hok, hm, hn, true_and, implies_true]
    have hL : ∀ l, evR g z b₀ (if fl l = true then pure (some (π.bare.wrap (sp l) (coins l))) else Keyed.use (.link y.party l)) =
        dL z b₀ y.party sp fl coins l := fun l => by
      unfold dL; by_cases q : fl l = true <;> simp only [q, if_true, if_false] <;> rfl
    simp only [hL]; exact if_congr Iff.rfl rfl rfl
  rw [lawR_bind (calm_checkList ..), hA]
  by_cases hs : Sized z b₀ (y.job, M₀) y.party sp fl coins
  swap
  · rw [if_neg hs, if_neg hs]; rfl
  rw [if_pos hs, if_pos hs]
  dsimp only
  refine (lawR_bind (g := g) (z := z) (c := each p.N fun l => Keyed.ask (Keyed.In.kappa (k l) (y.job, M₀) y.party l)) (o := false)
    (.each fun l => calm_askR (Keyed.In.kappa (k l) (y.job, M₀) y.party l)) _ _).trans ?_
  refine (lawR_bind (g := g) (z := z) (o := false) (.each fun _ => .map _ (calm_askR _)) _ _).trans ?_
  simp only [evR_each, evR_map, evR_ask]
  unfold Keyed.publish
  refine (lawR_bind (g := g) (z := z) (o := false) (.each fun _ => .elim (.pure _) fun _ => .map _ (.map _ (calm_askR _))) _ _).trans ?_
  refine (lawR_bind (g := g) (z := z) (o := false) (calm_askR _) _ _).trans ?_
  refine (lawWith_seq _ _ _ _).trans ?_
  refine ((congrArg (PMF.bind · _) (lawR_sign (g := g) (z := z) hj _ b₀)).trans (PMF.pure_bind _ _)).trans ?_
  have hw : evR g z b₀ (each p.N fun l => ((fun l => ((M₀ l).filter fun _ => l ≠ y.party).bind fun _ =>
      (dL z b₀ y.party sp fl coins l).map (decide (fl l = true), ·)) l).elim (pure none) fun e =>
      (fun m => some (⟨e.1, e.2.1, m, g.1 (.kappa (k l) (y.job, M₀) y.party l), fun t => (through M₀ y.party fun x =>
        spread (Keyed.Batch.rows (y.job, M₀)) (g.1 (.stream (k x) (y.job, M₀) y.party x)) t).at l -
        spread (Keyed.Batch.rows (y.job, M₀)) (g.1 (.stream (k l) (y.job, M₀) y.party l)) t⟩ : Wire p π.bare)) <$>
      Keyed.masked e.1 e.2 (y.job, M₀) y.party l (g.1 (.kappa (k l) (y.job, M₀) y.party l)) (k l)) =
      dW g z b₀ (y.job, M₀) y.party sp fl k coins := by
    rw [evR_each]; funext l
    unfold dW
    cases hM : M₀ l <;> by_cases hl : l = y.party <;> cases hd : dL z b₀ y.party sp fl coins l <;>
      simp [hM, hl, hd, Keyed.masked] <;> rfl
  unfold dH dC
  rw [← hw]
  rfl
end Gyre.Keyed.Typed
