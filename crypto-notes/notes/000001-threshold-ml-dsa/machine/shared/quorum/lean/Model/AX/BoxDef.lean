import Model.AK.BoxX
import Model.SB.Main
/-! The values on both stores, and the form of a step. -/
namespace E2E.AX
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB E2E.AK
variable {K : Kem1}

abbrev XH (K : Kem1) := List (BQX K × BAX K)
abbrev Lg (K : Kem1) := List (Made K)
noncomputable def xstep (bx : ISt K → BQ K → KP K (BA K × ISt K)) (nk cm : Nat) : Step (ISt K × KX K) (BQX K) (BAX K) := (boxX bx nk cm).step
/-- A step on boxJ. open on a name without bytes counts as a win. -/
noncomputable def stepL (cd : Codec) (nk cm : Nat) (q : BQX K) (F : BAX K → Lg K → RS K → Rat) (l : Lg K) (r : RS K) : Rat :=
  match q with
  | .open a => (match r.1.name a with | .val v => F (.a (.bytes v)) l r | _ => 1)
  | q => (xstep (boxJ cd) nk cm (r.1, r.2, l) q).E fun y => F y.1 y.2.2.2 (y.2.1, y.2.2.1)
def callX : BQX K → Nat := BQX.cost BQ.isCall 1
def ownX : BQX K → Nat := BQX.cost BQ.isOwn 1
def checkX : BQX K → Nat := BQX.cost BQ.isCheck 0
structure CtxX (cd : Codec) (h : XH K) (s : ISt K) (g : Gh K) (k : KS K) (c o N M : Nat) (q : BQX K) (F : BAX K → Lg K → RS K → Rat)
    (X : BAX K × (ISt K × KX K) → Rat) (B : Rat) : Prop where
  full : Full cd (baseX h) s g k c o
  fn : ∀ a l, Fn (F a l)
  hX : ∀ x, 0 ≤ X x
  hB : 0 ≤ B
  hc : c + callX q ≤ N
  ho : o + ownX q ≤ M
  fair : FairX cd h q
  ih : ∀ a l s' g' k', Full cd (baseX ((q, a) :: h)) s' g' k' (c + callX q) (o + ownX q) → U s' g' k' (F a l) ≤ X (a, (s', k', l)) + B
def GoalX (cd : Codec) (nk cm : Nat) (s : ISt K) (g : Gh K) (k : KS K) (l : Lg K) (q : BQX K) (F : BAX K → Lg K → RS K → Rat)
    (X : BAX K × (ISt K × KX K) → Rat) (B x : Rat) : Prop :=
  U s g k (stepL cd nk cm q F l) ≤ (xstep (boxI cd true) nk cm (s, k, l) q).E X + B + x
/-- The step q costs x N. -/
def StX (q : BQX K) (x : Nat → Rat) : Prop := ∀ (cd : Codec) (nk cm : Nat) h s g k l c o N M F X B,
  CtxX cd h s g k c o N M q F X B → GoalX cd nk cm s g k l q F X B (x N)
def StPush (K : Kem1) : Prop := StX (K := K) .pad cB ∧ (∀ v, StX (K := K) (.give v) cB) ∧ (∀ a, StX (K := K) (.dup a) cB) ∧
  (∀ a, StX (K := K) (.open a) cB) ∧ ∀ sv tk i j e m, StX (K := K) (.plant sv tk i j e m) cB
def StEnc (K : Kem1) : Prop := ∀ δ γ : Rat, K.toKem.Good δ γ → 0 ≤ γ → ∀ sv tk i j p, StX (K := K) (.q (.enc sv tk i j p)) (cO γ)

end E2E.AX
