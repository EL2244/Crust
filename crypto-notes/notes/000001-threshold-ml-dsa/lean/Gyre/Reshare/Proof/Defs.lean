import Gyre.Reshare.Statement
import Gyre.Engine.Proof.Steps
import Gyre.Circuit.Proof.Base
/-! # Shared definitions of the proof with committees -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header opensOf Valid Twin walk together)
variable {p : Setup}

/-- The honest listed members whose points `v` pass the test of the header `k`. -/
def passing (sid : Sid p) (k : Header p) (v : Party p → Rows p Fq) : Finset (Party p) :=
  {j | j ∉ p.C ∧ (sid.2 j).isSome ∧ ∑ e, sid.1.com.point j ^ e.val • k.sigma e = total k.gamma (v j)}
/-- Row `t` of dealer `i`: the interpolation of the points that pass if the header shows points, and else its own polynomial. -/
def rowPoly (ω : Coins p) (sid : Sid p) (h : Party p → Option (Header p)) (i : Party p) (t : Fin (p.rows + 16)) : Fq[X] :=
  match (h i).bind fun k => k.points.map (k, ·) with
  | some (k, v) => Lagrange.interpolate (passing sid k v) sid.1.com.point (v · t)
  | none => (trim (rowsOf sid) (dealt ω sid.1.com ((sid.2 i).getD 0)) t).poly
def tapePoly (ω : Coins p) (sid : Sid p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (x : ℕ) : Fq[X] :=
  ∑ i ∈ D, C (sid.1.com.point i ^ (x % (#D - sid.1.com.f))) * nth (rowPoly ω sid h i) (x / (#D - sid.1.com.f))
def tapeClear (ω : Coins p) (sid : Sid p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (x : ℕ) : Fq :=
  (tapePoly ω sid D h x).eval 0
def badDeal (sid : Sid p) (v : Party p → Rows p Fq) : Set (Ext Fq) :=
  {γ | sid.1.com.Ok ∧ ∃ J ⊆ sid.1.com.members, #J = sid.1.com.f + 2 ∧
    (¬ ∀ t, ∃ P : Fq[X], P.natDegree ≤ sid.1.com.f ∧ ∀ j ∈ J, P.eval (sid.1.com.point j) = v j t) ∧
    ∃ σ : Fin (p.f + 1) → Ext Fq, sid.1.com.cut σ = σ ∧ ∀ j ∈ J, ∑ e, sid.1.com.point j ^ e.val • σ e = total γ (v j)}
/-- The points of the members of `A` lie on polynomials of the committee's degree. -/
def Committee.OnDegree (c : Committee p) (A : Finset (Party p)) (v : Party p → Rows p Fq) : Prop :=
  ∀ t, ∃ P : Fq[X], P.natDegree ≤ c.f ∧ ∀ j ∈ A, P.eval (c.point j) = v j t

section Run
variable (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
def State.empty : State p := ⟨[], [], [], [], []⟩
def eager (G : Γ.Good) (g N : ℕ) (k : KeyDraw) (δ : ℕ → G.Draw) (ω : Coins p) :
    Hook p Empty (fun _ => Unit) ((List (Sid p × View p × List Fq) × ℕ) × ℕ × List Bytes) := fun s sid j V note v z =>
  (fun y => (y.1.1, y.1.2, y.2)) <$>
    (planted (Q := List Fq × Bytes) (R := fun _ => List (List Fq)) Γ H E g N k.2.2 (image (E k.2.2) k.key) call ω s sid j V note v
      z.1).serve (fun x (l : ℕ × List Bytes) => pure (opensOf G H E k x (δ l.1), l.1 + 1, x.2 :: l.2)) z.2
def hostMiddle (G : Γ.Good) (g : ℕ) {N : ℕ} (ω : Coins p) (k : KeyDraw) (δ : Fin N → G.Draw) :=
  answer Γ H E (eager Γ H E G g N k (fun j => if h : j < N then δ ⟨j, h⟩ else G.inh.some) ω) ω
def middle (G : Γ.Good) (g N : ℕ) (𝒜 : Adversary p) (ω : Coins p) (k : KeyDraw) (δ : Fin N → G.Draw) :
    Prog Empty (fun _ => Unit) ((Name p × Bytes × Sig) × State p × (List (Sid p × View p × List Fq) × ℕ) × ℕ × List Bytes) :=
  aside Ask.law (𝒜.serve (hostMiddle Γ H E G g ω k δ) (.empty, ([], 0), 0, []))
def hostPlain (ω : Coins p) := answer (Q := Empty) (R := fun _ => Unit) (σ := Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω
def real (𝒜 : Adversary p) (ω : Coins p) : Prog Empty (fun _ => Unit) ((Name p × Bytes × Sig) × State p × Unit) :=
  aside Ask.law (𝒜.serve (hostPlain Γ H E ω) (.empty, ()))
def middleWins (G : Γ.Good) (g N : ℕ) (𝒜 : Adversary p) : ℝ :=
  letI := G.fin; letI := G.inh
  Env.closed.Pr do
    let x ← sample (unif (Coins p × KeyDraw × (Fin N → G.Draw)))
    let y ← middle Γ H E G g N 𝒜 x.1 x.2.1 x.2.2
    pure (Valid H (x.2.1.2.2, E x.2.1.2.2) (image (E x.2.1.2.2) x.2.1.key) y.1.2.1 y.1.2.2 ∧ y.1.2.1 ∉ y.2.2.2.2)
def clear (ω : Coins p) (sid : Sid p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (s1 : Vec 5 Fq) : Plan Fq :=
  program Γ H E (size sid D) s1 (tapeClear ω sid D h) sid.1.kind
def badCoin (ω : Coins p) (sid : Sid p) (D : Finset (Party p)) (h : Party p → Option (Header p)) : View p → Finset (Ext Fq) :=
  epsilon fun bad => (∀ V, #(bad V) ≤ 16 ^ 6) ∧ ∀ s1 V, (clear Γ H E ω sid D h s1).LocksAt V → (clear Γ H E ω sid D h s1).Sized V →
    (∀ V₀ r, V₀ ++ [.coin r] <+: V → r ∉ bad V₀) →
    (∀ V₀ o, V = V₀ ++ [.shown o] → o = ((clear Γ H E ω sid D h s1).run V₀).1.front.2.1) → (clear Γ H E ω sid D h s1).True V
def skeleton (sid : Sid p) : View p → Plan PUnit × Bool
  | .dealt D _ :: V => (program Γ H E (size sid D) 0 0 sid.1.kind).run V
  | _ => (.stop, false)
/-- Some process of a fit committee accepted a header with a bad `γ` whose passing points are off the committee's degree, or read a
bad challenge and locked. -/
def Lucky (ω : Coins p) (s : State p) : Prop :=
  ∃ x ∈ s.procs, x.task.com.Fit ∧ ∃ M ∈ x.members, ∃ D h V, x.view = .dealt D h :: V ∧
  ((∃ i, ∃ k ∈ h i, ∃ v ∈ k.points, k.gamma ∈ badDeal (x.task, M) v ∧ ¬ x.task.com.OnDegree (passing (x.task, M) k v) v) ∨
    ∃ V₀ r, V₀ ++ [.coin r] <+: V ∧ r ∈ badCoin Γ H E ω (x.task, M) D h V₀ ∧ (skeleton Γ H E (x.task, M) x.view).2 = true)
def Next (ω : Coins p) (s s' : State p) : Prop := ∃ mv r, ¬ Leaves (· ≠ (r, s', ())) (hostPlain Γ H E ω mv (s, ()))
abbrev Later (ω : Coins p) : State p → State p → Prop := Relation.ReflTransGen (Next Γ H E ω)
abbrev Reached (ω : Coins p) (s : State p) : Prop := Later Γ H E ω .empty s
def State.member (s : State p) (sid : Sid p) (j : Party p) : Option (Proc p) :=
  ((sid.2 j).bind (s.procs[·]?)).filter fun y => y.party = j ∧ y.task = sid.1 ∧ y.members = some sid.2
def lockView (s : State p) (sid : Sid p) : View p :=
  ((List.finRange p.N).findSome? fun j => (s.member sid j).bind fun y =>
    y.view.inits.find? fun V => (skeleton Γ H E sid V).2).getD []
structure Used (p : Setup) where (sid : Sid p) (view : View p) (lockers : Finset (Party p))
def used (s : State p) (sid : Sid p) : Used p :=
  let V := lockView Γ H E s sid
  ⟨sid, V, {j | ∃ y ∈ s.member sid j, V <+: y.view}⟩
/-- The name is fit and descends from key generation number `g`. -/
def Descends (g : ℕ) (s : State p) (n : Name p) : Prop := s.born[g]? = some n.root.sid ∧ n.Fit
/-- The batch signs with, or moves, a sharing of that key. -/
def OnLine (g : ℕ) (s : State p) (sid : Sid p) : Prop := ∃ n ∈ sid.1.name, Descends g s n
def calls (g : ℕ) (s : State p) : List (Sid p × ℕ) :=
  (s.first.reverse.filter fun x => OnLine g s x.1).foldl
    (fun l x => l ++ (List.range x.2.2).map fun i => (x.1, (l.filter (·.1 = x.1)).length + i)) []
/-- The key generation, then the batches on its line in the order of their first use, and the attempts opened. -/
structure Record (p : Setup) where (key : Option (Used p)) (uses : List (Used p)) (calls : List (Sid p × ℕ))
def record (g : ℕ) (s : State p) : Record p :=
  ⟨(s.born[g]?).map (used Γ H E s), (((s.first.reverse.filter fun x => OnLine g s x.1).map (·.1)).eraseDups).map (used Γ H E s),
    calls g s⟩
def Record.batches (π : Record p) : List (Used p) := π.key.toList ++ π.uses
/-- The end of a run that is counted under key number `g`. -/
def Counted (g N : ℕ) (ω : Coins p) (s : State p) : Prop := ¬ Lucky Γ H E ω s ∧ (s.first.map (·.2.2)).sum ≤ N ∧
  ∃ root : Name p, root.root = root ∧ Descends g s root ∧ (∃ i, (s.stored i root).isSome) ∧ s.Protects root
def Won (g N : ℕ) (ω : Coins p) (y : (Name p × Bytes × Sig) × State p × Unit) : Prop :=
  Valid H (y.1.1.key.1, E y.1.1.key.1) y.1.1.key.2 y.1.2.1 y.1.2.2 ∧ Descends g y.2.1 y.1.1 ∧ (∃ i, (y.2.1.stored i y.1.1).isSome) ∧
    ¬ y.2.1.Excused y.1.1.root y.1.2.1 ∧ Counted Γ H E g N ω y.2.1
def Hopeful (g N : ℕ) (π : Record p) (ω : Coins p) (s : State p) : Prop :=
  Reached Γ H E ω s ∧ ∃ s', Later Γ H E ω s s' ∧ record Γ H E g s' = π ∧ Counted Γ H E g N ω s'
def luckChance (𝒜 : Adversary p) : ℝ := Env.closed.Pr do
  let ω ← sample (unif (Coins p)); (fun y => Lucky Γ H E ω y.2.1) <$> real Γ H E 𝒜 ω

/-! ## Sharings -/
/-- The sharing of `s₁` under a name, as polynomials in the point of its committee. -/
def keyPoly (ω : Coins p) : Name p → Vec 5 Fq[X]
  | .born c r M (.dealt D h :: V) .. =>
    match ((program Γ H E (size (⟨.keygen c, r⟩, M) D) 0 (tapePoly ω (⟨.keygen c, r⟩, M) D h) (.keygen c)).run V).1 with
    | .store _ _ s1 => s1
    | _ => 0
  | .moved old c r M (.dealt D h :: _) => fun i => C ((keyPoly ω old i).eval 0) +
      ∑ k ∈ range c.f, monomial (k + 1) (tapeClear ω (⟨.reshare old c, r⟩, M) D h (1280 * k + i))
  | _ => 0
def sharing (ω : Coins p) (sid : Sid p) : View p → Plan Fq[X] × Bool
  | .dealt D h :: V => (program Γ H E (size sid D) (sid.1.name.elim 0 (keyPoly Γ H E ω)) (tapePoly ω sid D h) sid.1.kind).run V
  | _ => (.stop, false)
def TrueView (ω : Coins p) (sid : Sid p) : View p → Prop
  | .dealt D h :: V => (clear Γ H E ω sid D h fun i => (sid.1.name.elim 0 (keyPoly Γ H E ω) i).eval 0).True V
  | _ => False
end Run

/-! ## The large steps -/
def LuckBound : Prop := ∀ (p : Setup) (Γ : Suite) H E (𝒜 : Adversary p) (qG a : ℕ), Bounded 𝒜 qG a →
  luckChance Γ H E 𝒜 ≤ (qG + p.T * a) * luck p
def Carries : Prop := ∀ (p : Setup) (Γ : Suite) (G : Γ.Good) H E (𝒜 : Adversary p) (g N : ℕ) (π : Record p),
  ∃ Θ : Coins p × KeyDraw × (Fin N → G.Draw) ≃ Coins p × KeyDraw × (Fin N → G.Draw), ∀ x,
    Env.closed.Pr ((fun y => Won Γ H E g N (Θ x).1 y ∧ record Γ H E g y.2.1 = π) <$> real Γ H E 𝒜 (Θ x).1) ≤
    Env.closed.Pr ((fun y => (Valid H (x.2.1.2.2, E x.2.1.2.2) (image (E x.2.1.2.2) x.2.1.key) y.1.2.1 y.1.2.2 ∧
      y.1.2.1 ∉ y.2.2.2.2) ∧ record Γ H E g y.2.1 = π) <$> middle Γ H E G g N 𝒜 x.1 x.2.1 x.2.2)
def ToMiddleAll : Prop := ∀ (p : Setup) (Γ : Suite) (G : Γ.Good) H E (𝒜 : Adversary p) (NG N : ℕ),
  (World.plain H E).Pr (game Γ H E NG N 𝒜) ≤ ∑ g ∈ range NG, middleWins Γ H E G g N 𝒜 + luckChance Γ H E 𝒜
end Gyre.Reshare
