import Gyre.Records.Late.Statement.Claims
import Gyre.Reshare.Proof.Defs
/-! # Luck in the late game, and the steps of the proof -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open scoped BigOperators
variable {p : Setup} {κ : Kinds p}

/-- Equal digests in the list come from equal data. -/
def Bound (l : List (Entry κ)) : Prop := ∀ a b d, .datum a d ∈ l → .datum b d ∈ l → a = b
/-- The headers behind the first transcript of a process. -/
def State.heads (s : State κ) (x : Proc κ) (h : Party p → Option (Head κ)) : Prop :=
  ∃ b V u, x.batch = some b ∧ x.seen = some V ∧ .datum (.first b.1 x.job.com (count b.2) V.D h u) V.head ∈ s.log
/-- Member `j` of the batch accepted the points `v` from dealer `i`, under a header with the digests `d`. -/
def State.Accepted (s : State κ) (sid : κ.Digest) (i : Party p) (d : Digests κ) (j : Party p) (v : Rows p Fq) : Prop :=
  ∃ x ∈ s.member sid j, ∃ h, s.heads x.1 h ∧ (h i).map (·.digests) = some d ∧ x.1.points i = v
/-- The points of the members `J` lie on polynomials of the committee's degree. -/
def OnCurves (c : Committee p) (J : Finset (Party p)) (v : Party p → Rows p Fq) : Prop :=
  ∃ P : Rows p (Poly p), ∀ t, c.cut (P t) = P t ∧ ∀ j ∈ J, v j t = c.at (P t) j
/-- `f + 2` members accepted points that fit no polynomials, and their totals fit one at the challenge. -/
def DealLuck (s : State κ) : Prop := ∃ x ∈ s.procs, ∃ b ∈ x.batch, ∃ i d a γ, let c := x.job.com
  i ∈ p.C ∧ .datum (.dealt b.1 (num c i) d) a ∈ s.log ∧ .read (.challenge a) γ ∈ s.log ∧
  ∃ (J : Finset (Party p)) (v : Party p → Rows p Fq), #J = c.f + 2 ∧ (∀ j ∈ J, s.Accepted b.1 i d j (v j)) ∧ ¬ OnCurves c J v ∧
    ∃ σ : Fin (p.f + 1) → Ext Fq, c.cut σ = σ ∧ ∀ j ∈ J, ∑ e, c.point j ^ e.val • σ e = total γ (v j)
/-- `Gyre.Reshare.badCoin`, as a function of the program in the clear. -/
def badOf (c : Vec 5 Fq → Plan Fq) : View p → Finset (Ext Fq) :=
  epsilon fun bad => (∀ V, #(bad V) ≤ 16 ^ 6) ∧ ∀ s1 V, (c s1).LocksAt V → (c s1).Sized V →
    (∀ V₀ r, V₀ ++ [.coin r] <+: V → r ∉ bad V₀) →
    (∀ V₀ o, V = V₀ ++ [.shown o] → o = ((c s1).run V₀).1.front.2.1) → (c s1).True V
variable (F : Format κ) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem badCoin_eq (ω : Coins p) (sid : Sid p) (D h) : Reshare.badCoin Γ H E ω sid D h = badOf (Reshare.clear Γ H E ω sid D h) := rfl
/-- A process of a fit committee locked after a challenge that is bad for the values which `f + 1` members with its first transcript interpolate. -/
def CoinLuck (s : State κ) : Prop := ∃ x ∈ s.procs, ∃ b ∈ x.batch, ∃ V ∈ x.seen, (place Γ H E s x).2 = true ∧ x.job.com.Fit ∧
  ∃ (J : Finset (Party p)) (y : Party p → Proc κ), #J = x.job.com.f + 1 ∧
    (∀ j ∈ J, (s.member b.1 j).map (·.1) = some (y j) ∧ (y j).seen.map (·.head) = some V.head) ∧
    ∃ V₀ r, V₀ ++ [.coin r] <+: V.rest ∧ (node Γ H E s x V.D V₀).1.front.1 = 1 ∧ r ∈ badOf (fun s1 => program Γ H E (rows x.job b.2 * (#V.D - x.job.com.f)) s1
      (fun u => ∑ j ∈ J, x.job.com.weight J j * tape x.job.com V.D (y j).points u) (x.job.kind (x.named.getD 0).1 (x.named.getD 0).2)) V₀
def Luck (s : State κ) : Prop := ¬ Bound s.log ∨ DealLuck s ∨ CoinLuck Γ H E s
abbrev plainHook : Hook κ Empty (fun _ => Unit) Unit := fun _ _ _ _ _ _ v z => pure (v, z)
/-- The chance of luck in a run whose nonces differ. -/
def luckChance (𝒜 : Adversary κ) : ℝ :=
  Env.closed.Pr ((fun y => Function.Injective y.1.2 ∧ Luck Γ H E y.2.2.1) <$> play F Γ H E plainHook () 𝒜)

/-- Without luck, by records of what honest processes accept and hash. It needs no law of the format but that it draws nothing. -/
def Records : Prop := ∀ (p : Setup) (κ : Kinds p) (F : Format κ) H E (𝒜 : Adversary κ) (NG N : ℕ), p.N ≤ 2 ^ 20 → (∀ a, NoDraw (F.code a)) →
  let W := World.plain H E
  Env.closed.Pr (game F gyre H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.Pr (Online.game W false (toOnline F H E g N 𝒜)) + luckChance F gyre H E 𝒜
/-- Luck is a witness or a clash among honest calls. -/
def Chained : Prop := ∀ (p : Setup) (κ : Kinds p) (F : Format κ) names c ν H E (𝒜 : Adversary κ) (a : ℕ) (e : ℝ),
  p.N ≤ 2 ^ 20 → F.Ok names c ν → Law.Calls Sum.isRight 𝒜 a →
  HashChain.Resists oracles hashes 𝒜 (sizes κ gyre c ν) (perMove κ c * a) ((p.N + 1) * a) e → luckChance F gyre H E 𝒜 ≤ e
def Begins : Prop := ∀ (p : Setup) (κ : Kinds p) (F : Format κ) H E (𝒜 : Adversary κ) (N g : ℕ),
  Online.Starts (.plain H E) (toOnline F H E g N 𝒜) N
end Gyre.Records.Late
