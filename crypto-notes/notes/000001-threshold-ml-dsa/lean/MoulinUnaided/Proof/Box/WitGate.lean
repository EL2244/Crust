import Common.Hops.Proof.Eval
import Common.Tools.GaussTheta
import Common.Tools.Prog
import Moulin.Proof.Chain.MoveNum
import Moulin.Proof.Gauss.Live.Base
import MoulinUnaided.Proof.Box.Base
import MoulinUnaided.Proof.Box.KeyingLoose
import MoulinUnaided.Proof.Box.KeyingMake
import MoulinUnaided.Proof.Box.WitCan
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Wit
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Live (mem_bind mem_pure)
variable {G : Setup} {α β δ ι : Type} {P : Finset (Party G)} {h : Party G}

theorem mem_of_law {μ : PMF α} {ν : PMF β} {Ψ : α → δ} {Φ : β → δ} (e : μ.map Ψ = ν.map Φ) {b} (hb : b ∈ ν.support) :
    ∃ a ∈ μ.support, Ψ a = Φ b :=
  (PMF.mem_support_map_iff ..).1 (e ▸ (PMF.mem_support_map_iff ..).2 ⟨b, hb, rfl⟩)
theorem mem_sample (O : Table) {p : PMF α} {a} (e : a ∈ p.support) : a ∈ (fixed O (sample p : X α)).support := by
  rwa [fixed_sample]
theorem mem_each : ∀ {n : ℕ} {p : Fin n → PMF α} {v : Fin n → α}, (∀ i, v i ∈ (p i).support) → v ∈ (each n p).support
  | 0, _, _, _ => (PMF.mem_support_pure_iff ..).2 (Subsingleton.elim _ _)
  | _ + 1, _, v, e => (PMF.mem_support_bind_iff ..).2 ⟨_, e 0, (PMF.mem_support_bind_iff ..).2
    ⟨_, mem_each fun i => e i.succ, (PMF.mem_support_pure_iff ..).2 (Fin.cons_self_tail v).symm⟩⟩
theorem mem_wide {n : ℕ} (v : Fin n → ℤ) : v ∈ (each n fun _ => gauss sW).support := mem_each fun i => by
  have := Chain.Move.sW_pos.ne'
  rw [PMF.mem_support_iff, Gauss.gauss_apply this, Ne, ENNReal.ofReal_eq_zero, not_le]
  exact div_pos (Gauss.rho_pos _ _) (Gauss.theta_pos' this _)

def Nil (r : Row ι Fp) : Prop := r.mask = 0 ∧ r.key = 0 ∧ r.prod = 0
def MoveNil (z : Conversion Fp) : Prop := (∀ i, Nil (z.tie i) ∧ ∀ a, (z.tie i).tie (.inr a) = 0) ∧ ∀ i, Nil (z.ω i)
def TeeNil (z : Image Fp) : Prop := Nil z.bits ∧ ∀ i, Nil (z.tz i)
abbrev nought : Sh G → Fp := fun _ => 0
theorem nil_map (r : Row ι (Sh G)) : Nil (r.map nought) := ⟨rfl, rfl, rfl⟩
theorem lone {o : α} {b b' : α → α} {m : (Sh G → Fp) → α → β} (hP : h ∈ P) (hl : Least P h) (e : b o = b' o)
    (hb : ∀ φ, m φ (b o) = m (φ ∘ blind h) o) (hb' : ∀ φ, m φ (b' o) = m (φ ∘ bare) o) :
    m (stand P h) o = m nought o ∧ ∀ j ∈ P, j ≠ h → m (share P j) o = m nought o := by
  have key (φ : Sh G → Fp) (h1 : ∀ v, φ (blind h v) = φ v) (h2 : ∀ v, φ (bare v) = 0) : m φ o = m nought o := by
    rw [← show φ ∘ blind h = φ from funext h1, ← hb, e, hb', show φ ∘ bare = nought from funext h2]
  exact ⟨key _ (stand_blind hP) (stand_bare hl), fun j hj ne =>
    key _ (share_blind P ne) (share_bare fun l => ne (le_antisymm (l h hP) (hl j hj)))⟩
theorem bare_one : bare (1 : Sh G) = 1 := rfl

def zeros (ρ : ℕ) (rid : Dig) (x : Script G) (w : WideInputs G) (g : Toss) : Named G :=
  ⟨ρ, x, w, g, 0, 0, fun i => said g ((0 : Points G) (some i)), rid⟩
variable {ρ : ℕ} {rid : Dig} {g : Toss} {x : Script G} {w : WideInputs G}
theorem holds_zero {d : Dealt G (Sh G)} (e : (d.map (value P)).point = 0) : d.holds P 0 = 0 :=
  funext fun o => funext fun p => by
    rw [Dealt.holds, show value P (d.point o p) = 0 from congrFun (congrFun e o) p]
    cases o <;> exact zero_add _
theorem zeros_fits {c : Program (Sh G) α} {deal : α → Dealt G (Sh G)} {o} (ho : x.out c = some o) (ht : x.True P c)
    (e : (deal o).holds P 0 = 0) : (zeros ρ rid x w g).Fits P c deal x :=
  ⟨ht, o, ho, fun _ _ => congrArg (fun v : Points G => said g (v _)) e⟩
theorem zeros_curve : (zeros ρ rid x w g).OneCurve 0 := fun l => ⟨0, by rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _,
  Polynomial.eval_zero, fun _ _ => Polynomial.eval_zero.trans (congrFun (said_zero g) l).symm⟩
theorem zeros_fair {s : State G} (e : (ρ, 0, g) ∈ s.tosses) : s.Fair (zeros ρ rid x w g) 0 = True :=
  eq_true ⟨0, e, rfl, fun _ _ => rfl⟩
def dealt (ρ : ℕ) (P : Finset (Party G)) (y : WideInputs G) (i : Party G) : Mv Fq := ∑ j ∈ P, y.at (G.t ρ) j (some i)
theorem zeros_held (y : WideInputs G) : (zeros ρ rid x w g).heldQ P y = dealt ρ P y := funext fun _ => add_zero _
def Redrawn (ρ : ℕ) (P : Finset (Party G)) (h : Party G) (w : WideInputs G) (a : Mv ℤ) (ψ : Fin 127 → Mv Fq) (y : WideInputs G) : Prop :=
  y.wide = update w.wide h a ∧ ∀ i, dealt ρ P y i = dealt ρ P w i + curve Fq ρ (a.modq - (w.wide h).modq) ψ i
theorem redrawn (hG : G.Ok) (hP : h ∈ P) (w : WideInputs G) (a : Mv ℤ) (ψ : Fin 127 → Mv Fq) :
    ∃ y ∈ (w.redraw h ρ).support, Redrawn ρ P h w a ψ y := by
  have law := congrArg PMF.support (wideGives G w h ρ hG)
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff ..).1 (law.ge ((PMF.mem_support_bind_iff ..).2
    ⟨a.1, mem_wide _, (PMF.mem_support_bind_iff ..).2 ⟨a.2, mem_wide _, (PMF.mem_support_bind_iff ..).2
      ⟨ψ, mem_support_unif ψ, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩))
  refine ⟨y, hy, congrArg Prod.fst e, fun i => ?_⟩
  have e' (j : Party G) : y.at (G.t ρ) j (some i) = _ := congrFun (congrFun (congrArg Prod.snd e) j) i
  simp only [dealt, e', sum_add_distrib, sum_ite_eq', if_pos hP]
theorem gate_make (hG : G.Ok) (hl : lead (G.on ρ) = some h) (least : Least (G.on ρ) h) (g : Toss) :
    ∃ x z te Δ, MoveNil z ∧ TeeNil te ∧ ∀ (O : Table) (s : State G) rid w e qm tk ψ mb ω α α' β β' a ψq, s.made < G.R →
    (ρ, 0, g) ∈ s.tosses → let r := (G.cls ρ).row; ∃ own : Party G → Conversion Fp × Image Fp, ∃ y, (∀ j ∈ G.on ρ, own j = if j = h then
      (z.plus (modP (keyOf e)).1 mb ω α α', te.plus r (keyOf e) qm β β') else (z, te)) ∧ Redrawn ρ (G.on ρ) h w a ψq y ∧
    s.addKeygen ρ rid True (fun j => (Δ + curve Fp ρ (whole r (keyOf e) tk - Δ) ψ j, dealt ρ (G.on ρ) y j)) own
      (fun j => (own j).1.sent (Least (G.on ρ) j) (y.wide j)) ∈ (fixed O (answer (.keygen (zeros ρ rid x w g)) s)).support := by
  have hP := (mem_sdiff.1 (lead_mem hl)).1
  obtain ⟨x, o, ho, ht, ⟨hY, hp⟩, hb⟩ := (can_making ρ g).script hP (takes_making hG ρ g) (image_making (value_one _) ρ g)
    (image_making (blind_one h) ρ g) (image_making bare_one ρ g)
  have hz := holds_zero hp
  have un := (untiedHolds G x).2.1 ρ g o ho
  obtain ⟨l1, l2⟩ := lone (m := fun φ (o : KeygenOut G (Sh G)) => (o.move.map φ, o.tee.map φ)) hP least hb (fun _ => rfl) fun _ => rfl
  refine ⟨x, o.move.map nought, o.tee.map nought, o.Δ, ⟨fun i => ⟨nil_map _, un.1 i⟩, fun _ => nil_map _⟩,
    ⟨nil_map _, fun _ => nil_map _⟩, fun O s rid w e qm tk ψ mb ω α α' β β' a ψq hs hc => ?_⟩
  have fits : (zeros ρ rid x w g).Fits _ _ _ x := zeros_fits ho ht hz
  have can : s.canKeygen (zeros ρ rid x w g) = some (h, o) := by
    show (lead (G.on ρ)).bind (fun h => (x.out (keygen G ρ g)).bind _) = _
    rw [hl, Option.bind_some, ho, Option.bind_some]
    exact if_pos ⟨hs, fits, (show o.deal.Y = 0 from hY) ▸ zeros_curve⟩
  obtain ⟨o', m1, e1⟩ := mem_of_law (keygenGives G (zeros ρ rid x w g) h o hG (lead_mem hl) ho fits)
    (mem_support_unif (e, qm, tk, ψ, (mb, ω, α, α'), β, β'))
  obtain ⟨y, m2, e2⟩ := redrawn (ρ := ρ) hG hP w a ψq
  refine ⟨_, y, fun j hj => (congrFun (congrArg Prod.snd e1) j).trans ?_, e2, ?_⟩
  · show (if j = h then _ else _) = _
    split_ifs with c
    · exact congrArg (fun z : Conversion Fp × Image Fp => (z.1.plus _ mb ω α α', z.2.plus _ _ qm β β')) l1
    · exact l2 j hj c
  rw [answer, can]
  refine mem_bind (mem_sample O m1) (mem_bind (mem_sample O m2) ((PMF.mem_support_pure_iff ..).2 ?_))
  have e4 := congrArg Prod.fst e1
  simp only [show (zeros ρ rid x w g).off = 0 from rfl, show (zeros ρ rid x w g).ρ = ρ from rfl, hz, Pi.zero_apply,
    zero_add] at e4 ⊢
  rw [zeros_fair hc, zeros_held]
  exact congrFun (congrFun (congrArg (s.addKeygen ρ rid True) (funext fun j =>
    congrArg (·, dealt ρ (G.on ρ) y j) (congrFun e4 j).symm)) _) _

end MoulinUnaided.Box.Wit
