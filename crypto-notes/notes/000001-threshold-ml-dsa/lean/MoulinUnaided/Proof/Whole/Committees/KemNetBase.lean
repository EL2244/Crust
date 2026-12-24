import MoulinUnaided.Proof.Whole.Committees.EndsNet
import MoulinUnaided.Proof.Whole.Kem.NetBase
open _root_.Common Common.Hop Moulin.Engine MoulinUnaided.Whole.DigestLayer
noncomputable section
namespace MoulinUnaided.Whole.Pairwise
open Classical
open _root_.Common (Tab lazyT)
open _root_.Common (Game)
open Moulin.Proof.Called.Net (Exact reread run_reread law_reread quiet)
variable {G : Setup} {T : Kinds} {I Q α σ τ τ' Z' : Type} {R : Q → Type} {V' : Z' → Type} {B : Net G T I R}

def Ghost.blind {S : Sight B σ} (g : Ghost (S.tabled (τ := τ))) (t₀ : τ) (τ' : Type) : Ghost (S.tabled (τ := τ')) :=
  let e (z : B.μ × σ × τ') : B.μ × σ × τ := (z.1, z.2.1, t₀)
  ⟨fun z => g.Good (e z), fun z => g.lost (z.1, t₀), fun z => g.Aims (e z), fun z => g.born (e z), fun z => g.rid (e z),
    fun z => g.root (e z), fun z => g.met (e z), fun z => g.passed (e z), fun z => g.stored (e z)⟩
section
variable {S : Sight B σ} {τ₀ : Type} {g : Ghost (S.tabled (τ := τ₀))} {t₀ : τ₀} {m m' : B.μ} {s s' : σ} {t u : τ} {t' u' : τ'}
theorem Ghost.Still.blind (h : (g.blind t₀ τ).Still (m, s, t) (m', s', u)) : (g.blind t₀ τ').Still (m, s, t') (m', s', u') :=
  ⟨⟨h.good, h.root, h.logged, h.sealed⟩, h.born, h.rid, h.met, h.passed, h.stored⟩
theorem Ghost.Went.blind {a d} (h : (g.blind t₀ τ).Went (m, s, t) a d (m', s', u)) :
    (g.blind t₀ τ').Went (m, s, t') a d (m', s', u') :=
  ⟨⟨h.good, h.root, h.logged, h.sealed⟩, h.started, h.born, h.first, h.rid, h.met, h.echo, h.gated, h.passed, h.wave, h.stored⟩
end
variable {Λ : Game I R α} {ν' : (z : Z') → PMF (V' z)} {rd : (z : Λ.Z) → Prog Z' V' (Λ.V z)} {ψ χ}
  (h : Exact Λ.ν ν' rd ψ χ) {S : Sight B Λ.σ} {τ₀ : Type} {g : Ghost (S.tabled (τ := τ₀))} {t₀ : τ₀}
include h
theorem goes_reread (x v m s F) : B.goes (below (reread Λ ν' rd)) 0 x v (m, s, F) =
    (B.goes (below Λ) 0 x v (m, s, ψ F)).map fun o => (o.1, o.2.1, o.2.2.1, χ F o.2.2.2) :=
  (congrArg (PMF.map _) (run_reread h (B.go x v m) s F)).trans ((PMF.map_comp ..).trans (.symm ((PMF.map_comp ..).trans rfl)))
theorem lawful_blind (h₀ : Law.Calls (fun _ => true) (raise (Λ.first ())) 0)
    (l : Lawful (below Λ) 0 (g.blind t₀ (Tab Λ.V))) : Lawful (below (reread Λ ν' rd)) 0 (g.blind t₀ (Tab V')) := by
  have step {x s F r} (hr : r ∈ (distM 0 ((below (reread Λ ν' rd)).answer x (s, F))).support) :
      ∃ U, (r.1, r.2.1, U) ∈ (distM 0 ((below Λ).answer x (s, ψ F))).support := by
    simp only [below, Bridge.lawM_ofLaw] at hr ⊢
    rw [law_reread h] at hr
    obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨_, hr'⟩
  refine ⟨fun r hr => ?_, fun x ⟨s, F⟩ hz r hr => ?_, fun x t n π r z hz => l.stays' x t n π r (z.1, fun _ => none) hz,
    fun x ⟨m, s, F⟩ hz r hr => ?_, fun x v ⟨m, s, F⟩ a hz ha o ho => ?_, fun x ⟨m, s, F⟩ hz hx r hr => ?_,
    fun x v ⟨m, s, F⟩ a hz ha => ?_, fun x t n π π' o e => ?_,
    fun x t n π o => l.fits x t n π (o.1, o.2.1, o.2.2.1, fun _ => none), fun x v ⟨m, s, F⟩ a hz ha o ho => ?_⟩
  · simp only [below, Bridge.lawM_ofLaw] at hr
    obtain ⟨r₁, hr₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rw [show raise ((reread Λ ν' rd).first ()) = _ from raise_lower _, h.law] at hr₁
    obtain ⟨r₂, hr₂, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr₁
    refine l.init (r₂.1.1, r₂.1.2, fun _ => none) ?_
    simp only [below, Bridge.lawM_ofLaw]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, quiet h₀ hr₂ _, rfl⟩
  · obtain ⟨U, hr⟩ := step hr
    exact l.stays x (s, ψ F) hz _ hr
  · replace hr : r ∈ (run (reread Λ ν' rd) (B.aim x m) (s, F)).support := hr
    rw [run_reread h] at hr
    obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact (l.aim x (m, s, ψ F) hz r' hr').imp_right fun ⟨a, b, c⟩ =>
      ⟨a.blind, b, fun y hy => ⟨(c y hy).born, (c y hy).test⟩⟩
  · rw [goes_reread h] at ho
    obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact (l.go x v (m, s, ψ F) a hz ha o' ho').imp_right fun w => w.blind
  · obtain ⟨U, hr⟩ := step hr
    exact (l.ora x (m, s, ψ F) hz hx _ hr).imp_right fun w => w.blind
  · rw [goes_reread h]
    refine Lines.Ends.bind_up (l.fresh x v (m, s, ψ F) a hz ha) fun o => ?_
    have e : (g.blind t₀ (Tab V')).drew (m, s, F) o.1.2 = (g.blind t₀ (Tab Λ.V)).drew (m, s, ψ F) o.1.2 := by
      cases o.1.2 <;> rfl
    dsimp only
    rw [e]
    cases (g.blind t₀ (Tab Λ.V)).drew (m, s, ψ F) o.1.2
    exacts [.symm ((PMF.pure_map _ o).trans rfl), .symm ((PMF.map_comp ..).trans rfl)]
  · exact congrArg (fun r => (r.1, r.2.1, r.2.2.1, o.2.2.2)) (l.reads x t n π π' (o.1, o.2.1, o.2.2.1, fun _ => none) e)
  · rw [goes_reread h] at ho
    obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    intro hl n d hd π
    have := l.stores x v (m, s, ψ F) a hz ha o' ho' hl n d hd π
    exact ⟨this.1, fun π₀ h0 hπ => congrArg (fun r => (r.1, r.2.1, r.2.2.1, χ F r.2.2.2)) (this.2 π₀ h0 hπ)⟩
end MoulinUnaided.Whole.Pairwise
