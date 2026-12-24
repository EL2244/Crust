import Gyre.Async.Proof.Keygen.AgreeKeptKeygen
import Gyre.Async.Proof.Keys.TrueKey
import Gyre.Async.Proof.Signing.Stage
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical Gyre.Async.Opening
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω' : Ω I}
variable {σ σ' σf : State ℕ (V L)} {ms msf : List (Sd L × ℕ × ℕ)} {Δ : Shift L} {m : Rec L} {x : Proc ℕ (V L)}

section Shape
variable (p : Game.Setup L) (u : Public) (H H' : Bytes → Common.Out)
theorem own_circ (τ τ' υ π circ) : (p.own u τ τ' υ π circ).circ = circ := rfl
attribute [local irreducible] colWeight Whole.bitProd in
theorem same_of {τ τ₁ : Place (V L) → V L} (τ') {υ υ₁} (π π₁ strm) {circ circ' : Circ Fq (V L) ℕ}
    (hk : ∀ dg, τ₁ (.kings dg) = τ (.kings dg)) (hd : ∀ s i n H, τ₁ (.deal s i n H) = τ (.deal s i n H)) (hu : υ₁ = υ)
    (hc : circ' = { circ with forms := circ'.forms, prods := circ'.prods, result := circ'.result, bits := circ'.bits
                              omega := circ'.omega, tee := circ'.tee }) :
    Both.Same₃ (p.params u τ υ π circ strm) (p.own u τ₁ τ' υ₁ π₁ circ') := by
  subst hu
  have hr : circ'.rows = circ.rows := by rw [hc]
  have e2 : (p.bare τ₁ u.1 circ' 0 0).colW = (p.bare τ u.1 circ 0 strm).colW := by
    funext s i prev N ro; simp only [Setup.bare, hd, hr]
  have e3 : (p.bare τ₁ u.1 circ' 0 0).coefW = (p.bare τ u.1 circ 0 strm).coefW := by
    funext s i prev N ro; simp only [Setup.bare, hd]
  have e : (p.bare τ₁ u.1 circ' 0 0).digestW = (p.bare τ u.1 circ 0 strm).digestW := by
    funext dg; simp only [Setup.bare, hk]
  obtain ⟨f, q, r, b, o, t, rfl⟩ : ∃ f q r b o t,
    circ' = { circ with forms := f, prods := q, result := r, bits := b, omega := o, tee := t } := ⟨_, _, _, _, _, _, hc⟩
  unfold Both.Same₃ Both.Same
  show Ctx.mk .. = Ctx.mk ..
  congr 1
variable (s : Sd L)
theorem rec_moved {c : Ctx Fq (V L) ℕ} {circ : Circ Fq (V L) ℕ} (y a b)
    (h : c.circ = { circ with forms := c.circ.forms, result := c.circ.result }) : let d := m.circ u c s y a b
    d = { circ with forms := d.forms, prods := d.prods, result := d.result, bits := d.bits, omega := d.omega, tee := d.tee } := by
  obtain ⟨f, r, e⟩ : ∃ f r, c.circ = { circ with forms := f, result := r } := ⟨_, _, h⟩
  clear h
  cases c
  dsimp only at e
  subst e
  rfl
theorem rec_lengths (c : Ctx Fq (V L) ℕ) (y a b) : let d := m.circ u c s y a b
    (∀ s η m vals st, (d.forms s η m vals st).length = (c.circ.forms s η m vals st).length) ∧
    (∀ s η vals k, (d.prods s η vals k).length = (c.circ.prods s η vals k).length) ∧
    d.omega.length = c.circ.omega.length ∧ (∀ xs, (d.tee xs).length = (c.circ.tee xs).length) ∧ d.result = c.circ.result := by
  refine ⟨fun _ _ _ _ _ => ?_, fun _ _ _ _ => ?_, ?_, fun _ => ?_, rfl⟩ <;> simp only [Rec.circ]
  case refine_2 => split_ifs <;> simp only [List.length_map, List.length_zipIdx]
  all_goals simp only [List.length_map, List.length_zipIdx]
end Shape
theorem hash_eq (ω ω' : Ω I) : ω'.H = ω.H := rfl
theorem Linked.kings (h : Linked E ω ω' σf msf Δ) (dg) : ω'.τ (.kings dg) = ω.τ (.kings dg) := h.rest _ fun _ _ _ _ _ _ => nofun
theorem Linked.deals (h : Linked E ω ω' σf msf Δ) (s i n H) : ω'.τ (.deal s i n H) = ω.τ (.deal s i n H) :=
  h.rest _ fun _ _ _ _ _ _ => nofun

abbrev Env.simWith (E : Env L) (ω' : Ω I) (m : Rec L) (s0 : Sd L) (y : Wire → V L) (a : Fq) (b : Bool) : Ctx Fq (V L) ℕ :=
  E.own ω' (m.circ E.u (E.own ω' (E.p.circuit E.u ω'.H)) s0 y a b)
theorem same_log (h : OnRun E ω ω' σ σf msf Δ) : Both.Same₃ (E.c ω) (E.own ω' (E.p.circuit E.u ω'.H)) :=
  same_of E.p E.u _ _ _ _ h.link.kings h.link.deals h.link.kept.1 (by rw [hash_eq ω ω'])
theorem same_sim (h : OnRun E ω ω' σ σf msf Δ) (s0 y a b) : Both.Same₃ (E.c ω) (Env.simWith E ω' m s0 y a b) :=
  same_of E.p E.u _ _ _ _ h.link.kings h.link.deals h.link.kept.1 (rec_moved E.u s0 y a b (by
    rw [own_circ, hash_eq ω ω']))
def SimCtx (E : Env L) (ω' : Ω I) (m : Rec L) (c' : Ctx Fq (V L) ℕ) : Prop :=
  c' = E.own ω' (E.p.circuit E.u ω'.H) ∨ ∃ s0 y a b, c' = Env.simWith E ω' m s0 y a b
theorem SimCtx.same (h : OnRun E ω ω' σ σf msf Δ) {c'} (hc : SimCtx E ω' m c') : Both.Same₃ (E.c ω) c' := by
  rcases hc with rfl | ⟨s0, y, a, b, rfl⟩
  exacts [same_log h, same_sim h s0 y a b]
theorem SimCtx.lengths {c'} (hc : SimCtx E ω' m c') : let d := E.p.circuit E.u ω'.H
    (∀ s η m vals st, (c'.circ.forms s η m vals st).length = (d.forms s η m vals st).length) ∧
    (∀ s η vals k, (c'.circ.prods s η vals k).length = (d.prods s η vals k).length) ∧
    c'.circ.omega.length = d.omega.length ∧ (∀ xs, (c'.circ.tee xs).length = (d.tee xs).length) ∧ c'.circ.result = d.result := by
  rcases hc with rfl | ⟨s0, y, a, b, rfl⟩
  · rw [own_circ]
    exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, rfl, fun _ => rfl, rfl⟩
  · have k := rec_lengths (m := m) E.u s0 (E.own ω' (E.p.circuit E.u ω'.H)) y a b
    rw [own_circ] at k ⊢
    exact k
theorem len_sim (h : OnRun E ω ω' σ σf msf Δ) {c'} (hc : SimCtx E ω' m c') (s pub st pt pt') :
    (c'.stepVals .none s pub st pt').length = ((E.c ω).stepVals .none s pub st pt).length := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hc.lengths
  exact Both.len_same₃ (hc.same h) (fun s η ms vals st => (h1 s η ms vals st).trans rfl) (fun s η vals k => (h2 s η vals k).trans rfl)
    (h3.trans rfl) (fun xs => (h4 xs).trans rfl) s pub st pt pt'

theorem OnRun.luckNow (h : OnRun E ω ω' σ σf msf Δ) : (E.c ω).NoLuck σ := h.below.noLuck h.luck
theorem OnRun.rows (h : OnRun E ω ω' σ σf msf Δ) : Both.Rows₂ (E.c ω) σ :=
  have G := (Env.good h.fit (ω := ω)).1
  ⟨G, from_of_reach h.now.reach, Top.decodedTrue _ G σ h.now.reach h.luckNow, Top.usedPrescribed _ G σ h.now.reach h.luckNow⟩
theorem kept_sim (h : OnRun E ω ω' σ σf msf Δ) {c'} (hc : SimCtx E ω' m c') :
    Both.Kept (E.c ω) c' σ := by
  intro s r pw mm V _ _ _
  have e0 : c'.circ.reads = (E.c ω).circ.reads := by
    have k := hc.same h
    generalize E.c ω = c at k
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := k.elim
    rfl
  simp only [Ctx.attemptResult, e0, hc.lengths.2.2.2.2]
  rfl
theorem pub_sim (h : OnRun E ω ω' σ σf msf Δ) (hx : x ∈ σ.procs)
    {c'} (hc : SimCtx E ω' m c') (s st run) :
    c'.pubFor .none ((E.move ω Δ).proc x) s st run = (E.c ω).pubFor .none x s st run :=
  Both.pub_kept₃ (hc.same h) h.rows (kept_sim h hc) hx (Both.alike_proc₃ _ x) s st run
theorem outcome_sim (h : OnRun E ω ω' σ σf msf Δ) (hx : x ∈ σ.procs)
    {c'} (hc : SimCtx E ω' m c') (s r) :
    c'.outcome .none ((E.move ω Δ).proc x) s r = (E.c ω).outcome .none x s r :=
  Both.outcome_kept₃ (hc.same h) h.rows (kept_sim h hc) hx (Both.alike_proc₃ _ x) s r
end Gyre.Async.Coupling
