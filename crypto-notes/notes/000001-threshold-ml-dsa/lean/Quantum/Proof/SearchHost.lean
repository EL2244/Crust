import Quantum.Proof.SearchCells
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # The host of Hide for Search, its conditions, and its two worlds

host reads a point through its three cells in world true and through the cell outside in world false, and its test of a
hit reads the bit. It meets Ok, and the bit of a named point is hidden at the share of the rare set. World true has the
chance of the program on the oracle itself. -/
noncomputable section
namespace Quantum.Hiding.Seek
open Classical Function Common
open scoped ENNReal
variable {X Z β : Type} {Y : X → Type} {V : Z → Type}
variable (μ : (x : X) → PMF (Y x)) (A : (x : X) → Set (Y x)) (h : ∀ x, share μ A x < 1)

/-- The player of Search sends no message. -/
abbrev NoMsg : Empty → Type := fun e => e.elim
/-- The host: world true reads the three cells, world false the cell outside, and a hit is the bit. -/
def host : Hide.Host NoMsg Y (Val A) where
  σ := Unit
  ν := laws μ A h
  start := .ret ()
  send := fun e => e.elim
  read := fun b _ x => if b then comp A x else
    (fun v : {y : Y x // y ∉ A x} => v.1) <$> Common.call (Q := Cell X) (R := Val A) (Cell.outside x)
  hit := fun _ x => Common.call (Q := Cell X) (R := Val A) (Cell.bit x)
theorem host_ok : (host μ A h).Ok := by
  refine ⟨fun b s p => ?_, fun s p v => trivial, fun g s p hg => ?_⟩
  · cases b
    · exact fun v => trivial
    · intro v; cases v <;> exact fun _ => trivial
  · have hb : g (.bit p) = false := by
      have := congrArg (fun m : PMF Bool => m (g (.bit p))) hg
      simpa [host, Common.call, fixed, PMF.pure_apply] using this
    simp only [host, comp, Common.call, fixed, hb, Bool.false_eq_true, ↓reduceIte]; rfl

/-- All calls of the program meet P. -/
def Only {Z : Type} {V : Z → Type} (P : Z → Prop) : Prog Z V β → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only P (k b)
  | .ask z k => P z ∧ ∀ v, Only P (k v)
theorem only_bind {Z : Type} {V : Z → Type} {γ : Type} {P : Z → Prop} {p : Prog Z V β} {f : β → Prog Z V γ}
    (hp : Only P p) (hf : ∀ b, Only P (f b)) : Only P (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | draw q k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact ⟨hp.1, fun v => ih v (hp.2 v)⟩
theorem only_serve {Q Z : Type} {R : Q → Type} {V : Z → Type} {σ : Type} {P : Z → Prop} {h' : (x : Q) → σ → Prog Z V (R x × σ)}
    (hh : ∀ x s, Only P (h' x s)) (p : Prog Q R β) (s : σ) : Only P (p.serve h' s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b s
  | ask x k ih => exact only_bind (hh x s) fun r => ih r.1 r.2
/-- A program whose calls miss the point z leaves z in the table as it was. -/
theorem only_keeps {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {P : Z → Prop} (p : Prog Z V β) (hp : Only P p) :
    ∀ T, ∀ r ∈ (lazyT ν p T).support, ∀ z, ¬ P z → r.2 z = T z := by
  induction p with
  | ret a => intro T r hr z _; rw [lazyT_ret, PMF.mem_support_pure_iff] at hr; rw [hr]
  | draw q k ih =>
    intro T r hr z hz; rw [lazyT_draw, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hb⟩ := hr; exact ih b (hp b) T r hb z hz
  | ask y k ih =>
    intro T r hr z hz
    obtain ⟨v, T₁, h₁, -, hv⟩ := path_ask hr
    cases e : T y with
    | some w => rw [lazyT_ask_some _ e] at hr; exact ih w (hp.2 w) T r hr z hz
    | none =>
      rw [lazyT_ask_none _ e, PMF.mem_support_bind_iff] at hr
      obtain ⟨w, -, hw⟩ := hr
      rw [ih w (hp.2 w) _ r hw z hz, update_of_ne (fun q => hz (by rw [q]; exact hp.1))]
/-- World false reads no bit. -/
theorem only_false (D : Hide.Player NoMsg Y β) :
    Only (fun c : Cell X => ∀ x, c ≠ .bit x) (D.serve ((host μ A h).answer false) ()) := by
  refine only_serve (fun c s => ?_) D ()
  rcases c with e | p | p
  · exact e.elim
  all_goals exact ⟨fun x => by simp, fun v => trivial⟩
/-- In world false the bit of any named point is still unread, so a hit has chance at most its share. -/
theorem host_hidden (ε : ℝ) (h0 : 0 ≤ ε) (hε : ∀ x, share μ A x ≤ .ofReal ε) : Hide.Hidden (host μ A h) ε := by
  intro P
  unfold Hide.names Hide.chance
  refine ENNReal.toReal_le_of_le_ofReal h0 ?_
  change lazy _ (P.serve ((host μ A h).answer false) () >>= fun r => _) _ true ≤ _
  rw [lazy_bind, PMF.bind_apply]
  refine mean_le_of_support _ _ _ fun r hr => ?_
  have keep := only_keeps _ _ (only_false μ A h P) _ r hr
  rcases r with ⟨⟨o, s⟩, T⟩
  cases o with
  | none => exact (show lazy _ (Prog.ret false) T true ≤ _ by rw [lazy_ret]; simp)
  | some p =>
    have e : T (.bit p) = none := keep (.bit p) fun q => q p rfl
    show lazy _ (.ask (.bit p) .ret) T true ≤ _
    rw [lazy_ask_none _ e]
    simp only [lazy_ret, PMF.bind_pure]
    exact (show bitLaw μ A p true = share μ A p by simp [bitLaw]) ▸ hε p
end Quantum.Hiding.Seek
