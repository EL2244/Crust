import Glaze.Finer.Game.Proof.Generated.WireSealsStock
import Glaze.Finer.Game.Proof.Generated.WireServiceGame
import Glaze.Finer.Game.Proof.Generated.WireServiceKem
-- A copy of `Glaze.Game.Proof.Generated.WireSealsUnfoldsStep` for cells of 11 bits and more signers.
/-! # The steps of the client over the ideal service, written flat -/
noncomputable section
namespace Glaze.Game.Generated.Seal.Unfold
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Gyre.Links (dist dist_pure dist_bind dist_map dist_sample dist_each closed_self via_closed closed_serve pr_closed)
open WireService
open scoped ENNReal

section General
variable {Q Z α σ : Type} {R : Q → Type} {V : Z → Type}
/-- The calls of the first family go to a host with no calls, and the others pass. -/
def beneath (h : (x : Q) → σ → Prog Empty Nil (R x × σ)) : (y : Q ⊕ Z) → σ → Prog Z V (Two R V y × σ)
  | .inl x, s => closed (h x s) | .inr z, s => (·, s) <$> call z
theorem dist_aside_serve (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Prog Empty Nil (R x × σ)) (p : Prog (Q ⊕ Z) (Two R V) α) (s : σ) :
    dist (Prod.fst <$> (aside ν p).serve h s) = (Env.random ν).law (Prod.fst <$> p.serve (beneath h) s) := by
  rw [Env.law_random, aside]
  generalize (fun _ => none : (z : Z) → Option (V z)) = T
  induction p using Prog.induction_do generalizing T s with
  | hp a => rfl
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, map_bind, dist_bind, dist_sample, ih]; rfl
  | hc x k ih =>
    simp only [serve_seq, serve_call, map_bind, dist_bind, ih]
    cases x with
    | inl x =>
      simp only [keeps, beneath, serve_map, serve_call, dist_map, PMF.bind_map]
      exact ((((closed_same (h x s)).left _).lazy_eq ν T).trans rfl).symm
    | inr z =>
      simp only [keeps, beneath, bind_map_left]
      show _ = lazy ν (.ask z _) T
      rw [lazy]
      cases T z with
      | some v => exact PMF.pure_bind _ _
      | none => simp only [serve_map, serve_sample, dist_map, dist_sample, PMF.bind_map, Functor.map_map]; rfl
theorem passed_beneath (h : (x : Q) → σ → Prog Empty Nil (R x × σ)) (p : Prog Z V α) (s : σ) :
    (p.via fun z => call (R := Two R V) (.inr z)).serve (beneath h) s = (·, s) <$> p := by
  simp only [serve_via, serve_call, beneath, serve_still, via_self]
theorem serve_each_pure {Q' : Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α} {s : σ}
    (e : ∀ i, (f i).serve h s = pure (v i, s)) : (each n f).serve h s = pure (v, s) := by
  induction n with
  | zero => exact congrArg (fun a => Prog.ret (a, s)) (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each_succ, serve_seq, e, pure_bind, ih (v := fun i => v i.succ) fun i => e i.succ, serve_pure]
    exact congrArg (fun a => Prog.ret (a, s)) (Fin.cons_self_tail v)
theorem serve_register {Γ : Setting} {π : Suite Γ.ρ} {Q' : Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (bad c) (x : Ask₆ π) (z) (s : σ) :
    (register bad c x z).serve h s = (·, s) <$> register bad c x z := by
  cases x with
  | coins x y => simp only [register]; split <;> simp
  | _ => rfl
end General

variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} (C : Finset (Party Γ.ρ))
abbrev Texts (Γ : Setting) := List (Party Γ.ρ × Bytes)
/-- The ideal service, with the oracles passed on. -/
def ideal (z : Stock π R₀) : (y : Service π R₀ ⊕ Hash₆ Γ) → Texts Γ → On₆ Γ (Two Service.Reply (Hashes₆ Γ) y × Texts Γ) :=
  beneath (serving C True True z (fun i m => π.sig.sign (z.id i).2 m) fun l c => pure (π.opens (z.kem l).2 c))
/-- Two stocks with the same honest keys and the same encapsulations to them. -/
structure Agree (z z' : Stock π R₀) : Prop where
  (id : ∀ i ∉ C, z'.id i = z.id i) (kem : ∀ i ∉ C, z'.kem i = z.kem i)
  (link : ∀ x, x.2.2 ∉ C → z'.link x = z.link x) (key : ∀ x, x.2.2 ∉ C → z'.key x = z.key x)
variable {C} {z z' : Stock π R₀}
theorem Agree.listed (a : Agree C z z') {l} (hl : l ∉ C) (c) : z'.listed C True l c = z.listed C True l c := by
  unfold Stock.listed
  refine (Option.map_congr (g := z.key) fun x hx => ?_).trans ?_
  · have f := List.find?_some hx
    obtain ⟨-, -, b, -⟩ := @of_decide_eq_true _ (_) f
    exact a.key x (b ▸ hl)
  · congr 2; funext x
    by_cases e : x.2.2 = l
    · rw [a.link x (e ▸ hl)]
    · simp only [e, false_and, and_false]
theorem check_eq (a : Agree C z z') (l vk m s b) : (checkBy (R₀ := R₀) C l vk m s).serve (ideal C z) b =
    pure (if l ∈ C then π.checks vk m s else π.checks (z'.id l).1 m s ∧ (l, m) ∈ b, b) := by
  unfold checkBy; split
  · rfl
  next c =>
    simp only [service, serve_call, ideal, beneath, serving, a.id l c, c, not_false_eq_true, true_and, true_imp_iff]; rfl
theorem crypt_eq (a : Agree C z z') {i} (hi : i ∉ C) (k) (c : Crypt π) (g : Register π) (b) :
    (fun r => (r.1, g, r.2)) <$> (byService C i k c).serve (ideal C z) b = lower C z' i (.inr c) (g, b) := by
  cases c with
  | sign m => simp only [byService, service, serve_call, ideal, beneath, serving, if_neg hi, lower, closed, via_map, Functor.map_map, a.id i hi]
  | verify l vk m s => simp only [byService, check_eq a, lower, map_pure]
  | encaps k l ek =>
    simp only [byService, lower]; split
    next c =>
      have e : ¬ (i ∈ C ∨ l ∈ C) := fun h => h.elim hi c.1
      simp only [service, serve_call, ideal, beneath, serving, if_neg e, a.link (⟨k, c.2⟩, i, l) c.1, a.listed c.1]; rfl
    next => simp only [closed_serve, Functor.map_map]
  | decaps c =>
    simp only [byService, service, serve_call, ideal, beneath, serving, if_neg hi, lower, a.listed hi, a.kem i hi]
    cases z.listed C True i c <;> rfl
variable {test : Pair → Prop} {list : Party Γ.ρ → π.sig.PK × π.kem.EK → π.sig.PK × π.kem.EK}
theorem step_eq (a : Agree C z z') {i} (hi : i ∉ C) (run x s g b) :
    (((remote R₀ test C list).step i run x () s).serve ((remote R₀ test C list).link (· ∈ C) i) g).serve (ideal C z) b =
      (fun r => (((r.1.1, s.1, r.1.2), r.2.1), r.2.2)) <$> (wired test i run x s.2).serve (lower C z' i) (g, b) := by
  simp only [serve_map, serve_via]
  rw [serve_serve_pair]
  simp only [Functor.map_map]
  congr 2
  funext y u
  rcases y with (h | y) | c
  · erw [link_onOracles]; simp only [serve_map, passed, serve_call, ideal, beneath, Functor.map_map, lower]
  · simp only [serve_call, Scheme.link, serve_register, Functor.map_map, lower]
  · erw [link_onOracles]; simp only [serve_map, Functor.map_map]; exact crypt_eq a hi _ c u.1 u.2

end Glaze.Game.Generated.Seal.Unfold
