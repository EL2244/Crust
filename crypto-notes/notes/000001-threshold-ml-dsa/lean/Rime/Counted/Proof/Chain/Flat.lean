import Rime.Counted.Proof.Chain.Chain
import Rime.Counted.Proof.Chain.Piece
import Rime.Counted.Proof.Library.Circuit.StateView
import Rime.Counted.Proof.Library.Programs.TopClose
import Rime.Counted.Proof.Library.Tables.Keep
open Cost Cost.Circuit Rime.Counted.Library.Tables.Keep
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace Rime.Counted
open Classical Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans Signs marker relabel forger lift moveString)
open Cost.Data (code)
open Cost.Chain (onto)
open Rime.Counted.Library.Programs (split asking atop nothing port tuple Routes Resends Tagged port_tagged below pieces)
open scoped ENNReal
open Cost.Circuit (toView)
open Rime.Counted.Library.Tables.Keep (keep run_keep)
variable {x : Caps} {I' Q' α' : Type} {R' : Q' → Type} [_root_.Cost.Data Q'] [∀ z, _root_.Cost.Data (R' z)] [_root_.Cost.Data α'] {E : Library} {δ : ℝ≥0∞} {X : Chain x I' R' α'} [m : Merges x X.V]
  {lay : I' → PMF Wide.Patch} {thin : X.σ × Wide.Patch → (z : Hash) → Low x R' (Ans x.L z)} {M : Reduction} {l v a : Code} {seen : Val → Val}
  {rP : _root_.Cost.Rep Wide.Patch} {θ : Ghost x} {y : Prices} {i β f out b n j : ℕ} {c : ℕ → ℕ} {φ : Shape} {ψ : Fees}

abbrev inner : Code := .pair .fst (.comp .fst (.comp .fst .snd))
def flatM (M : Reduction) (l v a : Code) : Reduction where
  first := .comp (Library.Tables.Keep.keep v) (.comp (.pair (.comp .fst .snd) (.pair (.comp .snd .snd) .fst)) (.pair l M.first))
  ans := .comp a toView
  host := .comp (Library.Tables.Keep.keep v) (.comp tidy (.pair (.comp M.host inner) (.comp .snd (.comp .fst .snd))))
  last := .comp M.last inner
def seenS {σ : Type} (seen : Val → Val) (rP : _root_.Cost.Rep Wide.Patch) (S : ℕ → _root_.Cost.Rep σ) (k : ℕ) : _root_.Cost.Rep (σ × Wide.Patch) :=
  fun s w => ∃ t p, S k s.1 t ∧ rP s.2 p ∧ w = pair (pair t p) (seen (pair t p))
theorem flat_ans {s t u} (h : Answers x E y i c θ (thin s) a φ u) (z : Hash) :
    Sim 0 (low θ E R') (fun r (w : Val × ℕ) g => sized (α := Ans x.L (moved θ z)) (2 ^ 23) r.1 w.1 ∧ r.2 = s ∧
      w.2 + (code (Sum.inl z : Call x)).size + g ≤ steps y c (kind x (.inl z)) (code (Sum.inl z : Call x)).size + 6)
      ((flat' x X lay thin).host (.inl (moved θ z)) s) (run E (flatM M l v a).ans (pair (code (Sum.inl z : Call x)) (pair t u))) := by
  refine (congrArg (Sim 0 _ _ _) (run_toView E a _ t u)).mpr (((h.1 z).right' _).left _ ?_)
  rintro r _ g ⟨u, ⟨h1, h2⟩, rfl⟩
  exact ⟨h1, rfl, by dsimp only; omega⟩
theorem flat_rest {S : ℕ → _root_.Cost.Rep X.σ} (C : Rest E δ β M (merged x X) θ (low θ E R') S (sized b) f out 0)
    (hv : ∀ t, ∃ k ≤ n, run E v t = pure (seen t, k))
    (ha : ∀ k s t P p, S k s t → rP P p → Answers x E y i c θ (thin (s, P)) a φ (seen (pair t p))) (hβ : ψ.β = β) (hf : f + n + 31 ≤ ψ.req)
    (hash : ∀ j < 2, ∀ ℓ, steps y c j (ℓ + 2) + 4 ≤ ψ.call + ψ.bit * ℓ + ℓ) :
    Cert E δ (flatM M l v a) Sum.isLeft (flat' x X lay thin) (fullPort θ ψ) (low θ E R') (seenS seen rP S) never (sized β) never (sized b) 0
      (fun _ => out + 8) fun _ => 0 where
  first _ _ h := h.elim
  ans z u s w k hz := by
    rintro ⟨_, ⟨⟩, hc, -⟩ ⟨t, p, hS, hP, rfl⟩
    obtain z | z := z
    swap
    · cases hz
    obtain ⟨h0, z, rfl, h1, -⟩ := hc
    obtain rfl : u = code (Sum.inl z : Call x) := by
      cases u with
      | num => cases z <;> cases h1
      | pair p q => cases h0; cases h1; rfl
    refine (flat_ans (ha k _ t _ p hS hP) z).mono fun r w g ⟨h2, h3, h4⟩ => ⟨h2.1, h3, ?_⟩
    have := hash (kind x (.inl z)) (by cases z <;> simp [kind]) (code z).size
    rw [show (code (Sum.inl z : Call x)).size = (code z).size + 2 by change 1 + _ + 1 = _; omega] at h4
    change _ ≤ ψ.call + ψ.bit * (code (moved θ z)).size
    rw [moved_size]; omega
  host z u s w k hz := by
    rintro ⟨_, ⟨⟩, hc, -⟩ ⟨t, p, hS, hP, rfl⟩
    obtain z | z := z
    · exact absurd rfl hz
    obtain ⟨u, rfl⟩ : ∃ u', u = pair (num 1) u' := by
      cases u with
      | num => cases hc.1
      | pair p q => cases hc.1; exact ⟨_, rfl⟩
    have h := C.host (.inr z) _ s.1 t k Bool.false_ne_true ⟨u, rfl, by subst hβ; exact hc.2⟩ hS
    change Sim _ _ _ (Prog.bind _ _) (Prog.bind (Prog.bind (Prog.bind (Prog.bind (run E M.host (pair (pair (num 1) u) t)) _) _) _) _)
    refine (((h.right' _).right' _).right' _).bind ?_
    rintro r _ g ⟨_, ⟨_, ⟨w, ⟨h1, k', h2, h3⟩, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨i', h7, h8⟩ := hv (pair w.1.snd p)
    change Sim _ _ _ _ (Prog.bind (run E (Library.Tables.Keep.keep v) (pair w.1.fst (pair w.1.snd p))) _)
    rw [run_keep h8]
    exact .ret ⟨h1, k', ⟨_, _, h2, hP, rfl⟩, by change _ ≤ f + k at h3; change _ ≤ ψ.req + k; dsimp only; omega⟩
  last u w s _ k hw := by
    rintro ⟨t, p, hS, hP, rfl⟩
    exact (C.last u w s.1 t k hw hS).right _ fun _ _ _ ⟨h1, h2⟩ => ⟨h1, by dsimp only; omega⟩
theorem flat_first {J S rI' rα' start next} (C : Upper E δ β M (merged x X) J S rI' rα' f start out next) (hJ : Lands (J θ) (low θ E R'))
    (hv : ∀ t, ∃ k ≤ n, run E v t = pure (seen t, k)) {z w} (hz : rI' z w) (hl : _root_.Cost.Ex E δ (low θ E R') w (sample (lay z)) rP l j) :
    Sim δ (low θ E R') (fun u (r : Val × ℕ) g => ∃ k, (seeds x u.1 r.1.fst ∧ ∀ τ, seenS seen rP (S ⟨τ, u.1⟩) k u.2 r.1.snd) ∧
      r.2 + g + k ≤ j + start + n + 18) ((flat' x X lay thin).first z) (run E (flatM M l v a).first w) := by
  change Sim _ _ _ (Prog.bind (sample (lay z)) fun P => Prog.bind _ _) (Prog.bind (Prog.bind (Prog.bind (run E l w) _) _) _)
  rw [bind_bind, bind_bind]
  refine hl.out.bind fun P p g ⟨hP, h0⟩ => ?_
  change Sim _ _ _ _ (Prog.bind (Prog.bind (run E M.first w) _) _)
  rw [bind_bind]
  refine (Library.Programs.Sim.lands hJ (C.first θ z w hz)).bind ?_
  rintro u r g' ⟨g₁, h1, k, ⟨h2, h3⟩, h4⟩
  obtain ⟨i', h7, h8⟩ := hv (pair r.1.snd p.1)
  change Sim _ _ _ _ (Prog.bind (run E (Library.Tables.Keep.keep v) (pair r.1.fst (pair r.1.snd p.1))) _)
  rw [run_keep h8]
  exact .ret ⟨k, ⟨h2, fun τ => ⟨_, _, h3 τ, hP, rfl⟩⟩, by dsimp only; omega⟩
theorem flat_small {s : ℕ} (h : Small M s) : (flatM M l v a).size ≤ 3 * s + l.size + 2 * v.size + a.size + 80 ∧
    (flatM M l v a).ans.size + (flatM M l v a).host.size ≤ s + v.size + a.size + 50 := by
  simp only [Small, flatM, Library.Tables.Keep.keep, Reduction.size, Code.size] at *; omega
end Rime.Counted
