import Rime.Counted.Proof.Chain.Whole
open Cost Cost.Circuit
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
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
open Cost.Circuit (toView keyBits beside)
set_option linter.unusedSectionVars false
variable {x : Caps} {D : Val → PMF ℤ} {y : Prices} {I' Q' α' : Type} {R' : Q' → Type} [Cost.Data I'] [Cost.Data Q'] [∀ z, Cost.Data (R' z)] [Cost.Data α'] [Nonempty α']
  [Inj Q'] [Inj α'] {δ : ℝ≥0∞} {i : ℕ} {c c' : ℕ → ℕ} {X : Chain x I' R' α'} [m : Merges x X.V] {lay : I' → PMF Wide.Patch}
  {thin : X.σ × Wide.Patch → (z : Hash) → Low x R' (Ans x.L z)} {Ml M : Reduction} {l v a : Code} {ψ : Fees} {Sl : Ghost x → ℕ → Cost.Rep (liftL x).σ}
  {F sl ol u b f st o n j : ℕ} {φ : Shape} {Φ : Val → ℕ} {seen : Val → Val} {rP : Cost.Rep Wide.Patch} {view : X.σ × Wide.Patch → Val → Prop}

def Sees (c : ℕ → ℕ) (E : Library) (δ : ℝ≥0∞) (β : ℕ) (M : Reduction) (X : Chain x I' R' α') (J : Ghost x → Port (Q' ⊕ X.Z) (Two R' X.V))
    (S : Ghost x → ℕ → Cost.Rep X.σ) (b f o : ℕ) (view : X.σ × Wide.Patch → Val → Prop) (rP : Cost.Rep Wide.Patch) (seen : Val → Val) (φ : Shape)
    (Φ : Val → ℕ) : Prop := ∀ θ k s t P p, S θ k s t → rP P p → let w := seen (pair t p)
  view (s, P) w ∧ (φ.fill w).Holds w ∧ φ.Writes keyBits (num 0) w (Φ t) ∧ Φ t + 2 ≤ room x c ∧ ∃ S', Rest E δ β M X θ (J θ) S' (sized b) f o 0 ∧
    S' k s t ∧ ∀ k' s' t', S' k' s' t' → S θ k' s' t' ∧ ∀ p', ∃ n, φ.Writes keyBits w (seen (pair t' p')) n ∧ n + Φ t + 2 ≤ c 6 + Φ t'
theorem low_plain {E : Library} (vk : Keys x.ρ x.W) : low ⟨1, vk⟩ E R' = low (plain x) E R' := by
  unfold low; congr 1
theorem whole_ready {J S rI'} (H : Hyps x D) (l₀ : Lends (library x D y i) x ψ) (C : Lifted (library x D y i) δ Ml ψ Sl F sl ol u)
    (hβ : ψ.β = x.B + spare + 2 ^ 14) (U : Upper (library x D y i) δ ψ.β M (merged x X) J S rI' (sized b) f st o 0)
    (hJ : ∀ θ, Lands (J θ) (low θ (library x D y i) R')) (hv : ∀ t, ∃ k ≤ n, run (library x D y i) v t = pure (seen t, k))
    (hl : ∀ z, rI' z (code z) ∧ Cost.Ex (library x D y i) δ (low (plain x) (library x D y i) R') (code z) (sample (lay z)) rP l j)
    (ans : ∀ θ t w, view t w → Answers x (library x D y i) y i c' θ (thin t) a φ w)
    (sees : Sees c (library x D y i) δ ψ.β M (merged x X) J S b f o view rP seen φ Φ) (hf : f + n + 31 ≤ ψ.req)
    (hash : ∀ j < 2, ∀ ℓ, steps y c' j (ℓ + 2) + 4 ≤ ψ.call + ψ.bit * ℓ + ℓ) (ho : o + 8 ≤ u) (more : More c' c) (still : Still X m fun _ => true)
    (short : ∀ t z, ¬ Shake.long z → Skips (Sum.elim (fun _ => false) turns) (thin t z)) :
    Fitted x D y i c δ (wholeM Ml (flatM M l v a)) (wholeL x X lay thin) wholeAt (wholeOf x) (plain x) (Sum.elim (fun _ => false) turns)
      (fun θ => twice (Sl θ) (seenS seen rP (S θ))) (F + 21) (sl + (j + st + n + 18) + 12) (ol + 12) b ∧
    Viewed x D y i c δ (wholeM Ml (flatM M l v a)) (wholeL x X lay thin) wholeAt (wholeOf x) (fun θ => twice (Sl θ) (seenS seen rP (S θ)))
      (F + 21) (ol + 12) b (Circuit.beside (Circuit.beside φ)) fun w => Φ w.snd.fst.fst + 2 := by
  have flat (θ) {S'} (R : Rest (library x D y i) δ ψ.β M (merged x X) θ (J θ) S' (sized b) f o 0) (h : ∀ k s t, S' k s t → S θ k s t) :=
    flat_rest (lay := lay) (thin := thin) (l := l) (rP := rP) (R.lands (hJ θ)) hv
      (fun k s t P p a b => ans θ _ _ (sees θ k s t P p (h _ _ _ a) b).1) rfl hf hash
  have whole (θ) {S'} (R : Rest (library x D y i) δ ψ.β M (merged x X) θ (J θ) S' (sized b) f o 0) (h : ∀ k s t, S' k s t → S θ k s t) :=
    whole_rest C hβ (flat θ R h) ho (fun k s w ⟨t, p, a, b, e⟩ => ⟨_, _, e, ans θ _ _ (sees θ k _ t _ p (h _ _ _ a) b).1⟩) more
  refine ⟨⟨Turns.beside (Z₀ := Empty ⊕ Empty) (piece_turns l₀) _ _ _, fun θ => whole θ (U.rest θ) fun _ _ _ => id, fun z w hw => ?_,
    whole_still H.ok.short still short⟩, ?_⟩
  · obtain ⟨rfl, -⟩ := hw
    refine (Sim.at join_low (first_comp (J := onM (plain x) _ (fullPort (plain x) ψ) (two noM noM)) (L := liftL x) (L' := flat' x X lay thin) (s := sl)
      (P' := fun u w k => seeds x u.1 w.fst ∧ ∀ τ, seenS seen rP (S ⟨τ, u.1⟩) k u.2 w.snd)
      (P := fun u w k => exact u.1 w.fst ∧ ∃ θ, twice (Sl θ) (seenS seen rP (S θ)) k u.2 w.snd)
      (flat_first U (hJ _) hv (hl z).1 (hl z).2) fun u w k h => ⟨_, fun k s t => ∀ τ, seenS seen rP (S ⟨τ, u.1⟩) k s t, ?_, h.2,
        (C.first u.1 _ h.1).mono fun _ _ _ ⟨k₁, a, b⟩ => ⟨k₁, b, fun k' _ _ d => ⟨a.1, _, k₁, k', rfl, a.2, d _⟩⟩⟩)).mono
      fun u w g ⟨k, ⟨a, θ, b⟩, d⟩ => ⟨⟨a, a ▸ keys_size H.row _⟩, θ, k, b, d⟩
    have R := flat ⟨1, u.1⟩ (U.rest _) fun _ _ _ => id
    rw [low_plain] at R
    have T : Cert (library x D y i) δ (flatM M l v a) Sum.isLeft (flat' x X lay thin) ((fullPort ⟨1, u.1⟩ ψ).only (·.isLeft)) (low (plain x) _ R')
        (fun k s t => ∀ τ, seenS seen rP (S ⟨τ, u.1⟩) k s t) never never never (sized b) 0 (fun _ => 0) fun _ => 0 :=
      ⟨fun _ _ h => h.elim, fun z w s t k a b d => R.ans z w s t k a b.1 (d 1), fun _ _ _ _ _ a b => absurd b.2 a, fun _ _ _ _ _ h => h.elim⟩
    have := T.hosts (Library.Programs.fits_marker (U := (fullPort ⟨1, u.1⟩ ψ).only (·.isLeft)) (e := fun z => pieceAt ⟨1, u.1⟩ ((two (x := x) noM noM).at' z))
      (n := fun z w => (two (x := x) noM noM).get z (pieceOf x.L ((two (x := x) noM noM).at' z) w)) fun z w h => port_tagged z w h.1)
    exact this
  rintro θ k s w ⟨k₁, k₂, rfl, h₁, t, p, h₂, h₃, e⟩
  obtain ⟨v₁, v₂, v₃, v₄, S', R, v₅, v₆⟩ := sees θ k₂ _ t _ p h₂ h₃
  rw [pair_of e] at h₁ ⊢
  refine ⟨⟨rfl, rfl, v₂⟩, fun j hj a' g n => ?_, ⟨0, Nat.succ_pos _, trivial, 0, Nat.succ_pos _, trivial, v₃⟩, v₄, _,
    whole θ R fun k s t h => (v₆ k s t h).1, ⟨k₁, k₂, rfl, h₁, t, p, v₅, h₃, rfl⟩, ?_⟩
  · obtain ⟨r, r1, r2⟩ := lay_view (v := w.fst) (lay_view (v := pair t p) ((ans θ _ _ v₁).2 j hj a' g n))
    exact ⟨r, r1, fun d => (r2 d).trans (more.units hj ..)⟩
  · rintro k' s' w' ⟨_, _, -, -, t', p', g₂, -, e'⟩
    obtain ⟨n, g, le⟩ := (v₆ _ _ _ g₂).2 p'
    rw [pair_of e']
    exact ⟨n + 2, ⟨0, Nat.succ_pos _, trivial, 0, Nat.succ_pos _, trivial, g⟩, show n + 2 + (Φ t + 2) ≤ c 6 + (Φ t' + 2) by omega⟩
theorem whole_size {s s' : ℕ} (h : Ml.size ≤ s') (h' : Small M s) : (wholeM Ml (flatM M l v a)).size + (wholeM Ml (flatM M l v a)).ans.size ≤
    s' + 5 * s + l.size + 4 * v.size + 5 * a.size + 300 := by
  have := flat_small (l := l) (v := v) (a := a) h'
  simp only [wholeM, flatM, Reduction.comp, handler, Reduction.size, Code.size, Nat.size_zero, Nat.size_one] at *; omega
theorem whole_plain {mk : Val → Bool} {q q' : ℕ} (h : Cost.Plain mk a q) (e : q ≤ q') : Cost.Plain mk (wholeM Ml (flatM M l v a)).ans q' :=
  Cost.Plain.mono (c := .comp (.comp a toView) toView) inferInstance (by simpa using e)
end Rime.Counted
