import Graupel.Adaptive.Keygen.Proof.Made.Plan
import Graupel.Adaptive.Keygen.Proof.Wire.KeyLaws
/-! # Keys from the KEM: tools on programs and on the draws of capsules -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Made
open Classical Finset Function Common
open Common.Channels (Capsule mean_lawWith_ret mean_lawWith_draw mean_lawWith_ask)
open scoped ENNReal
variable {Q Q' Z Z' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

/-- A host whose state is read through a map. -/
theorem serve_abs {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} (abs : σ → τ)
    (e : ∀ x s, (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s)) (p : Prog Q R α) (s : σ) :
    (fun r => (r.1, abs r.2)) <$> p.serve h s = p.serve h' (abs s) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs _ l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, _root_.map_bind, ih, ← e, bind_map_left]
theorem via_coins (g : (x : Q) → Prog Q' R' (R x)) (p : Moulin.Engine.M α) : (Moulin.Engine.draws p : Prog Q R α).via g = Moulin.Engine.draws p := by
  rw [Moulin.Engine.draws, via_via]
  refine congrArg (Prog.via · _) (funext ?_)
  rintro (_ | _ | _) <;> rfl
theorem via_foldlM {ι : Type} (g : (x : Q) → Prog Q' R' (R x)) (f : α → ι → Prog Q R α) (l : List ι) (a : α) :
    (l.foldlM f a).via g = l.foldlM (fun a i => (f a i).via g) a := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => simp only [List.foldlM_cons, via_bind, ih]
/-- A program with private oracles, whose other calls have fixed answers. -/
theorem mean_aside {O : Type} {RO : O → Type} (g : (y : O) → τ → PMF (RO y × τ)) (ν : (z : Z') → PMF (V' z)) (f : (z : Z) → V z)
    (p : Prog (Z ⊕ Z') (Two V V') α) (t : τ) (φ : α × τ → ℝ≥0∞) :
    mean (lawWith g ((aside ν p).via fun z => pure (f z)) t) φ = mean (lawWith (ro ν)
      (p.via fun | .inl z => pure (f z) | .inr z => call z) fun _ => none) fun r => φ (r.1, t) := by
  have e := Keyed.kept_eq (ν := ν) g (p.via fun | .inl z => pure (f z) | .inr z => call z) (fun _ => none) t
  rw [via_via, serve_via] at e
  rw [aside, via_map, via_serve, mean_lawWith_map]
  refine (congrArg (fun h => mean (lawWith g (p.serve h _) t) _) (funext₂ ?_)).trans ((congrArg (mean · _) e).trans (mean_map ..))
  rintro (z | z) T
  · rfl
  · refine Eq.trans ?_ (serve_call (keeps ν) (.inr z) T).symm
    simp only [keeps]
    split <;> rfl
/-- Two hosts that give the same answers until a frozen state, from which on ψ does not change. -/
theorem mean_frozen {h h' : (x : Q) → σ → PMF (R x × σ)} {Fz : σ → Prop} {ψ : σ → ℝ≥0∞}
    (same : ∀ x u, ∃ (β : Type) (μ : PMF β) (a a' : β → R x) (next : β → σ), h x u = μ.map (fun b => (a b, next b)) ∧
      h' x u = μ.map (fun b => (a' b, next b)) ∧ ∀ b, a b = a' b ∨ Fz (next b))
    (keep : ∀ x u, Fz u → ∀ r ∈ (h x u).support, Fz r.2 ∧ ψ r.2 = ψ u) (p : Prog Q R α) (u : σ) :
    mean (lawWith h p u) (fun r => ψ r.2) = mean (lawWith h' p u) fun r => ψ r.2 := by
  have keep' (x u) (z : Fz u) : ∀ r ∈ (h' x u).support, Fz r.2 ∧ ψ r.2 = ψ u := fun r m => by
    obtain ⟨β, μ, a, a', next, e, e', -⟩ := same x u
    rw [e'] at m
    obtain ⟨b, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact keep x u z (a b, next b) (e ▸ (PMF.mem_support_map_iff ..).2 ⟨b, m', rfl⟩)
  have still {g : (x : Q) → σ → PMF (R x × σ)} (k : ∀ x u, Fz u → ∀ r ∈ (g x u).support, Fz r.2 ∧ ψ r.2 = ψ u) (p : Prog Q R α) (u) (z : Fz u) :
      mean (lawWith g p u) (fun r => ψ r.2) = ψ u := by
    induction p generalizing u with
    | ret a => exact mean_lawWith_ret ..
    | draw l f ih => rw [mean_lawWith_draw]; exact (mean_congr _ fun b _ => ih b u z).trans (mean_const ..)
    | ask x f ih => rw [mean_lawWith_ask]; exact (mean_congr _ fun r m => (ih r.1 r.2 (k x u z r m).1).trans (k x u z r m).2).trans (mean_const ..)
  induction p generalizing u with
  | ret a => rw [mean_lawWith_ret, mean_lawWith_ret]
  | draw l f ih => rw [mean_lawWith_draw, mean_lawWith_draw]; exact mean_congr _ fun b _ => ih b u
  | ask x f ih =>
    obtain ⟨β, μ, a, a', next, e, e', same⟩ := same x u
    rw [mean_lawWith_ask, mean_lawWith_ask, e, e', mean_map, mean_map]
    refine mean_congr _ fun b _ => (same b).elim (fun q => ?_) fun z => (still keep _ _ z).trans (still keep' _ _ z).symm
    rw [← q]; exact ih _ _

/-! ## Draws -/
theorem mean_family {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → PMF α) (i : ι) (g : (ι → α) → ℝ≥0∞) :
    mean (family p) g = mean (p i) fun a => mean (family p) fun v => g (update v i a) := by
  have e (g : (ι → α) → ℝ≥0∞) : mean (family p) g = mean (each _ fun i => p ((Fintype.equivFin ι).symm i)) fun v => g (v ∘ Fintype.equivFin ι) :=
    mean_map ..
  simp only [e]
  rw [mean_each_update _ (Fintype.equivFin ι i), Equiv.symm_apply_apply]
  simp only [update_comp_equiv, Equiv.symm_apply_apply]
variable {N n : ℕ} {K₀ : Type} [Fintype K₀] [Inhabited K₀] (κ : Capsule K₀)
omit [Fintype K₀] [Inhabited K₀] in
/-- The key of the receiver and the capsule s may be drawn first. -/
theorem mean_drawn (s : Slot N n) (G : Drawn n κ N → ℝ≥0∞) : mean (drawn n κ) G = mean κ.keygen fun k => mean (κ.encaps k.1) fun x =>
    mean (family fun _ : Net.Seat N => κ.keygen) fun k' => mean (capsules n κ (update (fun j => (k' j).1) s.2.2 k.1)) fun cap =>
      G (update k' s.2.2 k, update cap s x) := by
  have e : mean (drawn n κ) G = mean (family fun _ : Net.Seat N => κ.keygen) fun k => mean (capsules n κ fun j => (k j).1) fun cap => G (k, cap) :=
    (mean_bind ..).trans (mean_congr _ fun k _ => mean_map ..)
  rw [e, mean_family _ s.2.2]
  refine mean_congr _ fun k _ => (mean_congr _ fun k' _ => ?_).trans (mean_comm ..)
  have : (fun j => (update k' s.2.2 k j).1) = update (fun j => (k' j).1) s.2.2 k.1 := funext fun j => apply_update (fun _ => Prod.fst) ..
  rw [this, capsules, mean_family _ s, update_self]
/-- The last draw of the solver. -/
theorem mean_last {m : ℕ} (l : m ≤ Fintype.card K₀) (p : Prop) : mean (unif K₀) (fun u => ind (p ∨ (Fintype.equivFin K₀ u).val < m)) =
    if p then 1 else (m : ℝ≥0∞) / Fintype.card K₀ := by
  split_ifs with e
  · simp only [e, true_or, ind_pos, mean_const]
  simp only [e, false_or]
  have c : #{u : K₀ | (Fintype.equivFin K₀ u).val < m} = m := by
    rw [← card_map (Fintype.equivFin K₀).toEmbedding]
    refine Eq.trans (congrArg card (Finset.ext fun i => ?_)) ((Fin.card_filter_val_lt (n := Fintype.card K₀) (m := m)).trans (min_eq_right l))
    simp [mem_map_equiv]
  rw [mean_unif]
  simp only [ind]
  refine congrArg (· / _) (Eq.trans ?_ (congrArg Nat.cast c))
  convert sum_boole _ _
end Graupel.Adaptive.Keygen.Made
