import Gyre.Links.Proof.Scrub
import Common.Ladder.Proof.Convolve
/-! # Uniform polynomials and items give uniform streams; fresh reads give uniform values -/
noncomputable section
namespace Gyre.Links.Shape
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

theorem mean_onto [Fintype α] [Fintype β] [AddCommGroup α] [AddCommGroup β] (f : α →+ β) (hf : Surjective f) (g : β → ℝ≥0∞) :
    mean (unif α) (fun a => g (f a)) = mean (unif β) g := by
  have h (b : β) : mean (unif α) (fun a => g (f a)) = mean (unif α) fun a => g (f a + b) := by
    obtain ⟨c, rfl⟩ := hf b
    simp only [← map_add]
    exact (mean_unif_equiv (Equiv.addRight c) fun a => g (f a)).symm
  calc mean (unif α) (fun a => g (f a)) = mean (unif β) fun b => mean (unif α) fun a => g (f a + b) := by
        rw [← mean_const (unif β) (mean _ _)]; exact congrArg _ (funext h)
    _ = mean (unif α) fun a => mean (unif β) fun b => g (f a + b) := mean_comm _ _ _
    _ = mean (unif α) fun _ => mean (unif β) g := congrArg _ (funext fun a => mean_unif_equiv (Equiv.addLeft (f a)) g)
    _ = _ := mean_const _ _
theorem point_inj (ok : p.Ok) : Injective (point (p := p)) := fun a b h => by
  have h : ((a.val : ℕ) : Fq) = (b.val : ℕ) := add_right_cancel h
  have := (ZMod.natCast_eq_natCast_iff' ..).1 h
  have ha := a.isLt; have hb := b.isLt; have := ok.1
  rw [Nat.mod_eq_of_lt (by unfold q; omega), Nat.mod_eq_of_lt (by unfold q; omega)] at *
  exact Fin.ext ‹_›
/-- Some polynomial of degree at most `f` takes given values at the seeded members. -/
theorem fits_seeded (ok : p.Ok) (M : Members p) (j : Party p) (v : Party p → Fq) : ∃ c : Poly p, ∀ l ∈ seeded M j, c.at l = v l := by
  haveI : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩
  let A := (seeded M j).toFinset
  have hA : #A ≤ p.f + 1 := (List.toFinset_card_le _).trans (List.length_take_le ..)
  have inj : Set.InjOn (point (p := p)) A := (point_inj ok).injOn
  let P := Lagrange.interpolate A point v
  have hP : P.natDegree < p.f + 1 := by
    by_cases h0 : P = 0
    · simp [h0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).2 ((Lagrange.degree_interpolate_lt _ inj).trans_le (by exact_mod_cast hA))
  refine ⟨fun k => P.coeff k, fun l hl => ?_⟩
  rw [← Lagrange.eval_interpolate_at_node v inj (List.mem_toFinset.2 hl), Polynomial.eval_eq_sum_range' hP, Poly.at,
    Fin.sum_univ_eq_sum_range fun k => P.coeff k * point l ^ k]
theorem streams_uniform (ok : p.Ok) (sid : Batch p π) (j : Party p) (g : (Party p → Rows p Fq) → ℝ≥0∞) :
    mean (unif (Rows p (Poly p))) (fun c => mean (unif (Party p → Rows p Fq)) fun u => g (streamsOf c sid j u)) = mean (unif _) g := by
  let f : Rows p (Poly p) × (Party p → Rows p Fq) →+ (Party p → Rows p Fq) :=
    AddMonoidHom.mk' (fun y => streamsOf y.1 sid j y.2) fun a b => by
      funext l t
      simp only [streamsOf, trim, gaps, Prod.fst_add, Prod.snd_add, Pi.add_apply]
      split_ifs <;> simp [Poly.at, trim, *, add_mul, sum_add_distrib] <;> ring
  refine (mean_unif_prod fun y => g (f y)).symm.trans (mean_onto f (fun v => ?_) g)
  choose c hc using fun t => fits_seeded ok sid.2 j (v · t)
  refine ⟨(c, fun l t => (trim sid.rows c t).at l - v l t), ?_⟩
  funext l t
  show streamsOf _ _ _ _ l t = _
  simp only [streamsOf, gaps]
  split_ifs with h
  · simp only [Pi.sub_apply, trim]
    split_ifs
    · simp
    · simp [hc t l h]
  · simp

theorem serve_congr {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {ok : Q → Prop} {c : Prog Q R α}
    (hc : Path ok (fun _ _ => True) (fun _ => True) c) {K K' : (x : Q) → σ → Prog Q' R' (R x × σ)} (h : ∀ x, ok x → K x = K' x) (b : σ) :
    c.serve K b = c.serve K' b := by
  induction c generalizing b with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun a => ih a (hc a) b)
  | ask x k ih => simp only [Prog.serve, h x hc.1]; exact congrArg _ (funext fun r => ih r.1 (hc.2 _ trivial) _)
theorem serve_each {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {K : (x : Q) → σ → Prog Q' R' (R x × σ)} {n : ℕ}
    {f : Fin n → Prog Q R α} {g : Fin n → Prog Q' R' α} {b : σ} (h : ∀ i, (f i).serve K b = (·, b) <$> g i) :
    (each n f).serve K b = (·, b) <$> each n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, serve_seq, h 0, bind_map_left, ih fun i => h i.succ, map_bind, serve_pure, map_pure]
/-- Reads of streams that the table lacks. -/
theorem fresh_streams {n : ℕ} (k : Fin n → Key) (sid : Batch p π) (j : Party p) (e : Fin n → Party p) (he : Injective e)
    (T : Tables p π) (hT : ∀ i, T (.inr (.stream (k i) sid j (e i))) = none) :
    Coupled (fun r s => r.1 = s ∧ (∀ i, r.2 (.inr (.stream (k i) sid j (e i))) = some (s i)) ∧
      ∀ a, (∀ i, a ≠ .inr (.stream (k i) sid j (e i))) → r.2 a = T a) 1 0
      (runs (each n fun i => (priv (.stream (k i) sid j (e i)) : Tabs p π (Rows p Fq))) T) (each n fun _ => unif (Rows p Fq)) := by
  induction n generalizing T with
  | zero => exact Coupled.pure ⟨rfl, fun i => i.elim0, fun _ _ => rfl⟩
  | succ n ih =>
    have ne (i : Fin n) : (.inr (.stream (k i.succ) sid j (e i.succ)) : In p π ⊕ In p π) ≠ .inr (.stream (k 0) sid j (e 0)) :=
      fun h => by injection h with h; injection h with _ _ _ h; exact Fin.succ_ne_zero i (he h)
    rw [each_succ, each_succ, runs, priv, lawWith_call_seq, ro_none _ (hT 0), PMF.bind_map]
    refine ((Coupled.refl (unif (Rows p Fq))).bind (k₂ := 1) (ε₂ := 0) fun v v' h => ?_).mono (fun _ _ h => h) (mul_one _).le (by simp)
    subst h
    dsimp only [comp]
    rw [lawWith_seq]
    refine ((ih (fun i => k i.succ) (fun i => e i.succ) (fun _ _ h => Fin.succ_injective _ (he h)) _
      fun i => (upd_ne (ne i) ..).trans (hT _)).bind (k₂ := 1) (ε₂ := 0) fun r s h => ?_).mono (fun _ _ h => h) (mul_one _).le (by simp)
    exact Coupled.pure ⟨by rw [h.1], Fin.cases ((h.2.2 _ fun i => (ne i).symm).trans (by simp)) h.2.1,
      fun a ha => (h.2.2 a fun i => ha i.succ).trans (upd_ne (ha 0) ..)⟩
end Gyre.Links.Shape
