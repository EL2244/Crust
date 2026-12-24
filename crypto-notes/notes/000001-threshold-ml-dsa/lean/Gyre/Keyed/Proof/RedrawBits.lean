import Gyre.Keyed.Proof.Scrub
import Common.Ladder.Proof.Convolve
/-! # Uniform polynomials and items give uniform streams; fresh reads give uniform values -/
noncomputable section
namespace Gyre.Keyed.Shape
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
theorem nth_add {n : ℕ} (v w : Fin n → Fq) (i : ℕ) : nth (v + w) i = nth v i + nth w i := by
  unfold nth; split <;> simp
theorem inlay_add (r : ℕ) (v v' : Rows p Fq) (w w' : Long) : inlay r (v + v') (w + w') = inlay r v w + inlay r v' w' := by
  funext c; simp only [inlay, Pi.add_apply]; split_ifs <;> simp [nth_add]
theorem streamsOf_add (sid : Batch p π) (j : Party p) (c c' : Rows p (Poly p)) (u u' : Party p → Rows p Fq) :
    streamsOf (c + c') sid j (u + u') = streamsOf c sid j u + streamsOf c' sid j u' := by
  funext l t
  simp only [streamsOf, trim, gaps, Pi.add_apply]
  split_ifs <;> simp [Poly.at, trim, *, add_mul, sum_add_distrib] <;> ring
theorem inlay_spread (r : ℕ) (hr : r ≤ p.rows) (hp : p.rows + 16 ≤ 2 ^ 25) (L : Long) : inlay r (spread (p := p) r L) L = L := by
  funext c
  have hc := c.isLt
  unfold inlay spread nth
  split_ifs <;> first | rfl | omega | skip
  all_goals simp_all <;> omega
theorem streams_uniform (ok : p.Ok) (hr : p.rows ≤ 2 ^ 24) (sid : Batch p π) (j : Party p) (g : (Party p → Long) → ℝ≥0∞) :
    mean (unif (Rows p (Poly p))) (fun c => mean (unif (Party p → Rows p Fq)) fun u => mean (unif (Party p → Long)) fun w =>
      g fun l => inlay sid.rows (streamsOf c sid j u l) (w l)) = mean (unif _) g := by
  let f : (Rows p (Poly p) × (Party p → Rows p Fq)) × (Party p → Long) →+ (Party p → Long) :=
    AddMonoidHom.mk' (fun y l => inlay sid.rows (streamsOf y.1.1 sid j y.1.2 l) (y.2 l)) fun a b => by
      funext l; simp only [Prod.fst_add, Prod.snd_add, streamsOf_add, Pi.add_apply, inlay_add]
  have e : (mean (unif (Rows p (Poly p))) fun c => mean (unif (Party p → Rows p Fq)) fun u => mean (unif (Party p → Long)) fun w =>
      g fun l => inlay sid.rows (streamsOf c sid j u l) (w l)) = mean (unif _) fun y => g (f y) := by
    rw [mean_unif_prod, mean_unif_prod]; rfl
  rw [e]
  refine mean_onto f (fun L => ?_) g
  have rl : sid.rows ≤ p.rows := min_le_left _ _
  choose c hc using fun t => fits_seeded ok sid.2 j (fun l => spread sid.rows (L l) t)
  refine ⟨((c, fun l t => (trim sid.rows c t).at l - spread sid.rows (L l) t), L), funext fun l => ?_⟩
  show inlay sid.rows (streamsOf c sid j _ l) (L l) = L l
  have : streamsOf c sid j (fun l t => (trim sid.rows c t).at l - spread sid.rows (L l) t) l = spread sid.rows (L l) := by
    funext t
    by_cases d : sid.rows ≤ t.val ∧ t.val < p.rows
    · have s0 : spread (p := p) sid.rows (L l) t = 0 := by
        unfold spread; rw [if_neg (by omega), if_neg (by omega)]
      simp only [streamsOf, gaps, trim, if_pos d, s0]
      split_ifs
      · simp [Poly.at]
      · show (0 : Poly p).at l - (if _ then 0 else _) = 0; rw [if_pos d]; simp [Poly.at]
    · have tc : trim sid.rows c t = c t := if_neg d
      simp only [streamsOf, gaps, tc]
      split_ifs with h2
      · rw [Pi.zero_apply, sub_zero]; exact hc t l h2
      · show (c t).at l - (if _ then 0 else _) = _; rw [if_neg d]; dsimp only; rw [tc]; ring
  rw [this, inlay_spread _ rl (by omega)]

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
      (runs (each n fun i => (priv (.stream (k i) sid j (e i)) : Tabs p π Long)) T) (each n fun _ => unif Long) := by
  induction n generalizing T with
  | zero => exact Coupled.pure ⟨rfl, fun i => i.elim0, fun _ _ => rfl⟩
  | succ n ih =>
    have ne (i : Fin n) : (.inr (.stream (k i.succ) sid j (e i.succ)) : In p π ⊕ In p π) ≠ .inr (.stream (k 0) sid j (e 0)) :=
      fun h => by injection h with h; injection h with _ _ _ h; exact Fin.succ_ne_zero i (he h)
    rw [each_succ, each_succ, runs, priv, lawWith_call_seq, ro_none _ (hT 0), PMF.bind_map]
    refine ((Coupled.refl (unif Long)).bind (k₂ := 1) (ε₂ := 0) fun v v' h => ?_).mono (fun _ _ h => h) (mul_one _).le (by simp)
    subst h
    dsimp only [comp]
    rw [lawWith_seq]
    refine ((ih (fun i => k i.succ) (fun i => e i.succ) (fun _ _ h => Fin.succ_injective _ (he h)) _
      fun i => (upd_ne (ne i) ..).trans (hT _)).bind (k₂ := 1) (ε₂ := 0) fun r s h => ?_).mono (fun _ _ h => h) (mul_one _).le (by simp)
    exact Coupled.pure ⟨by rw [h.1], Fin.cases ((h.2.2 _ fun i => (ne i).symm).trans (by simp)) h.2.1,
      fun a ha => (h.2.2 a fun i => ha i.succ).trans (upd_ne (ha 0) ..)⟩
/-- The tables after fresh reads of streams. -/
def fill {n : ℕ} (T : Tables p π) (k : Fin n → Key) (sid : Batch p π) (j : Party p) (e : Fin n → Party p) (s : Fin n → Long) :
    Tables p π := fun a => match a with
  | .inr (.stream k' sid' j' l') => if h : ∃ i, k i = k' ∧ sid = sid' ∧ j = j' ∧ e i = l' then some (s h.choose) else T _
  | a => T a
theorem fill_of {n : ℕ} {k : Fin n → Key} {sid : Batch p π} {j : Party p} {e : Fin n → Party p} (he : Injective e) {T U : Tables p π}
    {s : Fin n → Long} (h1 : ∀ i, U (.inr (.stream (k i) sid j (e i))) = some (s i))
    (h2 : ∀ a, (∀ i, a ≠ .inr (.stream (k i) sid j (e i))) → U a = T a) : U = fill T k sid j e s := by
  funext a
  by_cases h : ∃ i, a = .inr (.stream (k i) sid j (e i))
  · obtain ⟨i, rfl⟩ := h
    have ex : ∃ i', k i' = k i ∧ sid = sid ∧ j = j ∧ e i' = e i := ⟨i, rfl, rfl, rfl, rfl⟩
    have : ex.choose = i := he ex.choose_spec.2.2.2
    rw [h1]; show _ = dite _ _ _; rw [dif_pos ex, this]
  · push Not at h
    rw [h2 a h]
    unfold fill; split
    · rename_i k' sid' j' l'
      rw [dif_neg]
      rintro ⟨i, a1, rfl, rfl, a4⟩; exact h i (by rw [a1, a4])
    · rfl
theorem pmf_eq_of_le {p q : PMF α} (h : ∀ a, p a ≤ q a) : p = q := by
  by_contra ne
  obtain ⟨a, ha⟩ : ∃ a, p a < q a := by
    by_contra c; push Not at c; exact ne (PMF.ext fun a => le_antisymm (h a) (c a))
  have := ENNReal.tsum_lt_tsum (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top) h ha
  rw [PMF.tsum_coe, PMF.tsum_coe] at this; exact lt_irrefl _ this
theorem eq_of_coupled {p : PMF α} {q : PMF β} {F : β → α} (c : Coupled (fun a b => a = F b) 1 0 p q) : p = q.map F :=
  pmf_eq_of_le fun a => by
    have := c (fun x => if x = a then 1 else 0) (fun y => if F y = a then 1 else 0) (fun x => by split <;> simp)
      fun x y e => by subst e; rfl
    simp only [one_mul, add_zero, mean, mul_ite, mul_one, mul_zero, tsum_ite_eq] at this
    rw [PMF.map_apply]
    simpa [eq_comm] using this
/-- Fresh reads of streams draw uniform values. -/
theorem fresh_eq {n : ℕ} (k : Fin n → Key) (sid : Batch p π) (j : Party p) (e : Fin n → Party p) (he : Injective e)
    (T : Tables p π) (hT : ∀ i, T (.inr (.stream (k i) sid j (e i))) = none) :
    runs (each n fun i => (priv (.stream (k i) sid j (e i)) : Tabs p π Long)) T =
      (unif (Fin n → Long)).map fun s => (s, fill T k sid j e s) := by
  rw [← Ladder.each_unif]
  refine eq_of_coupled ((fresh_streams k sid j e he T hT).mono ?_ le_rfl le_rfl)
  rintro r s ⟨h1, h2, h3⟩
  exact Prod.ext h1 (fill_of he (h1 ▸ h2) h3)
end Gyre.Keyed.Shape
