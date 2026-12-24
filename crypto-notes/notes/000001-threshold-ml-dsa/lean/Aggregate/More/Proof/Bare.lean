import Aggregate.More.Proof.Open
import Aggregate.Outer.Proof.Keccak.Top
import Aggregate.Outer.Proof.Rounds.Dist
open Aggregate.Iop Aggregate.Iop.Inner Compressed

/-! # The Keccak layers with no nonce -/

noncomputable section
namespace Aggregate.More
open Classical Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Front Aggregate.Iop.Keccak Aggregate.Iop.Keccak.Top

variable {S T : Type}
attribute [local irreducible] chance
set_option linter.unusedSectionVars false

/-- The second tree is the first with its nonces, of at most 17 bits, left out. -/
inductive Bares : Prot S → Prot S → Prop
  | done (o) : Bares (.done o) (.done o)
  | send {M k k'} : (∀ m, Bares (k m) (k' m)) → Bares (.send M k) (.send M k')
  | ground {g} {C : Type} [Fintype C] [Nonempty C] {k k' : C → Prot S} : g ≤ 17 → (∀ c, Bares (k c) (k' c)) →
      Bares (ground g C k) (draw C k')

theorem ground_bind' {g : ℕ} {C : Type} [Fintype C] [Nonempty C] (k : C → Prot S) (q : S → Prot T) :
    (ground g C k).bind q = ground g C fun c => (k c).bind q :=
  congrArg (Prot.chal _ _) (funext fun _ => Flat3.check_bind _ _ _)

theorem Bares.bind {p p' : Prot S} {q q' : S → Prot T} (h : Bares p p') (hq : ∀ s, Bares (q s) (q' s)) :
    Bares (p.bind q) (p'.bind q') := by
  induction h with
  | done o => cases o; exacts [.done none, hq _]
  | send _ ih => exact .send ih
  | ground hg _ ih => rw [ground_bind']; exact .ground hg ih

theorem Bares.check {b : Prop} [Decidable b] {p p' : Prot S} (h : Bares p p') : Bares (Prot.check b p) (Prot.check b p') := by
  unfold Prot.check
  split
  · exact h
  · exact .done none

theorem Bares.doomed {ε : ℚ} (h0 : 0 ≤ ε) {R : S → Prop} {p p' : Prot S} (h : Bares p p')
    (hd : Doomed (ENNReal.ofReal ε) R p) : Doomed (ENNReal.ofReal (ε * 2 ^ 17 : ℚ)) R p' := by
  induction h with
  | done o => cases o; exacts [trivial, hd]
  | send _ ih => exact fun m => ih m (hd m)
  | @ground g C _ _ k k' hg _ ih =>
    refine doomed_draw_of {c | ¬ Doomed (ENNReal.ofReal ε) R (k c)} ?_ fun c hc => ih c (not_not.1 hc)
    have h1 : Pr (PMF.uniformOfFintype (Fin (2 ^ 64) × C)) _ ≤ _ := hd
    rw [Pr_uniform_eq_chance, ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast h0), Rat.cast_le] at h1
    have e : {c : Fin (2 ^ 64) × C | ¬ Doomed (ENNReal.ofReal ε) R (Prot.check (passes g c.1) (k c.2))} =
        {c | c.1 ∈ {w : Fin (2 ^ 64) | passes g w} ∧ c.2 ∈ {c | ¬ Doomed (ENNReal.ofReal ε) R (k c)}} := by
      ext c; simp [doomed_check]
    rw [e, OpFrame.chance_prod_mem, chance_passes (by omega), Open.pass_small (by omega), one_div,
      inv_mul_le_iff₀ (by positivity), mul_comm] at h1
    exact h1.trans (by gcongr; norm_num)

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2] {ly : Layout}

theorem bares_rounds {r r' : ℕ → E → Prot (E × E)} (h : ∀ k c, Bares (r k c) (r' k c)) (c : E) :
    ∀ n, Bares (Keccak.rounds r c n) (Keccak.rounds r' c n)
  | 0 => .done _
  | n + 1 => (bares_rounds h c n).bind fun _ => (h _ _).bind fun _ => .done _
theorem bares_eq {n : ℕ} (hn : n = 2 ∨ n = 3) (o c : E) : Bares (eqRound n o c) (Bare.eqRound n o c) :=
  .send fun _ => .ground (by rcases hn with rfl | rfl <;> decide) fun _ => .done _
theorem bares_close (w : Fin 5 → E) (c : E) : Bares (close w c) (Bare.close w c) :=
  .send fun _ => .ground (by decide) fun _ => .done _
theorem bares_lower (i : ℕ) (f : Keccak.Form E) : Bares (lower ly i f) (Bare.lower ly i f) :=
  (bares_rounds (fun k c => by
    split_ifs
    · exact .send fun _ => .ground (by decide) fun _ => .done _
    · exact bares_eq (.inl rfl) _ _) _ _).bind fun _ => (bares_close _ _).bind fun _ => .done _
theorem bares_lincheck (f : Keccak.Form E) : Bares (lincheck ly f) (Bare.lincheck ly f) :=
  (bares_rounds (fun _ _ => .send fun _ => .ground (by decide) fun _ => .done _) _ _).bind fun _ =>
    .send fun _ => (Bares.done _).check

/-- The top layer after its draw, with nonces. -/
def afterTop (ly : Layout) (ζ : E) (r : ℕ → E) : Prot (Keccak.Form E) :=
  (Keccak.rounds (fun k => eqRound (deg ly k) (r k)) 0 (9 + ly.fv)).bind fun o => (close (topWeight ly ζ o.2) o.1).bind
    fun c => ret ⟨c.1, c.2, o.2, topCarried ly (topWeight ly ζ o.2) c.2 o.2⟩

theorem tracks_afterTop {κ δ : ℚ} (hB : Bounds E (13 + ly.fv) κ δ) (h : Fits ly) (w : ℕ → ℕ → Fin 64 → E) (ζ : E)
    (r : ℕ → E) : Tracks κ δ ((0 : E) = ∑ j ∈ range (2 ^ (9 + ly.fv)), eqv (9 + ly.fv) r j * G ly w ζ (bitsOf j))
      (fun g => g.claim = formValue ly w 5 g) (afterTop ly ζ r) := by
  refine (tracks_rounds (fun k => 1 + r k) r (deg ly) (9 + ly.fv)
    (fun k _ claim q hq => ?_) (G ly w ζ) (fun k _ => degIn_G h w ζ k) 0).bind fun o => ?_
  · exact tracks_eqRound hB (n := deg ly k) (by unfold deg; split_ifs <;> omega)
      (by unfold deg; split_ifs <;> omega) _ claim q hq
  · refine ((tracks_close hB (topWeight ly ζ o.2) (extB ly w o.2) o.1
      (∑ x, topWeight ly ζ o.2 x * extO ly w o.2 x)).congr ?_ fun _ => Iff.rfl).bind fun c => tracks_ret ?_
    · simp only [G, mul_add, Finset.sum_add_distrib]
    · rw [form_value w _ c.1]

theorem chance_topPowers (h : Fits ly) (w : ℕ → ℕ → Fin 64 → E)
    (hP : ¬ ∀ t < 2 ^ ly.fv, ∀ y < 8, ∀ z x, err ly w x t y z = 0) :
    chance {d : E × E | (0 : E) = ∑ j ∈ range (2 ^ (9 + ly.fv)), eqv (9 + ly.fv) (powers d.2) j * G ly w d.1 (bitsOf j)} ≤
      (4 : ℕ) / (Fintype.card E : ℚ) + ((2 ^ (9 + ly.fv) : ℕ) : ℚ) / Fintype.card E := by
  push Not at hP
  obtain ⟨t, ht, y, hy, z, x, hx⟩ := hP
  have hz := z.2
  have hj : z.1 + 64 * y + 512 * t < 2 ^ (9 + ly.fv) := by rw [pow_add]; norm_num; omega
  have e1 : (z.1 + 64 * y + 512 * t) / 512 = t := by omega
  have e2 : (z.1 + 64 * y + 512 * t) / 64 % 8 = y := by omega
  have e3 : zOf (z.1 + 64 * y + 512 * t) = z := Fin.ext (by simp only [zOf]; omega)
  let q : E[X] := ∑ x' : Fin 5, monomial x'.1 (err ly w x' t y z)
  have hq0 : q ≠ 0 := by
    intro h0
    have : q.coeff x.1 = err ly w x t y z := by
      simp only [q, finsetSum_coeff, coeff_monomial, Fin.val_inj]
      simp
    rw [h0, coeff_zero] at this
    exact hx this.symm
  have hqd : q.natDegree ≤ 4 :=
    natDegree_sum_le_of_forall_le _ _ fun x' _ => (natDegree_monomial_le _).trans (by omega)
  have hev : ∀ ζ, G ly w ζ (bitsOf (z.1 + 64 * y + 512 * t)) = q.eval ζ := fun ζ => by
    rw [G_bitsOf h w ζ hj, e1, e2, e3]
    simp only [q, eval_finsetSum, eval_monomial, mul_comm]
  refine le_trans (chance_mono fun d hd => Or.inr (Eq.symm hd)) (chance_fst_or_snd_le {ζ : E | q.eval ζ = 0}
    (fun ζ => {u : E | ∑ j ∈ range (2 ^ (9 + ly.fv)), eqv (9 + ly.fv) (powers u) j * G ly w ζ (bitsOf j) = 0})
    (Front.chance_roots q hq0 hqd) (by positivity) fun ζ hζ =>
      chance_powers (g := fun p => ∑ j ∈ range (2 ^ (9 + ly.fv)), eqv (9 + ly.fv) p j * G ly w ζ (bitsOf j))
        (AffOn.sum _ fun _ _ => (AffOn.eqv _ _).mul_const _) ⟨bitsOf (z.1 + 64 * y + 512 * t), ?_⟩)
  rw [sum_eqv_bits hj fun j => G ly w ζ (bitsOf j), hev]
  exact hζ

theorem foldl_bind {C : Type} [Fintype C] [Nonempty C] (k : C → Prot S) (q : ℕ → S → Prot S) : ∀ l : List ℕ,
    l.foldl (fun p i => p.bind (q i)) (draw C k) = draw C fun c => l.foldl (fun p i => p.bind (q i)) (k c) := by
  intro l
  induction l generalizing k with
  | nil => rfl
  | cons i l ih => exact ih fun c => (k c).bind (q i)

/-- The layers after the first draw, with nonces. -/
def after (ly : Layout) (d : E × E) : Prot ((ℕ → E) × (Fin 64 → E)) :=
  ([4, 3, 2, 1, 0].foldl (fun p i => p.bind (lower ly i)) (afterTop ly d.1 (powers d.2))).bind (lincheck ly)

theorem tracks_after {κ δ : ℚ} (hB : Bounds E (13 + ly.fv) κ δ) (h : Fits ly) (β : Module.Basis (Fin 64) (ZMod 2) K)
    (W : ℕ → K) (d : E × E) : Tracks κ δ ((0 : E) = ∑ j ∈ range (2 ^ (9 + ly.fv)), eqv (9 + ly.fv) (powers d.2) j *
      G ly (wordsIn ly β W) d.1 (bitsOf j)) (fun o => Slices β ly.mu W o.1 o.2) (after ly d) :=
  have low := fun i => tracks_lower (ly := ly) hB (wordsIn ly β W) i
  ((((((tracks_afterTop hB h (wordsIn ly β W) d.1 (powers d.2)).bind (low 4)).bind (low 3)).bind (low 2)).bind
    (low 1)).bind (low 0)).bind_of_always (always_layers [4, 3, 2, 1, 0]
      (always_bind _ fun _ => always_bind _ fun _ => topCarried_ok _ _ _))
    (ret (0, fun z => ∑ y ∈ range (2 ^ ly.mu), eqv ly.mu 0 y * if bit β (W y) z = 1 then 1 else 0))
    (fun hd => doomed_ret.1 hd fun _ => rfl) (tracks_lincheck hB h β W)

theorem bares_after (d : E × E) : Bares (after ly d) (([4, 3, 2, 1, 0].foldl (fun p i => p.bind (Bare.lower ly i))
    ((Keccak.rounds (fun k => Bare.eqRound (deg ly k) (powers d.2 k)) 0 (9 + ly.fv)).bind fun o =>
      (Bare.close (topWeight ly d.1 o.2) o.1).bind fun c =>
        ret ⟨c.1, c.2, o.2, topCarried ly (topWeight ly d.1 o.2) c.2 o.2⟩)).bind (Bare.lincheck ly)) :=
  (((((((bares_rounds (fun k c => bares_eq (by unfold deg; split_ifs <;> simp) _ c) _ _).bind fun _ =>
    (bares_close _ _).bind fun _ => .done _).bind (bares_lower 4)).bind (bares_lower 3)).bind (bares_lower 2)).bind
      (bares_lower 1)).bind (bares_lower 0)).bind bares_lincheck

/-- **The layers with no nonce** leave false slices for a table that breaks the relation on units. -/
theorem bare_doomed (β : Module.Basis (Fin 64) (ZMod 2) K) (h : Fits ly) {κ : ℚ}
    (hκ : ((2 ^ (9 + ly.fv) + 8 : ℕ) : ℚ) / Fintype.card E ≤ κ) {W : ℕ → K} (hW : ¬ Item5 β ly W) :
    Doomed (ENNReal.ofReal κ) (fun o => Slices β ly.mu W o.1 o.2) (Bare.layers (E := E) ly) := by
  have hv := fv_le h
  have hB : Bounds E (13 + ly.fv) (Iop.pass (powG 1) / Fintype.card E) 0 :=
    ⟨le_rfl, le_rfl, pass_powG_pos _ (by omega), by omega, by omega⟩
  unfold Bare.layers Bare.top
  rw [foldl_bind]
  refine doomed_draw_of _ ((chance_topPowers h _ ((item5_iff (E := E) h β W).not.1 hW)).trans (le_trans ?_ hκ))
    fun d hd => ?_
  · rw [← add_div]; gcongr; push_cast; linarith
  refine ((bares_after d).doomed (by unfold Iop.pass; positivity) ((tracks_after hB h β W d).1 hd)).mono_real ?_
  · refine Rat.cast_le.2 (le_trans ?_ hκ)
    rw [Levels.pow1, Open.pass_small (by norm_num), div_mul_eq_mul_div]
    gcongr
    push_cast
    have : (0 : ℚ) ≤ 2 ^ (9 + ly.fv) := by positivity
    linarith

end Aggregate.More
