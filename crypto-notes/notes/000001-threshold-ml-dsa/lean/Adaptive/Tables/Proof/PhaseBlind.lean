import Adaptive.Tables.Proof.PhaseSum
import Adaptive.Tables.Proof.CellNamed
/-! # The reduction for a cell with uniform keys, against the run in which the cell is always off

World u holds the keys u in the cell. World 0 has the cell off in all phases, so it never reads them. -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Matrix Reset Quantum.Phases Box Function
open scoped ENNReal
variable {K G α : Type} {RG : G → Type} {M : Box K} (C : M.Cells) (γ : C.Γ) (P : ℕ) (V : Set C.Γ)

/-- The states that a reduction never meets. -/
def CellSeen (s : M.State) : Prop := (∃ e ∈ s.seen, C.cell e = γ) ∨ ¬ Distinct s.pub
abbrev hosts0 (m : ℕ) (b : Bool) := plain (C.onPoint ((if b then ∅ else C.onIn P V m) \ {γ})) RG
abbrev halt0 (m : ℕ) : M.State → M.Call G → Prop := C.onHidden (C.onIn P V m \ {γ})
abbrev hostsU (u : C.In γ → K) (m : ℕ) (b : Bool) := plain (fun s => if CellSeen C γ s then C.onPoint ((if b then ∅ else C.onIn P V m) \ {γ}) s
  else C.onPoint (if b then ∅ else C.onIn P V m) (withKeys C s γ u)) RG
def haltU (u : C.In γ → K) (m : ℕ) (s : M.State) (c : M.Call G) : Prop :=
  if CellSeen C γ s then halt0 C γ P V m s c else haltP C P V m (withKeys C s γ u) c
/-- The call holds one of the keys u as a string, in a place where its owner may stand. -/
def HoldsKeys (u : C.In γ → K) (s : M.State) : M.Call G → Prop
  | .hash p x => Distinct s.pub ∧ ∃ j i, p j = .str (u i) ∧ M.may s.pub x j i
  | _ => False
variable {C γ}
theorem stays {pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} {c : M.Call G} {s : M.State}
    (hs : ¬ CellSeen C γ s) (hc : ¬ quits C γ c) : Leaves (fun r => ¬ CellSeen C γ r.2) (plain pt RG c s) := by
  cases c with
  | hash p x => simp only [host]; split_ifs; exacts [fun _ => hs, hs]
  | «open» b c => simp only [host]; cases pickOne fun e => M.dest e = b ∧ s.pub.2 e = c <;> exact hs
  | sender e' => rintro (⟨e, rfl | u, v⟩ | u); exacts [hc (.inl ⟨_, v, rfl⟩), hs (.inl ⟨e, u, v⟩), hs (.inr u)]
  | receiver b =>
    rintro (⟨e, u | u, v⟩ | u); exacts [hs (.inl ⟨e, u, v⟩), hc (.inr (by rw [← v, ← C.dest_cell, u])), hs (.inr u)]
  | other y => exact fun _ => hs
theorem hidden_cell {s : M.State} (hs : ¬ CellSeen C γ s) {e} (he : C.cell e = γ) : e ∉ (C.whole s).seen :=
  fun ⟨e', u, v⟩ => hs (.inl ⟨e', u, v.trans he⟩)
/-- The worlds agree on a call that names no key of u, and on all calls if the cell is off. -/
theorem worlds_agree (u : C.In γ → K) (m : ℕ) (s : M.State) (c : M.Call G) (h : ¬ HoldsKeys C γ u s c ∨ γ ∉ C.onIn P V m) :
    (∀ b, hostsU (RG := RG) C γ P V u m b c s = hosts0 C γ P V m b c s) ∧ (haltU C γ P V u m s c ↔ halt0 C γ P V m s c) := by
  by_cases hs : CellSeen C γ s
  · exact ⟨fun b => host_congr _ _ fun p x _ => by rw [if_pos hs], by rw [haltU, if_pos hs]⟩
  have ds : Distinct s.pub := not_not.1 fun w => hs (.inr w)
  have own {e} (he : C.cell e = γ) : (withKeys C s γ u).key e = u ⟨e, he⟩ := patch_in C γ _ _ ⟨e, he⟩
  have out {e} (he : C.cell e ≠ γ) : (withKeys C s γ u).key e = s.key e := patch_out C _ _ he
  refine ⟨fun b => host_congr _ _ fun p x hc => ?_, ?_⟩
  · rw [if_neg hs]
    refine entry_congr fun j k hj e => ?_
    by_cases he : C.cell e = γ
    · refine iff_of_false (fun ⟨w, y, v⟩ => w.elim (hidden_cell hs he) fun w => ?_) fun ⟨w, _⟩ => w.elim (hidden_cell hs he) fun w => w.2 he
      refine h.elim (fun n => n ?_) fun n => ?_
      · subst hc; exact ⟨ds, j, ⟨e, he⟩, hj.trans (congrArg _ (v.symm.trans (own he))), y⟩
      · cases b; exacts [n (he ▸ w), w]
    · exact and_congr (or_congr .rfl ⟨fun w => ⟨w, he⟩, And.left⟩) (and_congr .rfl (by rw [← out he]))
  · rw [haltU, if_neg hs]
    cases c with
    | hash p x =>
      refine exists_congr fun e => ?_
      by_cases he : C.cell e = γ
      · refine iff_of_false (fun ⟨w, _, j, v, y⟩ => h.elim (fun n => n ⟨ds, j, ⟨e, he⟩, v.trans (congrArg _ (own he)), y⟩) fun n => n (he ▸ w))
          fun w => w.1.2 he
      · refine and_congr ⟨fun w => ⟨w, he⟩, And.left⟩ (and_congr .rfl (exists_congr fun j => and_congr ?_ .rfl))
        rw [show (C.whole (withKeys C s γ u)).key e = s.key e from out he]; rfl
    | _ => exact iff_of_false (fun ⟨_, _, w⟩ => w) fun ⟨_, _, w⟩ => w
theorem leaves_map' {Q β β' : Type} {R : Q → Type} {I : β' → Prop} (f : β → β') {p : Prog Q R β} (h : Leaves (fun b => I (f b)) p) :
    Leaves I (f <$> p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v => ih v (h v)
theorem names_strings {u : C.In γ → K} {s : M.State} {c : M.Call G} (w : HoldsKeys C γ u s c) : strings c = true := by
  cases c with
  | hash p x => obtain ⟨-, j, i, w, -⟩ := w; exact decide_eq_true ⟨j, _, w⟩
  | _ => exact w.elim
/-- From a state where the cell is hidden, world u is the game with the keys u. -/
theorem worldU {S : Regs} {ε : Type} (E : (y : G ⊕ (Fin M.ν → M.E ⊕ K) × M.X) → ε → PMF (Two RG (fun _ => M.Y) y × ε))
    (val : ε → Prog (G ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two RG fun _ => M.Y) S.V → S.V) {a : G → Bool}
    (u : C.In γ → K) {t : Tree S (M.Call G) (Call.Reply M RG) α} {c q d n} (ht : t.Caps c (Law.Plain (queried a) · 1) q d n) {s : M.State}
    (hs : ¬ CellSeen C γ s) (φ ψ x) : fm (S := twin S) E val (runP C P V (quits C γ) t (withKeys C s γ u) 0 false) φ ψ x =
      fm (S := twin S) E val (phased (hostsU C γ P V u) (haltU C γ P V u) Exposure (strings · = true) (quits C γ) P t s 0 false) φ ψ x := by
  refine phased_rel E val (fun s' s => s' = withKeys C s γ u ∧ ¬ CellSeen C γ s) (fun s' s r m y => ?_) (fun m b s' s y r hy => ?_) ht φ ψ _ _ x
    ⟨rfl, hs⟩ 0 false
  · rw [r.1, haltU, if_neg r.2]
  obtain ⟨rfl, hs⟩ := r
  let pt (s : M.State) := C.onPoint (if b then ∅ else C.onIn P V m) (withKeys C s γ u)
  have twice (s : M.State) : withKeys C (withKeys C s γ u) γ u = withKeys C s γ u := by simp only [withKeys, patch_patch]
  have nq : ¬ quits C γ y := hy.elim (fun w v => by rcases v with ⟨_, _, rfl⟩ | rfl <;> cases w) And.left
  refine ⟨(fun r => (r.1, withKeys C r.2 γ u, r.2)) <$> plain pt RG y s, ?_, ?_, ?_⟩
  · exact leaves_map' _ (leaves_mono (stays hs nq) fun r w => ⟨rfl, w⟩)
  · rw [Functor.map_map]
    exact (host_congr _ _ fun p x _ => by simp only [pt, twice]).trans (host_keys u (fun s => by simp only [pt, twice]) y s)
  · rw [Functor.map_map]
    exact (host_congr _ _ fun p x _ => by rw [if_neg hs]).trans (id_map _).symm

variable [Fintype K] [Nonempty K]
theorem share_at {ι : Type} [Fintype (ι → K)] (i : ι) (k : K) : Telling.share (fun u : ι → K => u i = k) ≤ 1 / Fintype.card K := by
  have c : (Finset.univ.filter (fun u : ι → K => u i = k) ×ˢ (Finset.univ : Finset K)).card ≤ (Finset.univ : Finset (ι → K)).card :=
    Finset.card_le_card_of_injOn (fun y => update y.1 i y.2) (fun _ _ => Finset.mem_univ _) fun y hy y' hy' e => by
      have e₂ : y.2 = y'.2 := by simpa using congrFun e i
      refine Prod.ext (funext fun j => ?_) e₂
      by_cases w : j = i
      · rw [w, (Finset.mem_filter.1 (Finset.mem_product.1 hy).1).2, (Finset.mem_filter.1 (Finset.mem_product.1 hy').1).2]
      · simpa [w] using congrFun e j
  rw [Finset.card_product, Finset.card_univ, Finset.card_univ] at c
  rw [Telling.share, div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos), one_mul]
  exact_mod_cast c
theorem share_names [Fintype (C.In γ → K)] {b : ℕ} (hb : M.Few b) (s : M.State) (c : M.Call G) :
    Telling.share (fun u => HoldsKeys C γ u s c) ≤ (min (Fintype.card (C.In γ)) b : ℕ) * (M.ν / Fintype.card K) := by
  cases c with
  | hash p x =>
    by_cases ds : Distinct s.pub; swap
    · exact (Telling.share_none fun u v => ds v.1).trans_le (by positivity)
    have one (j : Fin M.ν) : Telling.share (fun u : C.In γ → K => ∃ i ∈ Finset.univ.filter fun i : C.In γ => M.may s.pub x j i,
        p j = .str (u i)) ≤ (min (Fintype.card (C.In γ)) b : ℕ) * (1 / Fintype.card K) := by
      refine (Telling.share_exists_le _ (fun i (u : C.In γ → K) => p j = .str (u i)) (1 / Fintype.card K) fun i _ => ?_).trans ?_
      · by_cases w : ∃ k, p j = .str k
        · obtain ⟨k, w⟩ := w
          exact (Telling.share_mono fun u v => (Place.str.inj (w.symm.trans v)).symm).trans (share_at i k)
        · rw [Telling.share_none fun u v => w ⟨_, v⟩]; positivity
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_min (Finset.card_le_univ _) (le_trans ?_ (hb _ ds x j)))) (by positivity)
      rw [Set.ncard_eq_toFinset_card']
      exact Finset.card_le_card_of_injOn Subtype.val (fun i hi => by simpa using hi) Subtype.val_injective.injOn
    refine (Telling.share_mono fun u ⟨_, j, i, w, y⟩ => ⟨j, Finset.mem_univ _, i, by simpa using y, w⟩).trans
      ((Telling.share_exists_le Finset.univ _ _ fun j _ => one j).trans_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin]; ring
  | _ => exact (Telling.share_none fun u v => v).trans_le (by positivity)
theorem share_few {b : ℕ} (hb : M.Few b) (s : M.State) (c : M.Call G) : ∑' u, funs (C.In γ) K u * Textbook.ind (fun u => holdsC C γ u s c) u ≤
    (min (Fintype.card (C.In γ)) b : ℕ) * ((Fintype.card K : ℝ≥0∞)⁻¹ * M.ν) := by
  rcases le_total (Fintype.card (C.In γ)) b with w | w
  · rw [min_eq_left w]; exact share_holdsC s c
  · rw [min_eq_right w, ← mul_assoc]
    refine (share_clearC hb s c).trans (mul_le_mul' (le_of_eq ?_) (Nat.cast_le.2 (clearC_le s c)))
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]

variable (C γ)
/-- The chance of the run in which the cell is always off. -/
def offReading (E : Env G RG) (A : M.Player RG α) : ℝ≥0∞ :=
  ∑' z, unif M.Coins z * if ¬ Distinct (start z).pub then 0 else
    (termOf A (hosts0 C γ P V) (halt0 C γ P V) (quits C γ) P (start z)).val E fun _ => unif M.Y
variable {E : Env G RG} {A : M.Player RG α} {a : G → Bool} {q d h : ℕ}
  (hA : A.Meets strings (Law.Plain (queried a) · 1) q d h) (hE : Tabled E a)
include hA hE
/-- With uniform keys the game lies within the search term of the run in which the cell is always off. -/
theorem uniform_near {b : ℕ} (hb : M.Few b) : let μ : ℝ := (min (Fintype.card (C.In γ)) b : ℕ) * (M.ν / Fintype.card K)
    let η := ENNReal.ofReal ((√(h * μ) + 2 * √(d * q * μ)) ^ 2)
    let x := ∑' z, unif M.Coins z * ∑' u, funs (C.In γ) K u * valP C E A P V (quits C γ) (withKeys C (start z) γ u)
    x ≤ offReading C γ P V E A + η ∧ offReading C γ P V E A ≤ x + η := by
  intro μ η x
  have card : (Fintype.card (C.In γ → K) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have cpos : (Fintype.card (C.In γ → K) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have spread (F : M.Coins → ℝ≥0∞) : ∑' z, unif M.Coins z * (F z + η) = ∑' z, unif M.Coins z * F z + η := by rw [wsum_add, psum_const]
  have mean (F : (C.In γ → K) → ℝ≥0∞) : Fintype.card (C.In γ → K) * ∑' u, funs (C.In γ) K u * F u = ∑ u, F u := by
    rw [funs_eq, tsum_fintype]
    simp only [unif, PMF.uniformOfFintype_apply, ← Finset.mul_sum, ← mul_assoc, ENNReal.mul_inv_cancel cpos card, one_mul]
  have T (z : M.Coins) (E' : Env G RG) (hs : Still a E'.answer) (g x) := phased_shown (tab E' g) (sure E' g) (cut := Exposure)
    (touch := (strings · = true)) (quit := quits C γ) (P := P) (hA.2 (start z).pub) (W := C.In γ → K) (HoldsKeys C γ) (μ := μ) (by positivity)
    (share_names hb) (fun _ _ _ => names_strings)
    (fun u m s c w => worlds_agree P V u m s c (.inl w)) (fun m b c s e w => by
      cases c with
      | hash p x =>
        simp only [host]
        by_cases al : s.Allows p x
        · rw [if_pos al]; exact ⟨_, PMF.pure_bind _ _⟩
        · rw [if_neg al]; exact ⟨_, rfl⟩
      | _ => cases w) (start z) hA.1 x
  have lit (z : M.Coins) (ds : Distinct (start z).pub) (E' : Env G RG) (hs : Still a E'.answer) (g x) (u : C.In γ → K) :=
    (at_term hA hs (fun _ _ => plain_pointwise _) _ _ P (withKeys C (start z) γ u) g x).trans
      (worldU P V _ _ u (hA.2 (start z).pub) (s := start z) (fun w => w.elim (fun ⟨_, w, _⟩ => w) fun w => w ds) _ _ x)
  have off (z : M.Coins) (E' : Env G RG) (hs : Still a E'.answer) (g x) :=
    at_term hA hs (h := hosts0 C γ P V) (fun _ _ => plain_pointwise _) (halt0 C γ P V) (quits C γ) P (start z) g x
  refine ⟨(wsum_le fun z _ => ?_).trans_eq (spread _), (wsum_le fun z _ => ?_).trans_eq (spread _)⟩ <;>
    rw [← ENNReal.mul_le_mul_iff_right cpos card, mul_add, mean] <;> by_cases ds : Distinct (start z).pub
  · simpa [valP, show ∀ u, Distinct (withKeys C (start z) γ u).pub from fun _ => ds, ds] using mix₂ (fun _ => unif M.Y) hE (fun u => termOf A (hostsP C P V) (haltP C P V) (quits C γ) P (withKeys C (start z) γ u))
      (fun _ => termOf A (hosts0 C γ P V) (halt0 C γ P V) (quits C γ) P (start z)) 1 (Fintype.card (C.In γ → K) * η) fun E' hs g x => by
        rw [Finset.sum_congr rfl fun u _ => lit z ds E' hs g x u, off z E' hs g x, one_mul]; exact (T z E' hs g x).1
  · simp [valP, show ∀ u, ¬ Distinct (withKeys C (start z) γ u).pub from fun _ => ds]
  · simpa [valP, show ∀ u, Distinct (withKeys C (start z) γ u).pub from fun _ => ds, ds] using mix₂ (fun _ => unif M.Y) hE (fun _ => termOf A (hosts0 C γ P V) (halt0 C γ P V) (quits C γ) P (start z))
      (fun u => termOf A (hostsP C P V) (haltP C P V) (quits C γ) P (withKeys C (start z) γ u)) 1
      (Fintype.card (C.In γ → K) * η) fun E' hs g x => by
        rw [Finset.sum_congr rfl fun u _ => lit z ds E' hs g x u, off z E' hs g x, one_mul]; exact (T z E' hs g x).2
  · simp [ds]
omit [Fintype K] [Nonempty K] in
/-- If the cell is off in all phases, the game is that run, whatever the keys. -/
theorem off_exact (hV : ∀ m, γ ∉ C.onIn P V m) : reading C E A P V (quits C γ) = offReading C γ P V E A := by
  refine tsum_congr fun z => congrArg _ ?_
  unfold valP; split_ifs with ds; swap; · rfl
  let u : C.In γ → K := fun i => (start z).key i
  have e₁ : hostsU (RG := RG) C γ P V u = hosts0 C γ P V := by
    funext m b c s; exact (worlds_agree P V u m s c (.inr (hV m))).1 b
  have e₂ : haltU (G := G) C γ P V u = halt0 C γ P V := by
    funext m s c; exact propext (worlds_agree (RG := RG) P V u m s c (.inr (hV m))).2
  have back : withKeys C (start z) γ u = start z := by simp only [withKeys, u, patch_self]
  have (E' : Env G RG) (hs : Still a E'.answer) (g x) : (termOf A (hostsP C P V) (haltP C P V) (quits C γ) P (start z)).at E' g x =
      (termOf A (hosts0 C γ P V) (halt0 C γ P V) (quits C γ) P (start z)).at E' g x := by
    rw [at_term hA hs fun _ _ => plain_pointwise _, at_term hA hs fun _ _ => plain_pointwise _]
    have := worldU P V (tab E' g) (sure E' g) u (hA.2 (start z).pub) (s := start z) (fun w => w.elim (fun ⟨_, w, _⟩ => w) fun w => w ds)
      (Textbook.ind (· = true))
      (pair A.start A.start) x
    rwa [back, e₁, e₂] at this
  exact le_antisymm (val_congr hE _ fun E' hs g x => (this E' hs g x).le) (val_congr hE _ fun E' hs g x => (this E' hs g x).ge)
end Adaptive.Tables
