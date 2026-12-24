import Gyre.Records.Proof.Scrub
import Gyre.Records.Proof.Seeded
import Gyre.Keyed.Proof.RedrawTop
/-! # Uniform polynomials and items give uniform streams; fresh reads give uniform values -/
noncomputable section
namespace Gyre.Records.Shape
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key closed Digest Long spread start inlay)
open Gyre.Keyed.Shape (mean_onto inlay_add inlay_spread eq_of_coupled)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

/-- The rows that the stream of member `l` holds, for the polynomials `c` and the items `u`. -/
def rowsFor (c : Rows p (Poly p)) (sid : Batch p π) (j : Party p) (u : Party p → Rows p Fq) (l : Party p) : Rows p Fq :=
  fun t => sid.1.com.at (trim sid.rows (fun t => sid.1.com.cut (c t)) t) l - gaps sid j u l t
theorem rowsFor_add (sid : Batch p π) (j : Party p) (c c' : Rows p (Poly p)) (u u' : Party p → Rows p Fq) :
    rowsFor (c + c') sid j (u + u') = rowsFor c sid j u + rowsFor c' sid j u' := by
  funext l t
  have cut (a b : Poly p) : sid.1.com.cut (a + b) = sid.1.com.cut a + sid.1.com.cut b := by
    funext k; simp only [Committee.cut, Pi.add_apply]; split <;> simp
  simp only [rowsFor, trim, gaps, Pi.add_apply, cut]
  split_ifs <;> simp [Committee.at, trim, *, add_mul, sum_add_distrib] <;> ring
theorem streams_uniform (hr : p.rows ≤ 2 ^ 24) (sid : Batch p π) (ok : sid.1.com.Ok) (hM : ∀ i, (sid.2 i).isSome → i ∈ sid.1.com.members)
    (j : Party p) (g : (Party p → Long) → ℝ≥0∞) :
    mean (unif (Rows p (Poly p))) (fun c => mean (unif (Party p → Rows p Fq)) fun u => mean (unif (Party p → Long)) fun w =>
      g fun l => inlay sid.rows (rowsFor c sid j u l) (w l)) = mean (unif _) g := by
  let f : (Rows p (Poly p) × (Party p → Rows p Fq)) × (Party p → Long) →+ (Party p → Long) :=
    AddMonoidHom.mk' (fun y l => inlay sid.rows (rowsFor y.1.1 sid j y.1.2 l) (y.2 l)) fun a b => by
      funext l; simp only [Prod.fst_add, Prod.snd_add, rowsFor_add, Pi.add_apply, inlay_add]
  have e : (mean (unif (Rows p (Poly p))) fun c => mean (unif (Party p → Rows p Fq)) fun u => mean (unif (Party p → Long)) fun w =>
      g fun l => inlay sid.rows (rowsFor c sid j u l) (w l)) = mean (unif _) fun y => g (f y) := by
    rw [mean_unif_prod, mean_unif_prod]; rfl
  rw [e]
  refine mean_onto f (fun L => ?_) g
  have rl : sid.rows ≤ p.rows := min_le_left _ _
  choose c hcut hc using fun t => fits_seeded ok hM j (fun l => spread sid.rows (L l) t)
  refine ⟨((c, fun l t => sid.1.com.at (trim sid.rows c t) l - spread sid.rows (L l) t), L), funext fun l => ?_⟩
  show inlay sid.rows (rowsFor c sid j _ l) (L l) = L l
  have : rowsFor c sid j (fun l t => sid.1.com.at (trim sid.rows c t) l - spread sid.rows (L l) t) l = spread sid.rows (L l) := by
    funext t
    simp only [rowsFor, hcut]
    by_cases d : sid.rows ≤ t.val ∧ t.val < p.rows
    · have s0 : spread (p := p) sid.rows (L l) t = 0 := by
        unfold spread; rw [if_neg (by omega), if_neg (by omega)]
      simp only [gaps, trim, if_pos d, s0]
      split_ifs
      · simp [Committee.at]
      · show sid.1.com.at (0 : Poly p) l - (if _ then 0 else _) = 0; rw [if_pos d]; simp [Committee.at]
    · have tc : trim sid.rows c t = c t := if_neg d
      simp only [gaps, tc]
      split_ifs with h2
      · rw [Pi.zero_apply, sub_zero]; exact hc t l h2
      · show sid.1.com.at (c t) l - (if _ then 0 else _) = _; rw [if_neg d]; dsimp only; rw [tc]; ring
  rw [this, inlay_spread _ rl (by omega)]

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
/-- Fresh reads of streams draw uniform values. -/
theorem fresh_eq {n : ℕ} (k : Fin n → Key) (sid : Batch p π) (j : Party p) (e : Fin n → Party p) (he : Injective e)
    (T : Tables p π) (hT : ∀ i, T (.inr (.stream (k i) sid j (e i))) = none) :
    runs (each n fun i => (priv (.stream (k i) sid j (e i)) : Tabs p π Long)) T =
      (unif (Fin n → Long)).map fun s => (s, fill T k sid j e s) := by
  rw [← Ladder.each_unif]
  refine eq_of_coupled ((fresh_streams k sid j e he T hT).mono ?_ le_rfl le_rfl)
  rintro r s ⟨h1, h2, h3⟩
  exact Prod.ext h1 (fill_of he (h1 ▸ h2) h3)
end Gyre.Records.Shape
