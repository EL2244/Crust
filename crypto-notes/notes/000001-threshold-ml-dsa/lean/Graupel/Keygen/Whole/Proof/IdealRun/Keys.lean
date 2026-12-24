import Graupel.Keygen.Whole.Proof.Plan
import Graupel.Keygen.Whole.Proof.Read
/-! # Key generation: the stand-ins and the keys after the change are those of the run on stand-ins -/
noncomputable section
namespace Graupel.Keygen.Whole.Bridge
open Classical Finset Function Common
open Graupel.Proof.Rows (elt_zero elt_times)
attribute [local irreducible] rowsUnderSk rowsUnderOk group RingSk.element RingOk.element
variable (P : Public) (κ : Made) (I : Ideal) (R : Others)

theorem seeds_tuple : I.tuple.e.seeds = I.seeds := by
  funext b
  obtain ⟨i, h, k, n⟩ := Groups.exists_seed b
  simp only [Errors.seeds, h, Option.elim_some, Ideal.tuple, if_pos ((Groups.seed_sk i).2 ⟨b, k⟩), n]
  congr 1; apply Fin.ext; simp [Fin.ofNat, Nat.mod_eq_of_lt b.2]
theorem rows_congr {e e' : Errors} (h : ∀ g, ¬ g.Seed → e g = e' g) : e.rows = e'.rows := by
  have no (g : Group) (hg : ∀ i, g ≠ .sk i) : e g = e' g := h g fun s => by
    obtain ⟨i, -, e, -⟩ := (Groups.seed_iff g).1 s; exact hg i e
  unfold Errors.rows
  rw [no .small nofun]
  simp only [fun i => no (.ok i) nofun, fun j => no (.lock j) nofun]
  congr 1; funext i
  split_ifs with s
  exacts [rfl, by rw [h _ s]]
theorem rowsOf_tuple : rowsOf P I.tuple κ.value =
    chosenBodies P κ I + I.prepared.rests.rows + phi 0 P.table I.prepared.move 0 := by
  have a : I.tuple.e.rows = I.hard.rows + I.prepared.rests.rows := by
    rw [← Read.rows_add]; exact rows_congr fun g s => if_neg s
  have b := Read.phi_add P.table κ.value 0 I.gamma I.prepared.move I.seeds 0
  rw [add_zero, add_zero] at b
  rw [rowsOf, seeds_tuple, a, chosenBodies, show I.tuple.gamma = I.gamma + I.prepared.move from rfl, b]
  abel
theorem standing_eq : standing P κ I.tuple = (chosenKit P κ I R).lead := by
  rw [standing, rowsOf_tuple]; rfl

theorem phi_seed_row {i : Fin rowsUnderSk.length} {b : Fin 3} (h : rowsUnderSk[i].kind = .seed b) (T : Table) (γ : Gamma) :
    (phi 0 T γ 0).1 i = 0 := by
  show (if _ then _ else rowsUnderSk[i].payload (0, 0) 0 γ) - _ * RingSk.reduce _ (RingSk.element 0) = _
  rw [elt_zero, map_zero, mul_zero, sub_zero, if_neg (by rw [h]; nofun)]
  unfold Row.payload Row.limb
  rw [h]
  simp [elt_zero, elt_times]
/-- The move of the seed values reads the seed rows alone. -/
theorem seedMove_eq (v : View) : seedMove (rowsOf P I.tuple κ.value) v = seedMove (chosenBodies P κ I) v := by
  funext b
  obtain ⟨i, h, k, -⟩ := Groups.exists_seed b
  have e : (rowsOf P I.tuple κ.value).1 i = (chosenBodies P κ I).1 i := by
    rw [rowsOf_tuple]
    show (chosenBodies P κ I).1 i + (if _ then 0 else _) + (phi 0 P.table I.prepared.move 0).1 i = _
    rw [if_pos ((Groups.seed_sk i).2 ⟨b, k⟩), phi_seed_row k, add_zero, add_zero]
  simp only [seedMove, h, Option.elim_some, Group.read, Prod.fst_sub, Pi.sub_apply, e]

theorem sq_add_le {ι : Type} [Fintype ι] {a b : ι → ℝ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (ha : ∑ k, a k ^ 2 ≤ A ^ 2)
    (hb : ∑ k, b k ^ 2 ≤ B ^ 2) : ∑ k, (a k + b k) ^ 2 ≤ (A + B) ^ 2 := by
  have one (k) : (a k + b k) ^ 2 ≤ (1 + B / A) * a k ^ 2 + (1 + A / B) * b k ^ 2 := by
    have : (1 + B / A) * a k ^ 2 + (1 + A / B) * b k ^ 2 - (a k + b k) ^ 2 = (B * a k - A * b k) ^ 2 / (A * B) := by
      field_simp; ring
    exact sub_nonneg.1 (this ▸ by positivity)
  calc _ ≤ ∑ k, ((1 + B / A) * a k ^ 2 + (1 + A / B) * b k ^ 2) := sum_le_sum fun k _ => one k
    _ = (1 + B / A) * ∑ k, a k ^ 2 + (1 + A / B) * ∑ k, b k ^ 2 := by rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ (1 + B / A) * A ^ 2 + (1 + A / B) * B ^ 2 := by gcongr
    _ = _ := by field_simp; ring
/-- A move from a value near the moved centre to a value near the centre is short. -/
theorem near {γ d : Gamma} {a c : Fin 128 → ℝ} (hc : ∀ k, |c k| ≤ 1 / 2) (h : ∑ k, (γ k - (a k + c k)) ^ 2 ≤ 300 ^ 2)
    (h' : ∑ k, (((γ + d) k : ℤ) - a k) ^ 2 ≤ 11586 ^ 2) : ∑ k, d k ^ 2 ≤ 11900 ^ 2 := by
  have c' : ∑ k, (-c k) ^ 2 ≤ (6 : ℝ) ^ 2 := by
    refine (sum_le_card_nsmul _ _ ((1 / 2 : ℝ) ^ 2) fun k _ => ?_).trans (by norm_num)
    rw [neg_sq, ← sq_abs]; gcongr; exact hc k
  have := sq_add_le (by norm_num) (by norm_num) (sq_add_le (b := fun k => -(γ k - (a k + c k))) (B := 300) (by norm_num)
    (by norm_num) h' (by simpa only [neg_sq] using h)) c'
  have e (k) : (((γ + d) k : ℤ) - a k + -(γ k - (a k + c k)) + -c k : ℝ) = d k := by
    rw [Pi.add_apply, Int.cast_add]; ring
  simp only [e] at this
  exact_mod_cast this.trans (show _ ≤ (11900 : ℝ) ^ 2 by norm_num)

variable {P κ I R} (T N : ℕ) (C : Finset Party) (s : Run) {v : View}
theorem change_table (hf : Fine P κ I.tuple R v) :
    ((chosenKit P κ I R).change T N C s v).table (chosenKeys P κ I).table = v.table := by
  rw [hf.1]
  simp only [Tamper.Change.table, Kit.change, chosenKit, chosenKeys, add_sub_cancel]
/-- On a fine view the change gives the keys that the stored table names. -/
theorem change_moved (hc : ∀ k, |I.prepared.centre k| ≤ 1 / 2) (hI : I.Close κ.value) (hf : Fine P κ I.tuple R v) :
    ((chosenKit P κ I R).change T N C s v).moved (chosenKeys P κ I) = keysAt P κ I.tuple R v := by
  have a : I.gamma + (I.prepared.move + drift I.prepared.toSeen R v) = (keysAt P κ I.tuple R v).Γ := (add_assoc ..).symm
  have n := near hc hI (a ▸ hf.2.2)
  have g : ((chosenKit P κ I R).change T N C s v).gamma.1 = I.prepared.move + drift I.prepared.toSeen R v :=
    congrArg Subtype.val (dif_pos n)
  rw [Tamper.Change.moved, change_table T N C s hf, g, keysAt, seeds_tuple, seedMove_eq]
  congr 1
end Graupel.Keygen.Whole.Bridge
