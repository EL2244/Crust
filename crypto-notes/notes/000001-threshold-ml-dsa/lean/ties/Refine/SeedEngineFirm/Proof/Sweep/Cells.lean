import Refine.SeedEngineFirm.Proof.Sweep.Kit
import Refine.SeedEngine.Proof.Terms.Math
import Refine.SeedEngine.Proof.Plan.Vecs
/-! # Sums of rows, lane by lane -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)

variable {ι : Type} {m count planes len : ℕ} {I : Finset ι} {w : ι → Weights} {x : ι → ℕ → ℕ} {wide : Bool}

/-- Bit p of the words x 0, x 1, ... -/
def bitOf (x : ℕ → ℕ) (p : ℕ) : K := bitK ((x (p / 64)).testBit (p % 64))
theorem bitOf_shift (x : ℕ → ℕ) (a p : ℕ) : bitOf (fun u => x (a + u)) p = bitOf x (64 * a + p) := by
  rw [bitOf, bitOf, show (64 * a + p) / 64 = a + p / 64 by omega, show (64 * a + p) % 64 = p % 64 by omega]
theorem lanes_eq {R : Type} [CommRing R] (a : ι → R) (f : ι → ℕ → R) :
    ((List.range count).map fun l => ∑ i ∈ I, a i * ((List.range count).map (f i)).getD l 0) = (List.range count).map fun l => ∑ i ∈ I, a i * f i l :=
  map_range_congr fun _ h => sum_congr rfl fun _ _ => by rw [getD_range _ h]

theorem comb_bit : combine .Bit count I w (fun r => rowOf m .Bit count wide (x r)) = .k ((List.range count).map fun l => ∑ r ∈ I, (w r).k *
    if wide then ∑ b ∈ range m, bitOf (x r) (8 * b * ((count + 7) / 8) + l) * zeta m ^ b else bitOf (x r) l) := congrArg Vec.k (lanes_eq _ _)
theorem comb_k : combine .K count I w (fun r => rowOf m .K count wide (x r)) = .k ((List.range count).map fun l => ∑ r ∈ I, (w r).k *
    ∑ a ∈ range 256, gen ^ a * bitOf (x r) (256 * l + a)) := congrArg Vec.k (lanes_eq _ _)
theorem comb_q : combine .Residue count I w (fun r => rowOf m .Residue count wide (x r)) =
    .q ((List.range count).map fun l => ∑ r ∈ I, (w r).q * x r l) := congrArg Vec.q (lanes_eq _ _)
theorem comb_f : combine .F count I w (fun r => rowOf m .F count wide (x r)) =
    .f ((List.range count).map fun l => ∑ r ∈ I, inF (w r).q * pieceF (x r) 0 l) := congrArg Vec.f (lanes_eq _ _)
theorem comb_s : combine .Short count I w (fun r => rowOf m .Short count wide (x r)) =
    .ten ((List.range count).map fun l => ∑ r ∈ I, (w r).s * x r l) := congrArg Vec.ten (lanes_eq _ _)
theorem comb_p : combine .P26 count I w (fun r => rowOf m .P26 count wide (x r)) =
    .p26 ((List.range count).map fun l => ∑ r ∈ I, inP (w r).s * pOf ((List.range 26).map fun c => x r (26 * l + c))) := congrArg Vec.p26 (lanes_eq _ _)
theorem comb_z (n : Usize) : combine (.Z 32#usize) count I w (fun r => rowOf m (.Z n) count wide (x r)) = .two 32 ((List.range count).map fun l =>
    ∑ r ∈ I, (w r).l 32 * if wide then along (zetaL m 32) m fun b => x r (b * count + l) else x r l) := by
  refine congrArg (Vec.two 32) (Eq.trans ?_ (lanes_eq _ _))
  exact map_range_congr fun _ _ => sum_congr rfl fun _ _ => congrArg (_ * List.getD · _ _) (Vec.ls_two _)
theorem comb_l (n : Usize) : combine (.L 32#usize) count I w (fun r => rowOf m (.L n) count wide (x r)) = .two 32 ((List.range count).map fun l =>
    ∑ r ∈ I, (w r).l 32 * along (genL 32) 256 fun c => x r (256 * l + c)) := by
  refine congrArg (Vec.two 32) (Eq.trans ?_ (lanes_eq _ _))
  exact map_range_congr fun _ _ => sum_congr rfl fun _ _ => congrArg (_ * List.getD · _ _) (Vec.ls_two _)
theorem comb_g : combine .Large count I w (fun r => rowOf m .Large count wide (x r)) =
    .large ((List.range count).map fun l => ∑ r ∈ I, (w r).g * x r l) := congrArg Vec.large (lanes_eq _ _)
theorem comb_six : combine .Large6 count I w (fun r => rowOf m .Large6 count wide (x r)) = .large6 ((List.range count).map fun l =>
    ∑ r ∈ I, Large.inSix (w r).g * Large.sixFrom ((List.range 6).map fun c => x r (6 * l + c))) := congrArg Vec.large6 (lanes_eq _ _)

theorem cells_iff {T R : Type} [Inhabited T] {l : List T} {n : ℕ} {B : T → Prop} {f : T → R} {y : ℕ → R} :
    (l.length = n ∧ (∀ v ∈ l, B v) ∧ l.map f = (List.range n).map y) ↔ l.length = n ∧ ∀ j < n, B l[j]! ∧ f l[j]! = y j := by
  refine and_congr_right fun hl => ⟨fun ⟨h1, h2⟩ j hj => ⟨get_of_all h1 (hl ▸ hj), ?_⟩,
    fun h => ⟨all_of_get fun j hj => (h j (hl ▸ hj)).1, map_of_get hl fun j hj => (h j hj).2⟩⟩
  have := congrArg (·[j]?) h2
  simpa [hj, hl, getElem!_pos l j (hl ▸ hj)] using this
theorem range_inj {R : Type} {f g : ℕ → R} {n : ℕ} : (List.range n).map f = (List.range n).map g ↔ ∀ i < n, f i = g i := by
  simp
theorem isVec_q (l : alloc.vec.Vec U32) (y : ℕ → Fq) :
    IsVec m planes .Residue len (.Residues l) (.q ((List.range len).map y)) ↔ l.val.length = len ∧ ∀ j < len, IsQ l.val[j]! (y j) :=
  (and_iff_right rfl).trans cells_iff
theorem isVec_s (l : alloc.vec.Vec U32) (y : ℕ → Fs) :
    IsVec m planes .Short len (.Residues l) (.ten ((List.range len).map y)) ↔ l.val.length = len ∧ ∀ j < len, IsS l.val[j]! (y j) :=
  (and_iff_right rfl).trans cells_iff
theorem isVec_g (l : alloc.vec.Vec U64) (y : ℕ → Large.Fp) :
    IsVec m planes .Large len (.Wide l) (.large ((List.range len).map y)) ↔ l.val.length = len ∧ ∀ j < len, Large.IsP l.val[j]! (y j) :=
  (and_iff_right rfl).trans cells_iff
theorem isVec_bits (l : alloc.vec.Vec U64) (y : ℕ → K) : IsVec m planes .Bit (64 * len) (.Words l) (.k ((List.range (64 * len)).map y)) ↔
    l.val.length = planes * len ∧ ∀ p < 64 * len, pt m planes len l.val p = y p := by
  refine (and_iff_right rfl).trans ?_
  rw [Planes, show (64 * len + 63) / 64 = len by omega]
  exact and_congr_right fun _ => (and_iff_right fun _ _ _ _ _ => by omega).trans (range_inj.trans (forall₂_congr fun _ _ => eq_comm))
theorem pointsZ_eq (n : ℕ) (l : List U64) : pointsZ m n m len l = (List.range len).map (Gr.pt m len (zetaL m n) l) :=
  map_range_congr fun _ _ => sum_congr rfl fun _ _ => by simp only [Gr.nats_at]
theorem isVec_z (l : alloc.vec.Vec U64) (y : ℕ → Lam 32) : IsVec m m (.Z 32#usize) len (.Wide l) (.two 32 ((List.range len).map y)) ↔
    l.val.length = m * len ∧ Under 32 l.val ∧ ∀ j < len, Gr.pt m len (zetaL m 32) l.val j = y j := by
  refine (and_iff_right ⟨_, rfl, by simp⟩).trans ?_
  rw [pointsZ_eq, range_inj]

/-- The words and the residues of the weighted sum (0) or the plain sum (1). -/
def wordsAt (D : Drawn) (i : ℕ) : alloc.vec.Vec U64 := (D.words.val.map (·.val))[i]!
def valuesAt (D : Drawn) (i : ℕ) : alloc.vec.Vec U32 := (D.values.val.map (·.val))[i]!
/-- One of the two sums of class c, lane by lane. -/
def Cells (m planes c len : ℕ) (words : List U64) (values : List U32) (I : Finset ι) (w : ι → Weights) (x : ι → ℕ → ℕ) : Prop := match c with
  | 0 => words.length = planes * len ∧ ∀ p < 64 * len, pt m planes len words p = ∑ r ∈ I, (w r).k * bitOf (x r) p
  | 1 => values.length = len ∧ ∀ j < len, IsQ values[j]! (∑ r ∈ I, (w r).q * x r j)
  | 2 => values.length = len ∧ ∀ j < len, IsS values[j]! (∑ r ∈ I, (w r).s * x r j)
  | 3 => words.length = m * len ∧ Under 32 words ∧ ∀ j < len, Gr.pt m len (zetaL m 32) words j = ∑ r ∈ I, (w r).l 32 * x r j
  | _ => words.length = len ∧ ∀ j < len, Large.IsP words[j]! (∑ r ∈ I, (w r).g * x r j)
theorem sum_iff {c : ℕ} (D : Drawn) (i : ℕ) (h : c = 3 → planes = m) : IsVec m planes (unitRing c) (unitLanes c len) (sumOf D c i)
    (combine (unitRing c) (unitLanes c len) I w fun r => rowOf m (unitRing c) (unitLanes c len) false (x r)) ↔
      Cells m planes c len (wordsAt D i).val (valuesAt D i).val I w x := by
  match c with
  | 0 => exact (iff_of_eq (congrArg _ comb_bit)).trans (isVec_bits _ _)
  | 1 => exact (iff_of_eq (congrArg _ comb_q)).trans (isVec_q _ _)
  | 2 => exact (iff_of_eq (congrArg _ comb_s)).trans (isVec_s _ _)
  | 3 => rw [h rfl]; exact (iff_of_eq (congrArg _ (comb_z _))).trans (isVec_z _ _)
  | c + 4 => exact (iff_of_eq (congrArg _ comb_g)).trans (isVec_g _ _)
theorem holds_iff {c : ℕ} {own : Bool} {D : Drawn} (h : own = true → c < 3) : HoldsSums m c len own D I w x ↔ D.len.val = len ∧
    Cells m m c len (wordsAt D 0).val (valuesAt D 0).val I w x ∧
      (own = true → Cells m 1 c len (wordsAt D 1).val (valuesAt D 1).val I (fun _ => 1) x) :=
  and_congr_right fun _ => and_congr (sum_iff D 0 fun _ => rfl) (imp_congr_right fun o => sum_iff D 1 fun e => by have := h o; omega)
theorem words_at (D : Drawn) (i : Usize) (h : i.val < 2) : Array.index_usize D.words i ⦃ z => z.val = wordsAt D i.val ⦄ := by
  step as ⟨z, hz⟩
  rw [hz, wordsAt, getElem!_pos _ _ (by simp; omega), List.getElem_map]
theorem values_at (D : Drawn) (i : Usize) (h : i.val < 2) : Array.index_usize D.values i ⦃ z => z.val = valuesAt D i.val ⦄ := by
  step as ⟨z, hz⟩
  rw [hz, valuesAt, getElem!_pos _ _ (by simp; omega), List.getElem_map]

/-- A sum of rows may be formed coefficient by coefficient. -/
theorem by_coeffs {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (g : S) (d : ℕ) (a : ι → R) (z : ι → ℕ → ℕ) :
    ∑ c ∈ range d, φ (∑ r ∈ I, a r * z r c) * g ^ c = ∑ r ∈ I, φ (a r) * ∑ c ∈ range d, (z r c : S) * g ^ c := by
  simp only [map_sum, map_mul, map_natCast, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

end Refine.SeedEngineFirm.Proof.Pass
