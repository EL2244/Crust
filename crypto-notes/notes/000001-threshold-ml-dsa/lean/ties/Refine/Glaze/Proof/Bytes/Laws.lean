import Refine.Glaze.Proof.Game.Typed
import Refine.Glaze.Proof.Game.Across
/-! # The laws of cells, elements and extension elements -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common (each unif)
variable {α β : Type}

theorem str_string (n : ℕ) (f : Flow) (i : ℕ) : str (string n f i) = read f i n := by simp only [str, Mldsa.read]; rfl
theorem gives_string {n : ℕ} {f : Flow} {v} : f ∈ gives (fun f i => some (string n f i, i + n)) 0 v ↔ str v = read f 0 n := by
  rw [← str_string, str_inj]
  exact ⟨fun ⟨_, e⟩ => (Prod.mk.inj (Option.some.inj e)).1.symm, fun e => ⟨_, by rw [e]⟩⟩

/-- The pad of the cells of one attempt. -/
def cellsAt (f : Flow) (i : ℕ) : Option (Pad 10 × ℕ) := some (fun x => ((number (read f (i + 2 * x.val) 2) % 2 ^ 10 : ℕ) : ZMod (2 ^ 10)), i + 2 * (6 * 256))
theorem cell_law : (unif (Fin 2 → Fin 256)).map (fun b => ((number (str b) % 2 ^ 10 : ℕ) : ZMod (2 ^ 10))) = unif (ZMod (2 ^ 10)) := by
  have n (x : ZMod (2 ^ 10) × Fin 64) : number (le 2 (x.1.val + 1024 * x.2)) = x.1.val + 1024 * x.2 :=
    number_word (by have := ZMod.val_lt x.1; have := x.2.isLt; omega)
  have m (x : ZMod (2 ^ 10) × Fin 64) : (((x.1.val + 1024 * x.2) % 2 ^ 10 : ℕ) : ZMod (2 ^ 10)) = x.1 := by
    rw [show (x.1.val + 1024 * x.2) % 2 ^ 10 = x.1.val by have := ZMod.val_lt x.1; omega, ZMod.natCast_zmod_val]
  have e := bytes_word (n := 2) (fun x : ZMod (2 ^ 10) × Fin 64 => le 2 (x.1.val + 1024 * x.2))
    (fun b => (((number b % 2 ^ 10 : ℕ) : ZMod (2 ^ 10)), Fin.ofNat _ (number b / 1024))) (fun x => by
      rw [n, m, show (x.1.val + 1024 * x.2) / 1024 = x.2 by have := ZMod.val_lt x.1; omega, Fin.ofNat_val_eq_self]) (fun _ => by simp [le])
    (by rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]; norm_num)
  have := congrArg (PMF.map fun b : Bytes => ((number b % 2 ^ 10 : ℕ) : ZMod (2 ^ 10))) e
  rw [bytesLaw, PMF.map_comp, PMF.map_comp] at this
  refine this.trans ?_
  rw [← Common.Ladder.unif_fst (α := ZMod (2 ^ 10)) (β := Fin 64)]
  exact congrArg (PMF.map · _) (funext fun x => by simp only [Function.comp, n, m])
theorem law_cells : Law cellsAt (unif (Pad 10)) := by
  refine ((law_strings (6 * 256) 2).map fun s x => ((number (str (s x)) % 2 ^ 10 : ℕ) : ZMod (2 ^ 10))).congr
    (fun f i => congrArg some (Prod.ext (funext fun x => by simp only [strings, str_string]) rfl)) ?_
  rw [Common.unif_pi, Common.unif_pi, ← cell_law]
  exact Common.Ladder.each_map _ (fun _ => unif (Fin 2 → Fin 256)) fun _ b => ((number (str b) % 2 ^ 10 : ℕ) : ZMod (2 ^ 10))
theorem gives_cells {f : Flow} {v} : f ∈ gives cellsAt 0 v ↔ padList v = (List.range 1536).map fun x => number (read f (2 * x) 2) % 2 ^ 10 := by
  have val (x : ℕ) : ((x % 2 ^ 10 : ℕ) : ZMod (2 ^ 10)).val = x % 2 ^ 10 := by rw [ZMod.val_natCast, Nat.mod_mod]
  refine ⟨fun ⟨_, e⟩ => ?_, fun e => ⟨_, congrArg some (Prod.ext (funext fun x => ?_) rfl)⟩⟩
  · cases e
    exact List.ext_getElem (by rw [padList, List.length_ofFn, List.length_map, List.length_range]) fun x _ _ => by simp only [padList, List.getElem_ofFn, List.getElem_map, List.getElem_range, val, zero_add]
  · have := congrArg (·[x.val]?) e
    simp only [padList, List.getElem?_ofFn, x.isLt, dite_true, List.getElem?_map, List.getElem?_range (show x.val < 1536 from x.isLt),
      Option.map_some, Option.some.injEq] at this
    simp only [zero_add, ← this, ZMod.natCast_zmod_val]

/-- The values of a mask. -/
def masksAt (f : Flow) (i : ℕ) : Option (Response × ℕ) := some (fun x => ((number (read f (i + 10 * x.val) 10) : ℕ) : Fq), i + 10 * (5 * 256))
theorem mask_law : (unif (Fin (2 ^ 80))).map (fun x => (x.val : Fq)) = (unif (Fin 10 → Fin 256)).map fun b => ((number (str b) : ℕ) : Fq) := by
  have n (x : Fin (2 ^ 80)) : number (le 10 x) = x := number_word (x.isLt.trans_eq (by norm_num))
  have e := congrArg (PMF.map fun b : Bytes => ((number b : ℕ) : Fq)) (bytes_word (n := 10) (fun x : Fin (2 ^ 80) => le 10 x)
    (fun b => Fin.ofNat _ (number b)) (fun x => by rw [n]; exact Fin.ofNat_val_eq_self x) (by simp) (by rw [Fintype.card_fin]; norm_num))
  rw [bytesLaw, PMF.map_comp, PMF.map_comp] at e
  exact Eq.trans (congrArg (PMF.map · _) (funext fun x => by simp only [Function.comp, n])) e.symm
theorem indep_each {n : ℕ} (p : PMF α) : (Common.indep fun _ : Fin n => p) = each n fun _ => p := by
  ext v
  rw [Common.indep_apply, Common.each_apply]
theorem law_numbers (n w : ℕ) (g : ℕ → α) : Law (fun f i => some (fun x : Fin n => g (number (read f (i + w * x.val) w)), i + w * n))
    (each n fun _ => (unif (Fin w → Fin 256)).map fun b => g (number (str b))) := by
  refine ((law_strings n w).map fun s x => g (number (str (s x)))).congr
    (fun f i => congrArg some (Prod.ext (funext fun x => by simp only [strings, str_string]) rfl)) ?_
  rw [Common.unif_pi (n := n)]
  exact Common.Ladder.each_map _ (fun _ => unif (Fin w → Fin 256)) fun _ b => g (number (str b))
theorem law_masks : Law masksAt (Common.indep fun _ => (unif (Fin (2 ^ 80))).map fun x => (x.val : Fq)) :=
  (law_numbers (5 * 256) 10 (Nat.cast : ℕ → Fq)).congr (fun _ _ => rfl)
    ((indep_each _).trans (congrArg (fun p : PMF Fq => each (5 * 256) fun _ => p) mask_law))
theorem gives_fun {S : Flow → ℕ → α} {e : ℕ → ℕ} {f : Flow} {v} : f ∈ gives (fun f i => some (S f i, e i)) 0 v ↔ v = S f 0 :=
  ⟨fun ⟨_, h⟩ => (Prod.mk.inj (Option.some.inj h)).1.symm, fun h => ⟨_, by rw [h]⟩⟩
theorem gives_masks {f : Flow} {v : Response} : f ∈ gives masksAt 0 v ↔ ∀ x, v x = ((number (read f (10 * x.val) 10) : ℕ) : Fq) := by
  refine (gives_fun (S := fun f i (x : Fin (5 * 256)) => ((number (read f (i + 10 * x.val) 10) : ℕ) : Fq)) (e := (· + 10 * (5 * 256)))).trans ?_
  simp only [zero_add, funext_iff]

/-- A uniform word below a multiple of n is uniform modulo n. -/
theorem below_law (n m w : ℕ) [NeZero n] [NeZero m] [NeZero w] (h : n * m ≤ w) :
    (Common.given (unif (Fin w)) fun x => x.val < n * m).map (fun x => ((x.val % n : ℕ) : ZMod n)) = unif (ZMod n) := by
  let e (x : ZMod n × Fin m) : Fin w := ⟨x.1.val + n * x.2, by
    have := ZMod.val_lt x.1; have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt x.2.isLt); rw [Nat.mul_succ] at this; omega⟩
  have inj : Injective e := fun a b c => by
    have c : a.1.val + n * a.2 = b.1.val + n * b.2 := congrArg Fin.val c
    have p := NeZero.pos n
    have c1 := congrArg (· % n) c
    have c2 := congrArg (· / n) c
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt (ZMod.val_lt _),
      zero_add] at c1 c2
    exact Prod.ext (ZMod.val_injective n c1) (Fin.ext c2)
  have rng (x : Fin w) : x.val < n * m ↔ ∃ a, e a = x := ⟨fun c => ⟨((x.val : ZMod n), ⟨x.val / n, Nat.div_lt_of_lt_mul c⟩), Fin.ext (by
    simp only [e, ZMod.val_natCast]; exact Nat.mod_add_div _ _)⟩, fun ⟨a, c⟩ => by
      have := ZMod.val_lt a.1; have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt a.2.isLt); rw [Nat.mul_succ] at this
      rw [← c]; show a.1.val + n * a.2 < _; omega⟩
  have g : (Common.given (unif (Fin w)) fun x => x.val < n * m) = (unif (ZMod n × Fin m)).map e := by
    have card : (unif (Fin w)).toOuterMeasure {x | x.val < n * m} = (Fintype.card (ZMod n × Fin m) : ENNReal) / w := by
      rw [PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_fin]
      congr 2
      exact (Fintype.card_congr ((Equiv.ofInjective e inj).trans (Equiv.subtypeEquivRight fun x => (rng x).symm))).symm
    have w0 : (w : ENNReal) ≠ 0 := by exact_mod_cast NeZero.ne w
    have c0 : (Fintype.card (ZMod n × Fin m) : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    ext x
    rw [Common.given_apply (by rw [card]; exact ENNReal.div_ne_zero.2 ⟨c0, ENNReal.natCast_ne_top _⟩), card, PMF.map_apply]
    split
    · rename_i c
      obtain ⟨a, rfl⟩ := (rng x).1 c
      rw [tsum_eq_single a fun b hb => by rw [if_neg fun c => hb (inj c).symm], if_pos rfl, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
        Fintype.card_fin, ENNReal.inv_div (.inl (ENNReal.natCast_ne_top _)) (.inl w0), div_eq_mul_inv, ← mul_assoc,
        ENNReal.inv_mul_cancel w0 (ENNReal.natCast_ne_top _), one_mul]
    · rename_i c
      rw [zero_mul]
      exact (ENNReal.tsum_eq_zero.2 fun a => if_neg fun d => c ((rng x).2 ⟨a, d.symm⟩)).symm
  rw [g, PMF.map_comp, ← Common.Ladder.unif_fst (α := ZMod n) (β := Fin m)]
  exact congrArg (PMF.map · _) (funext fun x => by
    simp only [Function.comp, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val])
/-- One element of the field. -/
def element (f : Flow) (i : ℕ) : Option (F × ℕ) := (Glaze.below Moulin.P f i).map fun (x, k) => ((x : F), k)
theorem law_element : Law element (unif F) := by
  have n (x : Fin (2 ^ 64)) : number (le 8 x) = x := number_word (x.isLt.trans_eq (by norm_num))
  have top : 2 ^ 64 - 2 ^ 64 % Moulin.P = Moulin.P * (2 ^ 64 / Moulin.P) := by norm_num [Moulin.P]
  haveI : NeZero (2 ^ 64 / Moulin.P) := ⟨by norm_num [Moulin.P]⟩
  refine ((Law.first (g := fun x : Fin (2 ^ 64) => le 8 x) (bytes_word _ (fun b => Fin.ofNat _ (number b)) (fun x => ?_) (by simp)
    (by rw [Fintype.card_fin]; norm_num)) (fun b => if number b < 2 ^ 64 - 2 ^ 64 % Moulin.P then some (number b % Moulin.P) else none)
    (fun x => x.val < Moulin.P * (2 ^ 64 / Moulin.P)) (fun x => x.val % Moulin.P) (fun x => by rw [n, top]; split <;> simp_all) ⟨opening (le 8 0), 0, ?_⟩).map
    fun x => (x : F)).congr (fun _ _ => rfl) ?_
  · rw [n]; exact Fin.ofNat_val_eq_self x
  · rw [firstKept_first (v := 0) (by rw [read_opening _ (by simp), number_word (by norm_num)]; norm_num [Moulin.P])]
    rfl
  · rw [PMF.map_comp]
    exact (below_law Moulin.P _ (2 ^ 64) (Nat.mul_div_le _ _)).symm
/-- n elements, as the game's scores. -/
def scoresAt (n : ℕ) (f : Flow) (i : ℕ) : Option ((Fin n → Score) × ℕ) := (drawF f n i).map fun y => (fun k => field.symm (y.1.getD k 0), y.2)
theorem law_scores (n : ℕ) : Law (scoresAt n) (unif (Fin n → Score)) := by
  refine ((law_element.tuple n 0).map fun x k => field.symm (x k)).congr (fun f i => by
    rw [scoresAt, Option.map_map]; rfl) ?_
  rw [← Common.unif_pi]
  exact (Common.unif_map_equiv (Equiv.arrowCongr (.refl _) field.symm.toEquiv)).symm
theorem gives_scores {n : ℕ} {f : Flow} {v} : f ∈ gives (scoresAt n) 0 v ↔ ∃ y ∈ drawF f n 0, ∀ k : Fin n, y.1[k.val]! = field (v k) := by
  show (∃ j, (drawF f n 0).map _ = some (v, j)) ↔ _
  rcases drawF f n 0 with _ | y
  · simp
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, exists_and_left, exists_eq', and_true, Set.mem_setOf_eq, Option.mem_def,
      exists_eq_left', funext_iff, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    exact forall_congr' fun k => field.symm_apply_eq

end Refine.Glaze.Play
