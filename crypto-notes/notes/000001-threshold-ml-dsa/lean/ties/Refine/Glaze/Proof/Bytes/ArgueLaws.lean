import Refine.Glaze.Proof.Bytes.Distinct
import Refine.Glaze.Proof.Bytes.Laws
import Refine.GlazeProof.Proof.GameLaws
import Refine.GlazeProof.Proof.GameLists
import Refine.GlazeProof.Statement.Exact
/-! # The laws of what the verifier reads from uniform streams -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes unif each)
open Mldsa (read)
open Argument (matrix distinct position flat mixOf lawPlace lawList Ruled Streamed)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number Law
open scoped ENNReal
variable {α : Type}

/-- A word of w bytes as its low part below n and the rest. -/
theorem split_word (n m w : ℕ) [NeZero n] [NeZero m] (h : n * m = 256 ^ w) :
    bytesLaw w = (unif (Fin n × Fin m)).map (fun x => le w (x.1.val + n * x.2)) ∧
    ∀ x : Fin n × Fin m, number (le w (x.1.val + n * x.2)) % n = x.1 := by
  have e (x : Fin n × Fin m) : number (le w (x.1.val + n * x.2)) = x.1.val + n * x.2 := number_word (by
    have := x.1.isLt; have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt x.2.isLt); rw [Nat.mul_succ] at this; omega)
  have r (x : Fin n × Fin m) : (x.1.val + n * x.2) % n = x.1 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.1.isLt]
  refine ⟨bytes_word _ (fun b => (Fin.ofNat _ (number b), Fin.ofNat _ (number b / n))) (fun x => ?_) (fun _ => by simp [le])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, h]), fun x => by rw [e, r]⟩
  rw [e, Nat.add_mul_div_left _ _ (NeZero.pos n), Nat.div_eq_of_lt x.1.isLt, zero_add, Fin.ofNat_val_eq_self]
  exact Prod.ext (Fin.ext (r x)) rfl
def lowAt (n w : ℕ) [NeZero n] (f : Flow) (i : ℕ) : Option (Fin n × ℕ) := some (Fin.ofNat n (number (read f i w)), i + w)
theorem law_low (n m w : ℕ) [NeZero n] [NeZero m] (h : n * m = 256 ^ w) : Law (lowAt n w) (unif (Fin n)) := by
  refine ((Law.bytes w).map fun b => Fin.ofNat n (number b)).congr (fun _ _ => rfl) (Eq.symm ?_)
  rw [(split_word n m w h).1, PMF.map_comp, ← Common.Ladder.unif_fst (α := Fin n) (β := Fin m)]
  exact congrArg (PMF.map · _) (funext fun x => Fin.ext ((split_word n m w h).2 x))
theorem law_sample : Law Argument.sample (unif F) := by
  obtain ⟨e, r⟩ := split_word (2 ^ 44) 16 6 (by norm_num)
  have lt : Moulin.P < 2 ^ 44 := by norm_num [Moulin.P]
  refine (Law.first e _ (fun x => x.1.val < Moulin.P) (fun x => (x.1.val : F)) (fun x => by rw [r]; congr) ⟨opening (le 6 0), 0, ?_⟩).congr (fun _ _ => rfl) ?_
  · rw [firstKept_first (v := 0) (by rw [read_opening _ (by simp), number_word (by norm_num)]; norm_num [Moulin.P])]
    rfl
  have ap (a : F) : (Common.given (unif (Fin (2 ^ 44) × Fin 16)) fun x => x.1.val < Moulin.P).map (fun x => (x.1.val : F)) a =
      ∑ k : Fin 16, ((Finset.univ.filter fun x : Fin (2 ^ 44) × Fin 16 => x.1.val < Moulin.P).card : ℝ≥0∞)⁻¹ := by
    have g := given_unif (T := fun x : Fin (2 ^ 44) × Fin 16 => x.1.val < Moulin.P) ⟨(0, 0), by norm_num [Moulin.P]⟩
    rw [PMF.map_apply, ENNReal.tsum_prod', tsum_eq_single ⟨a.val, (ZMod.val_lt a).trans lt⟩ fun b ne => ENNReal.tsum_eq_zero.2 fun k => ?_, tsum_fintype]
    · exact Finset.sum_congr rfl fun k _ => by rw [if_pos (ZMod.natCast_zmod_val a).symm, g, if_pos (ZMod.val_lt a)]; congr
    · split
      · rename_i c
        rw [g, if_neg fun l => ne (Fin.ext (show b.val = a.val by rw [c, ZMod.val_natCast, Nat.mod_eq_of_lt l]))]
      · rfl
  rw [eq_given (p := PMF.map _ _) (T := fun _ => True) (fun _ n => (n trivial).elim) fun a b _ _ => by rw [ap, ap]]
  exact PMF.ext fun a => by rw [given_unif ⟨a, trivial⟩, if_pos trivial, PMF.uniformOfFintype_apply, Finset.filter_true, Finset.card_univ]

/-! ## Matrices -/
def rowsAt (r n : ℕ) (f : Flow) (i : ℕ) : Option (List (List F) × ℕ) := draws (draws (Argument.sample f) n) r i
theorem law_rows (r n : ℕ) : Law (rowsAt r n) ((each r fun _ => (each n fun _ => unif F).map List.ofFn).map List.ofFn) := (law_sample.many n).many r
theorem matrix_iff {f r n x} : matrix f r n = some x ↔ f ∈ gives (rowsAt r n) 0 x :=
  Option.map_eq_some_iff.trans ⟨fun ⟨p, e, c⟩ => ⟨p.2, c ▸ e⟩, fun ⟨_, e⟩ => ⟨_, e, rfl⟩⟩
theorem rows_mass {r n : ℕ} (x : Fin r → Fin n → F) :
    flows (gives (rowsAt r n) 0 (.ofFn fun j => .ofFn (x j))) = ((Moulin.P : ℝ≥0∞) ^ (n * r))⁻¹ := by
  rw [(law_rows r n).mass, ofFn_apply, Common.each_apply]
  simp only [ofFn_apply, Common.each_apply, PMF.uniformOfFintype_apply, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, ENNReal.inv_pow]
theorem rows_end (r n : ℕ) : ∀ᵐ f ∂flows, ∃ x : Fin r → Fin n → F, matrix f r n = some (.ofFn fun j => .ofFn (x j)) :=
  ((law_rows r n).ends 0).mono fun f ⟨y, e⟩ => by
    have m : matrix f r n = some y.1 := matrix_iff.2 ⟨y.2, e⟩
    obtain ⟨a, b⟩ := Argument.matrix_sized m
    exact ⟨_, m.trans (congrArg some (Argument.rows_of_list _ a b 0).symm)⟩
theorem unif_mass {β : Type} [Fintype β] [Nonempty β] {k : ℕ} (h : Nat.card β = Moulin.P ^ k) (v : β) : unif β v = ((Moulin.P : ℝ≥0∞) ^ k)⁻¹ := by
  rw [PMF.uniformOfFintype_apply, ← Nat.card_eq_fintype_card, h, Nat.cast_pow]
theorem card_score : Nat.card Score = Moulin.P := by rw [Nat.card_zmod]; norm_num [Moulin.P]
theorem card_law : Nat.card Glaze.Game.Law = 659 := by
  have n : lawList.Nodup := .of_map lawPlace (Argument.lawList_place ▸ List.nodup_range)
  have l : lawList.length = 659 := by simpa using congrArg List.length Argument.lawList_place
  rw [Nat.card_eq_fintype_card, ← l, ← List.toFinset_card_of_nodup n, ← Finset.card_univ]
  exact congrArg _ (Finset.ext fun x => by simp [Argument.mem_lawList])

/-- The place among rows and laws of challenge t. -/
def placeOf (t : Fin 762) : Fin 146 ⊕ Glaze.Game.Law :=
  if t.val < 68 then .inl (.ofNat _ t) else if t.val < 103 then .inl (.ofNat _ (t + 9)) else .inr (lawList.getD (t - 103) .norm)
theorem place_law (k : ℕ) (h : k < 659) : lawPlace (lawList.getD k .norm) = k := by
  have l : lawList.length = 659 := by simpa using congrArg List.length Argument.lawList_place
  have := congrArg (·[k]?) Argument.lawList_place
  simp only [List.getElem?_map, List.getElem?_range h, List.getElem?_eq_getElem (l ▸ h), Option.map_some, Option.some.injEq] at this
  rwa [List.getD_eq_getElem _ _ (l ▸ h)]
theorem mix_place (γ : List F) (t : Fin 762) : Ruled (placeOf t) ∧ mixOf γ (placeOf t) = γ.getD t 0 := by
  have := t.isLt
  unfold placeOf
  split_ifs with a b
  · have e : (Fin.ofNat 146 t.val).val = t := Nat.mod_eq_of_lt (by omega)
    exact ⟨.inl (by rw [e]; exact a), by rw [mixOf, e, if_pos a]⟩
  · have e : (Fin.ofNat 146 (t.val + 9)).val = t + 9 := Nat.mod_eq_of_lt (by omega)
    exact ⟨.inr (by rw [e]; omega), by rw [mixOf, e, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]⟩
  · exact ⟨trivial, by rw [mixOf, place_law _ (by omega), show 103 + (t.val - 103) = t by omega]⟩
theorem ruled_place {i} (h : Ruled i) : ∃ t, placeOf t = i := by
  rcases i with r | l
  · rcases h with h | h
    · exact ⟨⟨r, by omega⟩, by rw [placeOf, if_pos h]; exact congrArg _ (Fin.ofNat_val_eq_self r)⟩
    · refine ⟨⟨r - 9, by omega⟩, ?_⟩
      rw [placeOf, if_neg (by dsimp only; omega), if_pos (by dsimp only; omega)]
      exact congrArg _ (Fin.ext (by show (r.val - 9 + 9) % 146 = r; omega))
  · have len : lawList.length = 659 := by simpa using congrArg List.length Argument.lawList_place
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (Argument.mem_lawList l)
    refine ⟨⟨103 + k, by omega⟩, ?_⟩
    rw [placeOf, if_neg (by dsimp only; omega), if_neg (by dsimp only; omega)]
    exact congrArg _ (by rw [show 103 + k - 103 = k by omega, List.getD_eq_getElem _ _ hk])
theorem mix_iff {f : Flow} {v : Fin 5 → Mix} : (∃ γ ∈ matrix f 5 762, ∀ j i, Ruled i → v j i = mixOf (γ.getD j []) i) ↔
    matrix f 5 762 = some (.ofFn fun j => .ofFn fun t => v j (placeOf t)) := by
  refine ⟨fun ⟨γ, e, h⟩ => ?_, fun e => ⟨_, e, fun j i r => ?_⟩⟩
  · obtain ⟨a, b⟩ := Argument.matrix_sized e
    refine e.trans (congrArg some ((Argument.rows_of_list _ a b 0).symm.trans ?_))
    exact congrArg List.ofFn (funext fun j => congrArg List.ofFn (funext fun t => by rw [h j _ (mix_place [] t).1, (mix_place _ t).2]))
  · obtain ⟨t, rfl⟩ := ruled_place r
    rw [(mix_place _ t).2, Argument.getD_ofFn_fin, Argument.getD_ofFn_fin]

/-! ## Points and positions -/
def pointsAt (f : Flow) (i : ℕ) := picks (Argument.sample f) (2 ^ 20 ≤ ·.val) i 6
theorem six_le : 6 ≤ (Finset.univ.filter fun x : F => 2 ^ 20 ≤ x.val).card := by
  have lt (k : Fin 6) : 2 ^ 20 + k.val < Moulin.P := by have := k.isLt; norm_num [Moulin.P]; omega
  rw [← Finset.card_fin 6]
  refine Finset.card_le_card_of_injOn (fun k => ((2 ^ 20 + k.val : ℕ) : F)) (fun k _ => ?_) fun a _ b _ e => ?_
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (lt k)]; omega
  · have := congrArg ZMod.val e
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (lt _)] at this
    exact Fin.ext (by omega)
theorem law_points : Law pointsAt (newLaw (fun x : F => 2 ^ 20 ≤ x.val) 6) := law_sample.picks _ 6 (by convert six_le)
theorem points_iff {f : Flow} {l} : distinct (Argument.sample f) (2 ^ 20 ≤ ·.val) 6 = some l ↔ f ∈ gives pointsAt 0 l := distinct_iff
def placesAt (f : Flow) (i : ℕ) : Option (Finset (Fin 8192) × ℕ) := (picks (lowAt 8192 4 f) (fun _ => True) i 27).map fun y => (y.1.toFinset, y.2)
theorem law_places : Law placesAt (Common.given (unif (Finset (Fin 8192))) fun s => s.card = 27) :=
  (((law_low 8192 (2 ^ 19) 4 (by norm_num)).picks _ 27 (by rw [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; norm_num)).map
    List.toFinset).congr (fun _ _ => rfl) (newLaw_set (by rw [Fintype.card_fin]; norm_num)).symm
theorem places_iff {f : Flow} {s : Finset (Fin 8192)} : (∃ l ∈ distinct (position f) (fun _ => True) 27, s = Finset.univ.filter (·.val ∈ l)) ↔
    f ∈ gives placesAt 0 s := by
  have e : picks (position f) (fun _ => True) 0 27 = (picks (lowAt 8192 4 f) (fun _ => True) 0 27).map fun y => (y.1.map Fin.val, y.2) :=
    picks_map (t := lowAt 8192 4 f) Fin.val Fin.val_injective _ 27
  have m (l : List (Fin 8192)) : Finset.univ.filter (·.val ∈ l.map Fin.val) = l.toFinset :=
    Finset.ext fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map_of_injective Fin.val_injective, List.mem_toFinset]
  simp only [Option.mem_def, distinct_iff, e, gives, placesAt, Set.mem_setOf_eq]
  rcases picks (lowAt 8192 4 f) (fun _ => True) 0 27 with _ | ⟨l, j⟩
  · simp
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, exists_and_left, exists_eq', and_true, exists_eq_left', m]
    exact eq_comm
theorem finish_mass (v : Fin 4096 × Finset (Fin 8192)) : Common.given (unif (Fin 4096 × Finset (Fin 8192))) (fun x => x.2.card = 27) v =
    unif (Fin 4096) v.1 * Common.given (unif (Finset (Fin 8192))) (fun s => s.card = 27) v.2 := by
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 8192))) (n := 27)
    (by rw [Finset.card_univ, Fintype.card_fin]; norm_num)
  have ap (v : Fin 4096 × Finset (Fin 8192)) : ((unif (Fin 4096)).bind fun a => (Common.given (unif (Finset (Fin 8192))) fun s => s.card = 27).map (a, ·)) v =
      unif (Fin 4096) v.1 * Common.given (unif (Finset (Fin 8192))) (fun s => s.card = 27) v.2 := by
    rw [bind_at v.1 fun c n => by rw [PMF.map_apply]; exact ENNReal.tsum_eq_zero.2 fun d => if_neg fun e => n (congrArg Prod.fst e).symm, PMF.map_apply,
      tsum_eq_single v.2 fun d n => by rw [if_neg fun e => n (congrArg Prod.snd e).symm], if_pos rfl]
  rw [← ap, eq_given (p := PMF.bind _ _) (T := fun x : Fin 4096 × Finset (Fin 8192) => x.2.card = 27)
    (fun x n => by rw [ap, given_unif ⟨s, hs⟩, if_neg n, mul_zero])
    fun x y a b => by rw [ap, ap, given_unif ⟨s, hs⟩, given_unif ⟨s, hs⟩, if_pos a, if_pos b, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]]

end Refine.Glaze.Play
