import Refine.Glaze.Proof.Bytes.Base
import Refine.Glaze.Proof.Game.Fair
import Refine.Glaze.Proof.Game.Typed
import Refine.Glaze.Proof.Game.Twist
/-! # The words of a rotation on uniform bytes -/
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
open scoped ENNReal
open Common (each unif)
open Rotation Finset
variable {α β : Type}

/-! ## The text reads these words -/
theorem retry_map {t : ℕ → Option (α × ℕ)} (g : α → β) (keep : β → Prop) (i : ℕ) :
    retry (fun j => (t j).map fun y => (g y.1, y.2)) keep i = (retry t (fun a => keep (g a)) i).map fun y => (g y.1, y.2) := by
  have tr (n) : tried (fun j => (t j).map fun y => (g y.1, y.2)) n i = tried t n i := by
    induction n with
    | zero => rfl
    | succ n ih => rw [tried, tried, ih]; cases tried t n i <;> simp [Function.comp_def]
  have one (n) : (tried (fun j => (t j).map fun y => (g y.1, y.2)) n i >>= fun j => (t j).map fun y => (g y.1, y.2)) =
      (tried t n i >>= t).map fun y => (g y.1, y.2) := by rw [tr]; cases tried t n i <;> rfl
  have ex (n) : (∃ x ∈ (tried t n i >>= t).map fun y => (g y.1, y.2), keep x.1) ↔ ∃ x ∈ tried t n i >>= t, keep (g x.1) := by
    cases tried t n i >>= t <;> simp
  unfold retry
  simp only [one, ex]
  split <;> rfl
theorem pair_words (f : Flow) (i : ℕ) : pair f i = (pairWords f i).map fun y => (Spec.pair y.1, y.2) := by
  refine kept_map (g := Spec.pair) (fun j => ?_) i
  have s (b : Bytes) (h : b.length = 8) : number b % 2 ^ 64 = number b := Nat.mod_eq_of_lt (by have := number_lt b; rw [h] at this; omega)
  split
  · rw [Option.map_some, pair_eq, Fin.val_ofNat, Fin.val_ofNat, s _ (by simp [Mldsa.read]), s _ (by simp [Mldsa.read])]
  · rfl
theorem entriesFrom_eq (m x) : entriesFrom m x = (flat (x.map Spec.pair)).take m := by rw [entriesFrom, flat, List.flatMap_map]
theorem reflection_words (m : ℕ) (f : Flow) (i : ℕ) : reflection m f i =
    (vectorWords m f i).map fun y => ((Rotation.lifted (entriesFrom m y.1), Rotation.sign (entriesFrom m y.1)), y.2) := by
  have : entries m f = fun j => (draws (pairWords f) ((m + 1) / 2) j).map fun y => (entriesFrom m y.1, y.2) := funext fun j => by
    rw [entries, show pair f = _ from funext (pair_words f), draws_map, Option.map_map]
    exact congrArg (Option.map · _) (funext fun y => by rw [entriesFrom_eq]; rfl)
  rw [reflection_eq, this, retry_map, Option.map_map]; rfl
theorem made_words (f : Flow) (n : ℕ) : Rotation.made f n = ((List.range' 0 n).foldlM
    (fun (p : List (List Spec.Words) × ℕ) t => (vectorWords (257 - t) f p.2).map fun x => (p.1 ++ [x.1], x.2)) ([], 0)).map (fun p =>
      (p.1.mapIdx fun t x => (Rotation.lifted (entriesFrom (257 - t) x), Rotation.sign (entriesFrom (257 - t) x)), p.2)) ∧
    ∀ p ∈ (List.range' 0 n).foldlM (fun (p : List (List Spec.Words) × ℕ) t => (vectorWords (257 - t) f p.2).map fun x => (p.1 ++ [x.1], x.2))
      ([], 0), p.1.length = n := by
  induction n with
  | zero => exact ⟨rfl, fun p e => by cases e; rfl⟩
  | succ n ih =>
    obtain ⟨e, l⟩ := ih
    rw [Rotation.made] at e
    rw [Rotation.made, List.range'_concat, List.foldlM_append, List.foldlM_append, e]
    generalize (List.range' 0 n).foldlM (m := Option) (fun (p : List (List Spec.Words) × ℕ) t => (vectorWords (257 - t) f p.2).map fun x => (p.1 ++ [x.1], x.2))
      ([], 0) = q at l
    rcases q with _ | q
    · exact ⟨rfl, nofun⟩
    have l := l q rfl
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil, Nat.zero_add, Nat.one_mul,
      reflection_words]
    cases vectorWords (257 - n) f q.2 with
    | none => exact ⟨rfl, nofun⟩
    | some x => exact ⟨by simp [List.mapIdx_append, l], fun p e => by cases e; simp [l]⟩
def pairsAt (t : Fin 257) (w : Fin 129 → Spec.Words) : List Spec.Words := (List.ofFn w).take ((257 - t.val + 1) / 2)
theorem pairsAt_length (t w) : (pairsAt t w).length = (257 - t.val + 1) / 2 := by rw [pairsAt, List.length_take, List.length_ofFn]; omega
theorem from_length (t w) : (entriesFrom (257 - t.val) (pairsAt t w)).length = 257 - t.val := by
  rw [entriesFrom_eq, List.length_take, flat_length, List.length_map, pairsAt_length]; omega
theorem vector_from (t : Fin 257) (w) (n : Fin 257) : Spec.vector t w n = pad t (entriesFrom (257 - t.val) (pairsAt t w)) n := by
  unfold Spec.vector pad
  have l := pairsAt_length t w
  by_cases c : t ≤ n
  · have c' : t.val ≤ n.val := c
    have := n.isLt
    rw [if_pos c, if_pos c', getElem!_pos _ _ (by rw [from_length]; omega)]
    simp only [entriesFrom_eq, List.getElem_take]
    rw [← getElem!_pos (flat _) _ (by rw [flat_length, List.length_map]; omega), flat_get _ _ (by rw [List.length_map]; omega)]
    simp only [List.getElem_map, pairsAt, List.getElem_take, List.getElem_ofFn]
    rfl
  · rw [if_neg c, if_neg (show ¬ t.val ≤ n.val from c)]
theorem sum_from (t : Fin 257) (w) : ∑ n, Spec.vector t w n ^ 2 = Glaze.sq (entriesFrom (257 - t.val) (pairsAt t w)) := by
  have ht := t.isLt
  simp only [vector_from]
  rw [Fin.sum_univ_eq_sum_range (fun n => pad t (entriesFrom (257 - t.val) (pairsAt t w)) n ^ 2), ← sq257_pad _ t (by rw [from_length]; omega)]
  rfl
theorem expand_words {H s i k ω j} (e : turnWords (stream H "glaze/rotation" [s, eight i, eight k]) 0 = some (.ofFn fun t => pairsAt t (ω t), j)) :
    ∃ r ∈ expand H s i k, Turns r ω ∧ r.vectors.length = 257 ∧ r.tag = [s, eight i, eight k].flatMap fun b => eight b.length ++ b := by
  rw [turnWords, List.range_eq_range'] at e
  refine ⟨_, by rw [expand_eq, (made_words _ 257).1, e]; rfl, fun t => ?_, by simp only [List.length_map, List.length_mapIdx, List.length_ofFn], rfl⟩
  have ht := t.isLt
  have lx := from_length t (ω t)
  have sg : Spec.sign ω t = Rotation.sign (entriesFrom (257 - t.val) (pairsAt t (ω t))) := by rw [Spec.sign, vector_from, Rotation.sign]; simp [pad]
  dsimp only
  rw [getElem!_pos _ _ (by simp only [List.length_map, List.length_mapIdx, List.length_ofFn]; omega),
    getElem!_pos (List.map _ _) _ (by simp only [List.length_map, List.length_mapIdx, List.length_ofFn]; omega)]
  simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_ofFn, Fin.eta]
  refine ⟨sg, by simp [Rotation.lifted, lx], fun n => ?_⟩
  have hn := n.isLt
  rw [Spec.mirror, vector_from, sg, sum_from]
  generalize entriesFrom (257 - t.val) (pairsAt t (ω t)) = x at lx
  unfold pad Rotation.lifted
  by_cases c : n = t
  · subst c
    rw [if_pos le_rfl, if_pos rfl, if_pos le_rfl, Nat.sub_self, getElem!_pos (List.set _ _ _) 0 (by simp; omega), List.getElem_set_self]
    rfl
  · have : n.val ≠ t.val := fun e => c (Fin.ext e)
    rw [if_neg c, add_zero]
    split
    · rw [getElem!_pos (List.set _ _ _) _ (by simp; omega), List.getElem_set_ne (by omega), getElem!_pos _ _ (by omega)]
    · rfl
theorem matrix_coins {H r} {v : Twist .spec} (hω : Turns r v.word) (hl : r.vectors.length = 257)
    (c : ∀ a b, (v.coins a b).val = number (read (stream H "glaze/rotation-round" [r.tag]) (4 * (a.val * 257 + b.val)) 4) % 2 ^ 26) :
    matrix H r = Argument.flat v.rounded := by
  refine Eq.symm ?_
  rw [matrix, ← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map, List.ofFn_mul]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => ?_)))
  have hj := j.isLt
  simp only [Function.comp]
  rw [show (i.val * 257 + j.val) % 257 = j by omega, show (i.val * 257 + j.val) / 257 = i by omega, ← column_same hl hω, ← c]
  rfl

/-! ## Their law -/
/-- The law of a kept pair. -/
def pairLaw : PMF Spec.Words := Common.given (unif Spec.Words) fun x => 2 ^ 28 ≤ x.1.val
theorem law_pair : Law pairWords pairLaw := by
  have n (x : Fin (2 ^ 64)) : number (le 8 x) = x := number_word (x.isLt.trans_eq (by norm_num))
  have a (x : Spec.Words) : (le 8 x.1 ++ le 8 x.2).take 8 = le 8 x.1 := List.take_left' (by simp)
  have b (x : Spec.Words) : (le 8 x.1 ++ le 8 x.2).drop 8 = le 8 x.2 := List.drop_left' (by simp)
  refine (Law.first (g := fun x : Spec.Words => le 8 x.1 ++ le 8 x.2) (bytes_word _
    (fun b => (Fin.ofNat _ (number (b.take 8)), Fin.ofNat _ (number (b.drop 8)))) (fun x => ?_) (by simp)
    (by rw [Fintype.card_prod, Fintype.card_fin]; norm_num)) _ (fun x => 2 ^ 28 ≤ x.1.val) id (fun x => ?_)
    ⟨opening (le 8 (2 ^ 28) ++ le 8 0), 0, ?_⟩).congr (fun _ _ => rfl) (PMF.map_id _).symm
  · rw [a, b, n, n, Fin.ofNat_val_eq_self, Fin.ofNat_val_eq_self]
  · rw [a, b, n, n, Fin.ofNat_val_eq_self, Fin.ofNat_val_eq_self]; split <;> rfl
  · rw [firstKept_first (by rw [read_opening _ (by simp), List.take_left' (by simp), number_word (by norm_num)]; exact if_pos le_rfl)]
    rfl
/-- The pairs that vector t reads, on a list. -/
def Long (t : Fin 257) (x : List Spec.Words) : Prop := ((257 - t.val : ℕ) : ℤ) * 2 ^ 56 ≤ 4 * Glaze.sq (entriesFrom (257 - t.val) x)
def readLaw (t : Fin 257) : PMF (List Spec.Words) := (each ((257 - t.val + 1) / 2) fun _ => pairLaw).map List.ofFn
theorem long_iff (t : Fin 257) (w) : Long t (pairsAt t w) ↔ (257 - t.val : ℤ) * 2 ^ 56 ≤ 4 * ∑ i, Spec.vector t w i ^ 2 := by
  rw [Long, sum_from, Nat.cast_sub t.isLt.le]; rfl
theorem ofFn_apply {n} (p : PMF (Fin n → α)) (v) : p.map List.ofFn (List.ofFn v) = p v := by
  rw [PMF.map_apply]
  exact (tsum_eq_single v fun a na => if_neg fun c => na (List.ofFn_injective c).symm).trans (if_pos rfl)
theorem read_apply (t : Fin 257) (w) : readLaw t (pairsAt t w) = ∏ n with n.val < (257 - t.val + 1) / 2, pairLaw (w n) := by
  have e : pairsAt t w = List.ofFn fun n : Fin ((257 - t.val + 1) / 2) => w (n.castLE (by omega)) :=
    List.ext_getElem (by rw [pairsAt_length, List.length_ofFn]) fun n _ _ => by simp only [pairsAt, List.getElem_take, List.getElem_ofFn]; rfl
  rw [readLaw, e, ofFn_apply, Common.each_apply]
  refine prod_bij (fun n _ => n.castLE (by omega)) (fun n _ => by simp) (fun _ _ _ _ c => Fin.castLE_injective _ c)
    (fun n hn => ⟨⟨n, by simpa using hn⟩, mem_univ _, rfl⟩) fun _ _ => rfl
theorem read_map (t : Fin 257) : (each 129 fun _ => pairLaw).map (pairsAt t) = readLaw t := by
  have key : ∀ (n u : ℕ), u ≤ n → (each n fun _ => pairLaw).map (fun w => (List.ofFn w).take u) = (each u fun _ => pairLaw).map List.ofFn := by
    intro n
    induction n with
    | zero => intro u h; obtain rfl := Nat.le_zero.1 h; rfl
    | succ n ih =>
      intro u h
      cases u with
      | zero => exact (PMF.map_const _ _).trans (PMF.pure_map (List.ofFn (n := 0)) Fin.elim0).symm
      | succ u =>
        have one (m) (g : (Fin (m + 1) → Spec.Words) → List Spec.Words) : (each (m + 1) fun _ => pairLaw).map g =
            pairLaw.bind fun a => (each m fun _ => pairLaw).map fun v => g (Fin.cons a v) := by
          show PMF.map g (PMF.bind _ fun a => PMF.bind _ fun v => PMF.pure _) = _
          simp only [PMF.map_bind, PMF.pure_map]; rfl
        rw [one, one]
        refine congrArg _ (funext fun a => ?_)
        simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.take_succ_cons]
        exact (PMF.map_comp _ _ (a :: ·)).symm.trans ((congrArg _ (ih u (by omega))).trans (PMF.map_comp _ _ _))
  exact key 129 _ (by omega)
theorem some_long (t : Fin 257) : ∃ w ∈ (each 129 fun _ => pairLaw).support, Long t (pairsAt t w) := by
  let w₀ : Spec.Words := (⟨2 ^ 28, by norm_num⟩, 0)
  have p : (roundedUp (Spec.pair w₀).1 20, roundedUp (Spec.pair w₀).2 20) = (1896351578, 0) := by decide +kernel
  refine ⟨fun _ => w₀, ?_, ?_⟩
  · rw [PMF.mem_support_iff, Common.each_apply, prod_ne_zero_iff]
    exact fun n _ => mem_given (PMF.mem_support_uniformOfFintype _) le_rfl
  · have e (u : ℕ) : flat ((List.replicate u w₀).map Spec.pair) = (List.replicate u [1896351578, 0]).flatten := by
      induction u with
      | zero => rfl
      | succ u ih =>
        rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, ← ih, ← (Prod.mk.inj p).1, ← (Prod.mk.inj p).2]; rfl
    rw [Long, pairsAt, List.ofFn_const, List.take_replicate, entriesFrom_eq, e]
    revert t
    decide +kernel
theorem some_long' (t : Fin 257) : ∃ a ∈ (readLaw t).support, Long t a :=
  let ⟨w, m, l⟩ := some_long t; ⟨_, read_map t ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨w, m, rfl⟩, l⟩
theorem law_vector (t : Fin 257) : Law (vectorWords (257 - t.val)) (Common.given (readLaw t) (Long t)) :=
  (law_pair.many _).again _ (some_long' t)
theorem law_turn : Law turnWords ((each 257 fun t => Common.given (readLaw t) (Long t)).map List.ofFn) :=
  (Law.fold law_vector 257 id []).congr (fun f i => by
    rw [turnWords, ← List.map_coe_finRange_eq_range, List.foldlM_map, List.ofFn_id]) (by simp only [List.nil_append, id])
/-- The pairs that vector t does not read, and their mass. -/
def unread (t : Fin 257) (w : Fin 129 → Spec.Words) (n : Fin 129) : Spec.Words := if n.val < (257 - t.val + 1) / 2 then 0 else w n
def unreadMass (t : Fin 257) (w : Fin 129 → Spec.Words) : ℝ≥0∞ := ∏ n with ¬ n.val < (257 - t.val + 1) / 2, pairLaw (w n)
theorem kept_apply (t : Fin 257) (w) : Spec.kept t w = Common.given (readLaw t) (Long t) (pairsAt t w) * unreadMass t (unread t w) := by
  obtain ⟨x, m, l⟩ := some_long t
  have z : (each 129 fun _ => pairLaw).toOuterMeasure {w | Long t (pairsAt t w)} ≠ 0 := Common.event_ne_zero_iff.2 ⟨x, l, m⟩
  have e : (readLaw t).toOuterMeasure {x | Long t x} = (each 129 fun _ => pairLaw).toOuterMeasure {w | Long t (pairsAt t w)} := by
    rw [← read_map]; exact PMF.toOuterMeasure_map_apply _ _ _
  have k : Spec.kept t = Common.given (each 129 fun _ => pairLaw) fun w => Long t (pairsAt t w) := by simp only [long_iff]; rfl
  have u : unreadMass t (unread t w) = unreadMass t w := prod_congr rfl fun n hn => by rw [unread, if_neg (mem_filter.1 hn).2]
  rw [k, Common.given_apply z, Common.given_apply (e ▸ z), e, u, read_apply, Common.each_apply,
    ← prod_filter_mul_prod_filter_not univ fun n : Fin 129 => n.val < (257 - t.val + 1) / 2, unreadMass]
  split
  · ring
  · simp

end Refine.Glaze.Play
