import Faest.Proof.AvgReg
import Selection.Proof.Seeds.OracleDefs
/-! A pair at a new input of the oracle holds with the probability of a uniform value. -/
namespace Selection.Seeds.Hashed
open Faest Faest.Enum Selection.Ratio
open Faest.Prog hiding pure bind
variable {O : Sig} {lam s b w : Nat} {α : Type}

theorem append_inj {m n : Nat} {x x' : BitVec m} {y y' : BitVec n} (h : x ++ y = x' ++ y') : x = x' ∧ y = y' :=
  ⟨by simpa [BitVec.extractLsb'_append_eq_left] using congrArg (·.extractLsb' n m) h,
   by simpa [BitVec.extractLsb'_append_eq_right] using congrArg (·.extractLsb' 0 n) h⟩

def index (x : Input lam s b) : BitVec (s + lam + b) := x.1 ++ x.2.1 ++ x.2.2

theorem index_surj (i : BitVec (s + lam + b)) : ∃ x : Input lam s b, index x = i :=
  surj_of_inj_card (by simp [Nat.pow_add, Nat.mul_assoc]) (fun x y h => by
    have ⟨h1, h2⟩ := append_inj h
    have ⟨h3, h4⟩ := append_inj h1
    exact Prod.ext h3 (Prod.ext h4 h2)) i

theorem expect_table (g : Table lam s b w → Rat) : (randomTable lam s b w).expect g = avg g := by
  simp only [randomTable, bind_eq, pure_eq, expect_bind, expect_pure]
  rw [((isUnif_bits lam).vec w).vec]
  refine avg_inj_card (fun (T : Vector (Blocks lam w) (2 ^ (s + lam + b))) (x : Input lam s b) =>
    T.getD (index x).toNat (.replicate w 0)) ?_ (fun T T' h => ?_) g
  · rw [card_fun, card_vector]; simp [Nat.pow_add, Nat.mul_assoc]
  · ext1 i hi
    obtain ⟨x, hx⟩ := index_surj (lam := lam) (s := s) (b := b) (.ofNatLT i hi)
    simpa [hx, Vector.getD, hi] using congrFun h x

theorem holds_cons {H : Table lam s b w} {g G} : Holds H (g :: G) ↔ H g.1 = g.2 ∧ Holds H G := List.forall_mem_cons
theorem holds_append {H : Table lam s b w} {G G'} : Holds H (G ++ G') ↔ Holds H G ∧ Holds H G' :=
  List.forall_mem_append
theorem holds_nil (H : Table lam s b w) : ind (Holds H []) = 1 := ind_true fun _ h => nomatch h

noncomputable def wt (Q : List (Pair lam s b w)) : Rat := avg fun H => ind (Holds H Q)

theorem wt_fresh {g : Pair lam s b w} {Q : List (Pair lam s b w)} (h : g.1 ∉ Q.map (·.1)) :
    wt (g :: Q) = 1 / 2 ^ (lam * w) * wt Q := by
  rw [wt, avg_upd g.1, wt, ← avg_mul_left]
  refine avg_congr fun H => ?_
  have (y : Blocks lam w) : ind (Holds (upd H g.1 y) (g :: Q)) = ind (y = g.2) * ind (Holds H Q) := by
    rw [← ind_and]
    refine ind_congr (holds_cons.trans (and_congr (by rw [upd_same]) (forall_congr' fun e => forall_congr' fun he => ?_)))
    rw [upd_ne _ _ fun (e' : e.1 = g.1) => h (e' ▸ List.mem_map_of_mem he)]
  simp only [this, avg_mul_right]
  rw [avg_ind_eq, card_vector, card_bitVec, ← Nat.pow_mul]; simp

theorem wt_fresh_list {G Q : List (Pair lam s b w)} (h : ¬Known G (Q.map (·.1))) :
    wt (G ++ Q) = 1 / 2 ^ (lam * w * G.length) * wt Q := by
  induction G with
  | nil => simp; grind
  | cons g G ih =>
    simp only [Known, not_or, Classical.not_not, List.map_cons, List.nodup_cons, List.mem_cons, exists_eq_or_imp] at h ih
    rw [List.cons_append, wt_fresh (by rw [List.map_append, List.mem_append]; exact fun e => e.elim h.1.1 h.2.1),
      ih ⟨h.1.2, h.2.2⟩, List.length_cons, Nat.mul_succ, inv_pow_add]
    grind

theorem lsum_value (a : Blocks lam w) (g : Blocks lam w → Rat) : lsum elems (fun y => ind (a = y) * g y) = g a := by
  rw [lsum_pick nodup, ind_true (complete a), Rat.one_mul]

theorem fresh_from (R : OracleIn O lam s b w) (E : Cipher lam lam) (G : α → List (Pair lam s b w)) (g : α → Rat)
    (hg : ∀ a, 0 ≤ g a) (p : Prog O α) (Q : List (Pair lam s b w)) :
    avg (fun H => ind (Holds H Q) *
      (withFns (R.fns H E) (seenFrom R p (Q.map (·.1)))).expect fun r => ind (¬Known (G r.1) r.2) * g r.1) ≤
    avg (fun H => ind (Holds H Q) * (withFns (R.fns H E) p).expect fun a => weightO H (G a) * g a) := by
  induction p generalizing Q with
  | pure a =>
    simp only [seenFrom_pure, withFns_pure, expect_pure]
    by_cases hc : Known (G a) (Q.map (·.1))
    · refine avg_mono fun H => ?_
      rw [ind_false (Classical.not_not.2 hc), Rat.zero_mul, Rat.mul_zero]
      exact Rat.mul_nonneg (ind_nonneg _) (Rat.mul_nonneg (Rat.mul_nonneg (ind_nonneg _)
        (Rat.le_of_lt (two_pow_pos _))) (hg a))
    · have h1 := wt_fresh_list hc
      have h2 := Core.two_pow_mul_inv (lam * w * (G a).length)
      have h3 (H : Table lam s b w) : ind (Holds H Q) * (weightO H (G a) * g a) =
          ind (Holds H (G a ++ Q)) * (2 ^ (lam * w * (G a).length) * g a) := by
        simp only [weightO, holds_append, ind_and]; grind
      simp only [h3, ind_true hc, avg_mul_right]
      simp only [wt] at h1
      rw [h1]
      exact le_of_eq' (by grind)
  | unif m k ih =>
    simp only [seenFrom, simulate_unif, withFns_unif, expect_unif, ← avg_mul_left]
    rw [avg_comm, avg_comm (α := Table lam s b w)]
    exact avg_mono fun i => ih i Q
  | query q k ih =>
    simp only [seenFrom, simulate_query, query_bind, pure_bind', withFns_query]
    cases hq : R.hashes q with
    | none =>
      have e (H) : R.fns H E q = R.fns (fun _ => .replicate w 0) E q := R.oracle_congr _ _ _ _ (by simp [hq])
      simp only [e]
      exact ih _ Q
    | some x =>
      let a (y : Blocks lam w) := R.fns (fun _ => y) E q
      have split (F : O.R q → Table lam s b w → Rat) : avg (fun H => ind (Holds H Q) * F (R.fns H E q) H) =
          lsum elems fun y => avg fun H => ind (Holds H ((x, y) :: Q)) * F (a y) H := by
        rw [← avg_lsum]
        refine avg_congr fun H => ?_
        simp only [holds_cons, ind_and, Rat.mul_assoc, lsum_value]
        rw [R.oracle_congr H (fun _ => H x) E q (by simp [hq])]
      rw [split fun r H => (withFns (R.fns H E) (simulate _ (k r) ((some x).toList ++ Q.map (·.1)))).expect _,
        split fun r H => (withFns (R.fns H E) (k r)).expect fun a => weightO H (G a) * g a]
      exact lsum_mono fun y _ => ih _ ((x, y) :: Q)

theorem freshOracle (R : OracleIn O lam s b w) (E : Cipher lam lam) (p : Prog O α) (G : α → List (Pair lam s b w))
    (g : α → Rat) (hg : ∀ a, 0 ≤ g a) :
    (randomTable lam s b w).expect (fun H => (withFns (R.fns H E) (seenFrom R p [])).expect fun r =>
      ind (¬Known (G r.1) r.2) * g r.1) ≤
    (randomTable lam s b w).expect (fun H => (withFns (R.fns H E) p).expect fun a => weightO H (G a) * g a) := by
  simpa only [expect_table, holds_nil, Rat.one_mul, List.map_nil] using fresh_from R E G g hg p []

end Selection.Seeds.Hashed

namespace Selection.Seeds
open Faest Selection.Ratio Hashed

theorem tableUniform : TableUniform := by
  intro lam s b w xs ys hn hl
  have h := wt_fresh_list (G := xs.zip ys) (Q := []) (by simp [Known, List.map_fst_zip, hl, hn])
  simp only [Hashed.wt, holds_nil, avg_const, List.append_nil, List.length_zip, hl, Nat.min_self, Rat.mul_one] at h
  rw [pr_eq, expect_table, ← h]
  refine avg_congr fun H => ind_congr ?_
  clear h hn
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Holds]
  | cons x xs ih =>
    cases ys with
    | nil => cases hl
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq, List.zip_cons_cons, Hashed.holds_cons, ih ys (by simpa using hl)]

theorem boundGrows : BoundGrows := by
  intro lam lam' τ D m m' ν₀ ν qp qE hm h₀ hE
  have hc : ((m * (m - 1) / 2 : Nat) : Rat) ≤ (m' * (m' - 1) / 2 : Nat) :=
    Rat.natCast_le_natCast.2 (Nat.div_le_div_right (Nat.mul_le_mul hm (by omega)))
  have hx : (0 : Rat) ≤ qp * τ := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
  have hm' : (m : Rat) ≤ m' := Rat.natCast_le_natCast.2 hm
  have hM : (qp * τ * (2 * D + m) : Rat) ≤ qp * τ * (2 * D + m') := Rat.mul_le_mul_of_nonneg_left (by grind) hx
  have hM0 : (0 : Rat) ≤ qp * τ * (2 * D + m) := by exact_mod_cast Nat.zero_le _
  have hν : (0 : Rat) ≤ ν₀ - 1 := by have := Rat.natCast_le_natCast.2 h₀; push_cast at this; grind
  have hp (n) : (0 : Rat) ≤ 2 ^ n := Rat.le_of_lt (two_pow_pos n)
  have h1 := Rat.mul_le_mul_of_nonneg_right (div_le_div_right' (hp lam) hM) hE
  have h2 := Rat.mul_le_mul_of_nonneg_left hc hx
  have h3 := Rat.mul_le_mul_of_nonneg_right hM hν
  have h4 := pow_mono hM0 hM (ν + 1)
  simp only [bound]
  refine add_le (add_le (div_le_div_right' (hp _) ?_) (div_le_div_right' (hp _) (pow_mono hM0 hM 2)))
    (div_le_div_right' (Rat.mul_nonneg Rat.natCast_nonneg (hp _)) (by grind))
  grind

end Selection.Seeds
