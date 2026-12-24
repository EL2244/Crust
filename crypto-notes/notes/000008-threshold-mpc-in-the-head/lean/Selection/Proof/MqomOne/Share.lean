import Selection.Proof.Search
import Selection.Proof.Mqom.Meaning
import Selection.Proof.MqomOne.Meaning
/-! The search for a counter, with random indices. -/
namespace Selection.MqomOne
open Faest Faest.Enum Ratio Selection.Mqom
open Faest.Prog hiding pure bind
variable {P : Mqom.Params}

def indicesOf (x : BitVec (16 * P.tau)) : Indices P := .ofFn fun e => x.extractLsb' (16 * e) P.ell

theorem reg_indicesOf : Reg (indicesOf (P := P)) := by
  have h : P.ell ≤ 16 := by cases P <;> decide
  refine (Reg.ofFn.comp ((Reg.funMap fun _ => Reg.setWidth h).comp
    (Reg.fst.comp (Reg.chunks P.tau 16 0 (by omega))))).congr fun x => ?_
  refine congrArg Vector.ofFn (funext fun e => ?_)
  ext i hi
  simp [Nat.mul_comm, show i < 16 by omega, ← BitVec.getLsbD_eq_getElem, hi]

theorem avg_long : avg (fun x => ind (¬(mask (indicesOf (P := P) x)).cover ≤ tOpen P)) = 1 - share P := by
  have : share P = avg fun i => ind ((mask (P := P) i).cover ≤ tOpen P) := by
    rw [share, Prog.prob, expect_eq_ex]
    simp only [ex_bind, ex_vec (ex_bits _), ex_pure, ind_bool, decide_eq_true_eq]
  rw [this, reg_indicesOf fun i => ind (¬(mask i).cover ≤ tOpen P)]
  have h : (avg fun i => ind (¬(mask (P := P) i).cover ≤ tOpen P)) + (avg fun i => ind ((mask (P := P) i).cover ≤ tOpen P)) = 1 := by
    rw [← avg_add, avg_congr (g := fun _ => 1) fun i => ?_, avg_const]
    by_cases h : (mask i).cover ≤ tOpen P
    · rw [ind_true h, ind_false (fun h' => h' h), Rat.zero_add]
    · rw [ind_true h, ind_false h, Rat.add_zero]
  grind

theorem derive_before (f : Fns P) {id n m} (hn : n ≤ 2 ^ 32) (h : (ev f (search id n)).all (m ≤ ·.1.toNat)) :
    ∀ j < n, 2 ^ 32 - 1 - j < m → ev f (deriveChallenge id (.ofNat 32 (2 ^ 32 - 1 - j))) = none := by
  induction n with
  | zero => nofun
  | succ n ih =>
    simp only [search, ev_bind] at h
    intro j hj hm
    split at h
    · simp only [ev_pure, Option.all_some, BitVec.toNat_ofNat, decide_eq_true_eq] at h; omega
    · by_cases e : j = n
      · subst e; assumption
      · exact ih (by omega) h j (by omega) hm

theorem allRejected_eq (s k₀ k₁ g₀ g₁ r E) (J : List (BitVec 32)) : allRejected s k₀ k₁ g₀ g₁ r E J =
    (1 - r) ^ (J.filter fun j => (E.enc k₀ (j ++ g₀) ^^^ E.enc k₁ (j ++ g₁)).extractLsb' 0 s = 0).length := by
  induction J with
  | nil => simp [allRejected]
  | cons j J ih =>
    rw [allRejected, ih, rejected, List.filter_cons]
    split
    · next h => rw [ind_false fun h' => h' (of_decide_eq_true h), List.length_cons, Rat.pow_succ]; grind
    · next h => rw [ind_true fun h' => h (decide_eq_true h')]; grind

def withTable {M : Nat} (H : Hashes P) (T : Vector (BitVec (16 * P.tau)) M) : Hashes P
  | .xof6, x => if x.length = 544 then T.getD (ofBits 544 x).toNat 0 else H .xof6 x
  | t, x => H t x

theorem withTable_at {M : Nat} (H : Hashes P) (T : Vector _ M) {x : Bits} (h : x.length = 544) :
    withTable H T .xof6 x = T.getD (ofBits 544 x).toNat 0 := ite_eq_left h

theorem share_nonneg : 0 ≤ share P := expect_nonneg _ fun b => ind_bool b ▸ ind_nonneg _
theorem share_le_one : share P ≤ 1 := expect_le _ fun b => ind_bool b ▸ ind_le_one _

theorem search_long (H : Hashes P) (id : BitVec 256) {M left n : Nat} (hM : ∀ x : BitVec 544, x.toNat < M)
    (hl : left = 2 ^ 32) (hn : n ≤ 2 ^ 32) :
    avg (fun T : Vector _ M => icm fun E =>
      ind ((ev ((cipherIn (withTable H T)).fns E) (search id left)).all (n ≤ ·.1.toNat))) ≤ (1 - share P / 2 ^ P.w) ^ n := by
  have hw : P.w - 1 = 7 ∨ P.w - 1 = 8 ∨ P.w - 1 = 17 := by cases P <;> decide
  let x : BitVec 448 := H .xof5 (toBits id)
  let c₀ (E : Cipher 128 128) (j : BitVec 32) := E.enc (0b10#2 ++ x.extractLsb' 192 126) (j ++ x.extractLsb' 0 96)
  let c₁ (E : Cipher 128 128) (j : BitVec 32) := E.enc (0b11#2 ++ x.extractLsb' 320 126) (j ++ x.extractLsb' 96 96)
  let J := (List.range n).map (BitVec.ofNat 32)
  have hJ : J.Nodup := List.pairwise_map.2 (List.nodup_range.imp_of_mem fun ha hb hn e => by
    have := congrArg BitVec.toNat e
    simp only [List.mem_range, BitVec.toNat_ofNat] at ha hb this; omega)
  have h := allRejected_le (P.w - 1) _ _ (x.extractLsb' 0 96) (x.extractLsb' 96 96) (share_nonneg (P := P)) share_le_one hw
    (keys_differ (x.extractLsb' 192 126) (x.extractLsb' 320 126)) hJ [] nofun
    (by simp only [J, List.length_map, List.length_range, List.length_nil]; omega)
  rw [wt_nil, Rat.one_mul, List.length_map, List.length_range, missRate, show P.w - 1 + 1 = P.w by omega,
    show 1 - share P + share P * (1 - 1 / 2 ^ P.w) = 1 - share P / 2 ^ P.w by grind] at h
  simp only [icm] at h ⊢
  rw [← expect_avg_comm]
  refine Rat.le_trans (expect_mono _ fun E => ?_) h
  rw [ind_true (show E.Holds [] from nofun), Rat.one_mul, allRejected_eq]
  let text (j : BitVec 32) : Bits := toBits id ++ toBits j ++ toBits (c₀ E j) ++ toBits (c₁ E j)
  have len (j) : (text j).length = 544 := by simp [text, toBits]
  have h := Scheme.avg_entries (M := M) 0 (fun x => ¬(mask (indicesOf (P := P) x)).cover ≤ tOpen P)
    (l := (J.filter fun j => (c₀ E j ^^^ c₁ E j).extractLsb' 0 (P.w - 1) = 0).map fun j => (ofBits 544 (text j)).toNat)
    (nodup_map_of_inj (hJ.filter _) fun a b e => by
      have := congrArg toBits (BitVec.eq_of_toNat_eq e)
      rw [toBits_ofBits (len _), toBits_ofBits (len _)] at this
      simp only [text, List.append_assoc] at this
      exact (toBits_append_inj (toBits_append_inj this).2).1)
    fun a ha => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha; exact hM _
  rw [avg_long, List.length_map] at h
  refine Rat.le_trans (avg_mono fun T => ind_mono fun hf a ha => ?_) (le_of_eq' h)
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
  obtain ⟨hj, hp⟩ := List.mem_filter.1 hj
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hj
  rw [List.mem_range] at hm
  have := derive_before _ (by omega) hf (2 ^ 32 - 1 - m) (by omega) (by omega)
  rw [show 2 ^ 32 - 1 - (2 ^ 32 - 1 - m) = m by omega] at this
  generalize BitVec.ofNat 32 m = j at this hp ⊢
  simp only [deriveChallenge, Mqom.deriveChallenge, ev_bind, ev_pure] at this
  rw [ite_eq_left (by exact of_decide_eq_true hp)] at this
  rw [← withTable_at H T (len j)]
  simp only [ev_bind, ev_pure, Mqom.hash, Mqom.enc, cipherIn] at this
  have h' : Option.filter (fun i => decide ((mask i).cover ≤ tOpen P))
    (some (indicesOf (P := P) (withTable H T .xof6 (text j)))) = none := this
  generalize indicesOf (P := P) _ = i at h' ⊢
  simpa [Option.filter] using h'

theorem selWork : SelWork := by
  intro P H R n hn
  rw [randomIndices, bind_eq, expect_bind]
  have hM : ∀ x : BitVec 544, x.toNat < 2 ^ 544 := fun x => x.isLt
  generalize 2 ^ 544 = M at hM ⊢
  rw [expect_eq_ex, ex_vec (ex_bits _)]
  refine Rat.le_trans (avg_mono fun T => ?_) (search_long H R[0] hM rfl hn)
  rw [pure_eq, expect_pure]
  refine icm_mono fun E => ?_
  show ex ((cipherIn (withTable H T)).fns E) _ _ ≤ _
  rw [ex_bind, ex_det ((scheme P).sel_det _), ex_pure, ind_bool]
  exact ind_mono fun h => h

end Selection.MqomOne
