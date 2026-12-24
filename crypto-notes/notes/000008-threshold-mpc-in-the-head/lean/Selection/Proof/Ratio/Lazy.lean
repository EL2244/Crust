import Selection.Spec.Lazy
import Selection.Proof.Ratio.Log
import Selection.Proof.Ratio.Count
/-! Lazy sampling of the cipher. -/
namespace Selection.Ratio
open Faest
open Faest.Prog hiding pure bind
variable {κ n : Nat} {O : Sig} {α : Type}

def free (q : CipherQ κ n) (t : List (Call κ n)) : List (BitVec n) :=
  (blocks n).filter fun a => !t.any (q.excludes · a)

theorem mem_free {q : CipherQ κ n} {t a} : a ∈ free q t ↔ ∀ c ∈ t, q.excludes c a = false := by
  simp [free, mem_blocks]

theorem clashes_cons {c : Call κ n} {t} :
    clashes (c :: t) [] = false ↔ (∀ e ∈ t, ¬c.clash e) ∧ clashes t [] = false := by
  simp [clashes]

theorem answer_known {E : Cipher κ n} (hE : E.Valid) {t} (h : E.Holds t) {q : CipherQ κ n} {a}
    (hq : t.findSome? q.known = some a) : E.answer q = a := by
  obtain ⟨c, hc, ha⟩ := List.exists_of_findSome?_eq_some hq
  have := h c hc
  cases q with
  | enc k x => simp only [CipherQ.known] at ha; split at ha <;> simp only [Cipher.answer] <;> grind
  | dec k y =>
    have := (hE k c.inp).1
    simp only [CipherQ.known] at ha; split at ha <;> simp only [Cipher.answer] <;> grind

theorem answer_free {E : Cipher κ n} (hE : E.Valid) {t} (h : E.Holds t) {q : CipherQ κ n}
    (hq : t.findSome? q.known = none) : E.answer q ∈ free q t := by
  refine mem_free.2 fun c hc => ?_
  have h1 := List.findSome?_eq_none_iff.1 hq c hc
  have h2 := h c hc
  cases q with
  | enc k x =>
    have := (hE k c.inp).1
    have := (hE k x).1
    simp only [CipherQ.known, CipherQ.excludes, Cipher.answer] at *; grind
  | dec k y =>
    have := (hE k y).2
    simp only [CipherQ.known, CipherQ.excludes, Cipher.answer] at *; grind

theorem fresh_of_free {t} {q : CipherQ κ n} (hq : t.findSome? q.known = none) {a} (ha : a ∈ free q t) :
    ∀ e ∈ t, ¬(q.call a).clash e := fun e he => by
  have h1 := List.findSome?_eq_none_iff.1 hq e he
  have h2 := mem_free.1 ha e he
  cases q <;> simp only [CipherQ.known, CipherQ.excludes, CipherQ.call, clash_iff] at * <;> grind

theorem icm_split {t} {q : CipherQ κ n} (hq : t.findSome? q.known = none) (F : BitVec n → Cipher κ n → Rat) :
    icm (fun E => ind (E.Holds t) * F (E.answer q) E) =
      lsum (free q t) fun a => icm fun E => ind (E.Holds (q.call a :: t)) * F a E := by
  unfold icm
  rw [← expect_lsum]
  refine expect_congr_on (all_valid κ n) fun E hE => ?_
  simp only [holds_cons, holds_call hE, ind_and, Rat.mul_assoc]
  rw [lsum_pick (l := free q t) ((nodup_blocks n).filter _) _ fun a => ind (E.Holds t) * F a E]
  by_cases h : E.Holds t
  · rw [ind_true (answer_free hE h hq), Rat.one_mul]
  · simp [ind_false h]

theorem wt_split {t} {q : CipherQ κ n} (hq : t.findSome? q.known = none) :
    wt t = lsum (free q t) fun a => wt (q.call a :: t) := by
  simpa only [Rat.mul_one, wt] using icm_split hq fun _ _ => 1

theorem wt_cons {c : Call κ n} {t} (h : ∀ e ∈ t, ¬c.clash e) :
    wt t = (free (.enc c.key 0) t).length * wt (c :: t) := by
  have hq : t.findSome? (CipherQ.enc c.key c.inp).known = none := List.findSome?_eq_none_iff.2 fun e he => by
    have := h e he
    simp only [CipherQ.known, clash_iff] at *; grind
  rw [wt_split hq, ← lsum_const]
  refine lsum_congr fun a ha => wt_swap (y' := c.out) fun e he hk => ?_
  have := h e he
  have := mem_free.1 ha e he
  simp only [CipherQ.excludes, clash_iff] at *; grind

theorem mul_cancel {a b c : Rat} (h : 0 < a) (e : a * b = a * c) : b = c := by
  have := congrArg (a⁻¹ * ·) e
  simpa only [← Rat.mul_assoc, Rat.inv_mul_cancel a (by grind), Rat.one_mul] using this

theorem wt_free {t} {q : CipherQ κ n} (hq : t.findSome? q.known = none) {a} (ha : a ∈ free q t) :
    wt t = (free q t).length * wt (q.call a :: t) := by
  rw [wt_split hq, ← lsum_const]
  refine lsum_congr fun b hb => ?_
  have h1 := wt_cons (fresh_of_free hq ha)
  have h2 := wt_cons (fresh_of_free hq hb)
  have hk : (q.call b).key = (q.call a).key := by cases q <;> rfl
  have hm : (q.call a).out ∈ free (.enc (q.call a).key 0) t := mem_free.2 fun e he => by
    have := fresh_of_free hq ha e he
    simp only [CipherQ.excludes, clash_iff] at *; grind
  have hp : (0 : Rat) < (free (.enc (q.call a).key 0) t).length := Rat.natCast_pos.2 (List.length_pos_of_mem hm)
  rw [hk] at h2
  exact mul_cancel hp (h2.symm.trans h1)

theorem wt_nil : wt ([] : List (Call κ n)) = 1 := by
  simp [wt, icm, Cipher.Holds, ind_true]

theorem wt_pos {t : List (Call κ n)} (h : clashes t [] = false) : 0 < wt t := by
  have h1 := wt_fresh_list h
  rw [wt_nil, List.append_nil] at h1
  have h2 := wt_nonneg t
  have : wt t ≠ 0 := fun e => by rw [e] at h1; simp at h1; exact absurd h1 (by decide)
  grind

theorem expect_pick (l : List α) (d : α) (hl : 0 < l.length) (g : α → Rat) :
    l.length * avg (fun i : Fin (l.length - 1 + 1) => g (l.getD i d)) = lsum l g := by
  have e : l.length - 1 + 1 = l.length := by omega
  rw [e, avg, card_fin]
  have : lsum (List.finRange l.length) (fun i => g (l.getD i d)) = lsum l g := by
    rw [← lsum_map (List.finRange l.length) (fun i : Fin l.length => l.getD i d) g]
    congr 1
    apply List.ext_getElem <;> simp
  have hp : (0 : Rat) < l.length := Rat.natCast_pos.2 hl
  rw [← this]
  show _ * (lsum (List.finRange _) _ / _) = _
  grind

theorem lazyCall_known {q : CipherQ κ n} {t a} (h : t.findSome? q.known = some a) : lazyCall q t = .pure (a, t) := by
  simp only [lazyCall, h, pure_eq]

theorem lazyCall_fresh {q : CipherQ κ n} {t} (h : t.findSome? q.known = none) : lazyCall q t =
    .unif ((free q t).length - 1) fun i => .pure ((free q t).getD i 0, q.call ((free q t).getD i 0) :: t) := by
  simp only [lazyCall, h, pure_eq]; rfl

theorem lazy_eq (C : CipherIn O κ n) (g : α → Rat) (p : Prog O α) (t : List (Call κ n)) :
    icm (fun E => ind (E.Holds t) * (withFns (C.fns E) p).expect g) = wt t * (C.lazily p t).expect g := by
  simp only [CipherIn.lazily, bind_eq, pure_eq, expect_bind, expect_pure]
  induction p generalizing t with
  | pure a => simp [wt, icm, expect_mul_right]
  | unif m k ih => simp only [simulate_unif, withFns_unif, expect_unif, ← avg_mul_left, ← ih, icm, expect_avg_comm]
  | query q k ih =>
    simp only [simulate_query, withFns_query, expect_bind]
    cases hq : C.asks q with
    | none =>
      have e (E) : C.fns E q = C.fns (.const 0) q := C.fns_congr _ _ _ (by simp [hq])
      simp only [e, expect_pure, ih]
    | some c =>
      have e (E) : C.fns E q = C.fns (.const (E.answer c)) q :=
        C.fns_congr _ _ _ (by cases c <;> simp [hq, Cipher.answer, Cipher.const])
      simp only [expect_bind, expect_pure]
      cases hk : t.findSome? c.known with
      | some a =>
        simp only [lazyCall_known hk, expect_pure, ← ih]
        refine expect_congr_on (all_valid κ n) fun E hE => ?_
        by_cases h : E.Holds t
        · rw [e E, answer_known hE h hk]
        · simp [ind_false h]
      | none =>
        have := icm_split hk fun a E => (withFns (C.fns E) (k (C.fns (.const a) q))).expect g
        simp only [← e, ih] at this
        rw [this]
        simp only [lazyCall_fresh hk, expect_unif, expect_pure]
        cases hf : free c t with
        | nil => rw [wt_split hk, hf]; simp
        | cons a l =>
          have ha : a ∈ free c t := by simp [hf]
          rw [← hf, wt_free hk ha, Rat.mul_comm _ (wt _), Rat.mul_assoc]
          refine Eq.trans ?_ (congrArg _ (expect_pick (free c t) 0 (List.length_pos_of_mem ha) fun b =>
            (simulate _ (k (C.fns (.const b) q)) (c.call b :: t)).expect fun r => g r.1).symm)
          rw [← lsum_mul_left]
          refine lsum_congr fun b hb => ?_
          have hp : (0 : Rat) < (free c t).length := Rat.natCast_pos.2 (List.length_pos_of_mem ha)
          rw [mul_cancel hp ((wt_free hk hb).symm.trans (wt_free hk ha))]

theorem lazySampling : LazySampling := fun O κ n C α p g t h => by
  refine ⟨wt_pos h, Eq.trans ?_ (lazy_eq C g p t)⟩
  congr 1; funext E
  unfold ind; split <;> simp

/-- Pairs of calls with one key. -/
def pairs : List (Call κ n) → Nat
  | [] => 0
  | c :: t => t.countP (·.key = c.key) + pairs t

theorem length_free (k : BitVec κ) (t : List (Call κ n)) :
    2 ^ n ≤ (free (.enc k 0) t).length + t.countP (·.key = k) := by
  have := (nodup_blocks n).length_le_of_subset (l₂ := free (.enc k 0) t ++ (t.filter (·.key = k)).map (·.out))
    fun a _ => by
      simp only [List.mem_append, mem_free, CipherQ.excludes, List.mem_map, List.mem_filter]
      grind
  simpa [List.countP_eq_length_filter] using this

theorem wt_le {t : List (Call κ n)} (h : clashes t [] = false) :
    (1 - pairs t / 2 ^ n) * (wt t * (2 ^ n) ^ t.length) ≤ 1 := by
  induction t with
  | nil => simp [pairs, wt_nil, Rat.div_def]; grind
  | cons c t ih =>
    have ⟨h1, h2⟩ := clashes_cons.1 h
    have ih := ih h2
    have hN := two_pow_pos n
    have hF : (2 : Rat) ^ n ≤ (free (.enc c.key 0) t).length + (t.countP (·.key = c.key) : Nat) := by
      exact_mod_cast length_free c.key t
    rw [wt_cons h1] at ih
    rw [pairs, List.length_cons, Rat.pow_succ, Rat.natCast_add]
    have hX : 0 ≤ wt (c :: t) * (2 ^ n) ^ t.length := Rat.mul_nonneg (wt_nonneg _) (Rat.le_of_lt (Rat.pow_pos hN))
    have hp : (0 : Rat) ≤ pairs t / 2 ^ n := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.2 hN))
    have hc : (0 : Rat) ≤ (t.countP (·.key = c.key) : Nat) := Rat.natCast_nonneg
    generalize ((free (.enc c.key 0) t).length : Rat) = F at *
    generalize ((t.countP (·.key = c.key) : Nat) : Rat) = x at *
    have e : (1 - (x + pairs t) / 2 ^ n) * 2 ^ n = (1 - pairs t / 2 ^ n) * 2 ^ n - x := by grind
    generalize (pairs t : Rat) / 2 ^ n = r at *
    have hr := Rat.mul_nonneg hp hc
    rw [← Rat.mul_assoc (wt _), Rat.mul_comm _ (2 ^ n), ← Rat.mul_assoc, e]
    rw [Rat.mul_assoc F, ← Rat.mul_assoc] at ih
    by_cases h3 : r ≤ 1
    · have := Rat.mul_le_mul_of_nonneg_left hF (show 0 ≤ 1 - r by grind)
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (by grind) hX) ih
    · have := Rat.mul_pos (show 0 < r - 1 by grind) hN
      have := Rat.mul_le_mul_of_nonneg_right (show (1 - r) * 2 ^ n - x ≤ 0 by grind) hX
      grind

theorem pairs_append {a b : List (Call κ n)} (h : ∀ c ∈ a, ∀ e ∈ b, e.key ≠ c.key) :
    pairs (a ++ b) = pairs a + pairs b := by
  induction a with
  | nil => simp [pairs]
  | cons c a ih =>
    have : b.countP (·.key = c.key) = 0 := List.countP_eq_zero.2 fun e he => by simpa using h c (by simp) e he
    simp only [List.cons_append, pairs, List.countP_append, this, ih fun c hc => h c (by simp [hc])]; omega

theorem pairs_le (a : List (Call κ n)) : pairs a ≤ choose a.length 2 := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons c a ih =>
    have h1 (m : Nat) : choose m 1 = m := by induction m <;> simp [choose, *]; omega
    have := List.countP_le_length (p := fun e : Call κ n => decide (e.key = c.key)) (l := a)
    simp only [pairs, List.length_cons, choose.eq_3, h1, Nat.reduceAdd]; omega

theorem pairs_flatMap {ι : Type} (key : ι → BitVec κ) (f : ι → List (Call κ n)) (len : Nat)
    (hk : ∀ i, ∀ c ∈ f i, c.key = key i) (hl : ∀ i, (f i).length = len) {l : List ι} (hn : (l.map key).Nodup) :
    pairs (l.flatMap f) ≤ l.length * choose len 2 := by
  induction l with
  | nil => simp [pairs]
  | cons i l ih =>
    have ⟨h1, h2⟩ := List.nodup_cons.1 hn
    rw [List.flatMap_cons, pairs_append, List.length_cons, Nat.succ_mul]
    · have := pairs_le (f i); have := ih h2; rw [hl] at *; omega
    · intro c hc e he
      obtain ⟨j, hj, he⟩ := List.mem_flatMap.1 he
      rw [hk i c hc, hk j e he]
      exact fun e => h1 (List.mem_map.2 ⟨j, hj, e⟩)

variable {m len : Nat} {keys : Vector (BitVec κ) m}

theorem holds_streamCalls {E : Cipher κ n} {s : Streams n m len} :
    E.Holds (streamCalls keys s) ↔ E.streams keys len = s := by
  simp only [Cipher.Holds, streamCalls, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, Cipher.streams]
  constructor
  · intro h
    ext j hj b hb : 2
    simpa using h _ ⟨⟨j, hj⟩, ⟨b, hb⟩, rfl⟩
  · rintro rfl _ ⟨j, b, rfl⟩
    simp

theorem map_keys : (List.finRange m).map (keys[·]) = keys.toList := by
  apply List.ext_getElem <;> simp

theorem streams_fresh (hl : len ≤ 2 ^ n) (hk : keys.toList.Nodup) {E : Cipher κ n} (hE : E.Valid) :
    clashes (streamCalls keys (E.streams keys len)) [] = false := by
  rw [← Bool.not_eq_true, clashes_nil_iff, Classical.not_not, streamCalls, List.pairwise_flatMap]
  constructor
  · intro j _
    refine List.pairwise_map.2 ((List.nodup_finRange len).imp fun {a b} hab => ?_)
    have h1 : BitVec.ofNat n a ≠ BitVec.ofNat n b := fun e => hab (Fin.ext (by
      have := congrArg BitVec.toNat e
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this))
    have h2 := (hE keys[j] (.ofNat n a)).1
    have h3 := (hE keys[j] (.ofNat n b)).1
    simp only [clash_iff, Cipher.streams, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn] at *
    grind
  · rw [← map_keys, List.Nodup, List.pairwise_map] at hk
    refine hk.imp fun {i j} hij x hx y hy => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
    exact fun h => hij (clash_iff.1 h).1

theorem uniformStreams : UniformStreams := by
  intro O κ n C m len hl keys rest hk
  let G (s : Streams n m len) : Rat :=
    if clashes (streamCalls keys s) [] then 0 else (C.lazily (rest s) (streamCalls keys s)).expect fun b => ind (b = true)
  have h1 : icm (fun E => (withFns (C.fns E) (rest (E.streams keys len))).prob) =
      lsum Enum.elems fun s => wt (streamCalls keys s) * G s := by
    have this : ∀ s, wt (streamCalls keys s) * G s = icm fun E => ind (E.streams keys len = s) *
        (withFns (C.fns E) (rest s)).expect fun b => ind (b = true) := by
      intro s
      simp only [G]
      split
      · rename_i hc
        rw [Rat.mul_zero, ← expect_const (idealCipher κ n) 0]
        refine expect_congr_on (all_valid κ n) fun E hE => ?_
        rw [ind_false, Rat.zero_mul]
        rintro rfl
        simp [streams_fresh hl hk hE] at hc
      · simp only [← lazy_eq, holds_streamCalls]
    simp only [this, icm, ← expect_lsum, prob_eq]
    congr 1; funext E
    rw [lsum_pick Enum.nodup _ fun s => (withFns (C.fns E) (rest s)).expect fun b => ind (b = true),
      ind_true (Enum.complete _), Rat.one_mul]
  rw [h1, prob_eq, bind_eq, expect_bind, ((isUnif_bits n).vec len).vec m, avg, ← lsum_mul_left, ← lsum_div]
  refine lsum_mono fun s _ => ?_
  simp only [G]
  split
  · simp [ind_false, Rat.div_def]
  · rename_i hc
    have h2 := wt_le (t := streamCalls keys s) (by simpa using hc)
    have h3 : (streamCalls keys s).length = len * m := by
      simp [streamCalls, List.length_flatMap, Nat.mul_comm, List.map_const']
    have h4 : (pairs (streamCalls keys s) : Rat) ≤ m * choose len 2 := by
      have := pairs_flatMap (n := n) (keys[·]) (fun j : Fin m => (List.finRange len).map fun b : Fin len =>
        ⟨keys[j], .ofNat n b, s[j][b]⟩) len (by simp) (by simp) (l := List.finRange m) (map_keys ▸ hk)
      rw [List.length_finRange] at this
      exact_mod_cast this
    have h5 : (card (Streams n m len) : Rat) = (2 ^ n) ^ (len * m) := by
      rw [card_vector, card_vector, card_bitVec, ← Nat.pow_mul]; push_cast; rfl
    have hN := two_pow_pos n
    have hX : (0 : Rat) < (2 ^ n) ^ (len * m) := Rat.pow_pos hN
    have h6 := div_le_div_right' (Rat.le_of_lt hN) h4
    have h7 := Rat.mul_le_mul_of_nonneg_right (show 1 - m * choose len 2 / 2 ^ n ≤
      1 - (pairs (streamCalls keys s) : Rat) / 2 ^ n by grind) (wt_nonneg (streamCalls keys s))
    rw [h3, ← Rat.mul_assoc] at h2
    have h8 := div_le_div_right' (Rat.le_of_lt hX) h2
    rw [Rat.div_def, Rat.div_def 1, Rat.one_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one] at h8
    rw [h5, ← Rat.mul_assoc, Rat.div_def (expect _ _), Rat.mul_comm _ (_⁻¹)]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h7 h8) (expect_nonneg _ fun _ => ind_nonneg _)

end Selection.Ratio
