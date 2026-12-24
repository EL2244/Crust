import Standards.Fips203.Lemmas
import Refine.MoulinMajorityFull.RelayCost.Statement
import Refine.MoulinMajorityFull.Proof.KeyShareBytes
import MoulinMajority.Proof.AlgFit
import MoulinMajority.Proof.BytePack
/-! # The procedures give the values and the verdicts of the relay's tests -/
open MoulinMajority MoulinMajority.Approvals MoulinMajority.Byte
namespace Refine.MoulinMajorityFull.Plain
open Finset Common Polynomial
variable {G : Setup} {ι : Type}

theorem cutParts_encode : ∀ (l : List Bytes) (n : ℕ), l.length ≤ n → (encode l).length < 2 ^ 2037 → cutParts n (encode l) = l
  | [], n, _, _ => by cases n <;> rfl
  | p :: l, n + 1, h, e => by
    have hp : p.length < 2 ^ 2037 := (length_lt_of_mem (List.mem_cons_self ..)).trans_lt e
    have hl : (encode l).length < 2 ^ 2037 := lt_of_le_of_lt (by rw [encode_cons]; simp; omega) e
    have b : (Fin.ofNat 256 (lenBytes p.length) : ℕ) = (le (lenBytes p.length) (8 * p.length)).reverse.length := by
      simp [Nat.mod_eq_of_lt (lenBytes_lt hp)]
    rw [encode_cons, List.cons_append, List.cons_append, List.append_assoc, cutParts, b, List.take_left, List.drop_left, List.reverse_reverse,
      integer_le, Nat.mod_eq_of_lt (lt_lenBytes _), Nat.mul_div_cancel_left _ (by decide), List.take_left, List.drop_left,
      cutParts_encode l n (by simpa using h) hl]
theorem length_le : ∀ l : List Bytes, l.length ≤ (encode l).length
  | [] => le_rfl
  | p :: l => by have := length_le l; rw [encode_cons]; simp; omega
theorem parse_encode {l : List Bytes} (h : (encode l).length < 2 ^ 2037) : parse (encode l) = some l := by
  simp only [parse, cutParts_encode l _ (length_le l) h, if_true]
theorem decode_eq {d : Bytes} (h : d.length < 2 ^ 2037) : decodeParts d = parse d := by
  by_cases e : ∃ l, encode l = d
  · obtain ⟨l, rfl⟩ := e; rw [decode_encode l h, parse_encode h]
  · rw [decodeParts, dif_neg e, parse, if_neg fun c => e ⟨_, c⟩]
theorem short {n : ℕ} (h : n < 2 ^ 60) : n < 2 ^ 2037 := h.trans_le (@Nat.pow_le_pow_right 2 (by decide) 60 2037 (by decide))
theorem report_eq (y : Bytes) : reportIn y = readReport y := by
  refine Option.ext fun r => reportIn_eq_some.trans ⟨fun ⟨h, e⟩ => ?_, fun h => ?_⟩
  · subst e
    have t : (fun i : Fin (6 * 256) => (unpack [(true, 1536)] (packT r.t) i).2) = r.t := funext fun i => by
      have : i.val < 1536 := i.2
      rw [packT, unpack_pack]; simp [cut, Form.span, span, ofQ, Moulin.Engine.nth, this]
    have u : (fun i : Fin 32 => (List.ofFn r.rho).getD i 0) = r.rho := funext fun i => by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]
    rw [readReport, report_write, parse_encode (l := reportParts r) (short ((report_length h).trans_lt (by norm_num)))]
    simp only [reportParts]
    rw [t, u]; exact if_pos ⟨h, rfl⟩
  · unfold readReport at h
    split at h
    · dsimp only at h
      split_ifs at h with c
      cases h; exact c
    · cases h
theorem keys_iff {k : Kit G} {test : Bytes → Bool} (h : ∀ b, test b ↔ k.K.key b) (d : Bytes) : KeysOk k d ↔ keysOk test d := by
  simp only [KeysOk, keysOk, Bool.and_eq_true, decide_eq_true_eq, List.all_map, List.all_eq_true, List.mem_range, Function.comp, h]
  exact and_congr_left' ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

section
variable [DecidableEq ι] {x : ι → ℕ} {L : List ι} {f : ℕ} {y : ι → Row}
theorem step_coeff (u w : Twin) {p : List Twin} {Q : Twin[X]} (h : ∀ c, p.getD c 0 = Q.coeff c) (c : ℕ) :
    (List.zipWith (fun a v => (a - u * v) * w) (0 :: p) (p ++ [0])).getD c 0 = (C w * ((X - C u) * Q)).coeff c := by
  have a : (0 :: p).getD c 0 = (X * Q).coeff c := by cases c <;> simp [← h]
  have b : (p ++ [0]).getD c 0 = Q.coeff c := by
    rw [← h]; simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split
    · rfl
    · rw [List.getElem?_eq_none (by omega : p.length ≤ c)]; cases c - p.length <;> rfl
  rw [coeff_C_mul, sub_mul, coeff_sub, coeff_C_mul, ← a, ← b, mul_comm]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  by_cases l : c < p.length + 1
  · rw [List.getElem?_eq_getElem (by simpa using l), List.getElem?_eq_getElem (by simpa using l)]; rfl
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]; simp
theorem basis_eval (nd : L.Nodup) (l : L.length ≤ f + 1) {a : ι} (ha : a ∈ L) (e : ℕ) :
    ∑ c ∈ range (f + 1), (e : Twin) ^ c * (basis x L a).getD c 0 = MoulinMajority.weight x L.toFinset a e := by
  let Q (M : List ι) : Twin[X] := (M.map fun b => C ((x a : Twin) - x b)⁻¹ * (X - C (x b : Twin))).prod
  have key (M : List ι) : (∀ c, (M.foldr (fun b p => List.zipWith (fun u v => (u - x b * v) * ((x a : Twin) - x b)⁻¹) (0 :: p) (p ++ [0]))
      [1]).getD c 0 = (Q M).coeff c) ∧ (Q M).natDegree ≤ M.length := by
    induction M with
    | nil => exact ⟨fun c => by rcases c with _ | c <;> simp [Q, coeff_one], by simp [Q]⟩
    | cons b M ih =>
      refine ⟨fun c => (step_coeff _ _ ih.1 c).trans (by simp only [Q, List.map_cons, List.prod_cons, mul_assoc]), ?_⟩
      have := natDegree_X_sub_C_le (x b : Twin)
      have := natDegree_C_mul_le ((x a : Twin) - x b)⁻¹ (X - C (x b : Twin))
      have := ih.2
      exact (natDegree_mul_le (q := Q M)).trans (by rw [List.length_cons]; dsimp only; omega)
  obtain ⟨k₁, k₂⟩ := key (L.erase a)
  have := List.length_erase_of_mem ha; have := List.length_pos_of_mem ha
  have e₁ : (Q (L.erase a)).eval (e : Twin) = MoulinMajority.weight x L.toFinset a e := by
    simp only [Q, eval_list_prod, List.map_map, MoulinMajority.weight]
    rw [← List.prod_toFinset _ (nd.erase a)]
    refine prod_congr (by ext b; simp [nd.mem_erase_iff]) fun b _ => by simp [mul_comm]
  rw [← e₁, eval_eq_sum_range' (n := f + 1) (by omega)]
  exact sum_congr rfl fun c _ => by rw [basis, k₁, mul_comm]
theorem basis_length (a : ι) : (basis x L a).length = (L.erase a).length + 1 := by
  unfold basis; induction L.erase a with
  | nil => rfl
  | cons b M ih => simp [ih]
theorem horner (e : Twin) : ∀ (p : List Twin) (m : ℕ), p.length ≤ m → p.foldr (fun c s => c + e * s) 0 = ∑ c ∈ range m, e ^ c * p.getD c 0
  | [], _, _ => by simp
  | c :: p, m + 1, h => by
    rw [List.foldr_cons, horner e p m (by simpa using h), sum_range_succ', mul_sum, add_comm]
    exact congrArg₂ _ (sum_congr rfl fun i _ => by rw [pow_succ', mul_assoc]; rfl) (by simp)
theorem curve_coefficient (nd : L.Nodup) (l : L.length ≤ f + 1) (e : ℕ) :
    curve f (coefficient (bases x L y)) e = MoulinMajority.through x L.toFinset (fun a => (y a).at) e := funext fun i => by
  simp only [curve, MoulinMajority.through, coefficient, bases, List.map_map, Function.comp_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ← List.sum_toFinset _ nd, mul_sum, ← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun a ha => by rw [← sum_mul, basis_eval nd l (List.mem_toFinset.1 ha)]
theorem le_foldr {a : ℕ} : ∀ {l : List ℕ}, a ∈ l → a ≤ l.foldr max 0
  | b :: l, h => (List.mem_cons.1 h).elim (fun e => e ▸ le_max_left _ _) fun m => (le_foldr m).trans (le_max_right _ _)
theorem at_far {r : Row} {i : ℕ} (h : max r.1.size r.2.size ≤ i) : r.at i = 0 := by
  simp [Row.at, Array.getD, show ¬ i < r.1.size by omega, show ¬ i < r.2.size by omega]
variable (nd : L.Nodup) (hx : Set.InjOn x L.toFinset) (h128 : ∀ a ∈ L.toFinset, x a ≤ 128)
include nd hx h128
theorem fits_iff : fits x L f y ↔ ∀ a ∈ L.toFinset, (y a).at = curve f (coefficient (bases x (L.take (f + 1)) y)) (x a) := by
  have sub : (L.take (f + 1)).toFinset ⊆ L.toFinset := fun a e => List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 e))
  have nd' := nd.sublist (List.take_sublist (f + 1) L)
  have w (a i) : (((bases x (L.take (f + 1)) y).map fun p => (p.1.foldr (fun c s => c + (x a : Twin) * s) 0, p.2)).map fun p => p.1 * p.2.at i).sum =
      curve f (coefficient (bases x (L.take (f + 1)) y)) (x a) i := by
    rw [curve_coefficient nd' (List.length_take_le ..)]
    simp only [bases, List.map_map, Function.comp_def, ← List.sum_toFinset _ nd', MoulinMajority.through, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun b hb => ?_
    have m := List.mem_toFinset.1 hb
    have := List.length_erase_of_mem m; have := List.length_pos_of_mem m; have := List.length_take_le (f + 1) L
    rw [horner _ _ (f + 1) (by rw [basis_length]; omega), basis_eval nd' (List.length_take_le ..) m]
  simp only [fits, List.all_eq_true, List.mem_range, decide_eq_true_eq, w]
  refine ⟨fun g a ha => ?_, fun g a ha i _ => congrFun (g a (List.mem_toFinset.2 (List.mem_of_mem_drop ha))) i⟩
  rcases List.mem_append.1 ((List.take_append_drop (f + 1) L).symm ▸ List.mem_toFinset.1 ha) with e | e
  · rw [curve_coefficient nd' (List.length_take_le ..),
      through_at (hx.mono (coe_subset.2 sub)) (fun a e => h128 a (sub e)) _ (List.mem_toFinset.2 e)]
  · refine funext fun i => (lt_or_ge i _).elim (g a e i) fun l => ?_
    have far (s) (hs : s ∈ y a :: (bases x (L.take (f + 1)) y).map (·.2)) : Row.at s i = 0 :=
      at_far ((le_foldr (List.mem_map_of_mem hs)).trans l)
    rw [far _ List.mem_cons_self, ← w]
    refine (List.sum_eq_zero fun z hz => ?_).symm
    simp only [List.map_map, List.mem_map, Function.comp] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    rw [far _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hp)), mul_zero]
theorem fit_iff : (fit x L.toFinset f fun a => (y a).at).isSome ↔ fits x L f y := by
  rw [fit_isSome, fits_iff nd hx h128]
  refine ⟨fun ⟨c, g⟩ a ha => ?_, fun g => ⟨_, g⟩⟩
  have sub : (L.take (f + 1)).toFinset ⊆ L.toFinset := fun a e => List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 e))
  have nd' := nd.sublist (List.take_sublist (f + 1) L)
  rw [curve_coefficient nd' (List.length_take_le ..)]
  by_cases l : f + 1 ≤ L.length
  · rw [g a ha, ← through_curve (hx.mono (coe_subset.2 sub)) (fun a e => h128 a (sub e))
      (by rw [List.toFinset_card_of_nodup nd', List.length_take]; omega) c]
    exact sum_congr rfl fun b hb => congrArg _ (g b (sub hb)).symm
  · rw [List.take_of_length_le (by omega), through_at hx h128 _ ha]
end

theorem getD_front {K : Type} [Zero K] (n : ℕ) (g : ℕ → K) (r : Array K) (i : ℕ) :
    ((Array.range n).map g ++ r).getD i 0 = if i < n then g i else r.getD (i - n) 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.size_map, Array.size_range]
  split <;> simp [*]
theorem unpacked_at : ∀ (f : Form) (d : Bytes), (unpacked f d).at = unpack f d
  | [], _ => funext fun _ => by simp [unpacked, Row.at, unpack]
  | (b, c) :: f, d => funext fun i => by
    have ih := unpacked_at f (d.drop (Form.size [(b, c)]))
    rw [unpack, ← ih]
    cases b <;> simp [unpacked, Row.at, cat, span, Array.map_map, Function.comp_def, -Array.getD_eq_getD_getElem?, getD_front,
      Nat.shiftRight_eq_div_pow]
theorem listed_at (t : Task G) (c : Cut G) (j) : (listed t c j).at = (c.listed j).elim 0 fun y => unpack (y.1.entry t j) y.2 := by
  unfold listed; cases c.listed j
  exacts [funext fun _ => by simp [Row.at], unpacked_at ..]
theorem packed_eq : ∀ (f : Form) (v : Vals), packed f v = pack f v
  | [], _ => rfl
  | z :: l, v => by simp only [packed, pack, le, packed_eq l, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, pow_mul 2 8, Nat.reducePow]
theorem cut_eq : cutForms = cutBy := by
  funext l d
  simp only [cutForms, cutBy, canonical, unpacked_at, packed_eq, decide_eq_true_eq]
theorem zip_some {α β : Type} (g : α → β) : ∀ S : List α, (S.map some ++ [none]).zip (S.map g) = S.map fun i => (some i, g i)
  | [] => rfl
  | _ :: S => congrArg _ (zip_some g S)
theorem cut_echo {l : Link G} {e : String × Form} (h : l.fields = [.echo e.1 l.task.partyList l.task.partyList e.2]) (common private') :
    l.cut common private' = cutEcho l.task l.party e common private' := by
  simp only [Link.cut, cutEcho, cut_eq, h, List.flatMap_cons, List.flatMap_nil, List.append_nil, Field.senders, Field.common, Field.entry, ite_self,
    zip_some, List.map_map, Function.comp_def, Field.sources, Field.targets, Field.pieceAt, Field.piece, Bool.false_eq_true, if_false]
  convert rfl <;> exact decide_eq_decide.2 (by convert Iff.rfl)
theorem echo_at {t : Task G} {j n attempts live common private' e} (h : e ∈ echoAt t n attempts live) :
    (probe t j n attempts live).cut common private' = cutEcho t j e common private' := by
  unfold echoAt at h
  split at h <;> cases h <;> exact cut_echo (l := probe _ j _ _ live) rfl ..
theorem fit_listed (ok : G.Ok) {t : Task G} (ht : t.parties ⊆ G.members t.committee) (c : Cut G) :
    let y (j) := (c.listed j).elim 0 fun y => unpack (y.1.entry t j) y.2
    ((fit G.point t.parties t.f y).isSome ↔ fits G.point t.partyList t.f (listed t c)) ∧ ∀ v ∈ fit G.point t.parties t.f y,
      t.f + 1 ≤ #t.parties → ∀ e ≤ t.f, v e = coefficient (bases G.point (t.partyList.take (t.f + 1)) (listed t c)) e := by
  have e : t.partyList.toFinset = t.parties := sort_toFinset ..
  have hx : Set.InjOn G.point t.parties := (ok.2 _).1.injOn.mono (coe_subset.2 ht)
  have a := fit_iff (L := t.partyList) (f := t.f) (y := listed t c) (sort_nodup ..) (e ▸ hx) fun a _ => (ok.1 a).2
  have b := fits_iff (L := t.partyList) (f := t.f) (y := listed t c) (sort_nodup ..) (e ▸ hx) fun a _ => (ok.1 a).2
  simp only [e, listed_at] at a b
  exact ⟨a, fun v hv l => fit_unique hx (fun a _ => (ok.1 a).2) l hv (b.1 (a.1 (Option.isSome_of_mem hv)))⟩

variable {k : Kit G} {N : ℕ} {s : St G} {h : Party G} {d : Bytes}
theorem leads_iff {q} (e : decodeParts d = some q) : s.Leads k d h ↔ leads k s h q := by
  simp only [St.Leads, St.Lists, e, Option.mem_def, Option.some.injEq, exists_eq_left', leads, Option.any_eq_true, decide_eq_true_eq,
    List.find?_eq_some_iff_getElem, List.length_finRange, List.getElem_finRange, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨j, a, b, c, m⟩
    exact ⟨j, ⟨⟨b, c⟩, j, j.2, rfl, fun i l u => absurd (m _ u.2 u.1) (not_le.2 l)⟩, a⟩
  · rintro ⟨j, ⟨u, i, l, rfl, m⟩, a⟩
    exact ⟨_, a, u.1, u.2, fun j' c b => not_lt.1 fun t => m j' t ⟨b, c⟩⟩
theorem passes_iff (p : Proc G) (c : Public) : s.Passes k N h p c ↔ passes k N s h p c := by
  simp only [St.Passes, passes, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine and_congr_right' (and_congr_right fun len => and_congr_right' (and_congr_right' (and_congr_right' ?_)))
  cases c
  case start d | join d =>
    dsimp only
    rw [← decode_eq (short (len d (List.mem_singleton_self d)))]
    rcases e : decodeParts d with _ | q
    · simp [St.Admits, e]
    · simp [St.Admits, St.Caps, St.Holds, St.Stored, taskKind, e, leads_iff e, admits, and_assoc]
      intro _ _ _; simp only [imp_iff_not_or, not_or, Bool.not_eq_true]
  all_goals simp [St.Admits, St.Caps]
open Standards.Fips203 in
theorem keyCheck_form (b : Bytes) : keyCheck b = (b.length = 1568 && (List.range 512).all fun i =>
    let z := integer ((b.drop (3 * i)).take 3); z % 4096 < 3329 && z / 4096 < 3329) := by
  by_cases hl : b.length = 1568
  swap
  · simp [keyCheck, EncapsulationKeyCheck, hl, show ¬ b.length = 384 * @k ML_KEM_1024 + 32 from hl]
  let ek : 𝔹 (384 * 4 + 32) := ⟨(b.map (BitVec.ofFin (w := 8))).toArray, by simp [hl]⟩
  have bit (i t : ℕ) (hi : i < 512) (ht : t < 24) :
      (integer ((b.drop (3 * i)).take 3)).testBit t = (b[3 * i + t / 8]'(by omega)).val.testBit (t % 8) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    simp only [List.take_succ_cons, List.take_zero, integer, List.foldr_cons, List.foldr_nil, Nat.add_comm (Fin.val _),
      show 256 = 2 ^ 8 from rfl, Nat.testBit_two_pow_mul_add _ (Fin.isLt _)]
    interval_cases t <;> rfl
  have s (j : Fin 4) (h) (i : Fin 256) : Standards.Fips203.segment 12 (Standards.slice ek (384 * j) (384 * (j + 1)) h) i =
      integer ((b.drop (3 * (128 * j.val + i.val / 2))).take 3) / 2 ^ (12 * (i.val % 2)) % 2 ^ 12 := Nat.eq_of_testBit_eq fun t => by
    rw [Standards.Fips203.segment, testBit_sum, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    split
    next c =>
      rw [bit _ _ (by omega) (by omega), getElem_BytesToBits]
      simp only [Standards.slice, Vector.getElem_ofFn, ek, Vector.getElem_mk, List.getElem_toArray, List.getElem_map, c,
        decide_true, Bool.true_and, show (i.val * 12 + t) % 8 = (t + 12 * (i.val % 2)) % 8 by omega,
        show 384 * j.val + (i.val * 12 + t) / 8 = 3 * (128 * j.val + i.val / 2) + (t + 12 * (i.val % 2)) / 8 by omega]
      rfl
    next c => simp [c]
  have top (i : ℕ) (hi : i < 512) : integer ((b.drop (3 * i)).take 3) < 2 ^ 24 := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    simp only [List.take_succ_cons, List.take_zero, integer, List.foldr_cons, List.foldr_nil]; omega
  rw [Bool.eq_iff_iff, keyCheck, Option.isSome_iff_exists]
  simp only [hl, decide_true, Bool.true_and, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨e, h⟩ i hi => ?_, fun h => ⟨ek, (@EncapsulationKeyCheck_eq_some ML_KEM_1024 _ _).2 ⟨rfl, fun (j : Fin 4) i => ?_⟩⟩⟩
  · obtain ⟨c, h⟩ := (@EncapsulationKeyCheck_eq_some ML_KEM_1024 _ _).1 h
    obtain rfl : ek = e := Vector.toList_inj.1 c
    have a := (s ⟨i / 128, by omega⟩ _ ⟨2 * (i % 128), by omega⟩).symm.trans_lt (h _ _)
    have c := (s ⟨i / 128, by omega⟩ _ ⟨2 * (i % 128) + 1, by omega⟩).symm.trans_lt (h _ _)
    have := top i hi
    simp only [show 128 * (i / 128) + 2 * (i % 128) / 2 = i by omega, show 128 * (i / 128) + (2 * (i % 128) + 1) / 2 = i by omega,
      show 2 * (i % 128) % 2 = 0 by omega, show (2 * (i % 128) + 1) % 2 = 1 by omega, Standards.Fips203.q] at a c
    omega
  · have := h (128 * j + i / 2) (by omega)
    refine (s j _ i).trans_lt ?_
    rcases Nat.mod_two_eq_zero_or_one i with c | c <;> simp only [c, Standards.Fips203.q] <;> omega
theorem runs : Runs := by unfold Runs; simp only [keyCheck_form]; decide +kernel
theorem tests_decided : TestsDecided := by
  refine ⟨fun _ => decode_eq, report_eq, fun G k => ⟨fun _ => keys_iff, fun _ _ _ _ _ _ _ _ => echo_at, fun _ _ _ => passes_iff, fun s h d l => ?_, fun t => ?_,
    fun ok => ⟨fun s r t ht => ?_, fun t j n attempts live common private' ht => ?_, fun τ common private' => ?_⟩⟩⟩
  · rw [← decode_eq l]
    rcases e : decodeParts d with _ | q
    · simp [St.Leads, St.Lists, e]
    · exact leads_iff e
  · cases t <;> rfl
  · obtain ⟨⟨ρ, _⟩, -, rfl⟩ := Option.map_eq_some_iff.1 ht
    dsimp only
    split_ifs <;> first | exact filter_subset .. | skip
    rcases e : r.slots with _ | m
    · contradiction
    · exact fun j hj => filter_subset _ _ ((mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hj)))
  · exact exists_congr fun c => and_congr_right fun _ => (fit_listed ok ht c).1
  · intro t e he
    show ((((probe t τ.party τ.n 0 0).cut common private').bind fun c => fit G.point t.parties t.f fun j =>
      (c.listed j).elim 0 fun y => unpack (y.1.entry t j) y.2).getD 0) e = _
    rcases hc : (probe t τ.party τ.n 0 0).cut common private' with _ | c
    · rfl
    obtain ⟨a, b⟩ := fit_listed ok (t := t) subset_rfl c
    have m : τ.party ∈ G.members (G.committee τ.party) := by simp [Setup.members]
    have l : t.f + 1 ≤ #t.parties := by
      rcases (ok.2 (G.committee τ.party)).2.2 with z | z
      · rw [z] at m; cases m
      · show (G.threshold (G.committee τ.party) - 1) / 2 + 1 ≤ #(G.members (G.committee τ.party)); omega
    rw [Option.bind_some, Option.filter_some]
    rcases hv : fit G.point t.parties t.f (fun j => (c.listed j).elim 0 fun y => unpack (y.1.entry t j) y.2) with _ | v
    · rw [if_neg fun u => by simpa [hv] using a.2 u]; rfl
    · rw [if_pos (a.1 (by simp [hv]))]; exact b v hv l e he
end Refine.MoulinMajorityFull.Plain
