import Refine.Nilas.Statement.Raw
import Refine.Nilas.Witness.Calls
/-! # The value of a point can be put into a block, and taken out again -/
noncomputable section
namespace Refine.Nilas.Raw
open Common Rust Classical Function
open Refine.Nilas.Code hiding Move Adversary host game chance relay Counted Moves

/-! ## Kept values of a list -/
section Lists
variable {β : Type} {φ φ' : ℕ → Option β}
theorem kept_congr (h : ∀ i, (φ i).isSome = (φ' i).isSome) (l : List ℕ) : (l.filterMap φ).length = (l.filterMap φ').length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := h a
    rcases e : φ a with _ | x <;> rcases e' : φ' a with _ | y <;> simp [e, e'] at this ⊢ <;> exact ih
theorem kept_at {t n : ℕ} {v d : β} (e : φ t = some v) (h : t < n) :
    ((List.range n).filterMap φ).getD ((List.range t).filterMap φ).length d = v := by
  obtain ⟨k, rfl⟩ : ∃ k, n = t + 1 + k := ⟨n - t - 1, by omega⟩
  rw [List.range_add, List.range_succ, List.filterMap_append, List.filterMap_append, List.append_assoc,
    List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  simp [e]
theorem kept_place {m : ℕ} : ∀ {n : ℕ}, m < ((List.range n).filterMap φ).length →
    ∃ t < n, (φ t).isSome ∧ ((List.range t).filterMap φ).length = m
  | 0, h => absurd h (by simp)
  | n + 1, h => by
    by_cases c : m < ((List.range n).filterMap φ).length
    · obtain ⟨t, ht, e⟩ := kept_place c; exact ⟨t, by omega, e⟩
    · rw [List.range_succ, List.filterMap_append, List.length_append] at h
      rcases e : φ n with _ | x <;> simp [e] at h
      · omega
      · exact ⟨n, by omega, by rw [e]; rfl, by omega⟩
end Lists

/-! ## Rejection -/
variable {F F' : ℕ → Fin 256}
theorem blocks_le (F i) : blocks F i ≤ 6 := by
  unfold blocks
  rcases e : (List.range 6).find? _ with _ | k
  · exact le_rfl
  · exact (List.mem_range.1 (List.mem_of_find?_eq_some e)).le
theorem aligned (F) : ∀ j, ∃ m ≤ 6 * j, starts F j = 64 + 3 * (56 * m)
  | 0 => ⟨0, le_rfl, rfl⟩
  | j + 1 => let ⟨m, h, e⟩ := aligned F j
    ⟨m + blocks F (starts F j), by have := blocks_le F (starts F j); omega, by rw [starts]; omega⟩
theorem starts_mono (F) : Monotone (starts F) := monotone_nat_of_le_succ fun _ => Nat.le_add_right ..
theorem gathered_eq (F a k) : gathered F (64 + 3 * a) k = (List.range (56 * k)).filterMap fun i => triple F (a + i) := by
  unfold gathered triple
  congr 1; funext i
  rw [show 64 + 3 * a + 3 * i = 64 + 3 * (a + i) by omega, show 64 + 3 * a + (3 * i + 1) = 64 + 3 * (a + i) + 1 by omega,
    show 64 + 3 * a + (3 * i + 2) = 64 + 3 * (a + i) + 2 by omega]
/-- Both streams keep the same triples. -/
def Alike (F F' : ℕ → Fin 256) : Prop := ∀ t, (triple F t).isSome = (triple F' t).isSome
theorem Alike.length (h : Alike F F') (a k) : (gathered F (64 + 3 * a) k).length = (gathered F' (64 + 3 * a) k).length := by
  rw [gathered_eq, gathered_eq]; exact kept_congr (fun _ => h _) _
theorem Alike.blocks (h : Alike F F') (a) : blocks F (64 + 3 * a) = blocks F' (64 + 3 * a) := by
  simp only [Nilas.blocks, h.length]
theorem Alike.starts (h : Alike F F') : ∀ j, starts F j = starts F' j
  | 0 => rfl
  | j + 1 => by
    obtain ⟨m, -, e⟩ := aligned F j
    rw [Nilas.starts, Nilas.starts, ← h.starts j, e, h.blocks]
theorem Alike.slot (h : Alike F F') (t) : slot F t = slot F' t := by
  have k (a n) : ((List.range n).filterMap fun i => triple F (a + i)).length = ((List.range n).filterMap fun i => triple F' (a + i)).length :=
    kept_congr (fun _ => h _) _
  simp only [Raw.slot, h.starts, h t, k]
theorem Alike.full (h : Alike F F') (f : Full F) : Full F' := fun j hj => by
  obtain ⟨m, -, e⟩ := aligned F j
  have := f j hj
  rwa [e, h.blocks, h.length, ← e, h.starts] at this
theorem slot_some {t c} (h : slot F t = some c) : triple F t = some ((padOfStream F).2 c) ∧ t < 2016 := by
  obtain ⟨j, ej, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  swap; · cases h
  next k =>
  obtain rfl := Option.some.inj h
  obtain ⟨m, hm, e⟩ := aligned F j
  have up : 64 + 3 * t < starts F (j + 1) := by simpa using List.find?_some ej
  have low : starts F j ≤ 64 + 3 * t := by
    rcases j with _ | j
    · exact Nat.le_add_right ..
    · have := (List.find?_eq_some_iff_getElem.1 ej).2
      obtain ⟨i, hi, e1, e2⟩ := this
      rw [List.getElem_range] at e1; subst e1
      simpa using e2 j (by omega)
  obtain ⟨v, ev⟩ := Option.isSome_iff_exists.1 k.1
  have bl := blocks_le F (starts F j)
  rw [starts] at up
  refine ⟨?_, by omega⟩
  have a : (starts F j - 64) / 3 = 56 * m := by omega
  simp only [a] at k ⊢
  have d1 (x) (hx : x < 256) (p) : (Fin.divNat (⟨256 * j + x, p⟩ : Fin (6 * 256))).val = j := by simp only [Fin.coe_divNat]; omega
  have d2 (x) (hx : x < 256) (p) : (Fin.modNat (⟨256 * j + x, p⟩ : Fin (6 * 256))).val = x := by simp only [Fin.coe_modNat]; omega
  rw [ev, padOfStream]
  dsimp only
  rw [d1 _ k.2.1, d2 _ k.2.1, e, gathered_eq, kept_at (v := v) (by rw [← ev]; congr 1; omega) (by rw [← e]; omega)]
theorem slot_of (f : Full F) (c : Fin (6 * 256)) : ∃ t, slot F t = some c := by
  have hj : c.val / 256 < 6 := by omega
  obtain ⟨m, hm, e⟩ := aligned F (c / 256)
  have := f _ hj
  rw [e, gathered_eq] at this
  obtain ⟨i, hi, k1, k2⟩ := kept_place (m := c % 256) (lt_of_lt_of_le (Nat.mod_lt _ (by decide)) this)
  refine ⟨56 * m + i, ?_⟩
  have found : ((List.range 6).find? fun j => 64 + 3 * (56 * m + i) < starts F (j + 1)) = some (c.val / 256) := by
    refine List.find?_eq_some_iff_getElem.2 ⟨?_, c.val / 256, by simpa using hj, List.getElem_range _, fun j h => ?_⟩
    · rw [decide_eq_true_eq, starts, e]; omega
    · have := starts_mono F (show j + 1 ≤ c.val / 256 from h)
      simp only [List.getElem_range, Bool.not_eq_true', decide_eq_false_iff_not]; omega
  have a : (starts F (c / 256) - 64) / 3 = 56 * m := by omega
  rw [slot, found, Option.bind_some]
  simp only [a, Nat.add_sub_cancel_left, k2]
  rw [dif_pos ⟨k1, Nat.mod_lt _ (by decide), hj⟩]
  exact congrArg some (Fin.ext (Nat.div_add_mod ..))
theorem put_at (v F t) {c : ℕ} (hc : c < 3) : (put v F (64 + 3 * t + c)).val = (slot F t).elim (F (64 + 3 * t + c)).val
    fun s => ((v s).val + 2 ^ 23 * ((F (64 + 3 * t + 2)).val / 128)) / 256 ^ c % 256 := by
  simp only [put, show (64 + 3 * t + c - 64) / 3 = t by omega, show (64 + 3 * t + c - 64) % 3 = c by omega]
  cases slot F t <;> rfl
theorem val_lt (x : Fq) : x.val < 8380417 := ZMod.val_lt x
theorem triple_put (v F t) : triple (put v F) t = (slot F t).elim (triple F t) fun s => some (v s) := by
  have a := put_at v F t (c := 0) (by omega); have b := put_at v F t (c := 1) (by omega); have c := put_at v F t (c := 2) (by omega)
  rcases e : slot F t with _ | s <;> simp only [e, Option.elim, Nat.add_zero] at a b c ⊢
  · rw [triple, Fin.ext a, Fin.ext b, Fin.ext c]; rfl
  · have := val_lt (v s); have := (F (64 + 3 * t + 2)).2
    have z : 2 ^ 16 * (if (put v F (64 + 3 * t + 2)).val > 127 then (put v F (64 + 3 * t + 2)).val - 128 else (put v F (64 + 3 * t + 2)).val) +
        2 ^ 8 * (put v F (64 + 3 * t + 1)).val + (put v F (64 + 3 * t)).val = (v s).val := by
      rw [a, b, c]; split <;> omega
    simp only [triple, Fips204.coeffFromThreeBytes, z]
    rw [if_pos (by unfold q; omega), ZMod.natCast_zmod_val]
theorem alike_put (v F) : Alike F (put v F) := fun t => by
  rw [triple_put]
  rcases e : slot F t with _ | s
  · rfl
  · rw [(slot_some e).1]; rfl
theorem pad_put (f : Full F) (v) : (padOfStream (put v F)).2 = v := funext fun c => by
  obtain ⟨t, e⟩ := slot_of f c
  have := (slot_some ((alike_put v F).slot t ▸ e)).1
  rw [triple_put, e] at this
  exact (Option.some.inj this).symm
theorem split {p : ℕ} (h : 64 ≤ p) : ∃ t c, c < 3 ∧ p = 64 + 3 * t + c := ⟨(p - 64) / 3, (p - 64) % 3, by omega, by omega⟩
theorem put_own (F) {p : ℕ} (h : 64 ≤ p) : put (padOfStream F).2 F p = F p := by
  obtain ⟨t, c, hc, rfl⟩ := split h
  refine Fin.ext ((put_at _ F t hc).trans ?_)
  rcases e : slot F t with _ | s
  · rfl
  have k := (slot_some e).1
  simp only [triple, Fips204.coeffFromThreeBytes] at k
  generalize hz : 2 ^ 16 * (if (F (64 + 3 * t + 2)).val > 127 then (F (64 + 3 * t + 2)).val - 128 else (F (64 + 3 * t + 2)).val) +
    2 ^ 8 * (F (64 + 3 * t + 1)).val + (F (64 + 3 * t)).val = z at k
  split at k
  swap; · cases k
  next lt =>
  have := (F (64 + 3 * t)).2; have := (F (64 + 3 * t + 1)).2; have := (F (64 + 3 * t + 2)).2
  simp only [Option.elim]
  rw [← Option.some.inj k, ZMod.val_natCast, Nat.mod_eq_of_lt lt]
  obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  all_goals (try simp only [Nat.add_zero]); split at hz <;> omega
theorem put_twice (v w F) {p : ℕ} (h : 64 ≤ p) : put v (put w F) p = put v F p := by
  obtain ⟨t, c, hc, rfl⟩ := split h
  refine Fin.ext ?_
  rw [put_at _ _ t hc, put_at _ _ t hc, ← (alike_put w F).slot, put_at _ _ t hc, put_at w F t (c := 2) (by omega)]
  rcases slot F t with _ | s
  · rfl
  have := val_lt (w s); have := (F (64 + 3 * t + 2)).2
  simp only [Option.elim]
  rw [show ((w s).val + 2 ^ 23 * ((F (64 + 3 * t + 2)).val / 128)) / 256 ^ 2 % 256 / 128 = (F (64 + 3 * t + 2)).val / 128 by omega]
/-- Rejection reads no byte before place 64. -/
theorem triple_congr (h : ∀ p, 64 ≤ p → F p = F' p) (t) : triple F t = triple F' t := by
  rw [triple, triple, h _ (by omega), h _ (by omega), h _ (by omega)]
theorem pad_congr (h : ∀ p, 64 ≤ p → p < 6112 → F p = F' p) : (padOfStream F).2 = (padOfStream F').2 := by
  have g {m k} (l : m + k ≤ 36) : gathered F (64 + 3 * (56 * m)) k = gathered F' (64 + 3 * (56 * m)) k := by
    rw [gathered_eq, gathered_eq]
    refine List.filterMap_congr fun i hi => ?_
    have := List.mem_range.1 hi
    rw [triple, triple, h _ (by omega) (by omega), h _ (by omega) (by omega), h _ (by omega) (by omega)]
  have b {m} (l : m ≤ 30) : blocks F (64 + 3 * (56 * m)) = blocks F' (64 + 3 * (56 * m)) := by
    unfold blocks
    congr 1
    refine List.find?_congr fun k hk => ?_
    rw [g (by have := List.mem_range.1 hk; omega)]
  have s : ∀ j ≤ 5, starts F j = starts F' j := fun j => by
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro l
      obtain ⟨m, hm, e⟩ := aligned F j
      rw [starts, starts, ← ih (by omega), e, b (by omega)]
  funext c
  have hc : (c.divNat : ℕ) < 6 := c.divNat.2
  obtain ⟨m, hm, e⟩ := aligned F c.divNat
  simp only [padOfStream]
  rw [← s _ (by omega), e, ← b (by omega), g (by have := blocks_le F (64 + 3 * (56 * m)); omega)]
theorem put_congr (h : ∀ p, 64 ≤ p → F p = F' p) (v) {p : ℕ} (hp : 64 ≤ p) : put v F p = put v F' p := by
  have al : Alike F F' := fun t => by rw [triple_congr h]
  simp only [put, al.slot, h p hp, h (64 + 3 * ((p - 64) / 3) + 2) (by omega)]

/-! ## Blocks -/
variable {b set : ℕ} {f : Block}
theorem stream_lt (f : Block) {p : ℕ} (h : p < 6112) : stream f p = f ⟨p, h⟩ := dif_pos h
theorem stream_put (v) (f : Block) (p : ℕ) : stream (fun p => put v (stream f) p) p = put v (stream f) p := by
  by_cases c : p < 6112
  · exact stream_lt _ c
  · rw [stream, dif_neg c, put]
    rcases e : slot (stream f) ((p - 64) / 3) with _ | s
    · exact (show stream f p = 0 from dif_neg c).symm
    · have := (slot_some e).2; omega
theorem front_lt {y : Bytes} {p : Fin 6112} (h : p.val < y.length) : front y f p = y[p.val] := List.getD_eq_getElem _ _ h
theorem front_ge {y : Bytes} {p : Fin 6112} (h : y.length ≤ p.val) : front y f p = f p := List.getD_eq_default _ _ h
theorem stream_front {y : Bytes} {p : ℕ} (h : y.length ≤ p) : stream (front y f) p = stream f p := by
  unfold stream; split
  · exact front_ge h
  · rfl
theorem first_front {y : Bytes} (h : y.length ≤ 6112) : first (stream (front y f)) y.length = y :=
  List.ext_getElem List.length_ofFn fun i _ h2 => by
    simp only [first, List.getElem_ofFn]; rw [stream_lt _ (by omega), front_lt h2]
theorem front_front {y y' : Bytes} (h : y'.length ≤ y.length) : front y (front y' f) = front y f := funext fun p => by
  by_cases c : p.val < y.length
  · rw [front_lt c, front_lt c]
  · rw [front_ge (by omega), front_ge (by omega), front_ge (by omega)]
theorem front_first (n) : front (first (stream f) n) f = f := funext fun p => by
  by_cases c : p.val < (first (stream f) n).length
  · rw [front_lt c]; simp only [first, List.getElem_ofFn]; exact stream_lt _ p.2
  · exact front_ge (by omega)
theorem ofFn_first (F n) : List.ofFn (fix n (first F n)) = first F n := ofFn_fix n _ List.length_ofFn
theorem front_congr {y : Bytes} {f f' : Block} (h : ∀ p : Fin 6112, y.length ≤ p.val → f p = f' p) : front y f = front y f' :=
  funext fun p => by
    by_cases c : p.val < y.length
    · rw [front_lt c, front_lt c]
    · rw [front_ge (by omega), front_ge (by omega), h p (by omega)]
/-- Packing is onto, since it is one to one between sets of one size. -/
theorem pad_onto (y : Bytes) (h : y.length = 192 * b) : ∃ v : Pad b, padBytes v = y := by
  let e (v : Pad b) : Fin (192 * b) → Fin 256 := fix _ (padBytes v)
  have back (v) : List.ofFn (e v) = padBytes v := ofFn_fix _ _ (Witness.pad_length v)
  have inj : Injective e := fun v w c => by
    have : padBytes v = padBytes w := by rw [← back, c, back]
    rw [← padOf_flow 0 v, this, padOf_flow]
  have card : Fintype.card (Pad b) = Fintype.card (Fin (192 * b) → Fin 256) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← pow_mul, show 256 = 2 ^ 8 from rfl, ← pow_mul]; congr 1; omega
  obtain ⟨v, hv⟩ := ((Fintype.bijective_iff_injective_and_card e).2 ⟨inj, card⟩).2 (fix _ y)
  exact ⟨v, by rw [← back, hv, ofFn_fix _ _ h]⟩
theorem padOf_eq {F} {d : Dig} {v : Pad b} (h : first F (64 + 192 * b) = List.ofFn d ++ padBytes v) : padOf b F = v := by
  rw [← padOf_flow d v]; unfold padOf
  rw [h, first_flow _ (by rw [List.length_append, List.length_ofFn, Witness.pad_length])]
theorem first_take (F) {m n : ℕ} (h : m ≤ n) : (first F n).take m = first F m :=
  List.ext_getElem (by simp [first, h]) fun i _ _ => by simp [first]

/-- What the crate reads from the stream of a point. -/
def value : (z : Nilas.Point Bytes b) → (ℕ → Fin 256) → z.Ans
  | .h _, _ => 0
  | .list _, F | .key .., F => fix 64 (first F 64)
  | .share .., F => padOfStream F
  | .turn _, F | .spin .., F => words F
  | .nonce .., F => (fix 64 (first F 64), padOf b F)
theorem ans_value (O r) {z : Nilas.Point Bytes b} (h : ∀ x, z ≠ .h x) : ans (onBytes O r) set b z = value z (stream (r (spot set z))) := by
  have g (l : String) (x) (n : label l ≠ label "nilas/rho") : (onBytes O r).g (label l) x = stream (r (label l, x)) := if_neg n
  cases z with
  | h x => exact absurd rfl (h x)
  | share => rfl
  | _ => simp only [ans]; rw [g _ _ (by decide)]; rfl
theorem share_alike (v : Dig × Vec 6 Fq) (f : Block) (p : ℕ) (h : 64 ≤ p) :
    stream (front (List.ofFn v.1) fun p => put v.2 (stream f) p) p = put v.2 (stream f) p :=
  (stream_front (by rwa [List.length_ofFn])).trans (stream_put ..)
theorem fits_mend {z : Nilas.Point Bytes b} (v) (h : Fits (spot set z) f) : Fits (spot set z) (mend z v f) := by
  cases z
  case share => exact fun e => (show Alike (put v.2 (stream f)) _ from fun t => by
    rw [triple_congr fun p hp => (share_alike v f p hp).symm]; rfl).full ((alike_put _ _).full (h e))
  all_goals exact fun e => absurd e (by simp only [spot]; decide)
theorem turning_at (v f) (j : Fin 128) : (stream (turning v f) (2 * j.val)).val = (v j).val % 256 ∧
    (stream (turning v f) (2 * j.val + 1)).val = ((v j).val / 256 + 2 * ((stream f (2 * j.val + 1)).val / 2)) % 256 := by
  have := j.2
  rw [stream_lt _ (by omega), stream_lt _ (by omega), stream_lt _ (by omega), turning, turning, dif_pos (by dsimp only; omega),
    dif_pos (by dsimp only; omega)]
  simp only [Fin.val_ofNat, show 2 * j.val / 2 = j by omega, show (2 * j.val + 1) / 2 = j by omega, show 2 * j.val % 2 = 0 by omega,
    show ¬ (2 * j.val + 1) % 2 = 0 by omega, if_true, if_false, and_self]
theorem words_turning (v f) : words (stream (turning v f)) = v := funext fun j => by
  obtain ⟨a, c⟩ := turning_at v f j
  have hv : (v j).val < 512 := ZMod.val_lt _
  have := (stream f (2 * j.val + 1)).2
  rw [words, a, c, ← ZMod.natCast_zmod_val (v j), ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val]; omega
theorem turning_ext {f f' : Block} (h : ∀ p : Fin 6112, 256 ≤ p.val → f p = f' p)
    (k : ∀ j : Fin 128, (stream f (2 * j.val)).val = (stream f' (2 * j.val)).val ∧
      (stream f (2 * j.val + 1)).val = (stream f' (2 * j.val + 1)).val) : f = f' := funext fun p => by
  by_cases c : p.val < 256
  · obtain ⟨a, d⟩ := k ⟨p / 2, by omega⟩
    rw [stream_lt _ (by dsimp only; omega), stream_lt _ (by dsimp only; omega)] at a d
    refine Fin.ext ?_
    rcases Nat.mod_two_eq_zero_or_one p.val with e | e
    · convert a <;> (dsimp only; omega)
    · convert d <;> (dsimp only; omega)
  · exact h p (by omega)
theorem turning_own (f) : turning (words (stream f)) f = f :=
  turning_ext (fun p h => dif_neg (by omega)) fun j => by
    obtain ⟨a, c⟩ := turning_at (words (stream f)) f j
    have := (stream f (2 * j.val)).2; have := (stream f (2 * j.val + 1)).2
    rw [a, c, words, ZMod.val_natCast]; omega
theorem turning_twice (v w f) : turning v (turning w f) = turning v f :=
  turning_ext (fun p h => by simp only [turning, dif_neg (show ¬ p.val < 256 by omega)]) fun j => by
    obtain ⟨a, c⟩ := turning_at v (turning w f) j; obtain ⟨a', c'⟩ := turning_at v f j; obtain ⟨-, d⟩ := turning_at w f j
    have hv : (v j).val < 512 := ZMod.val_lt _
    have hw : (w j).val < 512 := ZMod.val_lt _
    have := (stream f (2 * j.val + 1)).2
    rw [a, c, a', c', d]; omega
theorem digest_front (v : Dig) (y : Bytes) (h : 64 + y.length ≤ 6112) : fix 64 (first (stream (front (List.ofFn v ++ y) f)) 64) = v := by
  have l : (List.ofFn v ++ y).length = 64 + y.length := by rw [List.length_append, List.length_ofFn]
  rw [← first_take _ (show 64 ≤ (List.ofFn v ++ y).length by omega), first_front (by omega), List.take_left' List.length_ofFn, fix_ofFn]
theorem value_mend (hb : b ≤ 16) {z : Nilas.Point Bytes b} (n : ∀ x, z ≠ .h x) (v) (h : Fits (spot set z) f) :
    value z (stream (mend z v f)) = v := by
  have d (v : Dig) (f : Block) : fix 64 (first (stream (front (List.ofFn v) f)) 64) = v := by
    simpa using digest_front (f := f) v [] (by decide)
  cases z with
  | h x => exact absurd rfl (n x)
  | list => exact d ..
  | key => exact d ..
  | turn => exact words_turning ..
  | spin => exact words_turning ..
  | share => exact Prod.ext (d ..) ((pad_congr fun p hp _ => share_alike v f p hp).trans (pad_put (h rfl) _))
  | nonce =>
    have l : (List.ofFn v.1 ++ padBytes v.2).length = 64 + 192 * b := by rw [List.length_append, List.length_ofFn, Witness.pad_length]
    exact Prod.ext (digest_front _ _ (by rw [Witness.pad_length]; omega)) (padOf_eq (d := v.1) (l ▸ first_front (by omega)))
theorem mend_own (z : Nilas.Point Bytes b) (f) : mend z (value z (stream f)) f = f := by
  have d : front (List.ofFn (fix 64 (first (stream f) 64))) f = f := by rw [ofFn_first, front_first]
  cases z with
  | h x => rfl
  | list => exact d
  | key => exact d
  | turn => exact turning_own f
  | spin => exact turning_own f
  | share => exact (front_congr fun p hp => (put_own _ (by rwa [List.length_ofFn] at hp)).trans (stream_lt _ p.2)).trans d
  | nonce =>
    obtain ⟨v, e⟩ := pad_onto (b := b) ((first (stream f) (64 + 192 * b)).drop 64) (by simp [first])
    have whole : first (stream f) (64 + 192 * b) = List.ofFn (fix 64 (first (stream f) 64)) ++ padBytes v := by
      rw [e, ofFn_first, ← first_take _ (Nat.le_add_right 64 (192 * b)), List.take_append_drop]
    show front (List.ofFn (fix 64 (first (stream f) 64)) ++ padBytes (padOf b _)) f = f
    rw [padOf_eq whole, ← whole, front_first]
theorem mend_twice (z : Nilas.Point Bytes b) (v w f) : mend z v (mend z w f) = mend z v f := by
  cases z with
  | h x => rfl
  | list => exact front_front (by simp)
  | key => exact front_front (by simp)
  | turn => exact turning_twice ..
  | spin => exact turning_twice ..
  | share =>
    refine front_congr fun p hp => ?_
    rw [List.length_ofFn] at hp
    exact (put_congr (share_alike w f) _ hp).trans (put_twice _ _ _ hp)
  | nonce => exact front_front (by simp [Witness.pad_length])
theorem real : Real := fun Y O t r ok hO h z hz => by
  have hb : Y.row.b ≤ 16 := (show ∀ w ∈ ShortLived.rows, w.b ≤ 16 by unfold ShortLived.rows; decide) _ (List.mem_of_find?_eq_some ok)
  have same (x) {i} (hi : i < 6112) : stream (r x) i = Fips204.Keccak.cshake256 x.1 x.2 i := (stream_lt _ hi).trans (h ..)
  have fst (x) {n} (hn : n ≤ 6112) : first (stream (r x)) n = first (Fips204.Keccak.cshake256 x.1 x.2) n :=
    congrArg List.ofFn (funext fun i => same x (by omega))
  have wd (x) : words (stream (r x)) = words (Fips204.Keccak.cshake256 x.1 x.2) := funext fun j => by
    rw [words, words, same x (by omega), same x (by omega)]
  rw [read, if_pos hz, ans_value _ _ hz.2]
  cases z with
  | h x => exact absurd rfl (hz.2 x)
  | list => simp only [value, ans, hO.g]; rw [fst _ (by decide)]; rfl
  | key => simp only [value, ans, hO.g]; rw [fst _ (by decide)]; rfl
  | turn => simp only [value, ans, hO.g]; rw [wd]; rfl
  | spin => simp only [value, ans, hO.g]; rw [wd]; rfl
  | share => exact (Prod.ext (congrArg (fix 64) (fst _ (by decide))) (pad_congr fun p _ hp => same _ hp)).trans (hO.gq ..).symm
  | nonce => simp only [value, ans, hO.g]; unfold padOf; rw [fst _ (by decide), fst _ (by omega)]; rfl
end Refine.Nilas.Raw
