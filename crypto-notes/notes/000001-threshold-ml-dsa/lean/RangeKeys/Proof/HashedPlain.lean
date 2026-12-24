import RangeKeys.Statement.HashedPlain
import RangeKeys.Proof.Sampler
import Common.Tools.Calls
import Common.Tools.Encoding
/-! # The plain encodings of names, records and vouches -/
set_option exponentiation.threshold 2000
noncomputable section
namespace RangeKeys.Hashed.Plain
open Common ShortLived RangeKeys.Lists Classical Finset Function
open scoped BigOperators
variable {G : Setting}

/-! ## Numbers -/
theorem index_val (d : Dig) : (index d).val = number d := finFunctionFinEquiv_apply d
/-- The cut of a numbered value, for any numbering. -/
def split {α : Type} {K M N : ℕ} (e : α ≃ Fin K) (h : K = M * 2 ^ N) : α ≃ Fin M × (Fin N → ZMod 2) :=
  e.trans <| (finCongr h).trans <| finProdFinEquiv.symm.trans (.prodCongr (.refl _) finFunctionFinEquiv.symm)
theorem split_high {α : Type} {K M N : ℕ} (e : α ≃ Fin K) (h : K = M * 2 ^ N) (d : α) : (split e h d).1.val = (e d).val / 2 ^ N := rfl
theorem split_low {α : Type} {K M N : ℕ} (e : α ≃ Fin K) (h : K = M * 2 ^ N) (d : α) (i : Fin N) :
    ((split e h d).2 i).val = (e d).val / 2 ^ i.val % 2 := by
  show (e d).val % 2 ^ N / 2 ^ i.val % 2 = _
  obtain ⟨k, z⟩ := Nat.exists_eq_add_of_lt i.isLt
  rw [show 2 ^ N = 2 ^ i.val * 2 ^ (k + 1) by rw [← pow_add, ← add_assoc, ← z], Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self 2 k.succ_ne_zero
theorem split_symm {α : Type} {K M N : ℕ} (e : α ≃ Fin K) (h : K = M * 2 ^ N) (r : Fin M) (b : Fin N → ZMod 2) :
    (e ((split e h).symm (r, b))).val = r.val * 2 ^ N + ∑ i, (b i).val * 2 ^ i.val := by
  refine (congrArg Fin.val (e.apply_symm_apply _)).trans ?_
  show (finFunctionFinEquiv (m := 2) b).val + 2 ^ N * r.val = _
  rw [add_comm, mul_comm]; exact congrArg _ (finFunctionFinEquiv_apply (m := 2) b)
theorem parts_eq (h : G.N ≤ 512) : ∃ e, (cut G h).parts = split index e := ⟨_, rfl⟩
theorem parts_high (h : G.N ≤ 512) (d : Dig) : ((cut G h).parts d).1.val = number d / 2 ^ G.N := by
  obtain ⟨e, he⟩ := parts_eq h; rw [he, split_high, index_val]
theorem parts_low (h : G.N ≤ 512) (d : Dig) (i : Party G) : (((cut G h).parts d).2 i).val = number d / 2 ^ i.val % 2 := by
  obtain ⟨e, he⟩ := parts_eq h; rw [he, split_low, index_val]
theorem parts_symm (h : G.N ≤ 512) (r : Fin (cut G h).M) (b : Bits G) :
    number ((cut G h).parts.symm (r, b)) = r.val * 2 ^ G.N + ∑ i, (b i).val * 2 ^ i.val := by
  obtain ⟨e, he⟩ := parts_eq h; rw [he, ← index_val, split_symm]

/-! ## Records -/
theorem strings_code (l l' : Bytes) : strings (l.flatMap ([1, ·]) ++ 0 :: l') = (l, l') := by
  induction l with
  | nil => cases l' <;> simp [strings]
  | cons b l ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, strings, if_true, ih]
theorem length_code (L : Record G) : (code L).length = G.N + 2 * L.2.1.length + 1 + L.2.2.length := by
  simp [code, List.length_flatMap]; omega
theorem decode_code (h : G.N ≤ 255) (L : Record G) : decode G (code L) = L := by
  refine Prod.ext (funext fun i => ?_) ?_
  · have e : (code L).getD i 0 = (L.1 i).elim 0 fun j => .ofNat 256 (j + 1) := by
      simp [code, List.append_assoc, List.getElem?_append_left, i.isLt]
    cases o : L.1 i with
    | none => rw [o] at e; simp only [decode, e]; exact dif_neg fun z => absurd z.1 (lt_irrefl 0)
    | some j =>
      have j1 : ((code L).getD i 0).val = j.val + 1 := by
        rw [e, o]; exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
      simp only [decode, j1]
      exact dif_pos ⟨j.val.succ_pos, j.isLt⟩
  · simp only [decode, code, List.append_assoc]
    rw [List.drop_left' (by simp), strings_code]
theorem formulas : Formulas :=
  ⟨index_val, fun _ _ => rfl, fun _ h => ⟨rfl, fun d => ⟨parts_high h d, parts_low h d⟩, parts_symm h⟩,
    fun _ L => ⟨length_code L, fun h => decode_code h L⟩⟩

/-! ## Strings -/
/-- Each string of 1,952 bytes is the encoding of a key. -/
theorem exists_key {m : Bytes} (h : m.length = 1952) : ∃ pk : PK, pk.encode = m := by
  let f (x : Rho × Vec 6 (Fin 1024)) : List.Vector (Fin 256) 1952 := ⟨(⟨x.1, 0, x.2⟩ : PK).encode, PK.length_encode _⟩
  have i : Injective f := fun x y e => let z := PK.encode_inj (congrArg Subtype.val e); Prod.ext z.1 z.2
  have s : Surjective f := ((Fintype.bijective_iff_injective_and_card f).2 ⟨i, by
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, prod_const, card_univ, card_vector]
    norm_num⟩).2
  obtain ⟨x, hx⟩ := s ⟨m, h⟩
  exact ⟨_, congrArg Subtype.val hx⟩
theorem vouch_parts {pre m : Bytes} {d : Dig} {pk : PK} {terms : Bytes} (e : m = vouch pre d pk terms) :
    List.ofFn d = (m.drop pre.length).take 64 ∧ pk.encode = ((m.drop pre.length).drop 64).take 1952 ∧
      terms = (m.drop pre.length).drop (64 + 1952) := by
  have e' : m.drop pre.length = List.ofFn d ++ (pk.encode ++ terms) := by
    rw [e, vouch, List.append_assoc, List.append_assoc, List.drop_left]
  have l : (List.ofFn d).length = 64 := List.length_ofFn
  rw [← List.drop_drop, e', List.take_left' l, List.drop_left' l, List.take_left' (PK.length_encode _),
    List.drop_left' (PK.length_encode _)]
  exact ⟨rfl, rfl, rfl⟩
theorem is_vouch {pre m : Bytes} : (∃ d pk terms, m = vouch pre d pk terms) ↔ pre <+: m ∧ pre.length + 64 + 1952 ≤ m.length := by
  constructor
  · rintro ⟨d, pk, terms, rfl⟩
    exact ⟨⟨_, by rw [vouch, List.append_assoc, List.append_assoc]⟩, by
      simp only [vouch, List.length_append, List.length_ofFn, PK.length_encode]; omega⟩
  · rintro ⟨⟨r, rfl⟩, l⟩
    rw [List.length_append] at l
    obtain ⟨pk, e⟩ := exists_key (m := (r.drop 64).take 1952) (by simp; omega)
    have l : (r.take 64).length = 64 := by simp; omega
    refine ⟨fun i => (r.take 64).get (i.cast l.symm), pk, (r.drop 64).drop 1952, ?_⟩
    rw [vouch, e, List.append_assoc, List.append_assoc, List.take_append_drop, ← List.ofFn_congr l, List.ofFn_get, List.take_append_drop]
theorem parses : Parses := fun G n most pre m => by
  refine ⟨?_, fun _ _ _ => vouch_parts, fun h D => ?_⟩
  · rw [← is_vouch]; simp only [Free, not_exists]; rfl
  · constructor
    · rintro z ⟨l, e, s⟩
      obtain ⟨pk, k⟩ := exists_key (m := m.take 1952) (by simp; omega)
      exact z _ pk s (by show m = pk.encode ++ code (G := setting G) _; rw [k, e, List.take_append_drop])
    · intro z L' pk s e
      have e : m = pk.encode ++ code (G := setting G) L' := e
      have d : m.drop 1952 = code (G := setting G) L' := by rw [e, List.drop_left' (PK.length_encode _)]
      rw [d, decode_code (G := setting G) h] at z
      exact z ⟨by rw [e, List.length_append, PK.length_encode]; omega, rfl, s⟩

/-! ## The premises and the bounds -/
theorem fit {w : ℕ} (h : Sized G w) (n most : ℕ) (pre : Bytes) : (book G n most pre).Fit (first G) w := by
  refine ⟨⟨h.size, fun j hj => ⟨⟨j.val, (mem_filter.1 hj).2⟩, rfl⟩, fun _ _ _ _ e => e, h.calls⟩, ?_, fun d pk terms d' pk' terms' e => ?_,
    LeftInverse.injective (decode_code (G := setting G) (h.size.2.trans (by norm_num)))⟩
  · exact (Fin.card_filter_val_lt ..).trans (min_eq_right ((Nat.div_le_self _ 3).trans (Nat.sub_le _ 1)))
  · obtain ⟨a, b, c⟩ := vouch_parts (pre := pre) (m := vouch pre d pk terms) rfl
    obtain ⟨a', b', c'⟩ := vouch_parts (pre := pre) (m := vouch pre d pk terms) e
    exact ⟨List.ofFn_injective (a.trans a'.symm), b.trans b'.symm, c.trans c'.symm⟩
theorem met : Met :=
  ⟨fun G _ h => ⟨fit h, fun row hr => ⟨hr, Sampler.fits (setting G) row hr⟩⟩, fun G h1 h2 e => ⟨⟨h1, h2⟩, by
    rw [e]
    exact ⟨fun _ _ => trivial, fun k m => Prog.Calls.sign (k := 1) (fun x => Prog.Calls.call_one x) 55 1000 k.1 k.2 m,
      fun _ m σ => (Prog.Calls.accepts (k := 1) (fun x => Prog.Calls.call_one x) 55 _ m σ).mono (by norm_num)⟩⟩,
    fun G size most pre n m h1 h2 h3 h4 h5 =>
      calc 2 * ((size + 1) * 2002 * (n + 2) + ((G.N + 4) * G.Λ + 3 * G.N + 4) * (n + 4)) +
            (2 * G.N * G.Λ + G.N * 0 + 10 * m + 8) * ((G.N + 2) * (n + 2 + 2) + 2)
          ≤ 2 * ((2 ^ 20 + 1) * 2002 * (2 ^ 64 + 2) + ((128 + 4) * 2 ^ 13 + 3 * 128 + 4) * (2 ^ 64 + 4)) +
            (2 * 128 * 2 ^ 13 + 128 * 0 + 10 * 2 ^ 10 + 8) * ((128 + 2) * (2 ^ 64 + 2 + 2) + 2) := by gcongr
        _ ≤ 2 ^ 97 := by norm_num⟩
theorem atRows_of (l : Lazy.Draws) (a : Hashed.AtRows) (b : TightAtRows) : AtRows := by
  intro G w s row hr size most repeats pre hU B X 𝒜 k n m t hA hk ht ht'
  have f := fit s size most pre
  have x := Sampler.fits (setting G) row hr repeats
  have e := (l _ B X s.cut _ w f 𝒜).2 n m hA row.widths
  have a := a _ B X s.cut _ w f x row hr hU 𝒜 k n m t hA hk ht ht'
  have b := b _ B X s.cut _ w f x row hr hU 𝒜 k n m t hA hk ht ht'
  rw [(e ..).1, one_mul, ← add_assoc (forged 𝒜)] at a
  rw [(e ..).2, one_mul, ← add_assoc (forged 𝒜)] at b
  exact ⟨a, b⟩
theorem atRowsQuantum_of (l : Lazy.Draws) (a : Hashed.AtRowsQuantum) (b : TightAtRowsQuantum) : AtRowsQuantum := by
  intro G w s row hr size most repeats pre hU B X 𝒜 k d h n m t caps hA hd ht' ℬ
  have f := fit s size most pre
  have x := Sampler.fits (setting G) row hr repeats
  have e := (l _ B X s.cut _ w f ℬ).2 n m hA row.widths
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have a := a _ B X s.cut _ w f x row hr hU 𝒜 k d h n m t caps hA ht hd ht'
    rw [(e ..).1, ← add_assoc (forged _)] at a
    exact a
  · have b := b _ B X s.cut _ w f x row hr hU 𝒜 k d h n m t caps hA ht hd ht'
    rw [(e ..).2, ← add_assoc (forged _)] at b
    exact b
end RangeKeys.Hashed.Plain
