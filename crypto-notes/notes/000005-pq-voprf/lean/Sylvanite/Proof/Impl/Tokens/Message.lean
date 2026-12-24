import Sylvanite.Gen.Tokens.Message
import Sylvanite.Proof.Impl.Tokens.Sha256
import Sylvanite.Proof.Impl.Tokens.TextBase
import Sylvanite.Proof.Impl.Tokens.View
import Sylvanite.Proof.Impl.Tokens.Loops
import Sylvanite.Proof.Math.Tokens.Message
/-! kind.rs and message.rs compute the parsers and encodings of Proof/Math/Tokens/Message.lean. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok

theorem kind_spec (v : U16) : kind.kind v ⦃ r => kind v.val = r.map kindV ⦄ := by
  unfold kind.kind sylvanite_core.params.REF_LEN
  split
  iterate 3
    simp only [kind.k, lift, bind_tc_ok]
    rw [show ∀ {α} (c : Prop) [Decidable c] (a b : α), (if c then Result.ok a else .ok b) = .ok (if c then a else b)
      from fun _ _ _ _ => (apply_ite ..).symm]
    simp only [bind_tc_ok, WP.spec_ok]; decide +kernel
  rename_i h1 h2 h3
  have ne : ∀ x : U16, (v = x → False) → ¬ x.val = v.val := fun x h e => h (UScalar.eq_of_val_eq e.symm)
  simp only [WP.spec_ok, Option.map_none, kind, kinds, List.find?_eq_none, List.forall_mem_cons, decide_eq_true_eq]
  exact ⟨ne _ h1, ne _ h2, ne _ h3, by simp⟩

/-- A value with the rest of the input. -/
def pv {α β} (v : α → β) (r : Option (α × Slice U8)) : Option (β × Bytes) := r.map fun p => (v p.1, bytesV p.2.val)
@[simp] theorem pv_none {α β} (v : α → β) : pv v none = none := rfl
@[simp] theorem pv_some {α β} (v : α → β) (a s) : pv v (some (a, s)) = some (v a, bytesV s.val) := rfl
abbrev sV (s : Slice U8) : Bytes := bytesV s.val

theorem vec_deref {α} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem cast_len (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have := x.hBounds
  rcases System.Platform.numBits_eq with h | h <;> simp [h] at this ⊢ <;> omega
theorem lift_cast_len (x : Usize) : lift (UScalar.cast .U64 x) ⦃ y => y.val = x.val ⦄ := by
  simp only [lift, WP.spec_ok, cast_len]
theorem sV_nil {s : Slice U8} : sV s = [] ↔ s.val.length = 0 := by simp [← List.length_eq_zero_iff]

theorem len_zero {α} {s : Slice α} : s.len = 0#usize ↔ s.val = [] := by
  rw [← List.length_eq_zero_iff]; scalar_tac

theorem take_pv (b : Slice U8) (n : Usize) : bytes.take b n ⦃ r => getN n.val (sV b) = pv sV r ⦄ := by
  refine WP.spec_mono (take_spec b n) ?_
  rintro (_ | ⟨x, r⟩) h
  · simp only [getN, pv_none]; rw [if_neg (by simp; scalar_tac)]
  · simp only [getN, pv_some, sV, h.2.1, h.2.2, bytesV_take, bytesV_drop]; rw [if_pos (by simp; scalar_tac)]

@[step] theorem put_be_spec (out : alloc.vec.Vec U8) (x : U64) (n : Usize) (hn : n.val ≤ 8)
    (h : out.length + n.val ≤ Usize.max) : message.put_be out x n ⦃ r =>
      bytesV r.val = bytesV out.val ++ be n.val x.val ∧ r.length = out.length + n.val ⦄ := by
  unfold message.put_be message.put_be_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U8 × Usize => p.2.val)
    (fun p => p.2.val ≤ n.val ∧ p.1.length + p.2.val = out.length + n.val ∧
      bytesV p.1.val ++ be p.2.val x.val = bytesV out.val ++ be n.val x.val)
  · rintro ⟨o, i⟩ ⟨a1, a2, a3⟩
    unfold message.put_be_loop.body
    dsimp only at a1 a2 a3 ⊢
    split
    · step as ⟨j, hj, _⟩
      step as ⟨s, hs⟩
      step as ⟨y, hy, _⟩
      step as ⟨c, hc⟩
      step as ⟨o', ho⟩
      refine ⟨by omega, by simp [ho] at a2 ⊢; omega, ?_, by omega⟩
      rw [← a3, show i.val = j.val + 1 by omega, be_cons, ho]
      have : c.bv = BitVec.ofNat 8 (x.val / 256 ^ j.val) := bv_of_val <| by
        rw [hc, UScalar.cast_val_eq, hy, hs, Nat.shiftRight_eq_div_pow, pow_mul]; rfl
      simp [this]
    · have : i.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      rw [this] at a2 a3
      exact ⟨by simpa using a3, a2⟩
  · simp

@[step] theorem be_value_spec (b : Slice U8) (h : b.length ≤ 8) : message.value b ⦃ x => x.val = beVal (sV b) ⦄ := by
  unfold message.value message.value_loop
  apply loop.spec_decr_nat (fun p : U64 × Usize => b.length - p.2.val)
    (fun p => p.2.val ≤ b.length ∧ p.1.val = beVal (bytesV (b.val.take p.2.val)))
  · rintro ⟨x, i⟩ ⟨a1, a2⟩
    unfold message.value_loop.body
    dsimp only at a1 a2 ⊢
    split
    · have hi : i.val < b.val.length := by scalar_tac
      have : x.val < 256 ^ 7 := by
        refine (a2 ▸ beVal_lt _).trans_le (Nat.pow_le_pow_right (by omega) ?_)
        simp; scalar_tac
      step as ⟨y, hy⟩
      step as ⟨c, hc⟩
      step as ⟨z, hz⟩
      have hz' : z.val = c.val := by scalar_tac
      step as ⟨w, hw⟩
      step as ⟨j, hj⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hj, List.take_succ_eq_append_getElem hi, bytesV_app, ← hc, hw, hy, hz', a2]
      exact (beVal_snoc _ _).symm
    · rw [List.take_of_length_le (by scalar_tac)] at a2
      exact (WP.spec_ok _).2 a2
  · simp

theorem get_be_spec (b : Slice U8) (n : Usize) (hn : n.val ≤ 8) :
    message.get_be b n ⦃ r => getBe n.val (sV b) = pv (·.val) r ⦄ := by
  unfold message.get_be
  step with take_pv as ⟨o, ho⟩
  rcases o with _ | ⟨x, r⟩
  · simp [getBe, ho]
  · have := ((reads_getN _ _ _ _).1 ho).1
    show WP.spec (_ >>= _) _
    step with be_value_spec x (by simp at this; scalar_tac) as ⟨v, hv⟩
    simp [sylvanite_ct.public64, getBe, ho, hv]

theorem get_len_spec (b : Slice U8) (n : U64) : message.get_len b n ⦃ r => getN n.val (sV b) = pv sV r ⦄ := by
  unfold message.get_len
  step with lift_cast_len as ⟨l, hl⟩
  split
  · simp only [WP.spec_ok, getN, pv_none]; rw [if_neg (by simp; scalar_tac)]
  · step as ⟨m, hm⟩
    have : m.val = n.val := by
      rw [hm, UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
      have := b.len.hBounds
      scalar_tac
    rw [← this]; exact take_pv b m

@[step] theorem put_vec_spec (out : alloc.vec.Vec U8) (x : Slice U8) (n : Usize) (hn : n.val ≤ 8)
    (h : out.length + n.val + x.length ≤ Usize.max) : message.put_vec out x n ⦃ r =>
      bytesV r.val = bytesV out.val ++ vecN n.val (sV x) ∧ r.length = out.length + n.val + x.length ⦄ := by
  unfold message.put_vec
  step with lift_cast_len as ⟨l, hl⟩
  step as ⟨o, h1, h2⟩
  step as ⟨r, hr⟩
  simp_all [vecN]

theorem get_vec_spec (b : Slice U8) (n : Usize) (hn : n.val ≤ 8) :
    message.get_vec b n ⦃ r => getVec n.val (sV b) = pv sV r ⦄ := by
  unfold message.get_vec
  step with get_be_spec as ⟨o, ho⟩
  rcases o with _ | ⟨x, r⟩
  · simp [getVec, ho]
  · simpa [getVec, ho] using get_len_spec r x

theorem get_array_spec (N : Usize) (b : Slice U8) :
    message.get_array N b ⦃ r => getN N.val (sV b) = pv (bytesV ·.val) r ⦄ := by
  unfold message.get_array
  step with take_pv as ⟨o, ho⟩
  rcases o with _ | ⟨x, r⟩
  · simp [ho]
  · have : x.val.length = N.val := by simpa using ((reads_getN _ _ _ _).1 ho).1
    show WP.spec (_ >>= _) _
    step as ⟨s, back, hs, hb⟩
    step as ⟨s1, h1⟩
    simp [ho, hb, h1, Array.from_slice_val _ _ this]

@[step] theorem put_len_spec (out : alloc.vec.Vec U8) (n : U64) (hn : n.val < 2 ^ 62) (h : out.length + 8 ≤ Usize.max) :
    message.put_len out n ⦃ r => bytesV r.val = bytesV out.val ++ varint n.val ∧ r.length ≤ out.length + 8 ⦄ := by
  unfold message.put_len
  split
  · step as ⟨o, h1, h2⟩
    exact ⟨by rw [h1, varint, if_pos (by scalar_tac)], by scalar_tac⟩
  · split
    · step as ⟨y, hy⟩
      step as ⟨o, h1, h2⟩
      exact ⟨by rw [h1, hy, varint, if_neg (by scalar_tac), if_pos (by scalar_tac)]; rfl, by scalar_tac⟩
    · split
      · step as ⟨y, hy⟩
        step as ⟨o, h1, h2⟩
        exact ⟨by rw [h1, hy, varint, if_neg (by scalar_tac), if_neg (by scalar_tac), if_pos (by scalar_tac)]; rfl,
          by scalar_tac⟩
      · step as ⟨y, hy⟩
        step as ⟨o, h1, h2⟩
        exact ⟨by rw [h1, hy, varint, if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by scalar_tac)]; rfl,
          by scalar_tac⟩

@[step] theorem put_var_spec (out : alloc.vec.Vec U8) (x : Slice U8) (hx : x.length < 2 ^ 62)
    (h : out.length + 8 + x.length ≤ Usize.max) : message.put_var out x ⦃ r =>
      bytesV r.val = bytesV out.val ++ vecVar (sV x) ∧ r.length ≤ out.length + 8 + x.length ⦄ := by
  unfold message.put_var
  step with lift_cast_len as ⟨n, hn⟩
  have hl : (sV x).length = n.val := by simp; scalar_tac
  step as ⟨o, h1, h2⟩
  step as ⟨r, hr⟩
  exact ⟨by rw [hr, bytesV_app, h1, vecVar, hl, List.append_assoc], by simp [hr] at *; omega⟩

theorem var_form_spec (b : Slice U8) (n : Usize) (base least : U64) (hn : n.val ≤ 8)
    (h : base.val + least.val ≤ U64.max) :
    message.var_form b n base least ⦃ r => varForm n.val base.val least.val (sV b) = pv sV r ⦄ := by
  unfold message.var_form
  step with get_be_spec as ⟨o, ho⟩
  rcases o with _ | ⟨x, r⟩
  · simp [varForm, ho]
  · show WP.spec (_ >>= _) _
    step as ⟨i, hi⟩
    simp only [varForm, ho, pv_some, Option.bind_some]
    split
    · rw [if_pos (by scalar_tac)]; simp
    · rw [if_neg (by scalar_tac)]
      step as ⟨j, hj, _⟩
      rw [← hj]; exact get_len_spec r j

theorem get_var_spec (b : Slice U8) : message.get_var b ⦃ r => getVar (sV b) = pv sV r ⦄ := by
  unfold message.get_var
  dsimp only
  split
  · rw [sV_nil.2 (by scalar_tac)]; simp [getVar]
  · have : 0 < b.val.length := by scalar_tac
    step as ⟨c, hc⟩
    obtain ⟨y, ys, e⟩ := List.exists_cons_of_length_pos this
    obtain rfl : c = y := by simp [hc, e]
    have g : getVar (sV b) = if c.val < 64 then varForm 1 0 0 (sV b) else if c.val < 128 then
        varForm 2 (2 ^ 14) (2 ^ 6) (sV b) else if c.val < 192 then varForm 4 (2 ^ 31) (2 ^ 14) (sV b) else
        varForm 8 (3 * 2 ^ 62) (2 ^ 30) (sV b) := by simp only [sV, e]; rfl
    split
    · rw [g, if_pos (show c.val < 64 by scalar_tac)]; exact var_form_spec b _ _ _ (by simp) (by scalar_tac)
    · rw [if_neg (show ¬ c.val < 64 by scalar_tac)] at g
      split
      · rw [g, if_pos (show c.val < 128 by scalar_tac)]; exact var_form_spec b _ _ _ (by simp) (by scalar_tac)
      · rw [if_neg (show ¬ c.val < 128 by scalar_tac)] at g
        split
        · rw [g, if_pos (show c.val < 192 by scalar_tac)]; exact var_form_spec b _ _ _ (by simp) (by scalar_tac)
        · rw [g, if_neg (show ¬ c.val < 192 by scalar_tac)]; exact var_form_spec b _ _ _ (by simp) (by scalar_tac)

theorem get_extension_spec (b : Slice U8) : message.get_extension b ⦃ r => getExt1 (sV b) = pv (·.val) r ⦄ := by
  unfold message.get_extension
  step with get_be_spec as ⟨o, ho⟩
  rcases o with _ | ⟨x, r⟩
  · simp [getExt1, ho]
  · show WP.spec (_ >>= _) _
    step with get_vec_spec as ⟨o1, h1⟩
    rcases o1 with _ | ⟨y, t⟩ <;> simp [getExt1, ho, h1]

@[step] theorem extension_list_spec (b : Slice U8) : message.extension_list b ⦃ r => r = true ↔ ExtList 0 (sV b) ⦄ := by
  unfold message.extension_list message.extension_list_loop
  apply loop.spec_decr_nat (fun p : Slice U8 × U64 × Bool => p.1.length + if p.2.2 then 1 else 0)
    (fun p => ExtList 0 (sV b) ↔ p.2.2 = true ∧ ExtList p.2.1.val (sV p.1))
  · rintro ⟨r, last, ok⟩ a
    unfold message.extension_list_loop.body
    dsimp only at a ⊢
    split
    · rename_i h
      subst h
      split
      · have ne : sV r ≠ [] := fun h => by have := sV_nil.1 h; scalar_tac
        step with get_extension_spec as ⟨o, ho⟩
        rw [extList_step ne, ho] at a
        rcases o with _ | ⟨k, t⟩
        · simpa using a
        · have := getExt1_lt ho
          refine (WP.spec_ok _).2 ⟨by simpa using a, ?_⟩
          simp at this ⊢; split <;> omega
      · rw [(sV_nil (s := r)).2 (by scalar_tac)] at a
        simpa [extList_nil] using a
    · simp_all
  · simp

theorem get_extensions_spec (b : Slice U8) : message.get_extensions b ⦃ r => getExtensions (sV b) = pv sV r ⦄ := by
  unfold message.get_extensions
  step with get_vec_spec as ⟨o, ho⟩
  rcases o with _ | ⟨x, r⟩
  · simp [getExtensions, ho]
  · have : message.MAX_EXTENSIONS.val = 256 := by simp [message.MAX_EXTENSIONS]
    show WP.spec (_ >>= _) _
    step as ⟨m, hm, _⟩
    simp only [getExtensions, ho, pv_some, Option.bind_some, bytesV_len]
    split
    · step as ⟨c, hc⟩
      split
      · step as ⟨j, hj⟩
        rw [if_pos ⟨by simp; scalar_tac, hc.1 ‹_›⟩, show 2 + x.val.length = j.val by scalar_tac]
        exact take_pv b j
      · rw [if_neg fun h => absurd (hc.2 h.2) ‹_›]; simp
    · rw [if_neg fun h => by have := h.1; simp at this; scalar_tac]; simp

@[step] theorem is_extensions_spec (b : Slice U8) :
    message.is_extensions b ⦃ r => r = true ↔ IsExtensions (bytesV b.val) ⦄ := by
  unfold message.is_extensions
  step with get_extensions_spec as ⟨o, ho⟩
  have w := reads_getExtensions.whole (sV b)
  have : IsExtensions (bytesV b.val) ↔ ∃ v, whole getExtensions (sV b) = some v :=
    ⟨fun h => ⟨_, (w _).2 ⟨h, rfl⟩⟩, fun ⟨v, h⟩ => by obtain ⟨a, e⟩ := (w v).1 h; rw [show bytesV b.val = v from e]; exact a⟩
  rw [this]
  rcases o with _ | ⟨x, r⟩
  · simp [whole, ho]
  · have := @sV_nil r
    simp [whole, ho, this, len_zero]

theorem name_chars : ∀ c : BitVec 8, c ∈ ascii "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-._:[]" ↔
    (97 ≤ c.toNat ∧ c.toNat ≤ 122) ∨ (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 58) ∨
    (45 ≤ c.toNat ∧ c.toNat ≤ 46) ∨ c.toNat = 95 ∨ c.toNat = 91 ∨ c.toNat = 93 := by decide +kernel

theorem name_byte_spec (c : U8) : message.name_byte c ⦃ r => r = decide (c.bv ∈
    ascii "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-._:[]") ⦄ := by
  have bt (c l h : U8) : message.between c l h = .ok (decide (l.val ≤ c.val ∧ c.val ≤ h.val)) := by
    unfold message.between; split <;> simp_all
  have e : c.bv.toNat = c.val := rfl
  unfold message.name_byte
  simp only [bt, bind_tc_ok, name_chars, e]
  split_ifs <;> simp only [WP.spec_ok, decide_eq_true_eq] at * <;> rw [Bool.eq_iff_iff] <;>
    simp only [decide_eq_true_eq, true_iff] <;> scalar_tac

@[step] theorem is_name_spec (s : Slice U8) : message.is_name s ⦃ r => r = true ↔ IsName (sV s) ⦄ := by
  unfold message.is_name message.is_name_loop IsName
  dsimp only
  by_cases h : s.val.length = 0
  · rw [show decide (s.len > 0#usize) = false from decide_eq_false (by scalar_tac), loop]
    simp [message.is_name_loop.body, sV_nil.2 h]
  · rw [show decide (s.len > 0#usize) = true from decide_eq_true (by scalar_tac)]
    refine WP.spec_mono (all_loop s message.name_byte (·.bv) (fun c => decide (c ∈
      ascii "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-._:[]")) name_byte_spec) fun r hr => ?_
    have := @sV_nil s
    simp_all [sV, bytesV]

@[step] theorem names_spec (s : Slice U8) (h : s.length < Usize.max) :
    message.names s ⦃ r => r.val.map (bytesV ·.val) = names (sV s) ⦄ := by
  unfold message.names
  have : message.names_loop s (.new _) (.new _) 0#usize ⦃ o p => o.length ≤ s.length ∧
      o.val.map (bytesV ·.val) ++ [bytesV p.val] = names (sV s) ⦄ := by
    unfold message.names_loop
    apply loop.spec_decr_nat (fun x : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec U8 × Usize => s.length - x.2.2.val)
      (fun x => x.2.2.val ≤ s.length ∧ x.1.length ≤ x.2.2.val ∧ x.2.1.length ≤ x.2.2.val ∧
        x.1.val.map (bytesV ·.val) ++ (names (bytesV (s.val.drop x.2.2.val))).modifyHead (bytesV x.2.1.val ++ ·) =
          names (sV s))
    · rintro ⟨o, p, i⟩ ⟨a1, a2, a3, a4⟩
      unfold message.names_loop.body
      dsimp only at a1 a2 a3 a4 ⊢
      split
      · have hi : i.val < s.val.length := by scalar_tac
        step as ⟨c, hc⟩
        rw [List.drop_eq_getElem_cons hi, ← hc, bytesV_cons, names_cons] at a4
        split
        · step as ⟨o', ho⟩
          step as ⟨j, hj⟩
          refine ⟨by scalar_tac, by simp [ho] at *; omega, by simp, ?_, by scalar_tac⟩
          rw [← a4, if_pos (by rw [‹c = 44#u8›]; rfl), ho, hj]
          cases names (bytesV (s.val.drop (i.val + 1))) <;> simp
        · step as ⟨p', hp⟩
          step as ⟨j, hj⟩
          refine ⟨by scalar_tac, by scalar_tac, by simp [hp] at *; omega, ?_, by scalar_tac⟩
          rw [← a4, if_neg fun e => absurd (U8.bv_eq_imp_eq c 44#u8 e) ‹_›, hp, hj]
          cases names _ <;> simp
      · rw [List.drop_of_length_le (by scalar_tac)] at a4
        exact (WP.spec_ok _).2 ⟨by scalar_tac, by simpa [names_nil] using a4⟩
    · cases h : names (sV s) <;> simp [h]
  step as ⟨o, p, h1, h2⟩
  step as ⟨r, hr⟩
  simp [hr, ← h2]

@[step] theorem all_names_spec (l : Slice (alloc.vec.Vec U8)) :
    message.all_names l ⦃ r => r = true ↔ ∀ x ∈ l.val.map (bytesV ·.val), IsName x ⦄ := by
  classical
  unfold message.all_names message.all_names_loop
  refine WP.spec_mono (all_loop l (fun v => message.is_name v.deref) (bytesV ·.val) (fun x => decide (IsName x))
    fun v => WP.spec_mono (is_name_spec _) fun b hb => ?_) fun r hr => by simp [hr]
  rw [Bool.eq_iff_iff, hb]; simp [sV]

@[step] theorem challenge_ok_spec (c : message.Challenge) :
    message.challenge_ok c ⦃ r => r = true ↔ (challengeV c).WF ⦄ := by
  have k : c.kind.val < 2 ^ 16 := c.kind.hBounds
  have tail (h1 : IsName (bytesV c.issuer.val)) (h2 : c.issuer.len ≤ 65535#usize)
      (h3 : c.context.val.length = 0 ∨ c.context.val.length = 32) :
      (if c.origin_info.len ≤ 65535#usize then if c.origin_info.len = 0#usize then Result.ok true else do
        let v ← message.names c.origin_info.deref
        message.all_names v.deref else Result.ok false) ⦃ r => r = true ↔ (challengeV c).WF ⦄ := by
    have h2' : c.issuer.val.length < 2 ^ 16 := by scalar_tac
    simp only [Challenge.WF, challengeV, bytesV_len, k, h1, h2', h3, true_and]
    split
    · have h4 : c.origin_info.val.length < 2 ^ 16 := by scalar_tac
      split
      · have : c.origin_info.val = [] := List.length_eq_zero_iff.1 (by scalar_tac)
        simp [this]
      · have : bytesV c.origin_info.val ≠ [] := by rw [← List.length_pos_iff, bytesV_len]; scalar_tac
        step with names_spec c.origin_info.deref (by simp; scalar_tac) as ⟨v, hv⟩
        step as ⟨r, hr⟩
        simp only [vec_deref, sV] at hv hr
        simp only [hr, hv, this, h4, false_or, and_true]
    · simp; scalar_tac
  unfold message.challenge_ok
  step as ⟨b, hb⟩
  simp only [sV, vec_deref] at hb
  split
  · split
    · split
      · exact tail (hb.1 ‹_›) ‹_› (.inl (by scalar_tac))
      · split
        · exact tail (hb.1 ‹_›) ‹_› (.inr (by scalar_tac))
        · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
          rintro ⟨-, -, -, h, -⟩; simp [challengeV] at h; scalar_tac
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨-, -, h, -⟩; simp [challengeV] at h; scalar_tac
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun h => absurd (hb.2 h.2.1) ‹_›

theorem cast16 {b : Bytes} {k : U64} {r} (h : getBe 2 b = some (k.val, r)) : (UScalar.cast .U16 k).val = k.val := by
  have := ((reads_getBe _ _ _ _).1 h).1
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt this

theorem read_challenge_spec (b : Slice U8) :
    message.read_challenge b ⦃ r => whole getChallenge (sV b) = okV challengeV r ⦄ := by
  unfold message.read_challenge
  step with get_be_spec as ⟨o, h0⟩
  rcases o with _ | ⟨k, b1⟩
  · simp [whole, getChallenge, h0, okV]
  show WP.spec (_ >>= _) _
  step with get_vec_spec as ⟨o, h1⟩
  rcases o with _ | ⟨i, b2⟩
  · simp [whole, getChallenge, h0, h1, okV]
  show WP.spec (_ >>= _) _
  step with get_vec_spec as ⟨o, h2⟩
  rcases o with _ | ⟨c, b3⟩
  · simp [whole, getChallenge, h0, h1, h2, okV]
  show WP.spec (_ >>= _) _
  step with get_vec_spec as ⟨o, h3⟩
  rcases o with _ | ⟨f, b4⟩
  · simp [whole, getChallenge, h0, h1, h2, h3, okV]
  show WP.spec (_ >>= _) _
  step as ⟨x, hx⟩
  step with to_vec_spec as ⟨v, hv⟩
  step with to_vec_spec as ⟨v1, hv1⟩
  step with to_vec_spec as ⟨v2, hv2⟩
  have e : challengeV ⟨x, v, v1, v2⟩ = ⟨k.val, sV i, sV c, sV f⟩ := by
    simp [challengeV, hx, cast16 h0, hv, hv1, hv2]
  have := @sV_nil b4
  split
  · have : b4.val.length = 0 := by scalar_tac
    step as ⟨t, ht⟩
    rw [e] at ht
    split <;> simp_all [whole, getChallenge, okV]
  · have : b4.val.length ≠ 0 := by scalar_tac
    simp only [whole, getChallenge, h0, h1, h2, h3, okV, pv_some, Option.bind_some, WP.spec_ok]
    split <;> simp_all

@[step] theorem write_challenge_spec (c : message.Challenge) (h : (challengeV c).WF) :
    message.write_challenge c ⦃ r => bytesV r.val = (challengeV c).enc ∧ r.length ≤ 131109 ⦄ := by
  obtain ⟨-, -, h1, h2, -, h3⟩ := h
  simp only [challengeV, bytesV_len] at h1 h2 h3
  replace h2 : c.context.val.length ≤ 32 := by omega
  unfold message.write_challenge
  step as ⟨k, hk⟩
  have hk' : k.val = c.kind.val := by scalar_tac
  step as ⟨o, a1, a2⟩
  step with put_vec_spec o c.issuer.deref 2#usize (by simp) (by simp at *; scalar_tac) as ⟨o1, b1, b2⟩
  step with put_vec_spec o1 c.context.deref 1#usize (by simp) (by simp at *; scalar_tac) as ⟨o2, c1, c2⟩
  step with put_vec_spec o2 c.origin_info.deref 2#usize (by simp) (by simp at *; scalar_tac) as ⟨o3, d1, d2⟩
  refine ⟨?_, by simp at *; omega⟩
  rw [d1, c1, b1, a1, hk']
  simp [Challenge.enc, challengeV, vec16_eq, vecN, sV]

@[step] theorem challenge_digest_spec (c : message.Challenge) (h : (challengeV c).WF) :
    message.challenge_digest c ⦃ r => bytesV r.val = sha256 (challengeV c).enc ⦄ := by
  unfold message.challenge_digest
  step as ⟨v, h1, h2⟩
  simpa [vec_deref, h1] using sha256_spec v.deref (by simp at *; scalar_tac)

@[step] theorem bare_spec (s : Slice U8) : message.bare s ⦃ r => bytesV r.val = bare (sV s) ⦄ := by
  unfold message.bare bare
  have l : (ascii ":443").length = 4 := rfl
  dsimp only
  split
  · step as ⟨i, hi, _⟩
    step as ⟨t, ht, _⟩
    step as ⟨u, hu⟩
    step as ⟨b, hb⟩
    have hi' : i.val = (sV s).length - 4 := by simp; scalar_tac
    have : b = true ↔ ascii ":443" <:+ sV s := by
      rw [hb, List.suffix_iff_eq_drop, l, ← hi', ht, hu, bytesV_drop, decide_eq_true_iff, eq_comm]; rfl
    split
    · step as ⟨w, hw, _⟩
      step as ⟨r, hr⟩
      rw [hr, if_pos (this.1 ‹_›), hw, ← hi']; simp [List.slice, bytesV_take]
    · rw [if_neg fun h => absurd (this.2 h) ‹_›]; exact lower_spec s
  · rw [if_neg fun h => by have := h.length_le; rw [l] at this; simp at this; scalar_tac]; exact lower_spec s

@[step] theorem allows_origin_spec (a b : Slice U8) (h : a.length < Usize.max) :
    message.allows_origin a b ⦃ r => r = true ↔ AllowsOrigin (bytesV a.val) (bytesV b.val) ⦄ := by
  unfold message.allows_origin AllowsOrigin
  have := @sV_nil a
  dsimp only
  split
  · simp [this.2 (by scalar_tac)]
  · have ne : bytesV a.val ≠ [] := fun h => by have := this.1 h; scalar_tac
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    unfold message.any_bare message.any_bare_loop
    have := any_loop v.deref (fun x => do
      let y ← message.bare x.deref
      bytes.eq y.deref w.deref) (bytesV ·.val) (fun x => decide (bare x = bare (sV b))) fun x => by
        step as ⟨y, hy⟩
        step as ⟨t, ht⟩
        simp_all [sV]
    simp only [bind_assoc] at this
    exact WP.spec_mono this fun r hr => by simp [hr, hv, ne]

@[step] theorem token_input_spec (t : message.Token) :
    message.token_input t ⦃ r => bytesV r.val = (tokenV t).input ⦄ := by
  unfold message.token_input
  step as ⟨k, hk⟩
  have hk' : k.val = t.kind.val := by scalar_tac
  step as ⟨o, a1, a2⟩
  step as ⟨s, hs⟩
  step with extend_spec o s (by simp_all; scalar_tac) as ⟨o1, h1⟩
  step as ⟨s1, hs1⟩
  step with extend_spec o1 s1 (by simp_all; scalar_tac) as ⟨o2, h2⟩
  step as ⟨s2, hs2⟩
  step with extend_spec o2 s2 (by simp_all; scalar_tac) as ⟨o3, h3⟩
  simp_all [Token.input, tokenV]

@[step] theorem write_token_spec (t : message.Token) : message.write_token t ⦃ r => bytesV r.val = (tokenV t).enc ⦄ := by
  unfold message.write_token
  step as ⟨o, ho⟩
  have : o.val.length = 98 := by simpa [Token.input, tokenV] using congrArg List.length ho
  step as ⟨s, hs⟩
  step with extend_spec o s (by simp_all; scalar_tac) as ⟨o1, h1⟩
  simp_all [Token.enc, tokenV]

theorem get_token_spec (b : Slice U8) : message.get_token b ⦃ r => getToken (sV b) = pv tokenV r ⦄ := by
  unfold message.get_token
  step with get_be_spec as ⟨o, h0⟩
  rcases o with _ | ⟨k, b1⟩
  · simp [getToken, h0]
  show WP.spec (_ >>= _) _
  step with get_array_spec as ⟨o, h1⟩
  rcases o with _ | ⟨x1, b2⟩
  · simp [getToken, h0, h1]
  show WP.spec (_ >>= _) _
  step with get_array_spec as ⟨o, h2⟩
  rcases o with _ | ⟨x2, b3⟩
  · simp [getToken, h0, h1, h2]
  show WP.spec (_ >>= _) _
  step with get_array_spec as ⟨o, h3⟩
  rcases o with _ | ⟨x3, b4⟩
  · simp [getToken, h0, h1, h2, h3]
  show WP.spec (_ >>= _) _
  step with get_array_spec as ⟨o, h4⟩
  rcases o with _ | ⟨x4, b5⟩
  · simp [getToken, h0, h1, h2, h3, h4]
  show WP.spec (_ >>= _) _
  simp only [lift, sylvanite_ct.public_slice, bind_tc_ok, WP.spec_ok]
  simp [getToken, h0, h1, h2, h3, h4, tokenV, cast16 h0]

theorem read_token_spec (b : Slice U8) : message.read_token b ⦃ r => whole getToken (sV b) = okV tokenV r ⦄ := by
  unfold message.read_token
  step with get_token_spec as ⟨o, h⟩
  rcases o with _ | ⟨t, r⟩
  · simp [whole, h, okV]
  have := @sV_nil r
  show WP.spec (if _ then _ else _) _
  split
  · simp [whole, h, okV, this.2 (by scalar_tac)]
  · have : sV r ≠ [] := fun h => by have := this.1 h; scalar_tac
    simp [whole, h, okV, this]

theorem get_request_spec (b : Slice U8) :
    message.get_request b ⦃ r => getRequest (sV b) = okV (fun p => (requestV p.1, sV p.2)) r ⦄ := by
  unfold message.get_request
  step with get_be_spec as ⟨o, h0⟩
  rcases o with _ | ⟨v, b1⟩
  · simp [getRequest, h0, okV]
  show WP.spec (_ >>= _) _
  step as ⟨x, hx⟩
  step with kind_spec as ⟨o, h1⟩
  rw [hx, cast16 h0] at h1
  rcases o with _ | k
  · simp [getRequest, h0, h1, okV]
  dsimp only
  step with get_be_spec as ⟨o, h2⟩
  rcases o with _ | ⟨id, b2⟩
  · simp [getRequest, h0, h1, h2, okV]
  show WP.spec (_ >>= _) _
  step with get_var_spec as ⟨o, h3⟩
  rcases o with _ | ⟨bl, b3⟩
  · simp [getRequest, h0, h1, h2, h3, okV]
  simp only [getRequest, h0, h1, h2, h3, pv_some, Option.bind_some, Option.map_some, bytesV_len]
  have e1 : (kindV k).minRequest = k.min_request.val := rfl
  have e2 : (kindV k).maxRequest = k.max_request.val := rfl
  show WP.spec (if _ then _ else _) _
  split
  · rw [if_pos (.inl (by scalar_tac))]; simp [okV]
  show WP.spec (if bl.len > k.max_request then _ else _) _
  split
  · rw [if_pos (.inr (by scalar_tac))]; simp [okV]
  rw [if_neg (show ¬ (bl.val.length < (kindV k).minRequest ∨ (kindV k).maxRequest < bl.val.length) by scalar_tac)]
  have : (if k.tagged = true then do
      let o5 ← message.get_extensions b3
      Result.ok (true, o5) else do
      let o5 ← bytes.take b3 0#usize
      Result.ok (false, o5)) ⦃ t o => t = k.tagged ∧
      (if (kindV k).tagged then getExtensions (sV b3) else getN 0 (sV b3)) = pv sV o ⦄ := by
    split
    · step with get_extensions_spec as ⟨o, ho⟩; simp [kindV, *]
    · step with take_pv as ⟨o, ho⟩; simp_all [kindV]
  refine WP.spec_bind this fun ⟨t, o⟩ ⟨h4, h5⟩ => ?_
  rw [h5]
  rcases o with _ | ⟨e, b5⟩
  · simp [okV]
  show WP.spec (_ >>= _) _
  step as ⟨i, hi⟩
  step with to_vec_spec as ⟨w, hw⟩
  step with to_vec_spec as ⟨w1, hw1⟩
  have : i.bv = BitVec.ofNat 8 id.val := bv_of_val (by rw [hi, UScalar.cast_val_eq]; rfl)
  simp [okV, requestV, h4, hw, hw1, this]

@[step] theorem read_request_spec (b : Slice U8) : message.read_request b ⦃ r => match r with
    | .Ok x => (requestV x).WF ∧ bytesV b.val = (requestV x).enc
    | .Err _ => ∀ x : Request, x.WF → bytesV b.val ≠ x.enc ⦄ := by
  have w := reads_getRequest.whole (sV b)
  have no (h : whole getRequest (sV b) = none) (x : Request) (a : x.WF) (e : bytesV b.val = x.enc) : False := by
    simpa [h] using (w x).2 ⟨a, e⟩
  unfold message.read_request
  step with get_request_spec as ⟨o, h⟩
  rcases o with ⟨x, r⟩ | e
  · have := @sV_nil r
    show WP.spec (if _ then _ else _) _
    split
    · exact (WP.spec_ok _).2 ((w _).1 (by simp [whole, h, okV, this.2 (by scalar_tac)]))
    · have : sV r ≠ [] := fun h => by have := this.1 h; scalar_tac
      exact (WP.spec_ok _).2 (no (by simp [whole, h, okV, this]))
  · exact (WP.spec_ok _).2 (no (by simp [whole, h, okV]))

@[step] theorem write_request_spec (k : U16) (t : U8) (b e : Slice U8) (hb : b.length ≤ 2 ^ 20) (he : e.length ≤ 256) :
    message.write_request k t b e ⦃ r =>
      bytesV r.val = be 2 k.val ++ [t.bv] ++ vecVar (bytesV b.val) ++ bytesV e.val ⦄ := by
  unfold message.write_request
  step as ⟨x, hx⟩
  have hk' : x.val = k.val := by scalar_tac
  step as ⟨o, a1, a2⟩
  step as ⟨o1, h1⟩
  step with put_var_spec o1 b (by omega) (by simp_all; scalar_tac) as ⟨o2, b1, b2⟩
  step with extend_spec o2 e (by simp_all; scalar_tac) as ⟨o3, h3⟩
  simp_all

@[step] theorem join_requests_spec (l : Slice (alloc.vec.Vec U8)) (h : l.length ≤ 16) (hl : ∀ x ∈ l.val, x.length ≤ 2 ^ 21) :
    message.join_requests l ⦃ r => bytesV r.val = encRequests (l.val.map (bytesV ·.val)) ⦄ := by
  unfold message.join_requests
  have : message.join_requests_loop l (.new _) 0#usize ⦃ a => a.length ≤ 16 * 2 ^ 21 ∧
      bytesV a.val = (l.val.map (bytesV ·.val)).flatten ⦄ := by
    unfold message.join_requests_loop
    apply loop.spec_decr_nat (fun x : alloc.vec.Vec U8 × Usize => l.length - x.2.val)
      (fun x => x.2.val ≤ l.length ∧ x.1.length ≤ x.2.val * 2 ^ 21 ∧
        bytesV x.1.val = ((l.val.take x.2.val).map (bytesV ·.val)).flatten)
    · rintro ⟨a, i⟩ ⟨a1, a2, a3⟩
      unfold message.join_requests_loop.body
      dsimp only at a1 a2 a3 ⊢
      split
      · have hi : i.val < l.val.length := by scalar_tac
        step as ⟨v, hv⟩
        have := hl v (hv ▸ List.getElem_mem hi)
        step with extend_spec a v.deref (by rw [vec_deref]; scalar_tac) as ⟨a', ha⟩
        step as ⟨j, hj⟩
        rw [vec_deref] at ha
        refine ⟨by scalar_tac, by simp [ha] at *; omega, ?_, by scalar_tac⟩
        rw [hj, List.take_succ_eq_append_getElem hi, ← hv, ha, bytesV_app, a3, List.map_append]; simp
      · rw [List.take_of_length_le (by scalar_tac)] at a3
        exact (WP.spec_ok _).2 ⟨by scalar_tac, a3⟩
    · simp
  step as ⟨a, h1, h2⟩
  step with put_var_spec (.new _) a.deref (by simp at *; omega) (by simp at *; scalar_tac)
    as ⟨r, hr, _⟩
  simp [hr, encRequests, sV, h2]

theorem row_prefix {l rs : List Request} {r : Bytes} (h : ∀ x ∈ l, x.WF) (h' : ∀ x ∈ rs, x.WF)
    (e : l.flatMap Request.enc ++ r = rs.flatMap Request.enc) : ∃ t, rs = l ++ t ∧ r = t.flatMap Request.enc := by
  induction l generalizing rs with
  | nil => exact ⟨rs, rfl, e⟩
  | cons x l ih =>
    rcases rs with _ | ⟨y, rs⟩
    · simp [Request.enc_ne_nil] at e
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc] at e
    obtain ⟨rfl, e'⟩ := Request.enc_prefix (h x (by simp)) (h' y (by simp)) e
    obtain ⟨t, rfl, g⟩ := ih (fun z hz => h z (by simp [hz])) (fun z hz => h' z (by simp [hz])) e'
    exact ⟨t, rfl, g⟩

/-- `b` is the row of these requests. -/
def IsRow (b : Bytes) (rs : List Request) : Prop := rs.length ≤ 16 ∧ (∀ r ∈ rs, r.WF) ∧ b = rs.flatMap Request.enc

theorem request_list_spec (b : Slice U8) : message.request_list b ⦃ r => match r with
    | some x => IsRow (sV b) (x.val.map requestV)
    | none => ∀ rs, ¬ IsRow (sV b) rs ⦄ := by
  unfold message.request_list
  have : message.request_list_loop (.new _) b true ⦃ o ok =>
      if ok then IsRow (sV b) (o.val.map requestV) else ∀ rs, ¬ IsRow (sV b) rs ⦄ := by
    unfold message.request_list_loop
    apply loop.spec_decr_nat (fun x : alloc.vec.Vec message.Request × Slice U8 × Bool =>
        x.2.1.length + if x.2.2 then 1 else 0)
      (fun x => if x.2.2 then x.1.length ≤ 16 ∧ (∀ r ∈ x.1.val.map requestV, r.WF) ∧
        sV b = (x.1.val.map requestV).flatMap Request.enc ++ sV x.2.1 else ∀ rs, ¬ IsRow (sV b) rs)
    · rintro ⟨o, r, ok⟩ a
      unfold message.request_list_loop.body
      dsimp only at a ⊢
      split
      · rw [if_pos ‹_›] at a
        obtain ⟨a1, a2, a3⟩ := a
        have pre {rs} (h : IsRow (sV b) rs) := row_prefix a2 h.2.1 (a3.symm.trans h.2.2)
        split
        · have ne : sV r ≠ [] := fun h => by have := sV_nil.1 h; scalar_tac
          step with get_request_spec as ⟨q, hq⟩
          rcases q with ⟨x, more⟩ | e
          · obtain ⟨w, e⟩ := (reads_getRequest _ _ _).1 hq
            have lt : more.val.length < r.val.length := by
              have := congrArg List.length e
              have := List.length_pos_iff.2 (requestV x).enc_ne_nil
              simp at *; omega
            show WP.spec (_ >>= _) _
            step as ⟨o', ho⟩
            have mb : kind.MAX_BATCH.val = 16 := by simp [kind.MAX_BATCH]
            refine ⟨?_, by simp [*]; split <;> omega⟩
            split
            · refine ⟨by simp [ho]; scalar_tac, ?_, by rw [a3, e, ho]; simp⟩
              simpa [ho, or_imp, forall_and] using ⟨by simpa using a2, w⟩
            · intro rs h
              obtain ⟨t, rfl, e'⟩ := pre h
              have := h.1
              have : t = [] := List.length_eq_zero_iff.1 (by rw [List.length_append, List.length_map] at this; scalar_tac)
              exact ne (by rw [e', this]; rfl)
          · refine (WP.spec_ok _).2 ⟨fun rs h => ?_, by simp [*]⟩
            obtain ⟨t, rfl, e'⟩ := pre h
            rcases t with _ | ⟨y, t⟩
            · exact ne e'
            · rw [e', List.flatMap_cons, reads_getRequest.enc (h.2.1 y (by simp))] at hq
              cases hq
        · rw [(sV_nil (s := r)).2 (by scalar_tac)] at a3
          exact (WP.spec_ok _).2 ⟨by simpa using a1, a2, by simpa using a3⟩
      · simpa [*] using a
    · simp
  step as ⟨o, ok, h⟩
  split <;> simp_all

@[step] theorem split_requests_spec (b : Slice U8) : message.split_requests b ⦃ r => match r with
    | .Ok x => IsBatch (bytesV b.val) (x.val.map requestV)
    | .Err _ => ∀ x, ¬ IsBatch (bytesV b.val) x ⦄ := by
  have batch {rs} (h : IsBatch (sV b) rs) : getVar (sV b) = some (rs.flatMap Request.enc, []) := by
    have := length_requests h.1 h.2.1
    exact (reads_getVar _ _ _).2 ⟨by omega, by simpa [encRequests, List.flatMap_def] using h.2.2⟩
  unfold message.split_requests
  step with get_var_spec as ⟨o, h⟩
  rcases o with _ | ⟨l, r⟩
  · exact (WP.spec_ok _).2 fun x hx => by simpa [h] using batch hx
  show WP.spec (if _ then _ else _) _
  split
  · refine (WP.spec_ok _).2 fun x hx => ?_
    have := (sV_nil (s := r)).1 (by simpa [h] using congrArg (Option.map Prod.snd) (batch hx))
    scalar_tac
  · step with request_list_spec as ⟨o, ho⟩
    rcases o with _ | x
    · refine (WP.spec_ok _).2 fun x hx => ho x ⟨hx.1, hx.2.1, ?_⟩
      simpa [h] using congrArg (Option.map Prod.fst) (batch hx)
    · refine (WP.spec_ok _).2 ⟨ho.1, ho.2.1, ?_⟩
      have := ((reads_getVar _ _ _).1 h).2
      rw [ho.2.2, show bytesV r.val = [] from sV_nil.2 (by scalar_tac)] at this
      simpa [encRequests, List.flatMap_def] using this

abbrev optV (o : Option (alloc.vec.Vec U8)) : Option Bytes := o.map (bytesV ·.val)

theorem put_response_spec (out : alloc.vec.Vec U8) (k : U16) (x : Option (alloc.vec.Vec U8))
    (hx : ∀ v ∈ x, v.length ≤ num(31 * fpBytes + digestBytes)) (h : out.length ≤ 2 ^ 20) : message.put_response out k x ⦃ r =>
      bytesV r.val = bytesV out.val ++ encResponse (k.val, optV x) ∧ r.length ≤ out.length + 8545 ⦄ := by
  unfold message.put_response
  rcases x with _ | v
  · step as ⟨r, hr⟩; simp [hr, encResponse]
  · have := hx v rfl
    step as ⟨o, ho⟩
    step as ⟨y, hy⟩
    have hk' : y.val = k.val := by scalar_tac
    step with put_be_spec o y 2#usize (by simp) (by simp_all; scalar_tac) as ⟨o2, a1, a2⟩
    step with extend_spec o2 v.deref (by simp_all; scalar_tac) as ⟨r, hr⟩
    simp_all [encResponse]; omega

@[step] theorem join_responses_spec (ks : Slice U16) (rs : Slice (Option (alloc.vec.Vec U8))) (h : ks.length = rs.length)
    (h2 : rs.length ≤ 16) (h3 : ∀ x ∈ rs.val, ∀ v ∈ x, v.length ≤ num(31 * fpBytes + digestBytes)) : message.join_responses ks rs ⦃ r =>
      bytesV r.val = encResponses ((ks.val.map (·.val)).zip (rs.val.map optV)) ⦄ := by
  unfold message.join_responses
  have : message.join_responses_loop ks rs (.new _) 0#usize ⦃ a => a.length ≤ 16 * 8545 ∧
      bytesV a.val = ((ks.val.map (·.val)).zip (rs.val.map optV)).flatMap encResponse ⦄ := by
    unfold message.join_responses_loop
    apply loop.spec_decr_nat (fun x : alloc.vec.Vec U8 × Usize => rs.length - x.2.val)
      (fun x => x.2.val ≤ rs.length ∧ x.1.length ≤ x.2.val * 8545 ∧
        bytesV x.1.val = (((ks.val.map (·.val)).zip (rs.val.map optV)).take x.2.val).flatMap encResponse)
    · rintro ⟨a, i⟩ ⟨a1, a2, a3⟩
      unfold message.join_responses_loop.body
      dsimp only at a1 a2 a3 ⊢
      split
      · have hi : i.val < rs.val.length := by scalar_tac
        step as ⟨k, hk⟩
        step as ⟨v, hv⟩
        step with put_response_spec a k v (h3 v (hv ▸ List.getElem_mem hi)) (by scalar_tac) as ⟨a', b1, b2⟩
        step as ⟨j, hj⟩
        refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        rw [hj, List.take_succ_eq_append_getElem (by simp; scalar_tac), b1, a3, List.flatMap_append, hk, hv]; simp
      · rw [List.take_of_length_le (by simp; scalar_tac)] at a3
        exact (WP.spec_ok _).2 ⟨by scalar_tac, a3⟩
    · simp
  step as ⟨a, g1, g2⟩
  step with put_var_spec (.new _) a.deref (by simp at *; omega) (by simp at *; scalar_tac)
    as ⟨r, hr, _⟩
  rw [hr, sV, vec_deref, g2]; rfl

theorem get_response_spec (b : Slice U8) (k : kind.Kind) :
    message.get_response b k ⦃ r => getResponse (kindV k) (sV b) = pv optV r ⦄ := by
  unfold message.get_response
  step with get_be_spec as ⟨o, h0⟩
  rcases o with _ | ⟨p, b1⟩
  · simp [getResponse, h0]
  simp only [getResponse, h0, pv_some, Option.bind_some]
  show WP.spec (if _ then _ else _) _
  split
  · rw [if_pos (by scalar_tac)]; simp
  rw [if_neg (by scalar_tac)]
  step with get_be_spec as ⟨o, h1⟩
  rcases o with _ | ⟨v, b2⟩
  · simp [h1]
  show WP.spec (_ >>= _) _
  step with take_pv as ⟨o, h2⟩
  have e : (kindV k).response = k.response.val := rfl
  have e' : (kindV k).value = k.value.val := rfl
  rcases o with _ | ⟨r, b3⟩
  · simp [h1, h2, e]
  simp only [h1, h2, e, e', pv_some, Option.bind_some]
  show WP.spec (if _ then _ else _) _
  split
  · step as ⟨x, hx⟩
    have : x.val = k.value.val := by scalar_tac
    split
    · step with to_vec_spec as ⟨w, hw⟩
      rw [if_pos (by scalar_tac)]; simp [hw]
    · rw [if_neg (by scalar_tac)]; simp
  · rw [if_neg (by scalar_tac)]; simp

theorem response_list_spec (b : Slice U8) (ks : Slice kind.Kind) : message.response_list b ks ⦃ r =>
    whole (getResponses (ks.val.map kindV)) (sV b) = r.map (·.val.map optV) ⦄ := by
  unfold message.response_list
  have : message.response_list_loop ks (.new _) b true 0#usize ⦃ o r ok => getResponses (ks.val.map kindV) (sV b) =
      if ok then some (o.val.map optV, sV r) else none ⦄ := by
    unfold message.response_list_loop
    apply loop.spec_decr_nat (fun x : alloc.vec.Vec (Option (alloc.vec.Vec U8)) × Slice U8 × Bool × Usize =>
        ks.length - x.2.2.2.val)
      (fun x => x.2.2.2.val ≤ ks.length ∧ x.1.length ≤ x.2.2.2.val ∧ getResponses (ks.val.map kindV) (sV b) =
        if x.2.2.1 then (getResponses ((ks.val.drop x.2.2.2.val).map kindV) (sV x.2.1)).map
          fun y => (x.1.val.map optV ++ y.1, y.2) else none)
    · rintro ⟨o, r, ok, i⟩ ⟨a1, a2, a3⟩
      unfold message.response_list_loop.body
      dsimp only at a1 a2 a3 ⊢
      split
      · rw [if_pos ‹_›] at a3
        split
        · have hi : i.val < ks.val.length := by scalar_tac
          step as ⟨k, hk⟩
          step with get_response_spec as ⟨q, hq⟩
          rw [List.drop_eq_getElem_cons hi, ← hk, List.map_cons, getResponses, hq] at a3
          rcases q with _ | ⟨x, more⟩
          · step as ⟨j, hj⟩
            exact ⟨by scalar_tac, by scalar_tac, by simpa using a3, by scalar_tac⟩
          · show WP.spec ((_ >>= _) >>= _) _
            rw [bind_assoc]
            step as ⟨o', ho⟩
            step as ⟨j, hj⟩
            refine ⟨by scalar_tac, by simp [ho] at *; omega, ?_, by scalar_tac⟩
            rw [a3, hj, ho]; simp [Function.comp_def]
        · rw [List.drop_of_length_le (by scalar_tac)] at a3
          simpa [getResponses] using a3
      · simp [*]
    · simp
  step as ⟨o, r, ok, h⟩
  have := @sV_nil r
  split
  · split
    · simp [whole, *, this.2 (by scalar_tac)]
    · have : sV r ≠ [] := fun h => by have := this.1 h; scalar_tac
      rw [if_pos ‹_›] at h
      simp only [whole, h, Option.bind_some, if_neg this, WP.spec_ok, Option.map_none]
  · simp [whole, *]

@[step] theorem split_responses_spec (b : Slice U8) (ks : Slice kind.Kind) : message.split_responses b ks ⦃ r =>
    readResponses (ks.val.map kindV) (bytesV b.val) = okV (·.val.map optV) r ∧ ∀ e, r = .Err e → e = .Malformed ⦄ := by
  unfold message.split_responses readResponses
  step with get_var_spec as ⟨o, h⟩
  rcases o with _ | ⟨l, r⟩
  · simp [whole, h, okV]
  have := @sV_nil r
  show WP.spec (if _ then _ else _) _
  split
  · have : sV r ≠ [] := fun h => by have := this.1 h; scalar_tac
    simp [whole, h, okV, this]
  · step with response_list_spec as ⟨o, ho⟩
    have e : whole getVar (bytesV b.val) = some (sV l) := by simp [whole, h, this.2 (by scalar_tac)]
    rcases o with _ | x <;> simp [e, ho, okV]

theorem decodeBy_whole {α} {p : Parser α} {WF enc} (h : Reads p WF enc) (b) : decodeBy WF enc b = whole p b :=
  Option.ext fun a => by
    rw [h.whole, decodeBy_eq_some fun _ _ x y e => (h.inj (r := []) (r' := []) x y (by simpa using e)).1]

theorem read_challenge_decode (b : Slice U8) :
    message.read_challenge b ⦃ r => decodeBy Challenge.WF Challenge.enc (bytesV b.val) = okV challengeV r ⦄ := by
  rw [decodeBy_whole reads_getChallenge]; exact read_challenge_spec b

theorem read_token_decode (b : Slice U8) :
    message.read_token b ⦃ r => decodeBy Token.WF Token.enc (bytesV b.val) = okV tokenV r ⦄ := by
  rw [decodeBy_whole reads_getToken]; exact read_token_spec b

end Sylvanite.Impl.Tok
