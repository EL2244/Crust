import Refine.Rime.Proof.ParamsAll
import Refine.Rime.Proof.DescribeBytes
import Refine.Rime.Proof.SessionBase
import Refine.Rime.Proof.Frame
import Refine.Rime.Proof.Pack
import Refine.Rime.Proof.Wipe
/-! # describe.rs -/
noncomputable section
namespace Rime.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Encoding Sess
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}

omit X in
theorem key_of {a : Array U8 32#usize} {x : Key} (h : bytes a.val = x.bytes) : key a = x := inj_B.1 ((key_bytes a).trans h)
omit X in
theorem owned_get (l : List (alloc.vec.Vec U8)) (j : ℕ) : (owned l)[j]! = bytes (l[j]!).val := by
  simp only [owned, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> rfl

/-! ## Identity keys -/
theorem identity_seed_spec (hX : Computes φ O) (s : Array U8 32#usize) :
    describe.identity_seed s ⦃ r => key r = hk O (.identity (key s)) ⦄ := by
  have := big
  unfold describe.identity_seed
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_frame "identity" _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, _⟩ => ?_
  refine spec_mono (secret_frame hX a1 _) fun r hr => key_of ?_
  rw [hr, to_slice_val, ← key_bytes]; rfl
theorem identity_key_spec (hX : Computes φ O) (s : Array U8 32#usize) : describe.identity_key s ⦃ r => let xi := hk O (.identity (key s))
    if φ.made xi then Gives r fun k => bytes k.val = (φ.pub xi).bytes else Refuses r .nobody ⦄ := by
  unfold describe.identity_key
  refine spec_bind (identity_seed_spec hX s) fun w hw => spec_bind (hX.identity w) fun vk hv => ?_
  rw [hw] at hv
  have hl := of_bytes hv
  by_cases c : φ.made (hk O (.identity (key s))) = true
  · rw [if_pos c] at hv hl
    rw [if_pos (UScalar.eq_of_val_eq (by simpa using hl))]
    exact (spec_ok _).2 (by dsimp only; rw [if_pos c]; exact ⟨vk, rfl, hv⟩)
  · rw [if_neg c] at hv hl
    rw [if_neg fun e => by have := congrArg UScalar.val e; simp [hl] at this]
    exact (spec_ok _).2 (by dsimp only; rw [if_neg c]; exact ⟨_, rfl, rfl⟩)
omit X in
theorem context_spec (nm : String) (c : Slice U8) (h : bytes c.val = ascii nm) (hl : nm.length ≤ 40) :
    pack.join (Array.to_slice (Array.make 12#usize [114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 107#u8, 101#u8, 121#u8, 103#u8,
      101#u8, 110#u8, 47#u8])) c ⦃ v => bytes v.val = context nm ∧ v.val.length < 256 ⦄ := by
  have := big
  have hc : c.val.length = nm.length := by rw [of_bytes h]; simp [ascii, String.length_toList]
  refine spec_mono (pack_join_spec _ c (by simp; omega)) fun v hv => ⟨?_, by rw [hv]; simp; omega⟩
  rw [hv, bytes_append, h, context, ascii, ascii, String.toList_append, List.map_append]; rfl
theorem sign_as (hX : Computes φ O) (nm : String) (s : Array U8 32#usize) (c m : Slice U8) (rnd : Array U8 32#usize)
    (h : bytes c.val = ascii nm) (hl : nm.length ≤ 40) : describe.identity_sign s c m rnd ⦃ r => Matches r
      (φ.sign (hk O (.identity (key s))) (context nm) (bytes m.val) (key rnd)) .nobody fun x y => bytes x.val = y.bytes ⦄ := by
  unfold describe.identity_sign
  refine spec_bind (identity_seed_spec hX s) fun w hw => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (context_spec nm c h hl) fun v ⟨hv, hv'⟩ => spec_bind (hX.sign w _ m rnd (by simpa using hv')) fun o ho => ?_
  rw [deref_val, hv, hw] at ho
  generalize φ.sign _ _ _ _ = y at ho
  cases o <;> cases y <;> simp at ho
  · exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · exact (spec_ok _).2 ⟨_, rfl, ho⟩
theorem verify_as (hX : Computes φ O) (nm : String) (vk c m sig : Slice U8) (h : bytes c.val = ascii nm) (hl : nm.length ≤ 40) :
    describe.identity_verify vk c m sig ⦃ r => r = true ↔ vk.length = 2592 ∧ sig.length = 4627 ∧
      φ.verify (fixed 2592 vk.val) (context nm) (bytes m.val) (fixed 4627 sig.val) = true ⦄ := by
  unfold describe.identity_verify
  simp only [lift, bind_tc_ok]
  refine spec_bind (context_spec nm c h hl) fun v ⟨hv, _⟩ => spec_mono (hX.verify vk _ m sig) fun r hr => ?_
  rwa [deref_val, hv] at hr
theorem description_hash (hX : Computes φ O) (d : Slice U8) (h : d.val.length < 2 ^ 31) : describe.description_id d
    ⦃ a => bytes a.val = first (O.shake256 (frame "rime/keygen/description" [bytes d.val])) 64 ⦄ := by
  have := big
  unfold describe.description_id
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_frame "description" _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  exact spec_bind (part_frame a0 _ (by omega)) fun f ⟨a1, _⟩ => public_frame hX a1 _
omit X in
theorem params_small (hρ : ρ ∈ served) {p : Description (G φ κ)} (hp : Names p) {d : List U8} (h : bytes d = paramsBytes (wire φ κ) p) :
    d.length < 2 ^ 14 := by
  have := masked_bounds ρ hρ; have := hp.1
  have := params_length p
  rw [of_bytes h]; omega
theorem description_id_spec (hX : Computes φ O) (hρ : ρ ∈ served) {p : Description (G φ κ)} (hp : Names p) (d : Slice U8)
    (h : bytes d.val = paramsBytes (wire φ κ) p) : describe.description_id d ⦃ a => dig a = pid O p ⦄ :=
  spec_mono (description_hash hX d (by have := params_small hρ hp h; omega)) fun a ha => dig_of (by rw [ha, h]; rfl)

/-! ## The keys of a description -/
omit X in
theorem place_of_spec (keys : Slice (alloc.vec.Vec U8)) (vk : Slice U8) (h : keys.val.length < 2 ^ 15) : describe.place_of keys vk
    ⦃ r => r.val = if bytes vk.val ∈ owned keys.val then (owned keys.val).idxOf (bytes vk.val) + 1 else 0 ⦄ := by
  unfold describe.place_of describe.place_of_loop
  refine index_loop _ (fun k (f : U16) => f.val = if bytes vk.val ∈ (owned keys.val).take k then
    ((owned keys.val).take k).idxOf (bytes vk.val) + 1 else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' f hi e hf
    have hi : i.val < keys.val.length := by simpa using hi
    have hi' : i.val < (owned keys.val).length := by simpa [owned] using hi
    have g : (owned keys.val)[i.val] = bytes (keys.val[i.val]!).val := by rw [← owned_get, getElem!_pos]
    unfold describe.place_of_loop.body
    simp only [e, bind_tc_ok, lift]
    rw [List.take_succ_eq_append_getElem hi', g]
    split
    · rename_i c
      have c : bytes vk.val ∉ (owned keys.val).take i.val := fun m => by rw [if_pos m, c] at hf; simp at hf
      refine spec_bind (slice_index keys i hi) fun v hv => spec_bind (same_spec _ vk) fun b hb => ?_
      rw [deref_val, hv] at hb
      split
      · rename_i k
        have k : bytes (keys.val[i.val]!).val = bytes vk.val := by rw [k] at hb; rw [of_decide_eq_true hb.symm]
        step as ⟨w, hw⟩
        refine ⟨_, rfl, ?_⟩
        rw [k, if_pos (by simp), List.idxOf_append, if_neg c, List.idxOf_cons_self, List.length_take]
        scalar_tac
      · rename_i k
        have k : bytes vk.val ≠ bytes (keys.val[i.val]!).val := fun x => k (by rw [hb, Rust.bytes_injective x]; simp)
        exact (spec_ok _).2 ⟨_, rfl, by rw [hf, if_neg c, if_neg (by rw [List.mem_append, List.mem_singleton]; exact fun y => y.elim c k)]⟩
    · rename_i c
      have c : bytes vk.val ∈ (owned keys.val).take i.val := by
        by_contra m; rw [if_neg m] at hf; exact c (UScalar.eq_of_val_eq hf)
      exact (spec_ok _).2 ⟨_, rfl, by rw [hf, if_pos c, if_pos (by simp [c]), List.idxOf_append, if_pos c]⟩
  · intro it it' f e hf
    unfold describe.place_of_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [owned])] at hf
omit X in
theorem read_key_spec (r : pack.Reader) (b : Slice U8) (keys : alloc.vec.Vec (alloc.vec.Vec U8)) (hn : keys.val.length < 2 ^ 15)
    (h : r.at.val ≤ b.length) : describe.read_key r b keys ⦃ x => x.2.1.refusal = r.refusal ∧
      if r.at.val + 2592 ≤ b.length then x.2.1.at.val = r.at.val + 2592 ∧
        owned x.2.2.val = owned keys.val ++ [((bytes b.val).drop r.at.val).take 2592] ∧
        (x.1 = true ↔ ((bytes b.val).drop r.at.val).take 2592 ∉ owned keys.val)
      else x.1 = false ⦄ := by
  have := big
  unfold describe.read_key
  refine spec_bind (reader_take_spec r b _ h) ?_
  rintro ⟨res, q'⟩ ⟨k1, k2⟩
  rw [identity_len] at k2
  split at k2
  · obtain ⟨⟨vk, rfl, hv⟩, k2⟩ := k2
    have ev : bytes vk.val = ((bytes b.val).drop r.at.val).take 2592 := by rw [hv, bytes_take, bytes_drop]
    refine spec_bind (place_of_spec _ _ (by simpa using hn)) fun w hw => ?_
    step as ⟨keys', hk⟩
    simp only [deref_val] at hw
    refine ⟨k1, ?_⟩
    rw [if_pos (by omega), ← ev]
    refine ⟨k2, by rw [hk]; simp [owned], ?_⟩
    rw [decide_eq_true_eq, UScalar.eq_equiv, hw]
    by_cases c : bytes vk.val ∈ owned keys.val
    · rw [if_pos c]; simp [c]
    · rw [if_neg c]; simp [c]
  · obtain ⟨rfl, -⟩ := k2
    exact (spec_ok _).2 ⟨k1, by rw [if_neg (by omega)]⟩
omit X in
theorem read_keys_spec (r : pack.Reader) (b : Slice U8) (n : U16) (hn : n.val < 2 ^ 15) (h : r.at.val ≤ b.length) :
    describe.read_keys r b n ⦃ res r' => r'.refusal = r.refusal ∧
      if r.at.val + 2592 * n.val ≤ b.length ∧ (slices ((bytes b.val).drop r.at.val) 2592 n.val).Nodup then
        r'.at.val = r.at.val + 2592 * n.val ∧ ∃ v, res = .Ok v ∧ owned v.val = slices ((bytes b.val).drop r.at.val) 2592 n.val
      else res = .Err .Malformed ⦄ := by
  have := big
  unfold describe.read_keys describe.read_keys_loop
  refine spec_bind (span_loop steps16 _ (fun k (x : pack.Reader × alloc.vec.Vec (alloc.vec.Vec U8) × Bool) =>
      x.1.refusal = r.refusal ∧ if x.2.2 then x.1.at.val = r.at.val + 2592 * k ∧ x.1.at.val ≤ b.length ∧
        owned x.2.1.val = slices ((bytes b.val).drop r.at.val) 2592 k ∧ (owned x.2.1.val).Nodup
      else ¬ (r.at.val + 2592 * n.val ≤ b.length ∧ (slices ((bytes b.val).drop r.at.val) 2592 n.val).Nodup))
    (fun x => x.1.refusal = r.refusal ∧ if x.2.2 then x.1.at.val = r.at.val + 2592 * n.val ∧ x.1.at.val ≤ b.length ∧
        owned x.2.1.val = slices ((bytes b.val).drop r.at.val) 2592 n.val ∧ (owned x.2.1.val).Nodup
      else ¬ (r.at.val + 2592 * n.val ≤ b.length ∧ (slices ((bytes b.val).drop r.at.val) 2592 n.val).Nodup))
    _ _ _ ⟨rfl, by simpa [owned, slices] using h⟩ ?_ ?_) ?_
  · rintro i it it' ⟨q, keys, fine⟩ - hi e ⟨h1, h2⟩
    unfold describe.read_keys_loop.body
    simp only [e, bind_tc_ok]
    cases fine with
    | false => exact (spec_ok _).2 (.inl ⟨_, rfl, h1, h2⟩)
    | true =>
      obtain ⟨h2, h3, h4, h5⟩ := h2
      dsimp only at h1 h2 h3 h4 h5
      have hl : keys.val.length = i.val := by simpa [owned] using congrArg List.length h4
      simp only [if_true]
      refine spec_bind (read_key_spec q b keys (by omega) h3) ?_
      rintro ⟨fine, q', keys'⟩ ⟨k1, k2⟩
      dsimp only at k1 k2
      refine (spec_ok _).2 (.inl ⟨_, rfl, k1.trans h1, ?_⟩)
      have e' := slices_succ ((bytes b.val).drop r.at.val) 2592 i.val
      rw [List.drop_drop, ← h2, ← h4] at e'
      split at k2
      · obtain ⟨k2, k3, k4⟩ := k2
        cases fine with
        | true =>
          exact ⟨by rw [k2, h2, Nat.mul_succ, Nat.add_assoc], k2 ▸ ‹_›, k3.trans e'.symm, k3 ▸ List.nodup_append.2 ⟨h5, by simp,
            fun a ha a' ha' x => k4.1 rfl (by rw [List.mem_singleton.1 ha'] at x; exact x ▸ ha)⟩⟩
        | false =>
          refine fun x => ?_
          have := slices_nodup (show i.val + 1 ≤ n.val by omega) x.2
          rw [e', List.nodup_append] at this
          exact Bool.false_ne_true (k4.2 fun c => this.2.2 _ c _ (by simp) rfl)
      · subst k2
        intro x
        have := x.1
        omega
  · rintro it it' ⟨q, keys, fine⟩ e h
    unfold describe.read_keys_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  · rintro ⟨q, keys, fine⟩ ⟨h1, h2⟩
    cases fine with
    | false => exact (spec_ok _).2 ⟨h1, by rw [if_neg h2]⟩
    | true =>
      obtain ⟨h2, h3, h4, h5⟩ := h2
      exact (spec_ok _).2 ⟨h1, by rw [if_pos ⟨h2 ▸ h3, h4 ▸ h5⟩]; exact ⟨h2, keys, rfl, h4⟩⟩

/-! ## The row of a description -/
/-- A byte that names a suite of the mode, or nothing that is served. -/
def PlainByte (x t n : ℕ) : Prop := Unserved x t ∨ Ours x n
/-- The suite that a byte names. -/
def suiteNo (j : ℕ) : Option params.Suite :=
  if 14 ≤ j then params.LATER.val[j - 14]? else if 1 ≤ j then params.SUITES.val[j - 1]? else none
omit X in
theorem suite_all (x : U8) : params.Suite.of x ⦃ o => o = suiteNo x.val ⦄ := by
  unfold params.Suite.of suiteNo
  simp only [lift, bind_tc_ok]
  by_cases c : 14 ≤ x.val
  · rw [if_pos (by scalar_tac), if_pos c]
    step as ⟨m, hm⟩
    have hm : m.val = 20 := by simpa using hm
    by_cases l : x.val < 20
    · rw [if_pos (by simp; scalar_tac)]
      step as ⟨i, hi⟩
      step as ⟨s, hs⟩
      rw [hs, ← List.getElem?_eq_getElem]; congr 1; simpa using hi
    · rw [if_neg (by simp; scalar_tac), if_pos (by scalar_tac), if_neg (by simp; scalar_tac), spec_ok, List.getElem?_eq_none (by simp; omega)]
  · rw [if_neg (by scalar_tac), if_neg c]
    by_cases l : 1 ≤ x.val
    · rw [if_pos (by scalar_tac), if_pos l, if_pos (by simp; scalar_tac)]
      step as ⟨i, hi⟩
      step as ⟨s, hs⟩
      rw [hs, ← List.getElem?_eq_getElem]; congr 1; simpa using hi
    · rw [if_neg (by scalar_tac), if_neg l, spec_ok]
omit X in
theorem suite_of (x : U8) (h : 1 ≤ x.val ∧ x.val ≤ 13) : params.Suite.of x ⦃ o => o = params.SUITES.val[x.val - 1]? ⦄ :=
  spec_mono (suite_all x) fun o ho => by rw [ho, suiteNo, if_neg (by omega), if_pos h.1]
omit X in
theorem serves_iff (f : params.Form) (x t : U8) : describe.serves f x t ⦃ r => r = true ↔ (f = .Masked ∨ f = .Flags ∨ x.val < 32) ∧
    (x.val % 128 < 64 ∨ (f = .Masked ∧ 3 ≤ t.val)) ∧ (x.val % 32 ∉ [15, 17, 18, 19] ∨ 128 ≤ x.val) ⦄ := by
  have eq (a b : params.Form) : params.Form.Insts.CoreCmpPartialEqForm.eq a b = ok (decide (a = b)) := by
    cases a <;> cases b <;> simp [params.Form.Insts.CoreCmpPartialEqForm.eq, read_discriminant, params.Form.read_discriminant]
  have sh (j : ℕ) (hj : j < 32) : core.option.Option.is_some_and P.Insts.CoreOpsFunctionFnOnceTupleSuiteBool (suiteNo j)
      params.Suite.shaped = ok (decide (j ∈ [15, 17, 18, 19])) := by
    unfold suiteNo params.LATER params.SUITES; interval_cases j <;> rfl
  unfold describe.serves
  step as ⟨i, hi⟩
  refine spec_bind (suite_all i) fun o ho => ?_
  rw [ho, hi, sh _ (Nat.mod_lt _ (by decide))]
  by_cases c : x.val % 32 ∈ [15, 17, 18, 19] <;> simp only [c, eq, bind_tc_ok, decide_eq_true_eq, decide_true, decide_false, if_true,
    if_false, Bool.false_eq_true, not_true, not_false_iff, and_false, and_true, or_false, false_or, true_or] <;> clear c <;>
    split_ifs <;> step* <;> simp_all <;> scalar_tac
omit X in
theorem unserved (x t n : U8) (k : U16) (h : Unserved x.val t.val) : describe.row_of x t n k ⦃ o => o = none ⦄ := by
  unfold describe.row_of
  step as ⟨i, hi⟩
  refine spec_bind (suite_all i) fun o ho => ?_
  have : o = none ∨ ∃ s, o = some s ∧ ∃ f, params.Suite.form s = ok f ∧ ¬ ((f = .Masked ∨ f = .Flags ∨ x.val < 32) ∧
      (x.val % 128 < 64 ∨ (f = .Masked ∧ 3 ≤ t.val)) ∧ (x.val % 32 ∉ [15, 17, 18, 19] ∨ 128 ≤ x.val)) := by
    rw [ho, hi]; unfold suiteNo params.LATER params.SUITES
    simp only [Unserved] at h
    have lt : x.val % 32 < 32 := Nat.mod_lt _ (by decide)
    generalize x.val % 32 = j at h lt
    interval_cases j <;> first | exact .inl rfl | exact .inr ⟨_, rfl, _, rfl, by simp at h ⊢; omega⟩
  obtain rfl | ⟨s, rfl, f, e, hf⟩ := this
  · simp
  simp only [bind_tc_ok, branch_some, core.convert.IntoFrom.into]
  refine spec_bind (find_any s _ _) fun r hr => ?_
  cases r with
  | none => simp
  | some row =>
    simp only [bind_tc_ok, branch_some, params.Row.form, hr row rfl, e]
    exact spec_bind (serves_iff f x t) fun b hb => by rw [if_neg (hb.not.2 hf)]; simp
omit X in
theorem suite_at (x : U8) (j : U8) (s : params.Suite) (h : j.val = x.val % 32) (h1 : 1 ≤ j.val ∧ j.val ≤ 13)
    (hs : params.SUITES.val[j.val - 1]? = some s) : (x % 32#u8 : Result U8) = ok j ∧ params.Suite.of j = ok (some s) := by
  obtain ⟨i, e, hi⟩ := spec_imp_exists (U8.rem_spec x (y := 32#u8) (by decide))
  obtain ⟨o, e', ho⟩ := spec_imp_exists (suite_of j h1)
  exact ⟨e.trans (congrArg ok (UScalar.eq_of_val_eq (hi.trans h.symm))), by rw [e', ho, hs]⟩
omit X in
theorem suite_cases (hρ : ρ ∈ served) : ∃ j : U8, j.val = (suite ρ).val % 32 ∧ (1 ≤ j.val ∧ j.val ≤ 13) ∧
    params.SUITES.val[j.val - 1]? = some (suiteName ρ) ∧ (32 ≤ (suite ρ).val % 64 ↔ Form.fewer) ∧ (128 ≤ (suite ρ).val ↔ Form.bound) ∧
    (64 ≤ (suite ρ).val % 128 ↔ Form.mode = .wanted) ∧ Ours (suite ρ).val ρ.n := by
  have := (masked_bounds ρ hρ).2.2
  unfold suite suiteName Ours params.SUITES
  cases Form.bound <;> cases Form.fewer <;> cases Form.mode <;> by_cases d : ρ.dist = .uniform <;> simp only [d, reduceCtorEq, if_true, if_false, Bool.false_eq_true]
  all_goals first
    | exact ⟨1#u8, rfl, by decide, rfl, by decide⟩ | exact ⟨5#u8, rfl, by decide, rfl, by decide⟩
    | exact ⟨2#u8, rfl, by decide, rfl, by decide, by decide, by decide, rfl, this⟩
omit X in
theorem row_at (x t n : U8) (k : U16) (hρ : ρ ∈ served) (h1 : byte x = suite ρ) (h2 : t.val = ρ.t) (h3 : n.val = ρ.n)
    (h4 : Form.fewer → k.val = ρ.K) : describe.row_of x t n k ⦃ o => ∃ row ∈ o, IsRow row ρ ⦄ := by
  obtain ⟨j, j1, j2, j3, c1, c2, c3, -⟩ := suite_cases hρ
  have hx : x.val = (suite ρ).val := congrArg Fin.val h1
  rw [← hx] at j1 c1 c2 c3
  obtain ⟨e0, e1⟩ := suite_at x j _ j1 j2 j3
  unfold describe.row_of
  simp only [e0, e1, bind_tc_ok, branch_some, core.convert.IntoFrom.into]
  refine spec_bind (find_served hρ _ _ (by simpa using h2) (by simpa using h3)) ?_
  rintro _ ⟨row, rfl, lo, hi', own, all⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a : Usize, a.val = ρ.K := ⟨⟨BitVec.ofNat _ ρ.K⟩, by
    have := row.attempts.hBounds; exact Nat.mod_eq_of_lt (by simpa using hi'.trans_lt row.attempts.bv.isLt)⟩
  have hr := all a₀ ha₀
  have three : Form.mode = .wanted → 3 ≤ t.val := fun e => by
    obtain ⟨f, -⟩ | ⟨-, -, f⟩ := served_cases hρ
    exacts [absurd (e.symm.trans f) nofun, h2 ▸ f e]
  have sv : describe.serves formName x t ⦃ r => r = true ⦄ := by
    refine spec_mono (serves_iff _ x t) fun r hr => hr.2 ?_
    have out : x.val % 32 ∉ [15, 17, 18, 19] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    refine ⟨(Classical.em (Form.mode = Mode.flags)).elim (fun e => .inr (.inl (formName_flags.2 e))) fun e => .inl (formName_masked.2 e), ?_, .inl out⟩
    by_cases w : Form.mode = .wanted
    · exact .inr ⟨formName_masked.2 (by simp [w]), three w⟩
    · exact .inl (by have := c3.not.2 w; omega)
  have ft : describe.fits x t k row.attempts ⦃ r => r = true ⦄ := by
    unfold describe.fits
    step as ⟨i, hi⟩
    by_cases f : Form.fewer
    · have := c1.2 f; have := h4 f
      rw [if_neg (by scalar_tac)]
      simp only [lift, bind_tc_ok]
      rw [if_pos (by scalar_tac)]
      exact (spec_ok _).2 (decide_eq_true (by scalar_tac))
    · have := c1.not.2 f
      rw [if_pos (by scalar_tac)]; simp
  simp only [bind_tc_ok, branch_some, show params.Row.form row = ok formName from hr.form]
  refine spec_bind sv fun _ e => ?_
  rw [if_pos e]
  refine spec_bind ft fun _ e => ?_
  rw [if_pos e]
  step as ⟨i, hi⟩
  step as ⟨l, hl⟩
  rw [show decide (x ≥ 128#u8) = Form.bound from Bool.eq_iff_iff.2 (by
      rw [← c2, decide_eq_true_eq, ge_iff_le, UScalar.le_equiv]; rfl),
    show decide (i ≥ 64#u8) = decide (Form.mode = .wanted) from decide_eq_decide.2 (by
      rw [← c3, ge_iff_le, UScalar.le_equiv, hi]; rfl)]
  by_cases f : Form.fewer
  · have := c1.2 f
    rw [if_pos (by scalar_tac)]
    simp only [lift, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, all _ (by simpa using h4 f)⟩
  · have := c1.not.2 f
    rw [if_neg (by scalar_tac)]
    exact (spec_ok _).2 ⟨_, rfl, all _ (own f)⟩
omit X in
theorem row_of_spec (x t n : U8) (k : U16) (hx : PlainByte x.val t.val n.val) : describe.row_of x t n k ⦃ o =>
    (∀ row ∈ o, ∃ ρ ∈ served, byte x = suite ρ ∧ t.val = ρ.t ∧ n.val = ρ.n ∧ (Form.fewer → k.val = ρ.K)) ∧
    ∀ ρ ∈ served, byte x = suite ρ → t.val = ρ.t → n.val = ρ.n → (Form.fewer → k.val = ρ.K) → ∃ row ∈ o, IsRow row ρ ⦄ := by
  by_cases c : ∃ ρ ∈ served, byte x = suite ρ ∧ t.val = ρ.t ∧ n.val = ρ.n ∧ (Form.fewer → k.val = ρ.K)
  · obtain ⟨ρ, hρ, h1, h2, h3, h4⟩ := c
    obtain ⟨o, e, -⟩ := spec_imp_exists (row_at x t n k hρ h1 h2 h3 h4)
    rw [e, spec_ok]
    exact ⟨fun _ _ => ⟨ρ, hρ, h1, h2, h3, h4⟩, fun ρ hρ h1 h2 h3 h4 => by have := row_at x t n k hρ h1 h2 h3 h4; rwa [e, spec_ok] at this⟩
  suffices describe.row_of x t n k ⦃ o => o = none ⦄ from
    spec_mono this fun o ho => ⟨by simp [ho], fun ρ hρ h1 h2 h3 h4 => absurd ⟨ρ, hρ, h1, h2, h3, h4⟩ c⟩
  obtain h | h := hx
  · exact unserved x t n k h
  by_cases low : Form.mode = .wanted ∧ t.val < 3
  · refine unserved x t n k (.inr (.inr (.inr (.inl ⟨?_, .inr low.2⟩))))
    simp only [Ours, low.1] at h; split_ifs at h <;> omega
  obtain ⟨j, s, j1, j2, j3, hs, back⟩ : ∃ (j : U8) (s : params.Suite), j.val = x.val % 32 ∧ (1 ≤ j.val ∧ j.val ≤ 13) ∧
      params.SUITES.val[j.val - 1]? = some s ∧ (if Form.mode = .flags then s = .Flags65 ∧ n.val ≤ 5 else s = .Masked65 ∨ s = .Gaussian65) ∧
      ∀ ρ : Row, s = suiteName ρ → byte x = suite ρ := by
    unfold Ours at h; unfold suite suiteName params.SUITES
    have v {y : Fin 256} (e : x.val = y.val) : byte x = y := Fin.ext e
    cases b : Form.bound <;> cases f : Form.fewer <;> cases e : Form.mode <;> simp only [b, e, f, reduceCtorEq, if_true, if_false, Bool.false_eq_true] at h ⊢
    all_goals first
      | exact ⟨2#u8, .Flags65, by rw [h.1]; rfl, by decide, rfl, ⟨rfl, h.2⟩, fun _ _ => v h.1⟩
      | (rcases h with h | h
         · exact ⟨1#u8, .Masked65, by rw [h]; rfl, by decide, rfl, .inl rfl, fun ρ a => by
             by_cases d : ρ.dist = .uniform
             · rw [if_pos d]; exact v h
             · rw [if_neg d] at a; cases a⟩
         · exact ⟨5#u8, .Gaussian65, by rw [h]; rfl, by decide, rfl, .inr rfl, fun ρ a => by
             by_cases d : ρ.dist = .uniform
             · rw [if_pos d] at a; cases a
             · rw [if_neg d]; exact v h⟩)
  obtain ⟨e0, e1⟩ := suite_at x j s j1 j2 j3
  obtain ⟨ρ, hρ, a1, a2, a3⟩ | no := find_sizes s (core.convert.num.FromU16U8.from t) (core.convert.num.FromU16U8.from n)
    (by simpa using hs) fun e => by simp; exact not_lt.1 fun a => low ⟨e, a⟩
  · have a2 : t.val = ρ.t := by simpa using a2
    have a3 : n.val = ρ.n := by simpa using a3
    have hx := back ρ a1
    by_cases f : Form.fewer
    swap
    · exact absurd ⟨ρ, listed_served hρ, hx, a2, a3, fun a => absurd a f⟩ c
    have out : ¬ (ρ.t < k.val ∧ k.val ≤ ρ.K) := fun ⟨lo, hi⟩ =>
      c ⟨{ ρ with K := k.val }, lower_served hρ lo hi fun a => absurd f a, hx, a2, a3, fun _ => rfl⟩
    have big : 32 ≤ x.val % 64 := by have := (suite_fewer ρ).2 f; rwa [← hx] at this
    unfold describe.row_of
    simp only [e0, e1, bind_tc_ok, branch_some, core.convert.IntoFrom.into]
    refine spec_bind (find_row hρ _ a1 _ _ (by simpa using a2) (by simpa using a3)) ?_
    rintro _ ⟨row, rfl, -, hr⟩
    have nofit : describe.fits x t k row.attempts ⦃ r => r = false ⦄ := by
      have : row.attempts.val = ρ.K := hr.attempts
      unfold describe.fits
      step as ⟨i, hi⟩
      rw [if_neg (by scalar_tac)]
      simp only [lift, bind_tc_ok]
      split
      · exact (spec_ok _).2 (decide_eq_false (by scalar_tac))
      · exact (spec_ok _).2 rfl
    simp only [bind_tc_ok, branch_some, show params.Row.form row = ok formName from hr.form]
    refine spec_bind (serves_iff _ x t) fun b _ => ?_
    split
    · exact spec_bind nofit fun _ a => by simp [a]
    · simp
  unfold describe.row_of
  simp only [e0, e1, bind_tc_ok, branch_some, core.convert.IntoFrom.into]
  exact spec_bind no fun o ho => by simp [ho]
omit X in
theorem read_row_spec (r : pack.Reader) (b : Slice U8) (h0 : r.at.val = 0) (hr : r.refusal = .Malformed)
    (hx : 5 ≤ b.length → PlainByte ((bytes b.val)[1]!).val ((bytes b.val)[2]!).val ((bytes b.val)[3]!).val) : describe.read_row r b ⦃ res r' => r'.refusal = .Malformed ∧
      ((res = .Err .Malformed ∧ ¬ (Heads (bytes b.val) ∧ ∃ ρ ∈ served, Named ρ (bytes b.val))) ∨
        ∃ row, res = .Ok row ∧ Heads (bytes b.val) ∧ (∃ ρ ∈ served, Named ρ (bytes b.val)) ∧
          (∀ ρ ∈ served, Named ρ (bytes b.val) → IsRow row ρ) ∧ r'.at.val = nameAt + ((bytes b.val)[4]!).val) ⦄ := by
  have na : (Form.fewer → nameAt = 7) ∧ (¬ Form.fewer → nameAt = 5) := ⟨fun f => if_pos f, fun f => if_neg f⟩
  unfold describe.read_row
  refine spec_bind (reader_array_spec _ r b (by omega)) ?_
  rintro ⟨res, r2⟩ ⟨k1, k2⟩
  rw [hr, h0] at *
  split at k2
  swap
  · obtain ⟨rfl, -⟩ := k2
    refine try_err _ _ ?_
    simp only [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 ⟨k1, .inl ⟨rfl, fun x => by have := x.1.1; simp at *; omega⟩⟩
  rename_i c
  obtain ⟨⟨v, rfl, hv⟩, k2⟩ := k2
  have c : 5 ≤ b.length := by simpa using c
  have lb : (bytes b.val).length = b.length := Rust.bytes_length _
  have g (j : Usize) (k : ℕ) (e : j.val = k) (hj : j.val < 5) : v.index_usize j ⦃ y => byte y = (bytes b.val)[k]! ⦄ :=
    spec_mono (array_index v j hj) fun y hy => by
      rw [← e, hy, bytes_get, hv, List.drop_zero, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (j := (5#usize).val) hj]
  refine try_ok _ _ (spec_bind (g 1#usize 1 rfl (by decide)) fun x ex => ?_)
  have att : describe.read_attempts r2 b x ⦃ res r4 => r4.refusal = .Malformed ∧ r4.at.val ≤ b.length ∧
      ((res = .Err .Malformed ∧ 32 ≤ x.val % 64 ∧ b.length < 7) ∨ ∃ k, res = .Ok k ∧ (x.val % 64 < 32 → r4.at.val = 5) ∧
        (32 ≤ x.val % 64 → r4.at.val = 7 ∧ k.val = Rust.number (((bytes b.val).drop 5).take 2))) ⦄ := by
    have k2 : r2.at.val = 5 := by simpa using k2
    unfold describe.read_attempts
    step as ⟨i, hi⟩
    split
    · refine spec_mono (reader_word_spec r2 b (by omega)) ?_
      rintro ⟨res, r4⟩ ⟨m1, m2⟩
      split at m2
      · obtain ⟨⟨w, rfl, hw⟩, m2⟩ := m2
        exact ⟨m1.trans k1, by omega, .inr ⟨w, rfl, fun _ => by scalar_tac, fun _ => ⟨by omega, k2 ▸ hw⟩⟩⟩
      · exact ⟨m1.trans k1, by rw [m2.2]; omega, .inl ⟨k1 ▸ m2.1, by scalar_tac, by omega⟩⟩
    · exact (spec_ok _).2 ⟨k1, by omega, .inr ⟨_, rfl, fun _ => k2, fun _ => by scalar_tac⟩⟩
  have ex' : x.val = ((bytes b.val)[1]!).val := congrArg Fin.val ex
  refine spec_bind att ?_
  rintro ⟨res, r4⟩ ⟨m1, m2, ⟨rfl, m3⟩ | ⟨k, rfl, m3, m4⟩⟩
  · refine try_err _ _ ?_
    simp only [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 ⟨m1, .inl ⟨rfl, fun y => by have := na.1 (y.1.2.2.1.1 (ex' ▸ m3.1)); have := y.1.2.2.2; omega⟩⟩
  have at4 (f : 32 ≤ x.val % 64 ↔ Form.fewer) : r4.at.val = nameAt := by
    by_cases g : Form.fewer
    exacts [(m4 (f.2 g)).1.trans (na.1 g).symm, (m3 (not_le.1 (f.not.2 g))).trans (na.2 g).symm]
  refine try_ok _ _ (spec_bind (g 4#usize 4 rfl (by decide)) fun l el => ?_)
  have el' : l.val = ((bytes b.val)[4]!).val := congrArg Fin.val el
  have el'' : (core.convert.num.FromUsizeU8.from l).val = l.val := by simp
  simp only [lift, bind_tc_ok]
  refine spec_bind (reader_skip_spec r4 b _ m2) ?_
  rintro ⟨res, r6⟩ ⟨n1, n2⟩
  have n1 := n1.trans m1
  split at n2
  swap
  · rename_i c'
    obtain ⟨rfl, -⟩ := n2
    rw [m1]
    refine try_err _ _ ?_
    simp only [Sess.residual, bind_tc_ok]
    refine (spec_ok _).2 ⟨n1, .inl ⟨rfl, fun y => ?_⟩⟩
    obtain ⟨-, -, y1, y2⟩ := y.1; have := at4 (ex' ▸ y1); omega
  rename_i c'
  obtain ⟨rfl, n2⟩ := n2
  refine try_ok _ _ (spec_bind (g 0#usize 0 rfl (by decide)) fun z ez => ?_)
  split
  · rename_i c''
    refine (spec_ok _).2 ⟨n1, .inl ⟨rfl, fun y => ?_⟩⟩
    have := congrArg Fin.val (ez.trans y.1.2.1)
    simp at c'' this; exact c'' this
  rename_i c''
  refine spec_bind (g 1#usize 1 rfl (by decide)) fun x' ex1 => spec_bind (g 2#usize 2 rfl (by decide)) fun t et =>
    spec_bind (g 3#usize 3 rfl (by decide)) fun n en => spec_bind (row_of_spec x' t n k (by
      rw [show x'.val = _ from congrArg Fin.val ex1, show t.val = _ from congrArg Fin.val et,
        show n.val = _ from congrArg Fin.val en]; exact hx c)) ?_
  have small {ρ : Row} (y : byte x' = suite ρ) : 32 ≤ x.val % 64 ↔ Form.fewer := by
    have := congrArg Fin.val (ex.trans (ex1.symm.trans y))
    rw [byte_val] at this; rw [this]; exact suite_fewer ρ
  have named (ρ : Row) : Named ρ (bytes b.val) ↔ byte x' = suite ρ ∧ t.val = ρ.t ∧ n.val = ρ.n ∧ (Form.fewer → k.val = ρ.K) := by
    rw [Named, ← ex1, show t.val = _ from congrArg Fin.val et, show n.val = _ from congrArg Fin.val en]
    exact and_congr_right fun y => and_congr_right fun _ => and_congr_right fun _ => imp_congr_right fun f => by rw [(m4 ((small y).2 f)).2]
  rintro o ⟨o1, o2⟩
  cases o with
  | none =>
    refine (spec_ok _).2 ⟨n1, .inl ⟨rfl, fun ⟨_, ρ, hρ, y⟩ => ?_⟩⟩
    simpa using o2 ρ hρ ((named ρ).1 y).1 ((named ρ).1 y).2.1 ((named ρ).1 y).2.2.1 ((named ρ).1 y).2.2.2
  | some row =>
    obtain ⟨ρ, hρ, y⟩ := o1 row rfl
    have m3 := at4 (small y.1)
    refine (spec_ok _).2 ⟨n1, .inr ⟨row, rfl, ⟨by omega, ?_, ex' ▸ small y.1, by omega⟩, ⟨ρ, hρ, (named ρ).2 y⟩,
      fun ρ hρ y => ?_, by omega⟩⟩
    · rw [← ez]; simp at c''; exact Fin.ext c''
    · obtain ⟨_, e, h⟩ := o2 ρ hρ ((named ρ).1 y).1 ((named ρ).1 y).2.1 ((named ρ).1 y).2.2.1 ((named ρ).1 y).2.2.2
      exact Option.some.inj e ▸ h
theorem read_spec (hX : Computes φ O) (b : Slice U8) (hb : b.val.length < 2 ^ 31) (hx : 5 ≤ b.length → PlainByte ((bytes b.val)[1]!).val ((bytes b.val)[2]!).val ((bytes b.val)[3]!).val) :
    describe.Description.read b ⦃ r => (r = .Err .Malformed ∧ ¬ Describes (bytes b.val)) ∨ ∃ d, r = .Ok d ∧ Describes (bytes b.val) ∧
      d.bytes.val = b.val ∧ bytes d.pid.val = first (O.shake256 (frame "rime/keygen/description" [bytes b.val])) 64 ∧
      ∀ ρ ∈ served, Named ρ (bytes b.val) → IsRow d.row ρ ∧
        owned d.keys.val = slices ((bytes b.val).drop (nameAt + ((bytes b.val)[4]!).val)) 2592 ρ.n ⦄ := by
  unfold describe.Description.read
  refine spec_bind (reader_new_spec _) fun r ⟨h0, hr⟩ => spec_bind (read_row_spec r b h0 hr hx) ?_
  rintro ⟨res, r2⟩ ⟨k1, ⟨rfl, k2⟩ | ⟨row, rfl, h1, ⟨ρ, hρ, hn⟩, h2, k2⟩⟩
  · refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 (.inl ⟨rfl, fun y => k2 ⟨y.parts.1, y.parts.2.imp fun _ z => ⟨z.1, z.2.1⟩⟩⟩)
  have hrow := h2 ρ hρ hn
  have en := hrow.n
  have := hrow.sizes
  have same (ρ' : Row) (h : Named ρ' (bytes b.val)) : ρ'.n = ρ.n := h.2.2.1.symm.trans hn.2.2.1
  have hl := h1.2.2.2
  have lb : (bytes b.val).length = b.length := Rust.bytes_length _
  refine try_ok _ _ (spec_bind (read_keys_spec r2 b row.n (by omega) (by omega)) ?_)
  rintro ⟨res, r4⟩ ⟨m1, m2⟩
  rw [k2, en] at m2
  split at m2
  swap
  · rename_i c
    subst m2
    refine try_err _ _ ?_
    simp only [Sess.residual]
    refine (spec_ok _).2 (.inl ⟨rfl, fun y => c ?_⟩)
    obtain ⟨ρ', -, y1, y2, y3⟩ := y.parts.2
    rw [same ρ' y1] at y2 y3
    exact ⟨by omega, y3⟩
  rename_i c
  obtain ⟨m2, v, rfl, hv⟩ := m2
  refine try_ok _ _ (spec_bind (reader_done_spec r4 b) fun res e => ?_)
  subst e
  split
  swap
  · rename_i c'
    rw [m1, k1]
    refine try_err _ _ ?_
    simp only [Sess.residual]
    refine (spec_ok _).2 (.inl ⟨rfl, fun y => c' ?_⟩)
    obtain ⟨ρ', -, y1, y2, -⟩ := y.parts.2
    rw [same ρ' y1] at y2
    omega
  rename_i c'
  refine try_ok _ _ (spec_bind (to_vec_spec b) fun w hw => spec_bind (description_hash hX b hb) fun a ha => (spec_ok _).2 ?_)
  exact .inr ⟨_, rfl, describes_of hρ h1 hn ⟨by omega, c.2⟩, hw, ha, fun ρ' hρ' y => ⟨h2 ρ' hρ' y, by rw [same ρ' y]; exact hv⟩⟩
theorem read_desc (hX : Computes φ O) (hρ : ρ ∈ served) {p : Description (G φ κ)} (hp : Names p) (d : Slice U8)
    (h : bytes d.val = paramsBytes (wire φ κ) p) : describe.Description.read d ⦃ r => Gives r (IsDesc O · p) ⦄ := by
  obtain ⟨-, h2, -, h4⟩ := described hρ p.name ((parties (G φ κ)).map p.keys) hp.1 (by simp)
  rw [← params_eq, ← h] at h2 h4
  refine spec_mono (read_spec hX d (by have := params_small hρ hp h; omega) fun _ => ?_) ?_
  · rw [h2.1, h2.2.2.1]; exact .inr (suite_cases hρ).choose_spec.2.2.2.2.2.2
  rintro r (⟨-, y⟩ | ⟨x, rfl, -, e1, e2, e3⟩)
  · exact absurd (h ▸ params_describes hρ hp) y
  · exact ⟨x, rfl, (e3 ρ hρ h2).1, hp, e1 ▸ h, ((e3 ρ hρ h2).2.trans h4).trans (keys_map p), dig_of (by rw [e2, h]; rfl)⟩
theorem read_refused (hX : Computes φ O) (d : Slice U8) (hd : d.length < 2 ^ 31)
    (hx : ∀ x ∈ (bytes d.val)[1]?, ∀ t ∈ (bytes d.val)[2]?, ∀ n ∈ (bytes d.val)[3]?, Unserved x.val t.val ∨ Ours x.val n.val) (h : ¬ Describes (bytes d.val)) :
    describe.Description.read d ⦃ r => r = .Err .Malformed ⦄ := by
  refine spec_mono (read_spec hX d hd fun c => ?_) ?_
  · have hl : 3 < (bytes d.val).length := by simp at c ⊢; omega
    have := hx _ (List.getElem?_eq_getElem (by omega)) _ (List.getElem?_eq_getElem (by omega)) _ (List.getElem?_eq_getElem hl)
    rw [getElem!_pos _ 1 (by omega), getElem!_pos _ 2 (by omega), getElem!_pos _ 3 hl]
    exact this
  rintro r (⟨y, -⟩ | ⟨x, -, y, -⟩)
  exacts [y, absurd y h]

/-! ## Parties -/
omit X in
theorem key_desc {d p} (hd : IsDesc O d p) {j : U16} {i : Party (G φ κ)} (h : IsParty j i) :
    describe.Description.key d j ⦃ r => bytes r.val = B.bytes (n := 2592) (p.keys i) ⦄ := by
  have hl : d.keys.val.length = ρ.n := by simpa [owned] using congrArg List.length hd.keys
  have h1 : j.val = i.val + 1 := h
  have h2 : i.val < ρ.n := i.isLt
  unfold describe.Description.key
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  have ea : a.val = i.val := by scalar_tac
  refine spec_bind (vec_index _ a (by omega)) fun v hv => (spec_ok _).2 ?_
  rw [deref_val, hv, ← owned_get, hd.keys, ea, getElem!_pos _ _ (by simpa using h2)]
  simp [parties]
theorem party_of_desc (hX : Computes φ O) {d p} (hd : IsDesc O d p) (s : Array U8 32#usize) : describe.Description.party_of d s
    ⦃ r => ((∀ i, ¬ Lists O p i (key s)) → Refuses r .nobody) ∧ ∀ i, Lists O p i (key s) → Gives r (IsParty · i) ⦄ := by
  have hl : d.keys.val.length = ρ.n := by simpa [owned] using congrArg List.length hd.keys
  have := hd.row.sizes
  unfold describe.Description.party_of
  refine spec_bind (identity_key_spec hX s) fun r hr => ?_
  dsimp only at hr
  split at hr
  swap
  · rename_i c
    obtain ⟨e, rfl, he⟩ := hr
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 ⟨fun _ => ⟨e, rfl, he⟩, fun i hi => absurd hi.1 c⟩
  rename_i c
  obtain ⟨vk, rfl, hv⟩ := hr
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine try_ok _ _ (spec_bind (place_of_spec _ _ (by simp; omega)) fun w hw => ?_)
  simp only [deref_val, hd.keys, hv] at hw
  have nd : ((parties (G φ κ)).map fun j => B.bytes (n := 2592) (p.keys j)).Nodup :=
    parties_nodup.map fun _ _ e => hd.names.2 (inj_B.1 e)
  have at' (i : Party (G φ κ)) (hi : Lists O p i (key s)) : w.val = i.val + 1 := by
    rw [hw, ← hi.2, if_pos (List.mem_map_of_mem (mem_parties i)), idxOf_of_get nd (k := i.val) (by simp [parties])]
  split
  · rename_i z
    exact (spec_ok _).2 ⟨fun _ => ⟨_, rfl, rfl⟩, fun i hi => by have := at' i hi; rw [z] at this; simp at this⟩
  · rename_i z
    refine (spec_ok _).2 ⟨fun hn => absurd (UScalar.eq_of_val_eq ?_) z, fun i hi => ⟨w, rfl, at' i hi⟩⟩
    rw [hw, if_neg]; · rfl
    intro m
    obtain ⟨j, -, e⟩ := List.mem_map.1 m
    exact hn j ⟨c, inj_B.1 e⟩
end Rime.Tie
