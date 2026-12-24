import Refine.RimeOpen.Proof.DescribeBytes
import Refine.RimeOpen.Proof.GroupAbs
import Refine.RimeOpen.Proof.Frame
import Refine.Rime.Proof.Describe
/-! # describe.rs, in the open form -/
noncomputable section
namespace Rime.Tie.OpenTie
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Encoding Sess
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ}

/-! ## Identity keys and the name of a description -/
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
omit X in
theorem params_small (hℓ : ℓ ∈ lines) {p : Description (G φ κ)} (hp : Names p) {d : List U8} (h : bytes d = paramsBytes (wire φ κ) p) :
    d.length < 2 ^ 14 := by
  have := line_bounds ℓ hℓ; have := hp.1
  rw [of_bytes h, params_length]; omega
theorem description_id_spec (hX : Computes φ O) (hℓ : ℓ ∈ lines) {p : Description (G φ κ)} (hp : Names p) (d : Slice U8)
    (h : bytes d.val = paramsBytes (wire φ κ) p) : describe.description_id d ⦃ a => dig a = pid O p ⦄ :=
  spec_mono (description_hash hX d (by have := params_small hℓ hp h; omega)) fun a ha => dig_of (by rw [ha, h]; rfl)

/-! ## The row of a description -/
/-- The byte 9, or a byte that names nothing that is served. -/
def OpenByte (x t : ℕ) : Prop := Unserved x t ∨ x = 9
omit X in
theorem row_at (x t n : U8) (k : U16) (hℓ : ℓ ∈ lines) (h1 : byte x = 9) (h2 : t.val = ℓ.t) (h3 : n.val = ℓ.n) :
    describe.row_of x t n k ⦃ o => ∃ row ∈ o, IsLine row ℓ ⦄ := by
  have hx : x.val = 9 := congrArg Fin.val h1
  obtain ⟨e0, e1⟩ := suite_at x 9#u8 .Open65 (by rw [hx]; rfl) (by decide) (by unfold params.SUITES; rfl)
  unfold describe.row_of
  simp only [e0, e1, bind_tc_ok, branch_some, core.convert.IntoFrom.into]
  refine spec_bind (find_row hℓ _ _ (by simpa using h2) (by simpa using h3)) ?_
  rintro _ ⟨row, rfl, hr⟩
  have sv : describe.serves .Open x t ⦃ r => r = true ⦄ := by
    exact spec_mono (Rime.Tie.serves_iff .Open x t) fun r e => e.2 (by simp [hx])
  have ft : describe.fits x t k row.attempts ⦃ r => r = true ⦄ := by
    unfold describe.fits
    step as ⟨i, hi⟩
    rw [if_pos (by scalar_tac)]; simp
  simp only [bind_tc_ok, branch_some, hr.form]
  refine spec_bind sv fun _ e => ?_
  rw [if_pos e]
  refine spec_bind ft fun _ e => ?_
  rw [if_pos e]
  step as ⟨i, hi⟩
  step as ⟨l, hl⟩
  rw [if_neg (by scalar_tac)]
  refine (spec_ok _).2 ⟨_, rfl, ?_⟩
  rw [show decide (x ≥ 128#u8) = row.bound from (decide_eq_false (by scalar_tac)).trans hr.bound.symm,
    show decide (i ≥ 64#u8) = row.wanted from (decide_eq_false (by scalar_tac)).trans hr.wanted.symm]
  exact hr
omit X in
theorem row_of_spec (x t n : U8) (k : U16) (hx : OpenByte x.val t.val) : describe.row_of x t n k ⦃ o =>
    (∀ row ∈ o, ∃ ℓ ∈ lines, byte x = 9 ∧ t.val = ℓ.t ∧ n.val = ℓ.n) ∧
    ∀ ℓ ∈ lines, byte x = 9 → t.val = ℓ.t → n.val = ℓ.n → ∃ row ∈ o, IsLine row ℓ ⦄ := by
  by_cases c : ∃ ℓ ∈ lines, byte x = 9 ∧ t.val = ℓ.t ∧ n.val = ℓ.n
  · obtain ⟨ℓ, hℓ, h1, h2, h3⟩ := c
    obtain ⟨o, e, -⟩ := spec_imp_exists (row_at x t n k hℓ h1 h2 h3)
    rw [e, spec_ok]
    exact ⟨fun _ _ => ⟨ℓ, hℓ, h1, h2, h3⟩, fun ℓ hℓ h1 h2 h3 => by have := row_at x t n k hℓ h1 h2 h3; rwa [e, spec_ok] at this⟩
  suffices describe.row_of x t n k ⦃ o => o = none ⦄ from
    spec_mono this fun o ho => ⟨by simp [ho], fun ℓ hℓ h1 h2 h3 => absurd ⟨ℓ, hℓ, h1, h2, h3⟩ c⟩
  obtain h | h := hx
  · exact unserved x t n k h
  obtain ⟨e0, e1⟩ := suite_at x 9#u8 .Open65 (by rw [h]; rfl) (by decide) (by unfold params.SUITES; rfl)
  obtain ⟨ℓ, hℓ, a2, a3⟩ | no := find_sizes (core.convert.num.FromU16U8.from t) (core.convert.num.FromU16U8.from n)
  · exact absurd ⟨ℓ, hℓ, Fin.ext h, by simpa using a2, by simpa using a3⟩ c
  unfold describe.row_of
  simp only [e0, e1, bind_tc_ok, branch_some, core.convert.IntoFrom.into]
  exact spec_bind no fun o ho => by simp [ho]
omit X in
theorem read_row_spec (r : pack.Reader) (b : Slice U8) (h0 : r.at.val = 0) (hr : r.refusal = .Malformed)
    (hx : 5 ≤ b.length → OpenByte ((bytes b.val)[1]!).val ((bytes b.val)[2]!).val) : describe.read_row r b ⦃ res r' => r'.refusal = .Malformed ∧
      ((res = .Err .Malformed ∧ ¬ (Headed (bytes b.val) ∧ ∃ ℓ ∈ lines, Named ℓ (bytes b.val))) ∨
        ∃ row, res = .Ok row ∧ Headed (bytes b.val) ∧ (∃ ℓ ∈ lines, Named ℓ (bytes b.val)) ∧
          (∀ ℓ ∈ lines, Named ℓ (bytes b.val) → IsLine row ℓ) ∧ r'.at.val = 5 + ((bytes b.val)[4]!).val) ⦄ := by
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
      ((res = .Err .Malformed ∧ 32 ≤ x.val % 64) ∨ ∃ k, res = .Ok k ∧ (x.val % 64 < 32 → r4.at.val = 5)) ⦄ := by
    unfold describe.read_attempts
    step as ⟨i, hi⟩
    split
    · refine spec_mono (reader_word_spec r2 b (by simp at k2; omega)) ?_
      rintro ⟨res, r4⟩ ⟨m1, m2⟩
      split at m2
      · obtain ⟨⟨w, rfl, -⟩, m2⟩ := m2
        exact ⟨m1.trans k1, by omega, .inr ⟨w, rfl, fun _ => by scalar_tac⟩⟩
      · exact ⟨m1.trans k1, by rw [m2.2]; simp at k2; omega, .inl ⟨k1 ▸ m2.1, by scalar_tac⟩⟩
    · exact (spec_ok _).2 ⟨k1, by simp at k2; omega, .inr ⟨_, rfl, fun _ => by simpa using k2⟩⟩
  have ex' : x.val = ((bytes b.val)[1]!).val := congrArg Fin.val ex
  refine spec_bind att ?_
  rintro ⟨res, r4⟩ ⟨m1, m2, ⟨rfl, m3⟩ | ⟨k, rfl, m3⟩⟩
  · refine try_err _ _ ?_
    simp only [Sess.residual, bind_tc_ok]
    exact (spec_ok _).2 ⟨m1, .inl ⟨rfl, fun y => by have := y.1.2.2.1; omega⟩⟩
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
    obtain ⟨-, -, y1, y2⟩ := y.1; omega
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
      rw [show x'.val = _ from congrArg Fin.val ex1, show t.val = _ from congrArg Fin.val et]; exact hx c)) ?_
  have named (ℓ : Line) : Named ℓ (bytes b.val) ↔ byte x' = 9 ∧ t.val = ℓ.t ∧ n.val = ℓ.n := by
    rw [Named, ex1, show t.val = _ from congrArg Fin.val et, show n.val = _ from congrArg Fin.val en]
  rintro o ⟨o1, o2⟩
  cases o with
  | none =>
    refine (spec_ok _).2 ⟨n1, .inl ⟨rfl, fun ⟨_, ℓ, hℓ, y⟩ => ?_⟩⟩
    simpa using o2 ℓ hℓ ((named ℓ).1 y).1 ((named ℓ).1 y).2.1 ((named ℓ).1 y).2.2
  | some row =>
    obtain ⟨ℓ, hℓ, y⟩ := o1 row rfl
    have small : x.val % 64 < 32 := by
      have := congrArg Fin.val (ex.trans (ex1.symm.trans y.1))
      rw [byte_val] at this; rw [this]; decide
    have m3 := m3 small
    refine (spec_ok _).2 ⟨n1, .inr ⟨row, rfl, ⟨by omega, ?_, ex' ▸ small, by omega⟩, ⟨ℓ, hℓ, (named ℓ).2 y⟩,
      fun ℓ hℓ y => ?_, by omega⟩⟩
    · rw [← ez]; simp at c''; exact Fin.ext c''
    · obtain ⟨_, e, h⟩ := o2 ℓ hℓ ((named ℓ).1 y).1 ((named ℓ).1 y).2.1 ((named ℓ).1 y).2.2
      exact Option.some.inj e ▸ h
theorem read_spec (hX : Computes φ O) (b : Slice U8) (hb : b.val.length < 2 ^ 31) (hx : 5 ≤ b.length → OpenByte ((bytes b.val)[1]!).val ((bytes b.val)[2]!).val) :
    describe.Description.read b ⦃ r => (r = .Err .Malformed ∧ ¬ Describes (bytes b.val)) ∨ ∃ d, r = .Ok d ∧ Describes (bytes b.val) ∧
      d.bytes.val = b.val ∧ bytes d.pid.val = first (O.shake256 (frame "rime/keygen/description" [bytes b.val])) 64 ∧
      ∀ ℓ ∈ lines, Named ℓ (bytes b.val) → IsLine d.row ℓ ∧
        owned d.keys.val = slices ((bytes b.val).drop (5 + ((bytes b.val)[4]!).val)) 2592 ℓ.n ⦄ := by
  unfold describe.Description.read
  refine spec_bind (reader_new_spec _) fun r ⟨h0, hr⟩ => spec_bind (read_row_spec r b h0 hr hx) ?_
  rintro ⟨res, r2⟩ ⟨k1, ⟨rfl, k2⟩ | ⟨row, rfl, h1, ⟨ℓ, hℓ, hn⟩, h2, k2⟩⟩
  · refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 (.inl ⟨rfl, fun y => k2 ⟨y.parts.1, y.parts.2.imp fun _ z => ⟨z.1, z.2.1⟩⟩⟩)
  have hrow := h2 ℓ hℓ hn
  have en := hrow.n
  have := hrow.sizes
  have same (ℓ' : Line) (h : Named ℓ' (bytes b.val)) : ℓ'.n = ℓ.n := h.2.2.symm.trans hn.2.2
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
    obtain ⟨ℓ', -, y1, y2, y3⟩ := y.parts.2
    rw [same ℓ' y1] at y2 y3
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
    obtain ⟨ℓ', -, y1, y2, -⟩ := y.parts.2
    rw [same ℓ' y1] at y2
    omega
  rename_i c'
  refine try_ok _ _ (spec_bind (to_vec_spec b) fun w hw => spec_bind (description_hash hX b hb) fun a ha => (spec_ok _).2 ?_)
  exact .inr ⟨_, rfl, describes_of hℓ h1 hn ⟨by omega, c.2⟩, hw, ha, fun ℓ' hℓ' y => ⟨h2 ℓ' hℓ' y, by rw [same ℓ' y]; exact hv⟩⟩
theorem read_desc (hX : Computes φ O) (hℓ : ℓ ∈ lines) {p : Description (G φ κ)} (hp : Names p) (d : Slice U8)
    (h : bytes d.val = paramsBytes (wire φ κ) p) : describe.Description.read d ⦃ r => Gives r (IsDesc O · p) ⦄ := by
  obtain ⟨-, h2, -, h4⟩ := described hℓ p.name ((parties (G φ κ)).map p.keys) hp.1 (by simp)
  rw [← params_eq, ← h] at h2 h4
  refine spec_mono (read_spec hX d (by have := params_small hℓ hp h; omega) fun _ => ?_) ?_
  · rw [h2.1]; exact .inr rfl
  rintro r (⟨-, y⟩ | ⟨x, rfl, -, e1, e2, e3⟩)
  · exact absurd (h ▸ params_describes hℓ hp) y
  · exact ⟨x, rfl, (e3 ℓ hℓ h2).1, hp, e1 ▸ h, ((e3 ℓ hℓ h2).2.trans h4).trans (keys_map p), dig_of (by rw [e2, h]; rfl)⟩
theorem read_refused (hX : Computes φ O) (d : Slice U8) (hd : d.length < 2 ^ 31)
    (hx : ∀ x ∈ (bytes d.val)[1]?, ∀ t ∈ (bytes d.val)[2]?, Unserved x.val t.val ∨ x.val = 9) (h : ¬ Describes (bytes d.val)) :
    describe.Description.read d ⦃ r => r = .Err .Malformed ⦄ := by
  refine spec_mono (read_spec hX d hd fun c => ?_) ?_
  · have hl : 3 < (bytes d.val).length := by simp at c ⊢; omega
    have := hx _ (List.getElem?_eq_getElem (by omega)) _ (List.getElem?_eq_getElem (by omega))
    rw [getElem!_pos _ 1 (by omega), getElem!_pos _ 2 (by omega)]
    exact this
  rintro r (⟨y, -⟩ | ⟨x, -, y, -⟩)
  exacts [y, absurd y h]

/-! ## Parties -/
omit X in
theorem key_desc {d p} (hd : IsDesc O d p) {j : U16} {i : Party (G φ κ)} (h : IsParty j i) :
    describe.Description.key d j ⦃ r => bytes r.val = B.bytes (n := 2592) (p.keys i) ⦄ := by
  have hl : d.keys.val.length = ℓ.n := by simpa [owned] using congrArg List.length hd.keys
  have h1 : j.val = i.val + 1 := h
  have h2 : i.val < ℓ.n := i.isLt
  unfold describe.Description.key
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  have ea : a.val = i.val := by scalar_tac
  refine spec_bind (vec_index _ a (by omega)) fun v hv => (spec_ok _).2 ?_
  rw [deref_val, hv, ← owned_get, hd.keys, ea, getElem!_pos _ _ (by simpa using h2)]
  simp [parties]
theorem party_of_desc (hX : Computes φ O) {d p} (hd : IsDesc O d p) (s : Array U8 32#usize) : describe.Description.party_of d s
    ⦃ r => ((∀ i, ¬ Lists O p i (key s)) → Refuses r .nobody) ∧ ∀ i, Lists O p i (key s) → Gives r (IsParty · i) ⦄ := by
  have hl : d.keys.val.length = ℓ.n := by simpa [owned] using congrArg List.length hd.keys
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
end Rime.Tie.OpenTie
