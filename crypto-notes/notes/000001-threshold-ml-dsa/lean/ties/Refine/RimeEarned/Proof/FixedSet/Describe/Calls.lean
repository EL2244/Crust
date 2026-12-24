import Refine.RimeEarned.Proof.FixedSet.Base
import Refine.RimeEarned.Proof.Rows
import Refine.Rime.Proof.Lengths
/-! # Identity keys, and the parts of a description -/
noncomputable section
namespace Refine.RimeEarned.FixedSet
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

omit [rime_earned.Ext] in
theorem leave {T : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
omit [rime_earned.Ext] in
/-- The operator ? on a result that matches s. -/
theorem try_gives {α β γ δ : Type} {P : α → β → Prop} {Q : γ → δ → Prop} {r : Res α} {s : Except Why β} (h : Gives P r s)
    {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result (Res γ)}
    {g : β → Except Why δ} (hb : ∀ e, f (.Break (.Err e)) = ok (.Err e))
    (hk : ∀ a b, P a b → s = .ok b → f (.Continue a) ⦃ (Gives Q · (g b)) ⦄) :
    (core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ (Gives Q · (s >>= g)) ⦄ := by
  rcases r with a | e <;> rcases s with w | b <;> simp only [gives_ok, gives_err, gives_ok_err, gives_err_ok] at h
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]; exact hk a b h rfl
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, hb]; exact (spec_ok _).2 h
theorem ascii_append (s t : String) : ascii (s ++ t) = ascii s ++ ascii t := by simp [ascii, String.toList_append]
theorem identity_seed_spec (C : Computes φ) (s) :
    describe.identity_seed s ⦃ k => bytes k.val = φ.HK "identity" [bytes s.val] 32 ⦄ := by
  have := usize_big
  unfold describe.identity_seed
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_spec _ "identity" (by decide) (by simp)) fun f ⟨h, l⟩ => ?_
  refine spec_bind (part_spec h _ (by rw [l]; simp; omega)) fun f1 ⟨h1, _⟩ => ?_
  exact spec_mono (secret_spec C h1 _) fun a e => by simpa [Head.hash] using e
theorem description_id_spec (C : Computes φ) (b : Slice U8) (hb : b.length < 2 ^ 31) :
    describe.description_id b ⦃ (bytes ·.val = φ.HK "description" [bytes b.val]) ⦄ := by
  have := usize_big
  unfold describe.description_id
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_spec _ "description" (by decide) (by simp)) fun f ⟨h, l⟩ => ?_
  refine spec_bind (part_spec h _ (by omega)) fun f1 ⟨h1, _⟩ => ?_
  exact spec_mono (public_spec C h1 _) fun a e => by simpa [Head.hash] using e
theorem identity_key_spec (C : Computes φ) (s) : describe.identity_key s ⦃ (Gives Same · (identityKey φ (bytes s.val))) ⦄ := by
  unfold describe.identity_key
  simp only [lift, bind_tc_ok, identityKey]
  step as ⟨z, hz⟩
  have ez : z = true ↔ bytes s.val = List.replicate 32 0 := by
    rw [hz, show (List.replicate 32 0 : Bytes) = bytes (List.replicate 32 0#u8) from rfl, bytes_inj]; simp
  split
  · next h => rw [need_neg fun k => k (ez.1 h)]; exact (spec_ok _).2 rfl
  next h =>
  rw [need_pos fun k => h (ez.2 k)]
  show _ ⦃ (Gives Same · (need _ _ >>= _)) ⦄
  refine spec_bind (identity_seed_spec C s) fun w hw => spec_bind (C.identity w) fun vk ⟨_, hv⟩ => ?_
  have l : (φ.identity (φ.HK "identity" [bytes s.val] 32)).length = vk.val.length := by rw [← hw, ← hv, bytes_length]
  have c : ext.IDENTITY.val = 2592 := by simp [ext.IDENTITY]
  split
  · next e =>
    have : vk.val.length = 2592 := by rw [← c, ← e]; simp
    rw [need_pos (by omega)]
    exact (spec_ok _).2 (hw ▸ hv)
  · next e =>
    have : vk.val.length ≠ 2592 := fun h => e (UScalar.eq_of_val_eq (by simp [h, c]))
    rw [need_neg (by omega)]
    exact (spec_ok _).2 rfl
/-- The context of a signature under an identity key. -/
theorem context_spec (c : Slice U8) (t : String) (hc : bytes c.val = ascii t ∧ c.length ≤ 40) :
    pack.join (Array.make 12#usize [114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 107#u8, 101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 47#u8]).to_slice c
    ⦃ v => bytes v.deref.val = ascii ("rime/keygen/" ++ t) ∧ v.deref.length < 256 ⦄ := by
  have := usize_big
  have l : c.val.length ≤ 40 := hc.2
  refine spec_mono (join_spec _ c (by simp; omega)) fun v e => ?_
  refine ⟨?_, by simp [Slice.length, e]; omega⟩
  rw [deref_val, e, bytes_append, hc.1, ascii_append]; congr 1
theorem identity_sign_spec (C : Computes φ) (s) (c : Slice U8) (t : String) (hc : bytes c.val = ascii t ∧ c.length ≤ 40) (msg rnd) :
    describe.identity_sign s c msg rnd ⦃ (Gives (fun v z => Same v z ∧ v.length = 4627) ·
      (identitySign φ (bytes s.val) t (bytes msg.val) (bytes rnd.val))) ⦄ := by
  unfold describe.identity_sign
  simp only [lift, bind_tc_ok]
  refine spec_bind (identity_seed_spec C s) fun w hw => spec_bind (context_spec c t hc) fun v ⟨hv, lv⟩ => ?_
  refine spec_bind (C.sign w _ msg rnd lv) fun o ⟨l, e⟩ => ?_
  rw [identitySign, ← hw, ← hv, ← e]
  cases o with
  | none => exact (spec_ok _).2 rfl
  | some sig => exact (spec_ok _).2 ⟨rfl, l sig rfl⟩
theorem identity_verify_spec (C : Computes φ) (vk c : Slice U8) (t : String) (hc : bytes c.val = ascii t ∧ c.length ≤ 40) (msg sig) :
    describe.identity_verify vk c msg sig
    ⦃ r => r = φ.verify (bytes vk.val) (ascii ("rime/keygen/" ++ t)) (bytes msg.val) (bytes sig.val) ⦄ := by
  unfold describe.identity_verify
  simp only [lift, bind_tc_ok]
  refine spec_bind (context_spec c t hc) fun v ⟨hv, _⟩ => ?_
  exact hv ▸ C.verify vk _ msg sig
omit [rime_earned.Ext] in
theorem owned_at {l : List (alloc.vec.Vec U8)} {j : ℕ} (h : j < l.length) : (owned l)[j]! = bytes l[j].val := by
  simp [owned, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]
omit [rime_earned.Ext] in
@[simp] theorem owned_length (l : List (alloc.vec.Vec U8)) : (owned l).length = l.length := by simp [owned]
theorem place_of_spec (keys : Slice (alloc.vec.Vec U8)) (vk : Slice U8) (h : keys.length < 2 ^ 16) : describe.place_of keys vk
    ⦃ r => r.val = if bytes vk.val ∈ owned keys.val then (owned keys.val).idxOf (bytes vk.val) + 1 else 0 ⦄ := by
  have h : keys.val.length < 2 ^ 16 := h
  unfold describe.place_of describe.place_of_loop
  refine index_loop _ (fun k (r : U16) => r.val = if bytes vk.val ∈ (owned keys.val).take k then (owned keys.val).idxOf (bytes vk.val) + 1 else 0)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' r hj e hr
    have hj : j.val < keys.val.length := by simpa using hj
    have hj' : j.val < (owned keys.val).length := by simpa using hj
    have t : (owned keys.val).take (j.val + 1) = (owned keys.val).take j.val ++ [bytes keys.val[j.val].val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj']; simp [owned]
    unfold describe.place_of_loop.body
    simp only [e, bind_tc_ok]
    split
    · next z =>
      have n : bytes vk.val ∉ (owned keys.val).take j.val := fun m => by rw [if_pos m, z] at hr; simp at hr
      step as ⟨v, hv⟩
      step as ⟨b, hb⟩
      have hv : v = keys.val[j.val] := by rw [hv]
      split
      · next y =>
        have q : bytes keys.val[j.val].val = bytes vk.val := by rw [← hv, ← hb.1 y, deref_val]
        have c : (UScalar.cast .U16 j).val = j.val := by simp only [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
        simp only [lift, bind_tc_ok]
        step as ⟨f, hf⟩
        refine ⟨_, rfl, ?_⟩
        rw [t, if_pos (by simp [q]), hf, c]
        congr 1
        rw [← List.take_append_drop (j.val + 1) (owned keys.val), t, List.append_assoc, List.idxOf_append, if_neg n, q]
        simp; omega
      · next y =>
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        have q : bytes vk.val ≠ bytes keys.val[j.val].val := fun q => y (hb.2 (by rw [deref_val, hv]; exact (bytes_inj.1 q).symm))
        rw [hr, if_neg n, if_neg (by rw [t]; simp [n, q])]
    · next z =>
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      have m : bytes vk.val ∈ (owned keys.val).take j.val := by
        by_contra n; rw [if_neg n] at hr; exact z (UScalar.eq_of_val_eq hr)
      rw [hr, if_pos m, if_pos (by rw [t]; simp [m])]
  · intro it it' r e hr
    unfold describe.place_of_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp)] at hr
theorem describe_loop_spec (keys : Slice (alloc.vec.Vec U8)) (out : alloc.vec.Vec U8)
    (h : out.length + (owned keys.val).flatten.length ≤ Usize.max) :
    describe.describe_loop ⟨0#usize, keys.len⟩ keys out ⦃ r => bytes r.val = bytes out.val ++ (owned keys.val).flatten ⦄ := by
  unfold describe.describe_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = bytes out.val ++ ((owned keys.val).take k).flatten)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' r hj e hr
    have hj : j.val < keys.val.length := by simpa using hj
    have hj' : j.val < (owned keys.val).length := by simpa using hj
    have t : (owned keys.val).take (j.val + 1) = (owned keys.val).take j.val ++ [bytes keys.val[j.val].val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj']; simp [owned]
    have le : ((owned keys.val).take (j.val + 1)).flatten.length ≤ (owned keys.val).flatten.length :=
      (List.Sublist.flatten (List.take_sublist _ _)).length_le
    have lr := congrArg List.length hr
    rw [t] at le
    simp only [List.flatten_append, List.length_append, List.flatten_singleton, bytes_length] at le lr
    unfold describe.describe_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨v, hv⟩
    have hv : v = keys.val[j.val] := by rw [hv]
    have h : out.val.length + (owned keys.val).flatten.length ≤ Usize.max := h
    refine spec_bind (extend_spec r _ (by rw [deref_val, hv]; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ho, bytes_append, hr, t, deref_val, hv]; simp
  · intro it it' r e hr
    unfold describe.describe_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp)] at hr
omit [rime_earned.Ext] in
theorem le_cast (n : Usize) : le 1 n.val = [byte (UScalar.cast .U8 n)] := by
  refine congrArg (fun x => [x]) (Fin.ext ?_)
  simp [UScalar.cast_val_eq, UScalarTy.numBits]
omit [rime_earned.Ext] in
theorem lengths_spec (keys : Slice (alloc.vec.Vec U8)) : describe.whole keys ⦃ b => (b ↔ ∀ k ∈ owned keys.val, k.length = 2592) ⦄ := by
  unfold describe.whole describe.whole_loop
  refine spec_mono (lengths_loop keys 2592 _ (fun j it it' b h e => ?_) fun it it' b e => by
    simp only [describe.whole_loop.body, e, bind_tc_ok]; rfl) fun _ h => h.trans lengths_owned
  simp only [describe.whole_loop.body, e, bind_tc_ok]
  step as ⟨v, hv⟩
  have hn : ext.IDENTITY.val = 2592 := by simp [ext.IDENTITY]
  generalize ext.IDENTITY = n at hn
  have c : (v.len = n) ↔ v.val.length = 2592 := ⟨fun q => by simpa [hn] using congrArg UScalar.val q, fun q => UScalar.eq_of_val_eq (by simpa [hn] using q)⟩
  simp only [c, ← hv]
omit [rime_earned.Ext] in
theorem flatten_length {α : Type} {n : ℕ} {l : List (List α)} (h : ∀ k ∈ l, k.length = n) : l.flatten.length = n * l.length := by
  induction l with
  | nil => rfl
  | cons k l ih => rw [List.flatten_cons, List.length_append, ih fun k m => h k (by simp [m]), h k (by simp), List.length_cons]; ring
theorem suite_spec (h : IsRow x ρ) : describe.suite x ⦃ r => r.val = suite ρ ⦄ := by
  unfold describe.suite suite
  rw [set_eq, bind_tc_ok, Row.k, ← h.set]
  cases x.set <;> simp [Mldsa.par, ml65, ml87]
theorem describe_spec (C : Computes φ) (h : IsRow x ρ) (title : Slice U8) (keys : Slice (alloc.vec.Vec U8)) :
    describe.describe x title keys ⦃ (Same · (if title.length < 256 ∧ keys.length < 256 ∧ ∀ k ∈ owned keys.val, k.length = 2592
      then written φ ρ (bytes title.val) (owned keys.val) else [])) ⦄ := by
  have := usize_big
  unfold describe.describe
  dsimp only
  by_cases c1 : title.len > 255#usize
  · rw [if_pos c1, if_neg fun c => by scalar_tac]; exact (spec_ok _).2 rfl
  by_cases c2 : keys.len > 255#usize
  · rw [if_neg c1, if_pos c2, if_neg fun c => by scalar_tac]; exact (spec_ok _).2 rfl
  rw [if_neg c1, if_neg c2]
  refine spec_bind (lengths_spec keys) fun a ha => ?_
  by_cases c3 : a = true
  swap
  · rw [if_neg c3, if_neg fun c => c3 (ha.2 c.2.2)]; exact (spec_ok _).2 rfl
  rw [if_pos c3, if_pos ⟨by scalar_tac, by scalar_tac, ha.1 c3⟩]
  have lt : title.val.length < 256 := by scalar_tac
  have lk : keys.val.length < 256 := by scalar_tac
  have fl := flatten_length (ha.1 c3)
  rw [owned_length] at fl
  refine spec_bind (suite_spec h) fun s hs => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (digest_spec C h) fun dg hd => ?_
  refine spec_bind (join_spec _ _ (by simp [Slice.length]; omega)) fun v hv => ?_
  refine spec_bind (join_spec _ _ (by simp [Slice.length, hv]; omega)) fun o ho => ?_
  refine spec_mono (describe_loop_spec keys o (by rw [fl]; simp [alloc.vec.Vec.length, ho, hv]; omega)) fun r hr => ?_
  rw [Same, hr, written, ← hs, ← hd, ← h.t, ← h.number, owned_length, bytes_length, show keys.val.length = keys.len.val by simp,
    show title.val.length = title.len.val by simp]
  simp only [List.flatMap_cons, List.flatMap_nil, le_cast, le_one, ho, hv, deref_val, to_slice_val, bytes_append]
  rfl
omit [rime_earned.Ext] in
theorem byte_at {l : List U8} {i : ℕ} (h : i < l.length) : (bytes l)[i]! = byte l[i] := by
  simp [bytes, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]
omit [rime_earned.Ext] in
theorem num_at {l : List U8} {i : ℕ} (h : i < l.length) : num (bytes l) i 1 = l[i].val := by
  have : part l i 1 = [l[i]] := by rw [part, List.drop_eq_getElem_cons h]; rfl
  rw [num, ← Basics.bytes_part, this]; exact number_one _
theorem head_eq : describe.HEAD = ok 70#usize := by
  have : describe.HEAD ⦃ r => r = 70#usize ⦄ := by unfold describe.HEAD; step as ⟨r, hr⟩; scalar_tac
  obtain ⟨r, e, rfl⟩ := spec_imp_exists this; exact e
theorem read_row_spec (C : Computes φ) (b : Slice U8) (h : 70 ≤ b.length) :
    describe.read_row b ⦃ (Gives (fun x ρ => IsRow x ρ ∧ ρ.kind = .fixed) · (do
      let ρ ← must .malformed (Row.find (num (bytes b.val) 5 1))
      need (ρ.kind = .fixed ∧ num (bytes b.val) 0 1 = 1 ∧ num (bytes b.val) 1 1 = suite ρ ∧ num (bytes b.val) 2 1 = ρ.T ∧
        num (bytes b.val) 3 1 = ρ.T) .malformed
      need (part (bytes b.val) 6 64 = ρ.digest φ) .refused
      pure ρ)) ⦄ := by
  have h : 70 ≤ b.val.length := h
  have e (i : ℕ) (hi : i < 70) := num_at (l := b.val) (i := i) (by omega)
  unfold describe.read_row
  step as ⟨i, hi⟩
  rw [e 5 (by omega), e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), ← hi]
  refine spec_bind (find_spec i) fun o ho => ?_
  generalize Row.find _ = o' at ho
  cases ho with
  | none => exact (spec_ok _).2 rfl
  | @some x ρ hx =>
    have no {p : Prop} (c : ¬ p) {g : Unit → Except Why Row} :
        (ok (.Err .Malformed) : Result (Res params.Row)) ⦃ (Gives (fun x ρ => IsRow x ρ ∧ ρ.kind = .fixed) · (need p .malformed >>= g)) ⦄ :=
      (spec_ok _).2 (by rw [need_neg c]; rfl)
    simp only [must_some, show ∀ (f : Row → Except Why Row), (Except.ok ρ >>= f) = f ρ from fun _ => rfl]
    step as ⟨i1, h1⟩
    simp only [lift, bind_tc_ok]
    have v1 : (core.convert.num.FromUsizeU8.from i1).val = i1.val := by simp
    refine spec_bind (Pₘ := fun z : Bool => z = true ↔ b.val[2].val = ρ.T ∧ b.val[3].val = ρ.T) ?_ fun sizes hz => ?_
    · split
      · next c =>
        have c : b.val[2].val = ρ.T := by rw [← hx.t, ← c, v1, h1]
        step as ⟨i3, h3⟩
        step as ⟨i4, h4⟩
        rw [decide_eq_true_eq, h3, h4, UScalar.eq_equiv, c]; simp
      · next c => exact (spec_ok _).2 ⟨nofun, fun z => absurd (UScalar.eq_of_val_eq (by rw [v1, h1, z.1, hx.t])) c⟩
    simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, kind_eq, bind_tc_ok, hx.kind]
    by_cases hk : ρ.kind = .fixed
    swap
    · rw [if_pos (by simp [kind, hk])]; exact no fun z => hk z.1
    rw [if_neg (by simp [kind, hk])]
    step as ⟨i3, h3⟩
    split
    · next c => exact no fun z => by rw [← h3] at z; scalar_tac
    next c0 =>
    step as ⟨i4, h4⟩
    refine spec_bind (suite_spec hx) fun s hs => ?_
    split
    · next c => exact no fun z => by rw [← h4, ← hs] at z; scalar_tac
    next c1 =>
    split
    swap
    · next c => exact no fun z => c (hz.2 z.2.2.2)
    next c2 =>
    rw [need_pos ⟨hk, by rw [← h3]; scalar_tac, by rw [← h4, ← hs]; scalar_tac, hz.1 c2⟩, head_eq, bind_tc_ok]
    step as ⟨s1, e1, l1⟩
    refine spec_bind (digest_spec C hx) fun dg hd => ?_
    refine spec_bind (same_spec _ _) fun r hr => ?_
    have er : r = true ↔ part (bytes b.val) 6 64 = ρ.digest φ := by
      rw [hr, ← bytes_inj, to_slice_val, hd, e1, List.slice, bytes_take, bytes_drop]; rfl
    show _ ⦃ (Gives _ · (need _ _ >>= _)) ⦄
    split
    · next y => rw [need_pos (er.1 y)]; exact (spec_ok _).2 ⟨hx, hk⟩
    · next y => rw [need_neg (mt er.2 y)]; exact (spec_ok _).2 rfl
theorem read_keys_spec (b : Slice U8) (a t : Usize) (ht : t.val ≤ 17) (h : a.val + 2592 * t.val ≤ b.length) :
    describe.read_keys b a t ⦃ keys distinct => owned keys.val = (List.range t.val).map (fun j => part (bytes b.val) (a.val + 2592 * j) 2592) ∧
      (distinct = true ↔ (owned keys.val).Nodup) ⦄ := by
  have h : a.val + 2592 * t.val ≤ b.val.length := h
  have := b.property
  have := usize_big
  have c : ext.IDENTITY.val = 2592 := by simp [ext.IDENTITY]
  unfold describe.read_keys describe.read_keys_loop
  refine index_loop _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec U8) × Bool) =>
    owned z.1.val = (List.range k).map (fun j => part (bytes b.val) (a.val + 2592 * j) 2592) ∧ (z.2 = true ↔ (owned z.1.val).Nodup)) _ _ _ _ (by simp)
    ⟨rfl, by simp [owned]⟩ ?_ ?_
  · rintro j it it' ⟨keys, ds⟩ hj e ⟨hk, hd⟩
    dsimp only at hk hd
    have lk : keys.val.length = j.val := by simpa using congrArg List.length hk
    unfold describe.read_keys_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨s, es, ls⟩
    step as ⟨vk, hv⟩
    refine spec_bind (place_of_spec _ _ (by simp [Slice.length]; omega)) fun i5 h5 => ?_
    step as ⟨keys1, hk1⟩
    have q : bytes vk.val = part (bytes b.val) (a.val + 2592 * j.val) 2592 := by
      rw [hv, es, List.slice, bytes_take, bytes_drop, part, h4, h1, h3, h2, hi, c]
      congr 1; omega
    have o : owned keys1.val = owned keys.val ++ [bytes vk.val] := by simp [owned, hk1]
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [o, hk, q]; simp [List.range_succ]
    · simp only [deref_val] at h5
      rw [o, List.nodup_append_comm, List.singleton_append, List.nodup_cons, Bool.and_eq_true, hd, and_comm, decide_eq_true_eq]
      refine and_congr_left fun _ => ⟨fun z m => ?_, fun m => UScalar.eq_of_val_eq (by rw [h5, if_neg m]; rfl)⟩
      rw [if_pos m, z] at h5; simp at h5
  · rintro it it' ⟨keys, ds⟩ e hk
    unfold describe.read_keys_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hk⟩
end Refine.RimeEarned.FixedSet
