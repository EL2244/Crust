import Refine.Rime87.Proof.Group
import Refine.Rime.Proof.Sized
/-! # confirm.rs, describe, and the claims on groups and recovery -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Mldsa87.Encoding Sess
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {p : Description (G φ κ)}

/-! ## Loops that find the first failure, and that join -/
theorem first_step {n : ℕ} {Q : Fin n → Prop} {m : ℕ} (hm : m < n) : (leastNo fun j => j.val < m + 1 ∧ Q j) =
    if (leastNo fun j : Fin n => j.val < m ∧ Q j) = 0 ∧ Q ⟨m, hm⟩ then m + 1 else leastNo fun j => j.val < m ∧ Q j := by
  rcases leastNo_spec fun j : Fin n => j.val < m ∧ Q j with ⟨h0, h⟩ | ⟨j, e, h1, h2⟩
  · split
    · rename_i c
      exact leastNo_of (j := ⟨m, hm⟩) ⟨by simp, c.2⟩ fun k hk u => h k ⟨hk, u.2⟩
    · rename_i c
      refine h0.symm ▸ leastNo_none fun j u => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 u.1 with v | rfl
      exacts [h j ⟨v, u.2⟩, c ⟨h0, u.2⟩]
  · rw [if_neg fun c => by omega, e]
    exact leastNo_of ⟨by omega, h1.2⟩ fun k hk u => h2 k hk ⟨Nat.lt_trans hk h1.1, u.2⟩
theorem first_all {n : ℕ} (Q : Fin n → Prop) : (leastNo fun j : Fin n => j.val < n ∧ Q j) = leastNo Q := leastNo_congr fun j => by simp
theorem first_zero {n : ℕ} (Q : Fin n → Prop) : (0#u16).val = leastNo fun j : Fin n => j.val < 0 ∧ Q j := (leastNo_none (by simp)).symm
theorem unnamed_eq (Q : Party (G φ κ) → Prop) : unnamed (parties _) Q = if leastNo Q = 0 then none else some .nobody := by
  unfold unnamed leastNo parties
  cases (List.finRange _).find? fun j => decide (Q j) <;> simp
theorem cast32 (b : Slice U8) (h : b.val.length < 2 ^ 32) : (UScalar.cast .U32 b.len).val = b.val.length := by scalar_tac
theorem extend_loop (v : Slice (alloc.vec.Vec U8)) (out : alloc.vec.Vec U8) (h : out.val.length + (owned v.val).flatten.length ≤ Usize.max)
    (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (hs : ∀ it it' i x, nextOf it = ok (some i, it') → body (it, x) = do
      let y ← v.index_usize i; let z ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 x y.deref; ok (cont (it', z)))
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done x)) :
    loop body (⟨0#usize, v.len⟩, out) ⦃ r => bytes r.val = bytes out.val ++ (owned v.val).flatten ⦄ := by
  refine index_loop _ (fun m (x : alloc.vec.Vec U8) => bytes x.val = bytes out.val ++ ((owned v.val).take m).flatten) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro m it it' x hm e hx
    have hm : m.val < v.val.length := by simpa using hm
    have e' : (owned v.val).take (m.val + 1) = (owned v.val).take m.val ++ [bytes (v.val[m.val]!).val] := by
      rw [List.take_succ_eq_append_getElem (by simpa [owned] using hm), ← owned_get, getElem!_pos]
    have le : ((owned v.val).take (m.val + 1)).flatten.length ≤ (owned v.val).flatten.length := ((List.take_sublist ..).flatten).length_le
    have lx := of_bytes hx
    rw [hs it it' m x e]
    rw [e', List.flatten_append] at le ⊢
    refine spec_bind (slice_index v m hm) fun y hy => spec_bind (extend_spec x _ (by
      simp only [List.length_append, List.flatten_singleton, Rust.bytes_length, deref_val, hy] at le lx ⊢; omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hz, bytes_append, hx, deref_val, hy, List.flatten_singleton, List.append_assoc]
  · intro it it' x e hx
    rw [hd it it' x e]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [owned])] at hx⟩
theorem describe_spec (hρ : ρ ∈ served) (hp : Names p) (t : U8) (k : U16) (label : Slice U8)
    (keys : Slice (alloc.vec.Vec U8)) (ht : t.val = ρ.t) (hc : k.val ≠ 0 ↔ Form.fewer) (hl : bytes label.val = p.name)
    (hk : Each keys.val (parties _) fun j => B.bytes (n := 2592) (p.keys j)) :
    describe.describe_with (suiteName ρ) ⟨false, Form.mode = .wanted, k⟩ t label keys ⦃ x => bytes x.val = paramsBytes { wire φ κ with attempts := if Form.fewer then some k.val else none } p ⦄ := by
  have K := masked_facts ρ hρ
  have nz : (k != 0#u16) = Form.fewer := by
    cases f : Form.fewer
    · exact (bne_eq_false_iff_eq ..).2 (UScalar.eq_of_val_eq (by_contra fun e => by simpa [f] using hc.1 e))
    · exact bne_iff_ne.2 fun e => hc.2 f (by rw [e]; rfl)
  have := big; have := masked_bounds ρ hρ; have := hp.1
  have l1 := of_bytes hl
  have l2 : keys.val.length = ρ.n := by simpa [owned] using congrArg List.length hk
  have fl : (owned keys.val).flatten = ((parties _).map p.keys).flatMap (B.bytes (n := 2592)) := by rw [hk, List.flatMap_def, keys_map]
  have su : params.Suite.byte (suiteName ρ) ⦃ x => x.val = (suite ρ).val % 32 ⦄ := by
    generalize hs : suiteName ρ = s
    have eq (a : params.Suite) : params.Suite.Insts.CoreCmpPartialEqSuite.eq a s = ok (decide (a = s)) := by
      cases a <;> cases s <;> simp [params.Suite.Insts.CoreCmpPartialEqSuite.eq, read_discriminant, params.Suite.read_discriminant]
    unfold params.Suite.byte params.Suite.byte_loop0 params.Suite.byte_loop1
    simp only [lift, bind_tc_ok]
    refine spec_bind (fold_loop _ (fun _ : U8 => ()) (fun _ _ => ()) (fun _ _ => True) _ _ _ (by simp) trivial ?_ ?_) fun y _ => ?_
    · intro i it it' x _ hi e _
      have hi : i.val < 6 := by simpa using hi
      unfold params.Suite.byte_loop0.body
      simp only [e, bind_tc_ok, lift]
      step as ⟨a, ha⟩
      simp only [eq, bind_tc_ok]
      split
      · step as ⟨w, hw⟩
        exact ⟨_, rfl⟩
      · exact (spec_ok _).2 ⟨_, rfl⟩
    · intro it it' x e
      unfold params.Suite.byte_loop0.body
      simp [e]
    refine spec_mono (fold_loop _ (fun x : U8 => x.val) (fun f a => if params.SUITES.val[a]? = some s then a + 1 else f) (fun _ _ => True)
      _ _ _ (by simp) trivial ?_ ?_) fun r h => h.1.trans ?_
    · intro i it it' x _ hi e _
      have hi : i.val < 13 := by simpa using hi
      unfold params.Suite.byte_loop1.body
      simp only [e, bind_tc_ok, lift]
      step as ⟨a, ha⟩
      simp only [eq, bind_tc_ok]
      rw [List.getElem?_eq_getElem (by simpa using hi), ← ha]
      generalize hb : decide (a = s) = b
      split
      · step as ⟨w, hw⟩
        exact ⟨_, rfl, by rw [if_pos (by rw [of_decide_eq_true (hb.trans ‹_›)])]; scalar_tac⟩
      · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun u => ‹¬ _› (hb ▸ decide_eq_true (Option.some.inj u))]⟩
    · intro it it' x e
      unfold params.Suite.byte_loop1.body
      simp [e]
    · subst hs
      unfold params.SUITES suite suiteName
      split_ifs <;> simp [List.range'] <;> rfl
  unfold describe.describe_with describe.join_keys describe.join_keys_loop
  refine Rime.Tie.past_test (by omega) (by omega) (by rw [hk]; simp) ?_
  refine spec_bind su fun y hy => ?_
  simp only [lift, bind_tc_ok, nz]
  have z (k : U8) : (k * core.convert.num.FromU8Bool.from false : Result U8) ⦃ r => r = 0#u8 ⦄ :=
    spec_mono (U8.mul_spec (show k.val * 0 ≤ _ by simp)) fun r hr => UScalar.eq_of_val_eq hr
  have a0 (x : U8) : (x + 0#u8 : Result U8) ⦃ r => r = x ⦄ := by
    step as ⟨r, hr⟩
    exact UScalar.eq_of_val_eq (by simpa using hr)
  have sv : (suite ρ).val = (suite ρ).val % 32 + 64 * (decide (Form.mode = .wanted)).toNat + 32 * Form.fewer.toNat := by
    unfold suite; split_ifs <;> simp_all <;> decide
  have w2 : (core.convert.num.FromU8Bool.from Form.fewer).val = Form.fewer.toNat := by cases Form.fewer <;> rfl
  have := Bool.toNat_le Form.fewer
  have w1 : (core.convert.num.FromU8Bool.from (decide (Form.mode = .wanted))).val = (decide (Form.mode = .wanted)).toNat := by
    cases decide (Form.mode = .wanted) <;> rfl
  have := Bool.toNat_le (decide (Form.mode = .wanted)); have := Nat.mod_lt (suite ρ).val (show 0 < 32 by decide)
  refine spec_bind (z _) fun _ e1 => e1 ▸ spec_bind (a0 y) fun _ e2 => e2 ▸ spec_bind (U8.mul_spec (by rw [w1, U8.max_eq]; show 64 * _ ≤ _; omega)) fun o ho =>
    spec_bind (U8.add_spec (by rw [ho, w1, U8.max_eq]; show _ + 64 * _ ≤ _; omega)) fun x₀ hx₀ => spec_bind (U8.mul_spec (by rw [w2, U8.max_eq]; show 32 * _ ≤ _; omega)) fun o' ho' =>
    spec_bind (U8.add_spec (by rw [hx₀, ho, ho', w1, w2, hy, U8.max_eq]; show _ + 64 * _ + 32 * _ ≤ _; omega)) fun x hx => ?_
  have hx : byte x = suite ρ := Fin.ext (by rw [byte_val, hx, hx₀, ho, ho', w1, w2, hy]; exact sv.symm)
  clear sv
  have z' : (core.convert.num.FromUsizeBool.from Form.fewer).val = Form.fewer.toNat := by
    cases Form.fewer <;> simp [core.convert.num.FromUsizeBool.from]
  refine spec_bind (Usize.mul_spec (by simp [z']; omega)) fun m hm => ?_
  have hm : m.val = 2 * Form.fewer.toNat := by simpa [z'] using hm
  step as ⟨s, s1, s2⟩
  have es : bytes s.val = (if Form.fewer then some k.val else none).elim [] le16 := by
    rw [s1, hm]
    cases f : Form.fewer <;> simp only [f, if_true, if_false, Bool.false_eq_true]
    · rfl
    · rw [Option.elim_some, le16_eq, ← u16_to_le]; simp [List.slice]
  have ls : s.val.length ≤ 2 := by rw [of_bytes es]; split <;> simp [le16]
  refine spec_bind (pack_join_spec _ s (by simp; omega)) fun u hu => spec_bind (pack_join_spec _ label (by simp [hu]; omega)) fun w hw => ?_
  have ew : bytes w.val = [1, suite ρ, .ofNat 256 ρ.t, .ofNat 256 ρ.n, .ofNat 256 p.name.length] ++ (if Form.fewer then some k.val else none).elim [] le16 ++ p.name := by
    rw [hw, deref_val, hu, bytes_append, bytes_append, hl, es, to_slice_val, ← hx]
    refine congrArg (· ++ _ ++ p.name) ?_
    show [byte 1#u8, byte x, byte t, byte (UScalar.cast .U8 keys.len), byte (UScalar.cast .U8 label.len)] = _
    congr 3
    · exact Fin.ext (ht.trans (Nat.mod_eq_of_lt (by omega)).symm)
    · congr 2
      · exact Fin.ext (by simp [l2])
      · exact Fin.ext (by simp [l1])
  refine spec_mono (extend_loop keys w (by rw [of_bytes ew, fl, flatMap_bytes_length, ← es]; simp; omega) _ (fun it it' i x e => ?_)
    fun it it' x e => ?_) fun r hr => by rw [hr, ew, fl]; simp [paramsBytes, Wire.attemptBytes, List.flatMap_map]
  all_goals simp only [describe.join_keys_loop.body, e, bind_tc_ok]; rfl

variable [X : rime.Ext] (hX : Computes φ O)
include hX
/-! ## Acknowledgements -/
theorem acknowledges : Acknowledges O := fun s gid fresh c hl hc => by
  have := sign_as hX "ack" s c gid fresh hc (by decide)
  rwa [← bytes_fixed gid.val hl] at this
theorem test_spec {c : group.Checked} {y} (h : IsChecked O p c y) (acks : Slice U8) : confirm.test c acks ⦃ r =>
    if acks.length ≠ 4627 * ρ.n then r = .Err .Malformed else (unnamed (parties _) fun j => ¬ Acks p (groupOf O (gidAt O p y) y.publicValues) j
      (((bytes acks.val).drop (4627 * j.val)).take 4627)).elim (r = .Ok ()) (Refuses r) ⦄ := by
  have := big; have hr := h.key.group.row; have := hr.sizes; have hn := hr.n
  unfold confirm.test
  simp only [lift, bind_tc_ok]
  refine spec_bind (Usize.mul_spec (by rw [signature_len, from16]; omega)) fun t ht => ?_
  rw [signature_len, from16, hn] at ht
  split
  · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)])
  have hl : acks.length = 4627 * ρ.n := by scalar_tac
  simp only [if_neg (not_not.2 hl), unnamed_eq]
  generalize hQ : (fun j : Party (G φ κ) => ¬ Acks p (groupOf O (gidAt O p y) y.publicValues) j
    (((bytes acks.val).drop (4627 * j.val)).take 4627)) = Q
  have loop' : confirm.first_failed c acks c.g.row.n ⦃ f => f.val = leastNo Q ⦄ := by
    unfold confirm.first_failed confirm.first_failed_loop
    step as ⟨e, he⟩
    refine span_loop steps16 _ (fun k (f : U16) => f.val = leastNo fun j : Fin ρ.n => j.val < k - 1 ∧ Q j) _ _ _ _ (first_zero Q) ?_ ?_
    · intro i it it' f h0 hi e hf
      have h0 : 1 ≤ i.val := h0
      have hk : i.val - 1 < ρ.n := by omega
      have pa : IsParty i (⟨i.val - 1, hk⟩ : Party (G φ κ)) := show i.val = i.val - 1 + 1 by omega
      have le : 4627 * (i.val - 1) + 4627 ≤ 4627 * ρ.n := by omega
      unfold confirm.first_failed_loop.body
      simp only [e, bind_tc_ok]
      rw [show i.val + 1 - 1 = i.val - 1 + 1 by omega, first_step hk, ← hf]
      split
      swap
      · exact (spec_ok _).2 (.inl ⟨_, rfl, by rw [if_neg fun u => ‹¬ _› (UScalar.eq_of_val_eq u.1)]⟩)
      rename_i z
      have one : confirm.acknowledged c acks i ⦃ b => b = true ↔ ¬ Q ⟨i.val - 1, hk⟩ ⦄ := by
        unfold confirm.acknowledged
        simp only [lift, bind_tc_ok]
        refine spec_bind (Usize.sub_spec (by rw [from16]; exact h0)) fun m ⟨hm, _⟩ => ?_
        have hm : m.val = i.val - 1 := by rw [hm, from16]; rfl
        refine spec_bind (Usize.mul_spec (by rw [signature_len]; omega)) fun a ha => spec_bind (key_desc h.description pa) fun k hk' =>
          spec_bind (Usize.add_spec (by rw [signature_len] at *; omega)) fun a' ha' => ?_
        rw [signature_len] at ha ha'
        refine spec_bind (slice_part acks a a' (by omega) (by have : acks.val.length = acks.length := rfl; omega)) fun s hs =>
          spec_mono (verify_as hX "ack" k _ _ s (by decide) (by decide)) fun b hb => ?_
        rw [ha', Nat.add_sub_cancel_left, ha, hm] at hs
        have l3 : k.length = 2592 := (of_bytes hk').trans (length_B _)
        rw [hb, ← hQ, not_not, Acks, ← hs, Rust.bytes_length, fixed, fixed, hk', fix_B, to_slice_val, ← dig_bytes, h.key.gid]
        exact ⟨fun u => u.2, fun u => ⟨l3, u⟩⟩
      refine spec_bind one fun b hb => ?_
      split
      · exact (spec_ok _).2 (.inl ⟨_, rfl, by rw [if_neg fun u => hb.1 ‹_› u.2]⟩)
      · exact (spec_ok _).2 (.inl ⟨_, rfl, by rw [if_pos ⟨by rw [z]; rfl, not_not.1 (mt hb.2 ‹_›)⟩]; omega⟩)
    · intro it it' f e hf
      unfold confirm.first_failed_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [show max (1#u16).val _ - 1 = ρ.n by simp; omega, first_all] at hf⟩
  refine spec_bind loop' fun f hf => ?_
  rw [← hf]
  split
  · exact (spec_ok _).2 (by rw [if_pos (by simp [*])]; rfl)
  · exact (spec_ok _).2 (by rw [if_neg fun u : f.val = 0 => ‹¬ f = 0#u16› (UScalar.eq_of_val_eq u)]; exact ⟨_, rfl, rfl⟩)

/-! ## Calls on recovery data -/
omit hX X in
theorem onRecord_of {α : Type} {m : Result (Res α)} {b : Bytes} {next : Res α → RecoveryData (G φ κ) → Prop}
    (h1 : ¬ headBytes p <+: b → m ⦃ r => Refuses r .refused ⦄) (h2 : headBytes p <+: b → (∀ y, ¬ IsRecord p b y) → m ⦃ r => Refuses r .malformed ⦄)
    (h3 : ∀ y, IsRecord p b y → m ⦃ r => next r y ⦄) : m ⦃ r => OnRecord p b r (next r) ⦄ := by
  obtain ⟨r, rfl⟩ : ∃ r, m = ok r := by
    by_cases c : headBytes p <+: b
    · by_cases c' : ∃ y, IsRecord p b y
      · exact (spec_imp_exists (h3 _ c'.choose_spec)).imp fun _ h => h.1
      · exact (spec_imp_exists (h2 c (not_exists.1 c'))).imp fun _ h => h.1
    · exact (spec_imp_exists (h1 c)).imp fun _ h => h.1
  simp only [spec_ok] at *
  exact ⟨h1, h2, h3⟩
variable (hρ : ρ ∈ served) (hp : Names p) (d : Slice U8) (hd : bytes d.val = paramsBytes (wire φ κ) p)
include hρ hp hd
theorem after_check {α : Type} (b : Slice U8)
    {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) group.Checked → Result (Res α)}
    (hf : ∀ e, f (.Break (.Err e)) = ok (.Err e)) {next : Res α → Group (G φ κ) → Prop}
    (hk : ∀ x y, IsRecord p (bytes b.val) y → IsChecked O p x y → f (.Continue x) ⦃ r => next r (groupOf O (gidAt O p y) y.publicValues) ⦄) :
    (group.check_for d b >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ r => OnRecord p (bytes b.val) r fun y =>
      (run O () (Mldsa87.check p y)).elim (Refuses r .nobody) (next r) ⦄ := by
  refine onRecord_of (fun c => ?_) (fun c c' => ?_) fun y h => ?_ <;> refine spec_bind (check_for_spec hX hρ hp d hd b) fun r ⟨k1, k2, k3⟩ => ?_
  · rw [k1 c]; exact try_err _ _ (by rw [hf]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩)
  · rw [k2 c c']; exact try_err _ _ (by rw [hf]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩)
  · have k := k3 y h
    simp only [run_check O () p y h]
    split at k
    · obtain ⟨x, rfl, k⟩ := k
      simp only [if_pos ‹∀ j, Certified O p y j›]
      exact try_ok _ _ (hk x y h k)
    · simp only [if_neg ‹¬ ∀ j, Certified O p y j›, k]
      exact try_err _ _ (by rw [hf]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩)
theorem group_spec (b : Slice U8) : group.group d b
    ⦃ r => OnRecord p (bytes b.val) r fun y => Matches r (run O () (Mldsa87.check p y)) .nobody (IsGroup O p) ⦄ := by
  unfold group.group
  exact after_check hX hρ hp d hd b (fun e => Sess.residual e) (next := fun r g => Gives r (IsGroup O p · g))
    fun x y _ h => (spec_ok _).2 ⟨_, rfl, h.key.group⟩
theorem signer_recover (s : Array U8 32#usize) (b : Slice U8) : session.Signer.recover s d b ⦃ r => OnRecord p (bytes b.val) r fun y =>
    ((∀ i, ¬ Lists O p i (key s)) → Refuses r .nobody) ∧ ∀ i, Lists O p i (key s) →
      Matches r (run O () (Mldsa87.recover p (key s) i y)) (recoverBlame O p (key s) i y) fun x z => IsSigner O p x z.1 z.2 ∧ key x.seed = key s ⦄ := by
  unfold session.Signer.recover
  refine spec_bind (holds_spec d b (by have := params_small hρ hp hd; omega)) fun r e => ?_
  rw [of_bytes hd, hd, ← headBytes] at e
  subst e
  split
  swap
  · rename_i n
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 ⟨fun _ => ⟨_, rfl, rfl⟩, fun u => absurd u n, fun y h => let ⟨c, e, _⟩ := h.parts; absurd ⟨c, e.symm⟩ n⟩
  rename_i c
  refine try_ok _ _ (spec_bind (recover_spec hX hρ hp s b c) fun r ⟨k1, k2⟩ => ?_)
  cases r with
  | Err e =>
    refine try_err _ _ ?_
    simp only [Sess.residual]
    have move {w} : Refuses (.Err e : Res (group.Group × share.Share × Array U8 64#usize)) w → Refuses (.Err e : Res session.Signer) w :=
      fun ⟨_, u, v⟩ => ⟨_, rfl, by cases u; exact v⟩
    refine (spec_ok _).2 ⟨fun n => absurd c n, fun _ n => move (k1 n), fun y h => ⟨fun n => move ((k2 y h).1 n), fun i hi => ?_⟩⟩
    have := (k2 y h).2 i hi
    revert this
    cases run O () (Mldsa87.recover p (key s) i y) with
    | none => exact move
    | some z => exact fun ⟨_, u, _⟩ => by cases u
  | Ok x =>
    obtain ⟨g, a, mac⟩ := x
    refine try_ok _ _ ?_
    simp only [lift, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (cut_spec _ _ _ (by simp)) fun w hw => (spec_ok _).2 ⟨fun n => absurd c n, fun _ n => ?_, fun y h => ⟨fun n => ?_, fun i hi => ?_⟩⟩
    · obtain ⟨_, u, _⟩ := k1 n; cases u
    · obtain ⟨_, u, _⟩ := (k2 y h).1 n; cases u
    · have := (k2 y h).2 i hi
      revert this
      cases run O () (Mldsa87.recover p (key s) i y) with
      | none => exact fun ⟨_, u, _⟩ => by cases u
      | some z =>
        rintro ⟨_, u, v⟩
        cases u
        exact ⟨_, rfl, v, congrArg (fixed 32) (hw.trans (by simp))⟩
omit hX X d hd in
theorem record_small {b : Bytes} {y} (h : IsRecord p b y) : b.length < 2 ^ 20 := by
  obtain ⟨c, rfl, ⟨h1, -⟩, -⟩ := h.parts
  have := params_length p; have := hp.1; have := masked_bounds ρ hρ
  have := publicLen_le (φ := φ) (κ := κ) hρ; have := boxLen_le hρ
  have : (boxLen (ρ := ρ) + 4627) * ρ.n ≤ 6100 * 8 := Nat.mul_le_mul (by omega) (by omega)
  rw [List.length_append, head_length]; omega
theorem confirm_spec (b : Slice U8) (v : Slice (alloc.vec.Vec U8)) : confirm.confirm d b v ⦃ r => OnRecord p (bytes b.val) r fun y =>
    (run O () (Mldsa87.check p y)).elim (Refuses r .nobody) fun g => if v.length ≠ ρ.n then Refuses r .refused else
      (unnamed (parties (G φ κ)) (fun j => (entry v.val (parties _) j).length ≠ 4627) <|>
        unnamed (parties _) fun j => ¬ Acks p g j (entry v.val (parties _) j)).elim
        (Gives r fun out => bytes out.val = confirmedBytes (bytes b.val) (owned v.val)) (Refuses r) ⦄ := by
  have := big; have := masked_bounds ρ hρ
  unfold confirm.confirm
  refine after_check hX hρ hp d hd b (fun e => Sess.residual e) fun x y h k => ?_
  have hn := k.key.group.row.n
  have small : b.val.length < 2 ^ 20 := Rust.bytes_length b.val ▸ record_small hρ hp h
  simp only [lift, bind_tc_ok]
  split
  · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)]; exact ⟨_, rfl, rfl⟩)
  have hl : v.length = ρ.n := by scalar_tac
  have hl' : v.val.length = ρ.n := hl
  have en (j : Party (G φ κ)) : entry v.val (parties _) j = bytes (v.val[j.val]!).val := by
    rw [entry, idxOf_of_get parties_nodup (k := j.val) (by simp [parties]), ← owned_get, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl
  simp only [if_neg (not_not.2 hl), unnamed_eq (fun j => (entry v.val (parties _) j).length ≠ 4627)]
  generalize hQ : (fun j : Party (G φ κ) => (entry v.val (parties _) j).length ≠ 4627) = Q
  have odd : confirm.first_odd v ⦃ f => f.val = leastNo Q ⦄ := by
    unfold confirm.first_odd confirm.first_odd_loop
    refine index_loop _ (fun k (f : U16) => f.val = leastNo fun j : Fin ρ.n => j.val < k ∧ Q j) _ _ _ _ (by simp) (first_zero Q) ?_ ?_
    · intro i it it' f hi e hf
      have hk : i.val < ρ.n := by simpa [hl'] using hi
      have c1 := cast16 i (by omega)
      unfold confirm.first_odd_loop.body
      simp only [e, bind_tc_ok, lift]
      rw [first_step hk, ← hf]
      split
      swap
      · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun u : f.val = 0 ∧ _ => ‹¬ f = 0#u16› (UScalar.eq_of_val_eq u.1)]⟩
      rename_i z
      refine spec_bind (slice_index v i (by omega)) fun w hw => ?_
      have q : Q ⟨i.val, hk⟩ ↔ (w.len != params.SIGNATURE) = true := by
        subst hQ
        beta_reduce
        rw [en, Rust.bytes_length, ← hw, bne_iff_ne, ne_eq, ne_eq, UScalar.eq_equiv, signature_len, vec_len_val]
      split
      · exact spec_bind (U16.add_spec (by rw [c1]; simp [U16.max_eq]; omega)) fun a ha =>
          (spec_ok _).2 ⟨_, rfl, by rw [if_pos ⟨by rw [z]; rfl, q.2 ‹_›⟩, ha, c1]; rfl⟩
      · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun u => ‹¬ _› (q.1 u.2)]⟩
    · intro it it' f e hf
      unfold confirm.first_odd_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [show v.len.val = ρ.n from hl, first_all] at hf⟩
  refine spec_bind odd fun f hf => ?_
  rw [← hf]
  split
  · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)]; exact ⟨_, rfl, rfl⟩)
  have f0 : f.val = 0 := by scalar_tac
  have all : ∀ z ∈ owned v.val, z.length = 4627 := fun z hz => by
    obtain ⟨j, hj, rfl⟩ := mem_get hz
    have hj' : j < ρ.n := by rw [← hl']; simpa [owned] using hj
    have := leastNo_eq_zero.1 (hf ▸ f0) ⟨j, hj'⟩
    subst hQ
    beta_reduce at this
    rwa [en, not_not, ← owned_get] at this
  have fl : (owned v.val).flatten.length = 4627 * ρ.n := by
    rw [List.length_flatten, List.map_congr_left (g := fun _ => 4627) all, List.map_const']; simp [owned, hl', mul_comm]
  rw [if_pos f0]
  unfold confirm.joined confirm.joined_loop
  refine spec_bind (extend_loop v _ (by rw [fl]; simp; omega) _ (fun it it' i x e => by simp only [confirm.joined_loop.body, e, bind_tc_ok]; rfl)
    fun it it' x e => by simp only [confirm.joined_loop.body, e, bind_tc_ok]; rfl) fun u hu => spec_bind (test_spec hX k _) fun r t => ?_
  have hu : bytes u.val = (owned v.val).flatten := hu
  have lu := of_bytes hu
  have part (j : Party (G φ κ)) : ((bytes u.val).drop (4627 * j.val)).take 4627 = entry v.val (parties _) j := by
    have := congrArg (·[j.val]!) (slices_flatten _ all)
    have hj : j.val < ρ.n := j.isLt
    rw [en, ← owned_get, ← this, hu, getElem!_pos _ _ (by simpa [owned, hl'] using hj)]; simp [slices]
  rw [if_neg (by simp; omega), deref_val] at t
  simp only [part] at t
  show _ ⦃ r => (unnamed _ _).elim _ _ ⦄
  generalize unnamed (parties (G φ κ)) _ = o at t
  cases o with
  | some w =>
    obtain ⟨e, rfl, he⟩ := t
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 ⟨e, rfl, he⟩
  | none =>
    obtain rfl : r = .Ok () := t
    refine try_ok _ _ (spec_bind (pack_join_spec _ _ (by simp; omega)) fun a ha => spec_bind (pack_join_spec _ b (by simp [ha]; omega)) fun c hc =>
      spec_bind (pack_join_spec _ _ (by simp [hc, ha]; omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩)
    beta_reduce
    rw [hz, deref_val, deref_val, hc, deref_val, ha, bytes_append, bytes_append, bytes_append, hu, to_slice_val, to_slice_val, u32_to_le,
      cast32 b (by omega), ← Rust.bytes_length, show bytes confirm.HEAD.val = ascii "rime/record" by
        unfold confirm.HEAD; decide]; rfl
theorem confirmed_spec (b : Slice U8) : confirm.check_confirmed d b ⦃ r =>
    ((∀ data rest, data.length < 2 ^ 32 → bytes b.val ≠ confirmedBytes data [rest]) → Refuses r .malformed) ∧
    ∀ data rest, data.length < 2 ^ 32 → bytes b.val = confirmedBytes data [rest] → OnRecord p data r fun y =>
      (run O () (Mldsa87.check p y)).elim (Refuses r .nobody) fun g => if rest.length ≠ 4627 * ρ.n then Refuses r .malformed else
        (unnamed (parties _) fun j => ¬ Acks p g j ((rest.drop (4627 * j.val)).take 4627)).elim (Gives r (IsGroup O p · g)) (Refuses r) ⦄ := by
  have lb : (bytes b.val).length = b.length := Rust.bytes_length _
  have head : bytes confirm.HEAD.val = ascii "rime/record" := by unfold confirm.HEAD; decide
  have parts {data rest : Bytes} (h : data.length < 2 ^ 32) (e : bytes b.val = confirmedBytes data [rest]) :
      b.length = 15 + data.length + rest.length ∧ (bytes b.val).take 11 = ascii "rime/record" ∧
      Rust.number (((bytes b.val).drop 11).take 4) = data.length ∧ (bytes b.val).drop 15 = data ++ rest := by
    rw [confirmedBytes, List.flatten_singleton, List.append_assoc, List.append_assoc] at e
    have d11 := (congrArg (List.drop 11) e).trans (List.drop_left' rfl)
    refine ⟨by rw [← lb, e]; simp [ascii]; omega, by rw [e]; rfl, ?_, ?_⟩
    · rw [d11, List.take_left' (le_length ..), number_le]; exact Nat.mod_eq_of_lt h
    · rw [show 15 = 11 + 4 from rfl, ← List.drop_drop, d11, List.drop_left' (le_length ..)]
  have stop {Q : Res group.Group → Bytes → Bytes → Prop} (n : ∀ data rest, data.length < 2 ^ 32 → bytes b.val ≠ confirmedBytes data [rest]) :
      (ok (.Err .Malformed) : Result (Res group.Group)) ⦃ r => ((∀ data rest, data.length < 2 ^ 32 → bytes b.val ≠ confirmedBytes data [rest]) →
        Refuses r .malformed) ∧ ∀ data rest, data.length < 2 ^ 32 → bytes b.val = confirmedBytes data [rest] → Q r data rest ⦄ :=
    (spec_ok _).2 ⟨fun _ => ⟨_, rfl, rfl⟩, fun data rest h e => absurd e (n data rest h)⟩
  unfold confirm.check_confirmed
  refine spec_bind (reader_new_spec _) fun r ⟨h0, h1⟩ => spec_bind (reader_array_spec _ r b (by omega)) ?_
  rintro ⟨res, r2⟩ ⟨k1, k2⟩
  rw [h0, h1] at *
  split at k2
  swap
  · obtain ⟨rfl, -⟩ := k2
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact stop fun data rest h e => ‹¬ _› (by have := (parts h e).1; show 11 ≤ _; omega)
  rename_i c11
  have c11 : 11 ≤ b.length - 0 := c11
  obtain ⟨⟨a, rfl, ha⟩, k2⟩ := k2
  have k2 : r2.at.val = 11 := k2
  refine try_ok _ _ ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun s hs => ?_
  have es : s = true ↔ (bytes b.val).take 11 = ascii "rime/record" := by
    rw [hs, decide_eq_true_eq, ← Rust.bytes_inj, to_slice_val, to_slice_val, head, ha, bytes_take]; rfl
  split
  swap
  · exact stop fun data rest h e => ‹¬ _› (es.2 (parts h e).2.1)
  refine spec_bind (reader_array_spec _ r2 b (by omega)) ?_
  rintro ⟨res, r4⟩ ⟨m1, m2⟩
  rw [k1, k2] at *
  split at m2
  swap
  · obtain ⟨rfl, -⟩ := m2
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact stop fun data rest h e => ‹¬ _› (by have := (parts h e).1; show 4 ≤ _; omega)
  rename_i c4
  have c4 : 4 ≤ b.length - 11 := c4
  obtain ⟨⟨w, rfl, hw⟩, m2⟩ := m2
  have m2 : r4.at.val = 15 := m2
  have ew : bytes w.val = ((bytes b.val).drop 11).take 4 := by rw [hw, bytes_take, bytes_drop]; rfl
  have el : (UScalar.cast .Usize (core.num.U32.from_le_bytes w)).val = Rust.number (((bytes b.val).drop 11).take 4) := by
    rw [← ew, ← u32_from_le]; scalar_tac
  refine try_ok _ _ (spec_bind (reader_take_spec r4 b _ (by omega)) ?_)
  rintro ⟨res, r6⟩ ⟨n1, n2⟩
  rw [m1, m2, el] at *
  split at n2
  swap
  · obtain ⟨rfl, -⟩ := n2
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact stop fun data rest h e => ‹¬ _› (by have := parts h e; omega)
  obtain ⟨⟨v, rfl, hv⟩, n2⟩ := n2
  generalize hN : Rust.number (((bytes b.val).drop 11).take 4) = N at *
  have ev : bytes v.val = ((bytes b.val).drop 15).take N := by rw [hv, bytes_take, bytes_drop]
  have lv : (bytes v.val).length = N := by rw [ev]; simp; omega
  have l4 : (((bytes b.val).drop 11).take 4).length = 4 := by simp; omega
  have lt : N < 2 ^ 32 := by have := number_lt (((bytes b.val).drop 11).take 4); rwa [hN, l4] at this
  have whole : bytes b.val = confirmedBytes (bytes v.val) [(bytes b.val).drop (15 + N)] := by
    have := le_of_number (((bytes b.val).drop 11).take 4)
    rw [l4, hN] at this
    rw [confirmedBytes, lv, this, ← es.1 ‹_›, ev, List.flatten_singleton, ← List.take_add, ← List.take_add, List.take_append_drop]
  refine try_ok _ _ (spec_mono (after_check hX hρ hp d hd v.deref (fun e => Sess.residual e) (next := fun r g =>
    if ((bytes b.val).drop (15 + N)).length ≠ 4627 * ρ.n then Refuses r .malformed else (unnamed (parties _) fun j =>
      ¬ Acks p g j ((((bytes b.val).drop (15 + N)).drop (4627 * j.val)).take 4627)).elim (Gives r (IsGroup O p · g)) (Refuses r))
    fun x y _ k => spec_bind (reader_rest_spec r6 b (by omega)) ?_) fun r h => ⟨fun n => absurd whole (n _ _ (lv ▸ lt)), fun data rest hl e => ?_⟩)
  · rintro ⟨res, r8⟩ ⟨-, ⟨u, rfl, hu⟩, -⟩
    have eu : bytes u.val = (bytes b.val).drop (15 + N) := by rw [hu, bytes_drop, n2]
    refine try_ok _ _ (spec_bind (test_spec hX k _) fun r t => ?_)
    rw [deref_val, eu, show u.deref.length = ((bytes b.val).drop (15 + N)).length by rw [← eu]; simp] at t
    split at t
    · subst t
      refine try_err _ _ ?_
      simp only [Sess.residual]
      exact (spec_ok _).2 (by rw [if_pos ‹_›]; exact ⟨_, rfl, rfl⟩)
    · simp only [if_neg ‹¬ _›]
      generalize unnamed (parties (G φ κ)) _ = o at t
      cases o with
      | some w =>
        obtain ⟨e, rfl, he⟩ := t
        refine try_err _ _ ?_
        simp only [Sess.residual]
        exact (spec_ok _).2 ⟨e, rfl, he⟩
      | none =>
        obtain rfl : r = .Ok () := t
        exact try_ok _ _ ((spec_ok _).2 ⟨_, rfl, k.key.group⟩)
  · obtain ⟨-, -, p1, p2⟩ := parts hl e
    obtain rfl : data = bytes v.val := by rw [ev, p2, p1, List.take_left]
    obtain rfl : rest = (bytes b.val).drop (15 + N) := by rw [← List.drop_drop, p2, p1, List.drop_left]
    simpa only [deref_val] using h
end Rime.Mldsa87.MaskedForm.Tie
