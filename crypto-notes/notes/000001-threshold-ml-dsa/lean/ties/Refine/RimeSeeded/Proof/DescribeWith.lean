import Refine.RimeSeeded.Proof.Describe
import Refine.Rime.Proof.Confirm
/-! # The description that describe_with writes for keys from seeds -/
noncomputable section
namespace Rime.Tie.Seeded
attribute [local instance] flagsForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Sess
open Rime.Encoding hiding entryBytes publicBytes
open Common hiding fixed
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n}

theorem describe_seeded (hρ : ρ ∈ Estimates.rows) {p : Description (G φ κ)} (hp : Names p) (d : Slice U8) (hd : bytes d.val = paramsBytes (wire φ κ) p) (t : U8) (label : Slice U8)
    (keys : Slice (alloc.vec.Vec U8)) (ht : t.val = ρ.t) (hl : bytes label.val = p.name)
    (hk : Each keys.val (parties _) fun j => B.bytes (n := 2592) (p.keys j)) :
    describe.describe_with (suiteName ρ) ⟨false, false, 0#u16⟩ t label keys ⦃ x => x.val = d.val ⦄ := by
  have := big; have := line_bounds ρ hρ; have := hp.1
  have l1 := of_bytes hl
  have l2 : keys.val.length = ρ.n := by simpa [owned] using congrArg List.length hk
  have fl : (owned keys.val).flatten = ((parties _).map p.keys).flatMap (B.bytes (n := 2592)) := by rw [hk, List.flatMap_def, keys_map]
  have su : params.Suite.byte (suiteName ρ) ⦃ x => x.val = (suite ρ).val ⦄ := by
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
    · unfold params.SUITES
      obtain h | h := suite_cases ρ hρ
      · rw [h.1, ← hs, h.2]; simp [List.range']
      · rw [h.1, ← hs, h.2.1]; simp [List.range']
  unfold describe.describe_with describe.join_keys describe.join_keys_loop
  refine Rime.Tie.past_test (by omega) (by omega) (by rw [hk]; simp) ?_
  refine spec_bind su fun y hy => ?_
  simp only [lift, bind_tc_ok]
  have z (k : U8) : (k * core.convert.num.FromU8Bool.from false : Result U8) ⦃ r => r = 0#u8 ⦄ :=
    spec_mono (U8.mul_spec (show k.val * 0 ≤ _ by simp)) fun r hr => UScalar.eq_of_val_eq hr
  have a0 (x : U8) : (x + 0#u8 : Result U8) ⦃ r => r = x ⦄ := by
    step as ⟨r, hr⟩
    exact UScalar.eq_of_val_eq (by simpa using hr)
  refine spec_bind (z _) fun _ e1 => e1 ▸ spec_bind (a0 y) fun _ e2 => e2 ▸ spec_bind (z _) fun _ e3 => e3 ▸ spec_bind (a0 y) fun _ e4 => e4 ▸
    spec_bind (z _) fun _ e5 => e5 ▸ spec_bind (a0 y) fun _ e6 => e6 ▸ ?_
  have hx : byte y = suite ρ := Fin.ext hy
  have z' : (core.convert.num.FromUsizeBool.from false).val = 0 := by simp [core.convert.num.FromUsizeBool.from]
  refine spec_bind (Usize.mul_spec (by simp [z'])) fun m hm => ?_
  have hm : m.val = 0 := by simpa [z'] using hm
  step as ⟨s, s1, s2⟩
  refine spec_bind (pack_join_spec _ s (by simp [s1, hm]; omega)) fun u hu => spec_bind (pack_join_spec _ label (by simp [hu, s1, hm]; omega)) fun w hw => ?_
  have ew : bytes w.val = [1, suite ρ, .ofNat 256 ρ.t, .ofNat 256 ρ.n, .ofNat 256 p.name.length] ++ p.name := by
    rw [hw, deref_val, hu, s1, hm, bytes_append, hl, to_slice_val, ← hx]
    refine congrArg (· ++ p.name) ?_
    show [byte 1#u8, byte y, byte t, byte (UScalar.cast .U8 keys.len), byte (UScalar.cast .U8 label.len)] = _
    congr 3
    · exact Fin.ext (ht.trans (Nat.mod_eq_of_lt (by omega)).symm)
    · congr 2
      · exact Fin.ext (by simp [l2])
      · exact Fin.ext (by simp [l1])
  refine spec_mono (extend_loop keys w (by rw [of_bytes ew, fl, flatMap_bytes_length]; simp; omega) _ (fun it it' i x e => ?_)
    fun it it' x e => ?_) fun r hr => Rust.bytes_injective (by rw [hr, ew, fl, hd, params_eq])
  all_goals simp only [describe.join_keys_loop.body, e, bind_tc_ok]; rfl
end Rime.Tie.Seeded
