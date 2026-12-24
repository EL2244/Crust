import Refine.Ogive.Proof.Recover.Check
import Refine.Ogive.Proof.Recover.Keys
import Refine.Ogive.Proof.Recover.Short
/-! # Load and Recover -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Rime (ascii)
open Refine.Mldsa (Poly SignedPoly IsMatrix AllRed)
variable [X : ogive.Ext] {φ : Fns}
open Keygen

omit X in
theorem flat_parts (b : Bytes) {H : List ℕ} (hn : H.Nodup) (hb : b.length = 32 * H.length) :
    H.flatMap (fun U => part b (32 * H.idxOf U) 32) = b := by
  have all (k : ℕ) (hk : k ≤ H.length) : (H.take k).flatMap (fun U => part b (32 * H.idxOf U) 32) = b.take (32 * k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [take_next hk, List.flatMap_append, ih (by omega), List.flatMap_singleton, hn.idxOf_getElem, Nat.mul_succ, List.take_add]; rfl
  have := all _ le_rfl
  rwa [List.take_length, ← hb, List.take_length] at this
theorem load_spec (hX : Computes φ) {x g} (h : IsGroup x g) (i : U16) (hi : i.val ∈ g.τ.parties) (secret : Slice U8)
    (hs : secret.val.length = g.τ.secretLen i.val) : load.load x i secret ⦃ r => Gave IsSigner r (load φ g i.val (bytes secret.val)) ⦄ := by
  have t := h.terms
  have := usize_big; have := t.fit.secretLen_le i.val
  have nd := t.fit.held_nodup i.val
  unfold load.load load
  refine spec_bind (held_spec t i) fun held hH => spec_bind (boxed_keys_spec t) fun k hk => ?_
  have hs' := hs
  unfold Terms.secretLen at hs' this
  step as ⟨a, ha⟩
  rw [hk] at ha
  refine spec_bind (slice_from rfl a (by rw [bytes_length]; omega)) fun s es => spec_bind (vec_bytes es) fun v ev => ?_
  simp only [wiped_new, bind_tc_ok, kept_eq, if_true]
  have lv : v.val.length = 32 * (g.τ.held i.val).length := by rw [length_of ev]; simp; omega
  have seed (U : ℕ) : g.seedIn i.val (bytes secret.val) U = part (bytes v.val) (32 * (g.τ.held i.val).idxOf U) 32 := by
    rw [ev, part_drop, ha, Group.seedIn, Nat.mul_add]
  refine spec_bind (keys_spec hX h i hi _ secret (deref_nats hH) hs) fun ⟨keys, listed⟩ ⟨hK, hL⟩ => ?_
  show (if listed = true then _ else _ : Result _) ⦃ _ ⦄
  split
  swap
  · next c => rw [need_neg fun q => c (hL.2 q)]; exact (spec_ok _).2 rfl
  next c =>
  rw [need_pos (hL.1 c), step_ok]
  refine spec_bind (pieces_spec hX h _ _ (deref_nats hH) nd (List.filter_subset' _) (by rw [deref_val]; omega)) fun ⟨pieces, drawn⟩ ⟨h1, h2⟩ => ?_
  simp only [deref_val, ← seed] at h1 h2
  show (if drawn = true then _ else _ : Result _) ⦃ _ ⦄
  split
  swap
  · next c => rw [need_neg fun q => c (h1.2 q)]; exact (spec_ok _).2 rfl
  next c =>
  rw [need_pos (h1.1 c), step_ok]
  have h2 := h2 c
  have hold : Holds ⟨x, i, keys, held, v, pieces, Array.repeat 14#usize 0#u8⟩ ⟨g, i.val, g.keyIn φ i.val (bytes secret.val), g.seedIn i.val (bytes secret.val),
      fun U => (piece φ g.τ (g.seedIn i.val (bytes secret.val) U) g.sid U).getD 0⟩ :=
    ⟨t, ⟨rfl, hi⟩, hH, List.forall₂_map_right_iff.2 (h2.imp fun _ _ k => k.1), fun U hU => by
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hU
      exact ((List.forall₂_iff_get.1 h2).2 m (h2.length_eq ▸ hm) hm).2⟩
  refine spec_bind (short_spec hold) fun b hb => ?_
  step as ⟨b', hb'⟩
  rw [← hb'] at hb
  split
  swap
  · next c => rw [need_neg fun q => c (hb.2 q)]; exact (spec_ok _).2 rfl
  next c =>
  rw [need_pos (hb.1 c)]
  refine (spec_ok _).2 ⟨h, hold.party, hK, hH, ⟨?_, fun U hU => ?_⟩, hold.pieces, hold.second, hb.1 c⟩
  · dsimp only
    rw [funext seed, flat_parts _ nd (by rw [bytes_length, lv])]; rfl
  · have := List.idxOf_lt_length_iff.2 hU
    dsimp only at this ⊢
    rw [seed, part_length _ (by rw [bytes_length]; omega)]
theorem recover_spec (hX : Computes φ) (seed) (description data : Slice U8) : load.Signer.recover seed description data ⦃ r =>
    Gave IsSigner r (recover φ (bytes seed.val) (bytes description.val) (bytes data.val)) ⦄ := by
  unfold load.Signer.recover recover
  refine spec_bind (check_spec hX _ _) fun r hr => try_gave hr (fun _ => residual_err _ _) fun c ⟨d, g, box⟩ ⟨hd, hg, eτ, hb, lb⟩ _ => ?_
  dsimp only at hd hg eτ hb lb ⊢
  refine spec_bind (party_of_spec hX hd seed) fun r hr => try_gave hr (fun _ => residual_err _ _) fun i j ⟨ei, hj⟩ _ => ?_
  subst ei
  have hj' := Terms.mem_parties.1 hj
  simp only [lift, bind_tc_ok]
  step as ⟨n, hn⟩
  have hn : n.val = i.val - 1 := by simpa using hn
  refine spec_bind (owned_vec hb n (by simp [Terms.parties]; omega)) fun v hv => ?_
  rw [Terms.parties, map_at _ (by omega), hn, show i.val - 1 + 1 = i.val by omega] at hv
  have lv := length_of hv
  rw [lb _ hj] at lv
  refine spec_bind (open_box_spec hX seed c.g.gid i _ (by rw [deref_val]; omega)) fun r hr => ?_
  rw [deref_val, hv, hg.names.2.1] at hr
  refine try_gave hr (fun _ => residual_err _ _) fun w secret ⟨hw, lw⟩ _ => ?_
  refine spec_mono (load_spec hX hg i (eτ ▸ hj) _ (by rw [deref_val, length_of hw, lw, eτ]; omega)) fun r hr => ?_
  rwa [deref_val, show bytes w.val = secret from hw] at hr
end Refine.Ogive
