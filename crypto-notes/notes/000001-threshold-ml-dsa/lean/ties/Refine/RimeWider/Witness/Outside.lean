import Refine.RimeWider.Proof.Sets
import Refine.RimeWider.Statement
import Refine.AllLive.Witness.Calls
/-! # Outside calls for given functions -/
noncomputable section
namespace Refine.RimeWider.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_wider
open Common hiding fixed part
open AllLive.Tie (first hat)
open AllLive.Tie.Witness (arrOf arrOf_bytes vecOf vecOf_bytes blocksOf blocksOf_bytes matrixOf isMat)

/-- The lengths that the laws of Computes ask of the functions, with weights of zero. -/
structure Sized (φ : Fns) : Prop where
  (identity : ∀ k, (φ.identity k).length ≤ 2592) (sign : ∀ k c m r, ∀ s ∈ φ.sign k c m r, s.length = 4627)
  (ek : ∀ d, (φ.ek d).length = 1568) (enc : ∀ e c, (φ.enc e c).1.length = 1568 ∧ (φ.enc e c).2.length = 32)
  (dec : ∀ d c, (φ.dec d c).length = 32) (weights : φ.weights = 0)

theorem big {n : ℕ} (h : n ≤ 2 ^ 32 - 1) : n ≤ Usize.max := h.trans usize_big
/-- A vector and an array that hold given bytes, if these fit. -/
def toVec (b : Bytes) : alloc.vec.Vec U8 := if h : b.length ≤ Usize.max then .from (unbytes b) (by simpa using h) else .new U8
def toArray (N : Usize) (b : Bytes) : Array U8 N := arr N (fix N.val b)
theorem toVec_bytes {b : Bytes} (h : b.length ≤ 2 ^ 32 - 1) : bytes (toVec b).val = b := by simp [toVec, big h]
theorem toVec_length {b : Bytes} (h : b.length ≤ 2 ^ 32 - 1) : (toVec b).length = b.length := by
  simpa using congrArg List.length (toVec_bytes h)
theorem toArray_bytes {N : Usize} {b : Bytes} (h : b.length = N.val) : bytes (toArray N b).val = b := by
  rw [toArray, bytes_arr, ofFn_fix _ _ h]
/-- A vector that holds a short list. -/
def listVec {T : Type} (l : List T) : alloc.vec.Vec T := if h : l.length ≤ Usize.max then .from l h else .new T
theorem listVec_val {T : Type} {l : List T} (h : l.length ≤ 2 ^ 32 - 1) : (listVec l).val = l := by simp [listVec, big h]
theorem first_length (o : AllLive.Tie.Stream) (n : ℕ) : (first o n).length = n := by simp [first]
theorem H_length (φ : Fns) (l p n) : (φ.H l p n).length = n := first_length ..

section
variable (φ : Fns) (label : String) (parts : List Bytes)
def inArray (N : Usize) : Result (Array U8 N) := ok (arrOf N (φ.flow label parts))
def inBytes (n : Usize) : Result (alloc.vec.Vec U8) := ok (vecOf (φ.flow label parts) n)
def inBlocks (n : Usize) : Result (alloc.vec.Vec (Array U8 136#usize)) := ok (blocksOf (φ.flow label parts) n)
theorem inArray_ok (N : Usize) : InArray φ (inArray φ label parts N) label parts := (spec_ok _).2 (arrOf_bytes ..)
theorem inBytes_ok (n : Usize) : InBytes φ (inBytes φ label parts n) n label parts := fun _ => (spec_ok _).2 (vecOf_bytes ..)
theorem inBlocks_ok (n : Usize) : InBlocks φ (inBlocks φ label parts n) n label parts := fun _ => (spec_ok _).2 (blocksOf_bytes ..)
end

/-- Calls of the crate rime that this crate never makes. -/
@[reducible] def unused : rime.Ext where
  hash_shake256 _ _ := fail .panic
  hash_f _ _ _ _ _ := fail .panic
  ext_sign _ _ _ _ := fail .panic
  ext_verify _ _ _ _ := fail .panic
  ext_verify_stock _ _ _ _ _ := fail .panic
  shaped_math_key_check _ _ := fail .panic
  ext_identity _ := fail .panic
  hash_shake128 _ _ := fail .panic
  ext_kem_public _ := fail .panic
  ext_kem_valid _ := fail .panic
  ext_encaps _ _ := fail .panic
  ext_decaps _ _ := fail .panic
  shaped_constants _ _ := fail .panic
  shaped_math_short_table _ := fail .panic
/-- The calls that compute φ. -/
@[reducible] def outside (φ : Fns) : rime_wider.Ext where
  toAllLive := AllLive.Tie.Witness.calls ⟨fun _ => 0, fun _ => true, fun _ _ => 0, fun _ _ => 0⟩ ⟨0, φ.fips, 0, fun _ => 0⟩
  toRime := unused
  labels_h a b := ok (toArray _ (take 64 (φ.fips (bytes a.val ++ bytes b.val))))
  labels_matrix rho := ok (matrixOf (hat (φ.mat (bytes rho.val))), φ.whole (bytes rho.val))
  labels_sets head n g m := words .U64 ((drawSets (φ.shake (bytes head.val)) n.val g.val m.val).map bitset)
  posterior_of _ held groups _ := ok (listVec (List.replicate (held.length * groups.length) 0#i64))
  rime_wider_ext_identity k := ok (toVec (φ.identity (bytes k.val)))
  rime_wider_ext_sign k c m r := ok ((φ.sign (bytes k.val) (bytes c.val) (bytes m.val) (bytes r.val)).map toVec)
  rime_wider_ext_verify a b c d := ok (φ.verify (bytes a.val) (bytes b.val) (bytes c.val) (bytes d.val))
  rime_wider_ext_kem_public d := ok (toVec (φ.ek (bytes d.val)))
  rime_wider_ext_kem_valid e := ok (φ.valid (bytes e.val))
  rime_wider_ext_encaps e c := ok (toVec (φ.enc (bytes e.val) (bytes c.val)).1, toArray 32#usize (φ.enc (bytes e.val) (bytes c.val)).2)
  rime_wider_ext_decaps d c := ok (toArray 32#usize (φ.dec (bytes d.val) (bytes c.val)))
  rime_wider_hash_commit_pad gid i sd a n len := ok (toVec ((List.range' a.val n.val).flatMap fun k =>
    φ.H "commit-pad" [bytes gid.val, le 2 i.val, bytes sd.val, le 2 k] len.val))
  labels_salt did vw x := let y := φ.H "salt" [bytes did.val, bytes vw.val, bytes x.val] 96
    ok (toArray _ (y.take 64), toArray _ (y.drop 64))
  labels_row x := inArray φ "row" [bytes x.val] _
  hash_head x := inArray φ "head" [bytes x.val] _
  rime_wider_hash_group x := inArray φ "group" [bytes x.val] _
  hash_piece x salt m n := inBlocks φ "piece" [bytes x.val, bytes salt.val, le 8 m.val] n
  hash_group_key G x := inArray φ "group-key" [le 8 G.val, bytes x.val] _
  hash_noise k salt m n := inBlocks φ "noise" [bytes k.val, bytes salt.val, le 8 m.val] n
  hash_own_key i x := inArray φ "own-key" [le 2 i.val, bytes x.val] _
  rime_wider_hash_token gid i k fresh := inArray φ "token" [bytes gid.val, le 2 i.val, bytes k.val, bytes fresh.val] _
  rime_wider_hash_nonce tk k n := inBlocks φ "nonce" [bytes tk.val, le 2 k.val] n
  rime_wider_hash_seed tk := inArray φ "seed" [bytes tk.val] _
  rime_wider_hash_commit gid i sd := inArray φ "commit" [bytes gid.val, le 2 i.val, bytes sd.val] _
  rime_wider_hash_session gid mu S digests sum := inArray φ "session" [bytes gid.val, bytes mu.val, le 8 S.val, bytes digests.val, bytes sum.val] _
  rime_wider_hash_label ssid x := inArray φ "label" [bytes ssid.val, bytes x.val] _
  rime_wider_hash_pad tk lb d n := inBlocks φ "score-pad" [bytes tk.val, bytes lb.val, le 2 d.val] n
  rime_wider_hash_coins tk lb n := inBytes φ "coin" [bytes tk.val, bytes lb.val] n
  rime_wider_hash_mask key lb k n := inBytes φ "mask" [bytes key.val, bytes lb.val, le 2 k.val] n
  hash_sub_seed s x := inArray φ "sub-seed" [bytes s.val, bytes x.val] _
  hash_sub_seed64 s x := inArray φ "sub-seed-64" [bytes s.val, bytes x.val] _
  labels_description x := inArray φ "description-for-pads" [bytes x.val] _
  hash_run s did fresh := inArray φ "run" [bytes s.val, bytes did.val, bytes fresh.val] _
  hash_draw run title x n := inBytes φ "draw" [bytes run.val, bytes title.val, le 8 x.val] n
  labels_entry did vw r j x := inArray φ "entry" [bytes did.val, bytes vw.val, le 1 r.val, le 2 j.val, bytes x.val] _
  labels_view vw r x := inArray φ "view" [bytes vw.val, le 1 r.val, bytes x.val] _
  hash_coin_commitment did j cts x := inArray φ "coin-commitment" [bytes did.val, le 2 j.val, bytes cts.val, bytes x.val] _
  labels_pair did vw i j low high := inArray φ "pair" [bytes did.val, bytes vw.val, le 2 i.val, le 2 j.val, bytes low.val, bytes high.val] _
  hash_seal k m := inArray φ "seal" [bytes k.val, le 8 m.val] _
  labels_seed_digest did vw m x := inArray φ "seed-digest" [bytes did.val, bytes vw.val, le 8 m.val, bytes x.val] _
  hash_keygen_mask k salt n := inBytes φ "keygen-mask" [bytes k.val, bytes salt.val] n
  hash_contribution did vw j x := inArray φ "contribution" [bytes did.val, bytes vw.val, le 2 j.val, bytes x.val] _
  labels_draw_on run title x := inArray φ "draw" [bytes run.val, bytes title.val, bytes x.val] _
  labels_contribution_pad did vw j sd n := inBytes φ "contribution-pad" [bytes did.val, bytes vw.val, le 2 j.val, bytes sd.val] n
  labels_opening x := inArray φ "opening" [bytes x.val] _
  labels_key_identifier did vw rho gid := inArray φ "key-identifier" [bytes did.val, bytes vw.val, bytes rho.val, bytes gid.val] _
  labels_enrolments x := inArray φ "enrolments" [bytes x.val] _
  hash_deal_key s row origin := inArray φ "deal-key" [bytes s.val, bytes row.val, bytes origin.val] _
  rime_wider_hash_deal dk purpose x n := inBytes φ "deal" [bytes dk.val, le 1 purpose.val, le 8 x.val] n
  hash_seeds_tag head i x := inArray φ "seeds" [bytes head.val, le 2 i.val, bytes x.val] _
  rime_wider_hash_parcel_pad ss n := inBytes φ "parcel-pad" [bytes ss.val] n
  rime_wider_hash_parcel_digest x := inArray φ "parcel" [bytes x.val] _
  labels_record_tag k i gid := inArray φ "record-tag" [bytes k.val, le 2 i.val, bytes gid.val] _

theorem few {ρ : Row} (h : ρ ∈ rows) {count : ℕ} (e : ρ.estimates = .family count) : ρ.most * ρ.many ≤ 2 ^ 32 - 1 := by
  obtain ⟨ρ, h9, z₀, rfl⟩ := rows_cases h
  simp only [nine, List.mem_cons, List.not_mem_nil, or_false] at h9
  rcases h9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases z₀ <;> first | cases e; done | skip
  all_goals simp only [Row.most, Row.many, Row.g, grouped, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
theorem named_sub (x : AllLive.Tie.Stream) {N : ℕ} (h : 1 ≤ N) (a b : ℕ) : named x N a b ⊆ Finset.Icc 1 N := fun i hi => by
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hi
  have := Nat.mod_lt (x p).val h
  exact Finset.mem_Icc.2 (by omega)

theorem computes {φ : Fns} (h : Sized φ) : @Computes (outside φ) φ := by
  refine @Computes.mk (outside φ) φ (fun _ _ => (spec_ok _).2 (fixed_arr 256#usize _)) (fun _ _ => (spec_ok _).2 ?h)
    (fun _ => (spec_ok _).2 ⟨isMat _, rfl⟩) ?sets ?weights (fun k => (spec_ok _).2 ?identity) (fun k c m r _ => (spec_ok _).2 ?sign)
    (fun _ _ _ _ => (spec_ok _).2 rfl) (fun d => (spec_ok _).2 ?ek) (fun _ _ => (spec_ok _).2 rfl)
    (fun e c _ _ => (spec_ok _).2 ?enc) (fun d c _ => (spec_ok _).2 (toArray_bytes (h.dec _ _)))
    (fun _ => inArray_ok ..) (fun _ => inArray_ok ..) (fun _ => inArray_ok ..) (fun _ _ _ _ => inBlocks_ok _ _ _ _)
    (fun _ _ => inArray_ok ..) (fun _ _ _ _ => inBlocks_ok _ _ _ _) (fun _ _ => inArray_ok ..) (fun _ _ _ _ => inArray_ok ..)
    (fun _ _ _ => inBlocks_ok _ _ _ _) (fun _ => inArray_ok ..) (fun _ _ _ => inArray_ok ..) ?commitPad
    (fun _ _ _ _ _ => inArray_ok ..) (fun _ _ => inArray_ok ..) (fun _ _ _ _ => inBlocks_ok _ _ _ _)
    (fun _ _ _ => inBytes_ok _ _ _ _) (fun _ _ _ _ => inBytes_ok _ _ _ _) (fun _ _ => inArray_ok ..) (fun _ _ => inArray_ok ..)
    (fun _ => inArray_ok ..) (fun _ _ _ => inArray_ok ..) (fun _ _ _ _ => inBytes_ok _ _ _ _) (fun _ _ _ _ _ => inArray_ok ..)
    (fun _ _ _ => inArray_ok ..) (fun _ _ _ _ => inArray_ok ..) (fun _ _ _ _ _ _ => inArray_ok ..) (fun _ _ => inArray_ok ..)
    (fun _ _ _ _ => inArray_ok ..) ?salt (fun _ _ _ => inBytes_ok _ _ _ _) (fun _ _ _ _ => inArray_ok ..) (fun _ => inArray_ok ..)
    (fun _ _ _ _ => inArray_ok ..) (fun _ => inArray_ok ..) (fun _ _ _ => inArray_ok ..) (fun _ _ _ _ => inBytes_ok _ _ _ _)
    (fun _ _ _ => inArray_ok ..) (fun _ _ => inBytes_ok _ _ _ _) (fun _ => inArray_ok ..)
    (fun _ _ _ => inArray_ok ..) (fun _ _ _ => inArray_ok ..) (fun _ _ _ _ _ => inBytes_ok _ _ _ _)
  case h => exact toArray_bytes (by rw [take, List.length_take, List.length_ofFn]; rfl)
  case sets =>
    intro head n g m h1 h64 hm l _
    refine words_spec .U64 _ (big (by simp [drawSets]; omega)) fun x hx => ?_
    obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
    exact bitset_lt ((named_sub _ h1 _ _).trans (Finset.Icc_subset_Icc_right h64))
  case weights =>
    intro x ρ i count held groups fixed hx he _ _ h1 h2
    have l1 : held.length = (ρ.held φ i).length := by simpa using congrArg List.length h1
    have l2 : groups.length = (ρ.own φ i).length := by simpa using congrArg List.length h2
    have b := (Nat.mul_le_mul (held_length (φ := φ) hx.listed i) (own_length (φ := φ) hx.listed i)).trans (few hx.listed he)
    refine (spec_ok _).2 ?_
    rw [listVec_val (by rw [List.length_replicate, l1, l2]; exact b), l1, l2, h.weights]
    simp only [ints, List.map_replicate, Pi.zero_apply]
    rw [show List.map (0 : ℕ → ℤ) (ρ.own φ i) = List.replicate (ρ.own φ i).length 0 from List.map_const']
    generalize (ρ.held φ i) = l
    induction l with
    | nil => simp
    | cons a l ih => rw [List.flatMap_cons, ← ih, List.length_cons, Nat.succ_mul, Nat.add_comm, List.replicate_add]; rfl
  case identity =>
    have f : (φ.identity (bytes k.val)).length ≤ 2 ^ 32 - 1 := (h.identity _).trans (by norm_num)
    exact ⟨by rw [toVec_length f]; exact h.identity _, toVec_bytes f⟩
  case sign =>
    cases e : φ.sign (bytes k.val) (bytes c.val) (bytes m.val) (bytes r.val) with
    | none => simp
    | some s =>
      have l := h.sign _ _ _ _ s e
      have f : s.length ≤ 2 ^ 32 - 1 := by omega
      exact ⟨fun t ht => by cases ht; rw [toVec_length f, l], congrArg some (toVec_bytes f)⟩
  case ek =>
    have f : (φ.ek (bytes d.val)).length ≤ 2 ^ 32 - 1 := by rw [h.ek]; norm_num
    exact ⟨by rw [toVec_length f, h.ek], toVec_bytes f⟩
  case enc =>
    have f : (φ.enc (bytes e.val) (bytes c.val)).1.length ≤ 2 ^ 32 - 1 := by rw [(h.enc _ _).1]; norm_num
    exact ⟨by rw [toVec_length f, (h.enc _ _).1], Prod.ext (toVec_bytes f) (toArray_bytes (h.enc _ _).2)⟩
  case commitPad =>
    intro gid i sd a n len h1 h2
    refine (spec_ok _).2 (toVec_bytes ?_)
    rw [List.length_flatMap]
    simp only [H_length, List.map_const', List.length_range', List.sum_replicate, smul_eq_mul]
    exact (Nat.mul_le_mul (show n.val ≤ 2 ^ 16 by omega) h2).trans (by norm_num)
  case salt =>
    intro did vw x
    refine (spec_ok _).2 ?_
    show bytes (toArray _ _).val ++ bytes (toArray _ _).val = _
    rw [toArray_bytes (by simp [H_length]), toArray_bytes (by simp [H_length]), List.take_append_drop]

/-! ## From claims to runs -/
theorem same_vec {u v : alloc.vec.Vec U8} {b} (hu : Same u b) (hv : bytes v.val = b) : u = v :=
  alloc.vec.Vec.ext _ _ (bytes_injective (hu.trans hv.symm))
theorem gives {α β : Type} {x : Result (Res α)} {P : α → β → Prop} {s b} (h : x ⦃ r => Gives P r s ⦄) (e : s = .ok b) :
    ∃ a, x = ok (.Ok a) ∧ P a b := by
  subst e
  obtain ⟨r, e, h⟩ := spec_imp_exists h
  cases r with
  | Ok a => exact ⟨a, e, h⟩
  | Err _ => exact h.elim
theorem moves {α β σ τ : Type} {x : Result (Res α × σ)} {P : α → β → Prop} {R : σ → τ → Prop} {d s b t}
    (h : x ⦃ r x' => Moves P R d s r x' ⦄) (e : s = .ok (b, t)) : ∃ a y, x = ok (.Ok a, y) ∧ P a b ∧ R y t := by
  subst e
  obtain ⟨⟨r, y⟩, e, h, -⟩ := spec_imp_exists h
  cases r with
  | Ok a => exact ⟨a, y, e, h⟩
  | Err _ => exact h.elim
/-- A vector of vectors that holds a list of byte strings. -/
def toVecs (l : List Bytes) : alloc.vec.Vec (alloc.vec.Vec U8) := listVec (l.map toVec)
theorem toVecs_owned {l : List Bytes} (h : l.length ≤ 2 ^ 32 - 1) (hl : ∀ b ∈ l, b.length ≤ 2 ^ 32 - 1) :
    owned (toVecs l).deref.val = l := by
  rw [deref_val, toVecs, listVec_val (by simpa), owned, List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun b hb => toVec_bytes (hl b hb)
theorem owned_get {v : List (alloc.vec.Vec U8)} {l : List Bytes} (h : owned v = l) {k : ℕ} (hk : k < l.length) :
    bytes (v[k]!).val = l[k]! := by
  subst h
  rw [owned, List.length_map] at hk
  rw [getElem!_pos v k hk, owned, getElem!_pos _ k (by simpa), List.getElem_map]
end Refine.RimeWider.Witness
