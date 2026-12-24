import Refine.RimeEarned.Proof.Base
import Refine.RimeEarned.Statement.Calls
/-! # Outside calls for given functions -/
noncomputable section
namespace Refine.RimeEarned.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped
open Fips204 (Bytes)

/-- The lengths that the laws of Computes ask of the functions. -/
structure Sized (φ : Fns) : Prop where
  (identity : ∀ k, (φ.identity k).length ≤ 2592) (sign : ∀ k c m r, ∀ s ∈ φ.sign k c m r, s.length = 4627)
  (ek : ∀ d, (φ.ek d).length = 1568) (enc : ∀ e c, (φ.enc e c).1.length = 1568 ∧ (φ.enc e c).2.length = 32)
  (dec : ∀ d c, (φ.dec d c).length = 32)

theorem big {n : ℕ} (h : n ≤ 2 ^ 32 - 1) : n ≤ Usize.max := h.trans usize_big
/-- A vector, a slice and an array that hold given bytes, if these fit. -/
def toVec (b : Bytes) : alloc.vec.Vec U8 := if h : b.length ≤ Usize.max then .from (unbytes b) (by simpa using h) else .new U8
def toSlice (b : Bytes) : Slice U8 := (toVec b).deref
def toArray (N : Usize) (b : Bytes) : Array U8 N := arr N (fix N.val b)
theorem toVec_bytes {b : Bytes} (h : b.length ≤ Usize.max) : bytes (toVec b).val = b := by simp [toVec, h]
theorem toVec_length {b : Bytes} (h : b.length ≤ Usize.max) : (toVec b).length = b.length := by
  simpa using congrArg List.length (toVec_bytes h)
theorem toSlice_bytes {b : Bytes} (h : b.length ≤ Usize.max) : bytes (toSlice b).val = b := by
  rw [toSlice, deref_val, toVec_bytes h]
theorem toArray_bytes {N : Usize} {b : Bytes} (h : b.length = N.val) : bytes (toArray N b).val = b := by
  rw [toArray, bytes_arr, ofFn_fix _ _ h]
/-- A vector that holds a short list. -/
def vecOf {T : Type} (l : List T) : alloc.vec.Vec T := if h : l.length ≤ Usize.max then .from l h else .new T
theorem vecOf_val {T : Type} {l : List T} (h : l.length ≤ 2 ^ 32 - 1) : (vecOf l).val = l := by simp [vecOf, big h]

section
variable (φ : Fns) (tag : String) (parts : List Bytes)
def fills (N : Usize) : Result (Array U8 N) := ok (toArray N (φ.HW tag parts N.val))
def reads' (n : Usize) : Result (alloc.vec.Vec U8) := ok (toVec (φ.HW tag parts n.val))
def blocks (n : Usize) : Result (alloc.vec.Vec (Array U8 136#usize)) :=
  ok (vecOf ((List.range n.val).map fun m => toArray 136#usize (first (fun i => φ.flow tag parts (136 * m + i)) 136)))
theorem fills_ok (N : Usize) : Fills φ (fills φ tag parts N) tag parts := (spec_ok _).2 (toArray_bytes (by simp [Fns.HW]))
theorem reads_ok (n : Usize) : Streams φ (reads' φ tag parts n) n tag parts := fun h =>
  (spec_ok _).2 (toVec_bytes (big (by simp [Fns.HW]; omega)))
theorem first_blocks (o : ℕ → Fin 256) (n : ℕ) :
    (List.range n).flatMap (fun m => first (fun i => o (136 * m + i)) 136) = first o (136 * n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, ih]; simp [first, Nat.mul_succ, List.range_add]
theorem blocks_ok (n : Usize) : Blocks φ (blocks φ tag parts n) n tag parts := fun h => (spec_ok _).2 (by
  rw [vecOf_val (by simp; omega), List.flatMap_map, Fns.HW, ← first_blocks]
  exact List.flatMap_congr fun m _ => toArray_bytes (by simp))
end

/-- The calls that compute φ. -/
@[reducible] def outside (φ : Fns) : rime_earned.Ext where
  capped_hash_f k p s l out := ok (.from ((List.range out.length).map fun m =>
    toArray 136#usize (φ.block (bytes k.val) p.val (s.val + m) (bytes l.val))) (by simp))
  capped_hash_labelled l y out := ok (toSlice (first (φ.labelled (bytes l.val) (bytes y.val)) out.length))
  capped_hash_shake256 y out := ok (toSlice (first (φ.shake (bytes y.val)) out.length))
  capped_ext_identity k := ok (toVec (φ.identity (bytes k.val)))
  capped_ext_sign k c m r := ok ((φ.sign (bytes k.val) (bytes c.val) (bytes m.val) (bytes r.val)).map toVec)
  capped_ext_verify a b c d := ok (φ.verify (bytes a.val) (bytes b.val) (bytes c.val) (bytes d.val))
  capped_ext_kem_public d := ok (toVec (φ.ek (bytes d.val)))
  capped_ext_kem_valid e := ok (φ.valid (bytes e.val))
  capped_ext_encaps e c := ok (toVec (φ.enc (bytes e.val) (bytes c.val)).1, toArray 32#usize (φ.enc (bytes e.val) (bytes c.val)).2)
  capped_ext_decaps d c := ok (toArray 32#usize (φ.dec (bytes d.val) (bytes c.val)))
  pieces_ramp_group x := fills φ "group" [bytes x.val] _
  pieces_ramp_piece x salt m n := blocks φ "piece" [bytes x.val, bytes salt.val, le 8 m.val] n
  pieces_ramp_group_key G x := fills φ "group-key" [le 8 G.val, bytes x.val] _
  pieces_ramp_noise k salt m n := blocks φ "noise" [bytes k.val, bytes salt.val, le 8 m.val] n
  pieces_ramp_sub_seed s x := fills φ "sub-seed" [bytes s.val, bytes x.val] _
  pieces_ramp_sub_seed64 s x := fills φ "sub-seed-64" [bytes s.val, bytes x.val] _
  pieces_ramp_run s did fresh := fills φ "run" [bytes s.val, bytes did.val, bytes fresh.val] _
  pieces_ramp_draw run title x n := reads' φ "draw" [bytes run.val, bytes title.val, le 8 x.val] n
  pieces_ramp_coin_commitment did j cts x := fills φ "coin-commitment" [bytes did.val, le 2 j.val, bytes cts.val, bytes x.val] _
  pieces_ramp_contribution did vw j x := fills φ "contribution" [bytes did.val, bytes vw.val, le 2 j.val, bytes x.val] _
  pieces_ramp_keygen_mask k salt n := reads' φ "keygen-mask" [bytes k.val, bytes salt.val] n
  pieces_ramp_seal k m := fills φ "seal" [bytes k.val, le 8 m.val] _
  pieces_labels_description x := fills φ "description" [bytes x.val] _
  pieces_labels_entry did vw r j x := fills φ "entry" [bytes did.val, bytes vw.val, le 1 r.val, le 2 j.val, bytes x.val] _
  pieces_labels_key_identifier did vw rho gid := fills φ "key-identifier" [bytes did.val, bytes vw.val, bytes rho.val, bytes gid.val] _
  pieces_labels_pair did vw i j low high :=
    fills φ "pair" [bytes did.val, bytes vw.val, le 2 i.val, le 2 j.val, bytes low.val, bytes high.val] _
  pieces_labels_seed_digest did vw m x := fills φ "seed-digest" [bytes did.val, bytes vw.val, le 8 m.val, bytes x.val] _
  pieces_labels_opening x := fills φ "opening" [bytes x.val] _
  pieces_labels_salt did vw x := fills φ "salt" [bytes did.val, bytes vw.val, bytes x.val] _
  pieces_labels_view vw r x := fills φ "view" [bytes vw.val, le 1 r.val, bytes x.val] _

theorem computes {φ : Fns} (h : Sized φ) : @Computes (outside φ) φ := by
  refine @Computes.mk (outside φ) φ (fun y o => (spec_ok _).2 ?_) (fun l y o _ _ => (spec_ok _).2 ?_)
    (fun k p s l o _ _ => (spec_ok _).2 ?_) (fun k => (spec_ok _).2 ?_) (fun k c m r _ => (spec_ok _).2 ?_)
    (fun _ _ _ _ => (spec_ok _).2 rfl) (fun d => (spec_ok _).2 ?_)
    (fun _ _ => (spec_ok _).2 rfl) (fun e c _ _ => (spec_ok _).2 ?_) (fun d c _ => (spec_ok _).2 ?_)
    (fun _ => fills_ok ..) (fun _ _ _ _ => blocks_ok _ _ _ _) (fun _ _ => fills_ok ..) (fun _ _ _ _ => blocks_ok _ _ _ _) (fun _ _ => fills_ok ..)
    (fun _ _ => fills_ok ..) (fun _ _ _ => fills_ok ..) (fun _ _ _ _ => reads_ok _ _ _ _) (fun _ _ _ _ => fills_ok ..)
    (fun _ _ _ _ => fills_ok ..) (fun _ _ _ => reads_ok _ _ _ _) (fun _ _ => fills_ok ..) (fun _ => fills_ok ..)
    (fun _ _ _ _ _ => fills_ok ..) (fun _ _ _ _ => fills_ok ..) (fun _ _ _ _ _ _ => fills_ok ..) (fun _ _ _ _ => fills_ok ..)
    (fun _ => fills_ok ..) (fun _ _ _ => fills_ok ..) (fun _ _ _ => fills_ok ..)
  · exact toSlice_bytes (by simp)
  · exact toSlice_bytes (by simp)
  · simp only [Slice.from_val, List.map_map]
    exact List.map_congr_left fun m _ => toArray_bytes (by simp [RimeCapped.Fns.block])
  · have f : (φ.identity (bytes k.val)).length ≤ Usize.max := big ((h.identity _).trans (by norm_num))
    exact ⟨by rw [toVec_length f]; exact h.identity _, toVec_bytes f⟩
  · cases e : φ.sign (bytes k.val) (bytes c.val) (bytes m.val) (bytes r.val) with
    | none => simp
    | some s =>
      have l := h.sign _ _ _ _ s e
      have f : s.length ≤ Usize.max := big (by omega)
      exact ⟨fun t ht => by cases ht; rw [toVec_length f, l], congrArg some (toVec_bytes f)⟩
  · have f : (φ.ek (bytes d.val)).length ≤ Usize.max := big (by rw [h.ek]; norm_num)
    exact ⟨by rw [toVec_length f, h.ek], toVec_bytes f⟩
  · have f : (φ.enc (bytes e.val) (bytes c.val)).1.length ≤ Usize.max := big (by rw [(h.enc _ _).1]; norm_num)
    exact ⟨by rw [toVec_length f, (h.enc _ _).1], Prod.ext (toVec_bytes f) (toArray_bytes (h.enc _ _).2)⟩
  · exact toArray_bytes (h.dec _ _)

/-! ## From claims to runs -/
theorem same_vec {u v : alloc.vec.Vec U8} {b} (hu : Same u b) (hv : bytes v.val = b) : u = v :=
  alloc.vec.Vec.ext _ _ (bytes_injective (hu.trans hv.symm))
theorem gives {α β : Type} {x : Result (Res α)} {P : α → β → Prop} {s} {Q : β → Prop} (h : x ⦃ r => Gives P r s ⦄)
    (e : ∃ b, s = .ok b ∧ Q b) : ∃ a b, x = ok (.Ok a) ∧ P a b ∧ Q b := by
  obtain ⟨b, rfl, hb⟩ := e
  obtain ⟨r, e, h⟩ := spec_imp_exists h
  cases r with
  | Ok a => exact ⟨a, b, e, h, hb⟩
  | Err _ => exact h.elim
/-- A call that changes the process, and one that reads it. -/
theorem commits {α β : Type} {x : Result (Res α × process.Process)} {P : α → β → Prop} {M : process.Process → Process → Prop} {b p}
    {s : Except Why β × Process} (h : x ⦃ r y => Gives P r s.1 ∧ M y s.2 ⦄) (e : s = (.ok b, p)) :
    ∃ a y, x = ok (.Ok a, y) ∧ P a b ∧ M y p := by
  subst e
  obtain ⟨⟨r, y⟩, e, h, hy⟩ := spec_imp_exists h
  cases r with
  | Ok a => exact ⟨a, y, e, h, hy⟩
  | Err _ => exact h.elim
theorem of_next {σ α β : Type} {P : α → β → Prop} {u : σ} {r b v} (h : Ends P u r (.next b v)) : ∃ a m, r = .Ok (a, m) ∧ P a b ∧ Same m v := by
  match r, h with
  | .Ok (a, m), h => exact ⟨a, m, rfl, h⟩
theorem of_wait {σ α β : Type} {P : α → β → Prop} {u : σ} {r v} (h : Ends P u r (.wait v)) : ∃ m, r = .Err (.Wait u m) ∧ Same m v := by
  match r, h with
  | .Err (.Wait _ m), ⟨rfl, h⟩ => exact ⟨m, rfl, h⟩
end Refine.RimeEarned.Witness
