import Rime.Proof.Game.MassWork
import Rime.Reasons.Statement.Reductions
import Rime.Witness.InnerControls.KeyBase
open Common.Hop Rime.Masked Rime.Model
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace Rime.Reasons
open Classical Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Control Rime.Keygen
variable {ρ : Row} {W : World ρ.n} {α β : Type} {n m : ℕ}

theorem sure_lift {p : X (Model.signer ρ W) α} (h : NoDraw p) : Sure (OptionT.lift p : Y (Model.signer ρ W) α) := Hop.noDraw_bind h fun _ => trivial
theorem sure_attempt {c : Y (Model.signer ρ W) α} (h : Sure c) : Sure (attempt c) := sure_lift h
theorem sure_session (x : Masked.Point ρ W) : Sure (OptionT.lift (call (Ora.s (T := Model.signer ρ W) x)) : Y (Model.signer ρ W) _) := fun _ => trivial
section
attribute [local irreducible] Sure
theorem sure_failing {c : Party (Model.setting ρ W) → Y (Model.signer ρ W) Unit} (h : ∀ j, Sure (c j)) (l) : Sure (failing c l) := by
  induction l with
  | nil => exact .pure _
  | cons j l ih => exact (sure_attempt (h j)).bind fun _ => .ite ih (.pure _)
theorem sure_orSay {w} {c : Y (Model.signer ρ W) Unit} (h : Sure c) : Sure (orSay w c) := (sure_attempt h).bind fun _ => .pure _
theorem sure_naming {l} {c : Party (Model.setting ρ W) → Y (Model.signer ρ W) Unit} (h : ∀ j, Sure (c j)) : Sure (naming l c) :=
  (sure_failing h l).bind fun _ => .pure _
theorem sure_unnamed {l} {c : Party (Model.setting ρ W) → Y (Model.signer ρ W) Unit} (h : ∀ j, Sure (c j)) : Sure (unnamed l c) :=
  (sure_failing h l).bind fun _ => .pure _
theorem sure_namingBelow {i} {c : Party (Model.setting ρ W) → Y (Model.signer ρ W) Unit} (h : ∀ j, Sure (c j)) : Sure (namingBelow i c) :=
  (sure_failing h _).bind fun _ => .pure _
theorem sure_firstOf {c : Y (Model.signer ρ W) (Option Why)} {l d} (h : Sure c) (h' : Sure (firstOf l d)) : Sure (firstOf (c :: l) d) :=
  h.bind fun _ => .elim h' fun _ => .pure _
theorem sure_last {d : Y (Model.signer ρ W) Why} (h : Sure d) : Sure (firstOf [] d) := h
theorem sure_loadWhy (i) (P : Public (Model.setting ρ W)) (x) : Sure (loadWhy i P x) := by
  unfold loadWhy
  repeat' first
    | with_reducible first
      | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.need _ | exact Sure.pure _ | exact Sure.failure
      | exact sure_keyId .. | exact sure_piece .. | exact sure_view .. | exact sure_unboxed .. | exact sure_spill ..
      | apply sure_firstOf | apply sure_last | apply sure_attempt | apply sure_orSay | apply sure_naming | apply sure_namingBelow
      | apply sure_failing | apply Sure.bind | apply Sure.all | apply Sure.mapM | apply Sure.ite | apply Sure.elim | intro _
    | split | dsimp only
theorem sure_roundKeys (i) (a : Run (Model.setting ρ W)) (r) : Sure (roundKeys i a r) := by
  cases a <;> cases r <;> unfold roundKeys <;>
  repeat' first
    | with_reducible first
      | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.need _ | exact Sure.pure _ | exact Sure.failure
      | exact sure_keyId .. | exact sure_piece .. | exact sure_view .. | exact sure_unboxed .. | exact sure_spill ..
      | apply sure_firstOf | apply sure_last | apply sure_attempt | apply sure_orSay | apply sure_naming | apply sure_namingBelow
      | apply sure_failing | apply Sure.bind | apply Sure.all | apply Sure.mapM | apply Sure.ite | apply Sure.elim | intro _
    | split | dsimp only
theorem sure_roundWhy (p i x) (a : Run (Model.setting ρ W)) (r) : Sure (roundWhy p i x a r) := by
  cases a <;> cases r <;> unfold roundWhy <;>
  repeat' first
    | with_reducible first
      | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.need _ | exact Sure.pure _ | exact Sure.failure
      | exact sure_keyId .. | exact sure_piece .. | exact sure_view .. | exact sure_unboxed .. | exact sure_spill .. | exact sure_loadWhy ..
      | apply sure_firstOf | apply sure_last | apply sure_attempt | apply sure_orSay | apply sure_naming | apply sure_unnamed | apply sure_namingBelow
      | apply sure_failing | apply Sure.bind | apply Sure.all | apply Sure.mapM | apply Sure.ite | apply Sure.elim | intro _
    | split | dsimp only
theorem sure_recoverWhy (i) (r : RecoveryData (Model.setting ρ W)) (b) : Sure (recoverWhy i r b) := by
  unfold recoverWhy
  repeat' first
    | with_reducible first
      | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.need _ | exact Sure.pure _ | exact Sure.failure
      | exact sure_keyId .. | exact sure_piece .. | exact sure_view .. | exact sure_unboxed .. | exact sure_spill .. | exact sure_loadWhy ..
      | apply sure_firstOf | apply sure_last | apply sure_attempt | apply sure_orSay | apply sure_naming | apply sure_unnamed | apply sure_namingBelow
      | apply sure_failing | apply Sure.bind | apply Sure.all | apply Sure.mapM | apply Sure.ite | apply Sure.elim | intro _
    | split | dsimp only
theorem sure_sessionWhy (i gid) (y : Masked.Req ρ W) (s) : Sure (sessionWhy i gid y s) := by
  cases y <;> unfold sessionWhy <;>
  repeat' first
    | with_reducible first
      | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.need _ | exact Sure.pure _ | exact Sure.failure
      | exact sure_keyId .. | exact sure_piece .. | exact sure_view .. | exact sure_unboxed .. | exact sure_spill .. | exact sure_session _
      | apply sure_firstOf | apply sure_last | apply sure_attempt | apply sure_orSay | apply sure_naming | apply sure_namingBelow
      | apply sure_failing | apply Sure.bind | apply Sure.all | apply Sure.mapM | apply Sure.ite | apply Sure.elim | intro _
    | split | dsimp only
theorem sure_whyWith (C) {k b} (hk : ∀ j a r, Sure (k j a r)) (hb : ∀ p j r, Sure (b p j r)) (y : Move ρ W) (s) :
    Sure (whyWith C k b y s) := by
  cases y <;> unfold whyWith <;>
  repeat' first
    | with_reducible first
      | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.need _ | exact Sure.pure _ | exact Sure.failure
      | exact sure_keyId .. | exact sure_piece .. | exact sure_view .. | exact sure_unboxed .. | exact sure_spill .. | exact hk .. | exact hb .. | exact sure_roundWhy .. | exact sure_recoverWhy .. | exact sure_sessionWhy ..
      | apply sure_firstOf | apply sure_last | apply sure_attempt | apply sure_orSay | apply sure_naming | apply sure_namingBelow
      | apply sure_failing | apply Sure.bind | apply Sure.all | apply Sure.mapM | apply Sure.ite | apply Sure.elim | intro _
    | split | dsimp only
theorem sure_why (C) (y : Move ρ W) (s) : Sure (why C y s) :=
  sure_whyWith C sure_roundKeys (fun _ _ _ => sure_unboxed ..) y s
theorem sure_spiltKeys (d i) (a : Run (Model.setting ρ W)) (r) : Sure (keysFrom d i a r) := by
  cases a <;> cases r <;> unfold keysFrom <;>
  repeat' first
    | with_reducible first
      | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.need _ | exact Sure.pure _ | exact Sure.failure
      | exact sure_keyId .. | exact sure_piece .. | exact sure_view .. | exact sure_unboxed .. | exact sure_spill ..
      | apply sure_firstOf | apply sure_last | apply sure_attempt | apply sure_orSay | apply sure_naming | apply sure_namingBelow
      | apply sure_failing | apply Sure.bind | apply Sure.all | apply Sure.mapM | apply Sure.ite | apply Sure.elim | intro _
    | split | dsimp only
theorem sure_whyFrom (d) (y : Move ρ W) (s) : Sure (whyFrom d y s) :=
  sure_whyWith _ (sure_spiltKeys d) (fun _ _ _ => (Sure.test _).bind fun _ => .pure _) y s
theorem sure_spillOf (y : Move ρ W) (s) : Sure (shownAt y s) := by
  cases y <;> unfold shownAt <;>
  repeat' first
    | with_reducible first
      | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.need _ | exact Sure.pure _ | exact Sure.failure
      | exact sure_keyId .. | exact sure_piece .. | exact sure_view .. | exact sure_unboxed .. | exact sure_spill ..
      | apply sure_firstOf | apply sure_last | apply sure_attempt | apply sure_orSay | apply sure_naming | apply sure_namingBelow
      | apply sure_failing | apply Sure.bind | apply Sure.all | apply Sure.mapM | apply Sure.ite | apply Sure.elim | intro _
    | split | dsimp only
theorem sure_after (p) (a : Run (Model.setting ρ W)) (r m) : Sure (after p a r m) := by
  cases a <;> cases r <;> cases m <;> unfold after <;>
  repeat' first
    | with_reducible first
      | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.need _ | exact Sure.pure _ | exact Sure.failure
      | exact sure_keyId .. | exact sure_piece .. | exact sure_view .. | exact sure_unboxed .. | exact sure_spill ..
      | apply sure_firstOf | apply sure_last | apply sure_attempt | apply sure_orSay | apply sure_naming | apply sure_namingBelow
      | apply sure_failing | apply Sure.bind | apply Sure.all | apply Sure.mapM | apply Sure.ite | apply Sure.elim | intro _
    | split | dsimp only
theorem sure_track (y : Move ρ W) (r s) : Sure (track y r s) := by
  cases y <;> unfold track <;>
  repeat' first
    | with_reducible first
      | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.need _ | exact Sure.pure _ | exact Sure.failure
      | exact sure_keyId .. | exact sure_piece .. | exact sure_view .. | exact sure_unboxed .. | exact sure_spill .. | exact sure_after ..
      | apply sure_firstOf | apply sure_last | apply sure_attempt | apply sure_orSay | apply sure_naming | apply sure_namingBelow
      | apply sure_failing | apply Sure.bind | apply Sure.all | apply Sure.mapM | apply Sure.ite | apply Sure.elim | intro _
    | split | dsimp only
end

theorem cost_attempt {c : Y (Model.signer ρ W) α} (h : Cost n c) : Cost n (attempt c) := .lift h
theorem cost_session (x : Masked.Point ρ W) : Cost 1 (OptionT.lift (call (Ora.s (T := Model.signer ρ W) x)) : Y (Model.signer ρ W) _) := .lift (calls_one _)
theorem cost_failing {c : Party (Model.setting ρ W) → Y (Model.signer ρ W) Unit} {l} (hl : l.length ≤ (Model.setting ρ W).width) (h : ∀ j, Cost n (c j)) :
    Cost ((Model.setting ρ W).width * n) (failing c l) := by
  refine Cost.mono (n := l.length * n) ?_ (Nat.mul_le_mul_right _ hl)
  clear hl
  induction l with
  | nil => exact .pure _
  | cons j l ih => exact (Cost.bind (cost_attempt (h j)) fun _ => .ite ih (.pure0 _)).mono (by simp [Nat.succ_mul]; omega)
theorem cost_orSay {w} {c : Y (Model.signer ρ W) Unit} (h : Cost n c) : Cost n (orSay w c) := Cost.bind (m := 0) (cost_attempt h) fun _ => .pure _
theorem cost_naming {l} {c : Party (Model.setting ρ W) → Y (Model.signer ρ W) Unit} (hl : l.length ≤ (Model.setting ρ W).width) (h : ∀ j, Cost n (c j)) :
    Cost ((Model.setting ρ W).width * n) (naming l c) := Cost.bind (m := 0) (cost_failing hl h) fun _ => .pure _
theorem cost_unnamed {l} {c : Party (Model.setting ρ W) → Y (Model.signer ρ W) Unit} (hl : l.length ≤ (Model.setting ρ W).width) (h : ∀ j, Cost n (c j)) :
    Cost ((Model.setting ρ W).width * n) (unnamed l c) := Cost.bind (m := 0) (cost_failing hl h) fun _ => .pure _
theorem cost_namingBelow {i} {c : Party (Model.setting ρ W) → Y (Model.signer ρ W) Unit} (h : ∀ j, Cost n (c j)) :
    Cost ((Model.setting ρ W).width * n) (namingBelow i c) := Cost.bind (m := 0) (cost_failing len_parties h) fun _ => .pure _
theorem cost_firstOf {c : Y (Model.signer ρ W) (Option Why)} {l d} (h : Cost n c) (h' : Cost m (firstOf l d)) :
    Cost (n + m) (firstOf (c :: l) d) := Cost.bind h fun _ => Cost.elim (m := 0) h' fun _ => .pure _
theorem cost_last {d : Y (Model.signer ρ W) Why} (h : Cost n d) : Cost n (firstOf [] d) := h
theorem cost_loadWhy (i) (P : Public (Model.setting ρ W)) (x) : Cost (66 * (Model.setting ρ W).width + 3) (loadWhy i P x) := by
  unfold loadWhy
  apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_zip (len_above _) | exact len_filter len_parties
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | apply cost_firstOf | apply cost_last | apply cost_attempt | apply cost_orSay | apply cost_naming | apply cost_namingBelow
      | apply cost_failing | intro _
    | split | dsimp only
  dsimp only [Model.setting] at *; omega
abbrev half (ρ : Row) (W : World ρ.n) : ℕ := 100 * ((Model.setting ρ W).width + 1) ^ 2
abbrev part (ρ : Row) (W : World ρ.n) : ℕ := 40 * ((Model.setting ρ W).width + 1) ^ 2
theorem cost_roundKeys (i) (a : Run (Model.setting ρ W)) (r) : Cost (2 * (Model.setting ρ W).width + 1) (roundKeys i a r) := by
  cases a <;> cases r <;> simp only [roundKeys] <;> (try exact .pure _) <;> apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_zip (len_above _) | exact len_filter len_parties
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | apply cost_firstOf | apply cost_last | apply cost_attempt | apply cost_orSay | apply cost_naming | apply cost_namingBelow
      | apply cost_failing | intro _
    | split | dsimp only
  all_goals (dsimp only [Model.setting] at *; omega)
theorem cost_spiltKeys (d i) (a : Run (Model.setting ρ W)) (r) : Cost (2 * (Model.setting ρ W).width + 1) (keysFrom d i a r) := by
  cases a <;> cases r <;> simp only [keysFrom] <;> (try exact .pure _) <;> apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_zip (len_above _) | exact len_filter len_parties
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | apply cost_firstOf | apply cost_last | apply cost_attempt | apply cost_orSay | apply cost_naming | apply cost_namingBelow
      | apply cost_failing | intro _
    | split | dsimp only
  all_goals (dsimp only [Model.setting] at *; omega)
theorem cost_roundWhy (p i x) (a : Run (Model.setting ρ W)) (r) : Cost (part ρ W) (roundWhy p i x a r) := by
  cases a <;> cases r <;> simp only [roundWhy] <;> (try exact .pure _) <;> apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _ | exact cost_loadWhy ..
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_zip (len_above _) | exact len_filter len_parties
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | apply cost_firstOf | apply cost_last | apply cost_attempt | apply cost_orSay | apply cost_naming | apply cost_unnamed | apply cost_namingBelow
      | apply cost_failing | intro _
    | split | dsimp only
  all_goals nlinarith [Nat.zero_le (Model.setting ρ W).width]
theorem cost_recoverWhy (i) (r : RecoveryData (Model.setting ρ W)) (b) : Cost (part ρ W) (recoverWhy i r b) := by
  unfold recoverWhy
  apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _ | exact cost_loadWhy ..
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_zip (len_above _) | exact len_filter len_parties
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | apply cost_firstOf | apply cost_last | apply cost_attempt | apply cost_orSay | apply cost_naming | apply cost_namingBelow
      | apply cost_failing | intro _
    | split | dsimp only
  all_goals nlinarith [Nat.zero_le (Model.setting ρ W).width]
theorem cost_sessionWhy (i gid) (y : Masked.Req ρ W) (s) : Cost (Model.setting ρ W).width (sessionWhy i gid y s) := by
  cases y <;> simp only [sessionWhy] <;> (try exact .fail) <;> apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _ | exact cost_session _
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_zip (len_above _) | exact len_filter len_parties
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | apply cost_firstOf | apply cost_last | apply cost_attempt | apply cost_orSay | apply cost_naming | apply cost_namingBelow
      | apply cost_failing | intro _
    | split | dsimp only
  all_goals (dsimp only [Model.setting] at *; omega)
theorem cost_unboxed (p : Description (Model.setting ρ W)) (seed i r) : Cost ((Model.setting ρ W).width + 6) (unboxed (T := Model.signer ρ W) p seed i r) :=
  (Cost.bind (cost_check ..) fun _ => cost_unbox ..).mono (by dsimp only [Model.setting]; omega)
theorem cost_whyWith (C) {k b} (hk : ∀ j a r, Cost (2 * (Model.setting ρ W).width + 1) (k j a r)) (hb : ∀ p j r, Cost ((Model.setting ρ W).width + 6) (b p j r))
    (y : Move ρ W) (s) : Cost (50 * ((Model.setting ρ W).width + 1) ^ 2) (whyWith C k b y s) := by
  cases y <;> simp only [whyWith] <;> (try exact .fail) <;> apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _ | exact hk .. | exact hb .. | exact cost_roundWhy .. | exact cost_recoverWhy .. | exact cost_sessionWhy ..
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_zip (len_above _) | exact len_filter len_parties
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | apply cost_firstOf | apply cost_last | apply cost_attempt | apply cost_orSay | apply cost_naming | apply cost_namingBelow
      | apply cost_failing | intro _
    | split | dsimp only
  all_goals nlinarith [Nat.zero_le (Model.setting ρ W).width]
theorem cost_why (C) (y : Move ρ W) (s) : Cost (50 * ((Model.setting ρ W).width + 1) ^ 2) (why C y s) :=
  cost_whyWith C cost_roundKeys (fun _ _ _ => cost_unboxed ..) y s
theorem cost_whyFrom (d) (y : Move ρ W) (s) : Cost (50 * ((Model.setting ρ W).width + 1) ^ 2) (whyFrom d y s) :=
  cost_whyWith _ (cost_spiltKeys d) (fun _ _ _ => (Cost.bind (cost_test _) fun _ => .pure0 _).mono (by omega)) y s
theorem cost_instSpill (i) (a : Run (Model.setting ρ W)) (r) : Cost (3 * (Model.setting ρ W).width + 3) (Run.spill (T := Model.signer ρ W) i a r) := by
  cases a <;> cases r <;> simp only [Run.spill] <;> (try exact .pure _) <;> apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_zip (len_above _) | exact len_filter len_parties
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | apply cost_firstOf | apply cost_last | apply cost_attempt | apply cost_orSay | apply cost_naming | apply cost_namingBelow
      | apply cost_failing | intro _
    | split | dsimp only
  all_goals (dsimp only [Model.setting] at *; omega)
theorem cost_spill (y : Move ρ W) (s) : Cost (50 * ((Model.setting ρ W).width + 1) ^ 2) (shownAt y s) := by
  cases y <;> simp only [shownAt] <;> (try exact .fail) <;> apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _ | exact cost_instSpill .. | exact cost_unboxed ..
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_zip (len_above _) | exact len_filter len_parties
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | apply cost_firstOf | apply cost_last | apply cost_attempt | apply cost_orSay | apply cost_naming | apply cost_namingBelow
      | apply cost_failing | intro _
    | split | dsimp only
  all_goals nlinarith [Nat.zero_le (Model.setting ρ W).width]
theorem cost_after (p) (a : Run (Model.setting ρ W)) (r m) : Cost ((Model.setting ρ W).width + 2) (after p a r m) := by
  cases a <;> cases r <;> cases m <;> simp only [after] <;> (try first | exact .fail | exact .pure _) <;> apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_zip (len_above _) | exact len_filter len_parties
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | apply cost_firstOf | apply cost_last | apply cost_attempt | apply cost_orSay | apply cost_naming | apply cost_namingBelow
      | apply cost_failing | intro _
    | split | dsimp only
  all_goals (dsimp only [Model.setting] at *; omega)
theorem cost_track (y : Move ρ W) (r s) : Cost ((Model.setting ρ W).width + 3) (track y r s) := by
  cases y <;> simp only [track] <;> (try exact .fail) <;> apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _ | exact cost_after ..
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_zip (len_above _) | exact len_filter len_parties
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | apply cost_firstOf | apply cost_last | apply cost_attempt | apply cost_orSay | apply cost_naming | apply cost_namingBelow
      | apply cost_failing | intro _
    | split | dsimp only
  all_goals (dsimp only [Model.setting] at *; omega)
theorem cost_round' (x p seed i) (a : Run (Model.setting ρ W)) (r) : Cost (half ρ W) (Model.round x p seed i a r) := by
  cases a <;> cases r <;> simp only [Model.round] <;> (try exact .fail) <;> apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_zip (len_above _) | exact len_filter len_parties
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | apply cost_firstOf | apply cost_last | apply cost_attempt | apply cost_orSay | apply cost_naming | apply cost_namingBelow
      | apply cost_failing | intro _
    | split | dsimp only
  all_goals nlinarith [Nat.zero_le (Model.setting ρ W).width]
theorem cost_answer (x) (y : Move ρ W) (s) :
    Law.Calls (fun _ => true) (Model.answer x y s) (half ρ W + 5 * Share.work ρ) := by
  have big : 200 * (Model.setting ρ W).width + 100 ≤ half ρ W := by unfold half; nlinarith [Nat.zero_le (Model.setting ρ W).width]
  cases y <;> simp only [Model.answer] <;> (try split) <;> (try split) <;> (try exact trivial)
  · refine Spent.mono (Spent.bind (n := half ρ W) ?_ fun _ => .pure0 _) (by omega)
    unfold round1
    apply Cost.mono
    repeat' first
      | with_reducible first
        | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
        | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
        | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _
        | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
        | exact len_filter (len_above _) | exact len_zip (len_above _) | exact len_filter len_parties
        | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
        | apply cost_firstOf | apply cost_last | apply cost_attempt | apply cost_orSay | apply cost_naming | apply cost_namingBelow
        | apply cost_failing | intro _
      | split | dsimp only
    nlinarith [Nat.zero_le (Model.setting ρ W).width]
  · exact Spent.mono (Spent.bind (cost_round' ..) fun _ => .pure0 _) (by omega)
  · exact Spent.mono (Spent.bind (cost_recover ..) fun _ => .pure0 _) (by dsimp only [Model.setting] at *; omega)
  · exact Spent.mono (Spent.bind (spent_sample _) fun _ => .map (cost_sign ..)) (by omega)
  · exact Spent.mono (Spent.map (spent_held _ (spent_session ..))) (by omega)
theorem cost_told {D : Type} (τ : Tell ρ W D) (h : ∀ y s, Law.Calls (fun _ => true) (τ.tell y s) (half ρ W)) (x) (y : Move ρ W) (s) :
    Law.Calls (fun _ => true) (answer τ x y s) (work (Model.setting ρ W) (Share.work ρ)) :=
  Law.calls_mono (calls_add (cost_answer x y s) fun _ => Law.calls_map.2 (calls_ite (h y s) trivial)) (by unfold work half; omega)
theorem cost_secrets (y : Move ρ W) (s) : Law.Calls (fun _ => true) ((secrets W).tell y s) (half ρ W) :=
  Law.calls_map.2 ((cost_spill y s).mono (by unfold half; omega))

variable (g : Control.Table (Model.signer ρ W))
theorem val_attempt (c : Y (Model.signer ρ W) α) : Live.val g (attempt c) = some (Live.val g c) := Live.ev_bind g c.run _
theorem val_session (x : Masked.Point ρ W) : Live.val g (OptionT.lift (call (Ora.s (T := Model.signer ρ W) x)) : Y (Model.signer ρ W) _) = some (g (.s x)) := rfl
theorem val_failing (c : Party (Model.setting ρ W) → Y (Model.signer ρ W) Unit) (l) :
    Live.val g (failing c l) = some (l.find? fun j => (Live.val g (c j)).isNone) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [failing, val_bind, val_attempt, Option.bind_some, val_ite, ih, List.find?_cons]
    cases Live.val g (c j) <;> rfl
theorem val_firstOf (c : Y (Model.signer ρ W) (Option Why)) (l d) :
    Live.val g (firstOf (c :: l) d) = (Live.val g c).bind fun o => o.elim (Live.val g (firstOf l d)) some := by
  rw [firstOf, val_bind]; congr 1; funext o; cases o <;> rfl
theorem fixed_told {D : Type} (τ : Tell ρ W D) (h : ∀ y s, NoDraw (τ.tell y s)) (x) (y : Move ρ W) (s) :
    fixed g (answer τ x y s) = (fixed g (Model.answer x y s)).map fun r =>
      ((r.1, if refuses y r.1 then ev g (τ.tell y s) else τ.quiet), r.2) := by
  rw [answer, Hop.fixed_bind, PMF.map]
  congr 1; funext r
  rw [fixed_map, comp_apply]
  split
  · rw [fixed_of_noDraw g (h y s), PMF.pure_map]
  · exact PMF.pure_map ..
theorem still_reasons (y : Move ρ W) (s) : NoDraw ((reasons W).tell y s) := sure_why W.C y s
theorem still_secrets (y : Move ρ W) (s) : NoDraw ((secrets W).tell y s) := Hop.noDraw_map _ (sure_spillOf y s)
end Rime.Reasons
