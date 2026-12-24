import Rime.Estimates.Repair.Proof.HashBytes.OrderKey
noncomputable section
namespace Rime.Estimates.Repair.Whole
open Rime.Estimates.Whole
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Encoding
variable {G : Setting} {T : Signer G} {C : Coding T}
theorem options_len {α β : Type} {f : α → Option β} {l : List α} {r : List β} (h : l.mapM f = some r) : r.length = l.length := by
  induction l generalizing r with
  | nil => cases h; rfl
  | cons a l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨t, e, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; simp [ih e]
theorem found_len (h : G.n ≤ 10) {q : Party G} {l x} (e : Repair.found q l = some x) : x.length ≤ 1024 :=
  (options_len e).trans_le (held_lt h q)
variable (S : C.Sound) (z : Sizes C.w) (x : Key) (gid : Dig) (q : Party G)
include S z
theorem tidy_seatKem : Tidy C (repairKem x gid q) fun _ => True :=
  tidy_map _ (tidy_H S z (x := .mend _ _ (.kem _)) (num_lt z.few q))
theorem tidy_stream (j ct) : Tidy C (Repair.stream gid q x j ct) fun _ => True :=
  tidy_then (tidy_H S z (x := .wrap ..) ⟨num_lt z.few j, num_lt z.few q⟩) fun _ => tidy_H S z (x := .pad _) trivial
theorem tidy_give (a ek) : Tidy C (give x gid q a ek) fun _ => True :=
  tidy_then (tidy_any _) fun _ => tidy_then (tidy_H S z (x := .mend _ _ (.coin ..)) ⟨num_lt z.few _, num_lt z.few q⟩) fun _ =>
    tidy_then (tidy_stream S z ..) fun _ => tidy_then (tidy_any _) fun _ => tidy_pure trivial
theorem tidy_offered (dk l) : Tidy C (offered gid q dk l) fun _ => True :=
  tidy_map _ (tidy_mapM fun _ _ => tidy_then (tidy_stream S z ..) fun _ => tidy_pure trivial)
theorem tidy_ids (P : Public G) (l) : Tidy C (tested P l) fun _ => True :=
  tidy_mapM fun _ _ => tidy_then (tidy_seedId S z ..) fun _ => tidy_pure trivial
theorem tidy_rebox (t : Tagged C) (P) {y : List Key} (hy : y.length ≤ 1024) : Tidy C (rebox x gid q P y) fun _ => True :=
  tidy_then (tidy_H S z (x := .mac ..) ⟨num_lt z.few q, by rw [keys_len]; omega⟩) fun _ =>
    tidy_then (tidy_H S z (x := .box ..) trivial) fun _ => tidy_then (tidy_unbox S z _ _ (num_lt z.few q) _) fun _ =>
    tidy_then (tidy_discard (tidy_load S z t ..)) fun _ => tidy_then (tidy_any _) fun _ => tidy_pure trivial
theorem tidy_reopen {p : Description G} (h : p.name.length < 256) (r b) : Tidy C (reopen p x q r b) fun _ => True :=
  tidy_bind (tidy_check S z h r) fun _ _ => tidy_then (tidy_any _) fun _ =>
    tidy_then (tidy_unbox S z _ _ (num_lt z.few q) _) fun _ => tidy_pure trivial
theorem tidy_abroad {w : Abroad G} (h : C.FairAbroad w) : Tidy C w.gid fun _ => True := by
  cases w with
  | foreign r V pub => exact tidy_then (tidy_root S z h) fun _ => tidy_H S z (x := .group ..) trivial
  | corrupt _ => exact tidy_pure trivial
theorem tidy_work {w : Work G} (h : FairWork w) : Tidy C (w.answer x gid) fun _ => True := by
  cases w with
  | mend m => cases m <;> exact tidy_H S z (x := .mend ..) h
  | shut j secret =>
    obtain ⟨a, b⟩ := h
    exact tidy_then (tidy_H S z (x := .mac ..) ⟨a, by omega⟩) fun _ => tidy_then (tidy_H S z (x := .box ..) trivial) fun _ =>
      tidy_pure trivial
  | unshut j b tail =>
    obtain ⟨a, -, c⟩ := h
    refine tidy_then (tidy_H S z (x := .box ..) trivial) fun p => tidy_then (tidy_H S z (x := .mac ..) ⟨a, ?_⟩) fun _ =>
      tidy_then (tidy_any _) fun _ => tidy_pure trivial
    have := xor_lt z.few b.1 p
    simp only [List.length_append]; omega
theorem tidy_bare (w : Repair.Bare) : Tidy C (w.answer x) fun _ => True := by
  cases w
  · exact tidy_H S z (x := .identity _) trivial
  · exact tidy_H S z (x := .run ..) trivial
end Rime.Estimates.Repair.Whole
