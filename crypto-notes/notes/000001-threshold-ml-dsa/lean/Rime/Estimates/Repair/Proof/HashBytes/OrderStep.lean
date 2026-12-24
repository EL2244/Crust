import Rime.Estimates.Repair.Proof.HashBytes.OrderKey
noncomputable section
namespace Rime.Estimates.Repair.Whole
open Rime.Estimates.Whole
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Encoding
variable {G : Setting} {T : Signer G} {C : Coding T}
def Shaped : Run G → Prop | .four _ _ _ _ _ _ e₃ .. => ∀ j, Listed j (e₃ j).pairIds | _ => True
variable (S : C.Sound) (z : Sizes C.w) {p : Description G} (h : p.name.length < 256) (x : Key) (i : Party G)
include S z h
theorem tidy_start : Tidy C (start p x i) fun r => Shaped r.2 :=
  tidy_then (tidy_H S z (x := .description _) h) fun _ => tidy_then (tidy_sample _) fun _ => tidy_then (tidy_H S z (x := .run ..) trivial) fun _ =>
    tidy_then (tidy_H S z (x := .draw _ _ .role) trivial) fun _ => tidy_then (tidy_H S z (x := .draw _ _ .nonce) trivial) fun _ =>
    tidy_then (tidy_H S z (x := .dealDraw ..) trivial) fun _ => tidy_then (tidy_H S z (x := .coin ..) trivial) fun _ =>
    tidy_then (tidy_mapM fun j _ => tidy_bind (tidy_payload S z _ i j) fun _ e => tidy_H S z (x := .dealDigest ..) e) fun _ => tidy_pure trivial
theorem tidy_one (σ rs mine e) : Tidy C ((Run.one σ rs mine).step p x i (.one e)) fun r => ∀ a ∈ r.2, Shaped a := by
  have n := num_lt z.few
  refine tidy_then (tidy_H S z (x := .description _) h) fun _ => tidy_tested fun t => tidy_then (tidy_all fun _ _ => tidy_all fun _ _ =>
    tidy_then (tidy_H S z (x := .dealDigest ..) (by simp [Small])) fun _ => tidy_any _) fun _ =>
    tidy_then (tidy_view S z _ (by omega) fun j => ?_) fun _ => tidy_then (tidy_H S z (x := .draw _ _ .kem) trivial) fun _ =>
    tidy_then (tidy_H S z (x := .dealDraw ..) trivial) fun _ => tidy_then (tidy_H S z (x := .entry (.two _)) trivial) fun _ =>
    tidy_then (tidy_H S z (x := .round ..) ⟨by omega, n i⟩) fun _ => tidy_then (tidy_H S z (x := .draw _ _ .sig) trivial) fun _ =>
    tidy_then (tidy_hostSign S z ..) fun _ => tidy_pure (by rintro _ ⟨⟩; trivial)
  exact (t.2 j).trans_lt ((above_len z.few j).trans (by omega))
theorem tidy_two (σ rs V e₁ mine e) : Tidy C ((Run.two σ rs V e₁ mine).step p x i (.two e)) fun r => ∀ a ∈ r.2, Shaped a := by
  have n := num_lt z.few
  simp only [Run.step]
  repeat' first
    | with_reducible first
      | exact tidy_pure trivial | exact tidy_any _ | exact tidy_expand _ | exact tidy_piece S z .. | exact tidy_seedId S z ..
      | exact tidy_mono (tidy_payload S z ..) fun _ _ => trivial
      | apply tidy_then | apply tidy_ite | apply tidy_mapM | apply tidy_all | intro _
    | exact tidy_pure (by rintro _ ⟨⟩; trivial)
    | exact tidy_view S z _ (by omega) fun _ => trivial
    | refine tidy_H S z ?_; first | trivial | exact h | exact n _ | exact ⟨by omega, n _⟩ | exact ⟨n _, n _⟩ | exact hide_lt z.few ..
theorem tidy_three (σ rs V V' e₁ rho sid k mine e parcel) :
    Tidy C ((Run.three σ rs V V' e₁ rho sid k mine).step p x i (.three e parcel)) fun r => ∀ a ∈ r.2, Shaped a := by
  have n := num_lt z.few
  simp only [Run.step]
  refine tidy_then (tidy_H S z (x := .description _) h) fun _ => tidy_tested fun t => tidy_then (tidy_H S z (x := .draw _ _ .kem) trivial) fun _ =>
    tidy_bind (tidy_each (P := fun y => y.1.length < 2 ^ 40) fun j m => tidy_then (tidy_H S z (x := .pair ..) ⟨n _, n _⟩) fun _ =>
      tidy_then (tidy_H S z (x := .tag ..) ?_) fun _ => tidy_then (tidy_any _) fun _ => tidy_then (tidy_H S z (x := .pad _) trivial) fun _ =>
      tidy_then (tidy_H S z (x := .give _) trivial) fun _ => tidy_pure (hide_lt z.few ..)) fun got g => tidy_tested fun u =>
    tidy_then (tidy_all fun y m => tidy_then (tidy_H S z (x := .dealDigest ..) (g _ (List.of_mem_zip m).2)) fun _ => tidy_any _) fun _ =>
    tidy_then (tidy_view S z _ (by omega) fun j => ?_) fun _ => tidy_ite
      (tidy_then (tidy_pure trivial) fun _ => tidy_pure (by rintro _ ⟨⟩; exact fun j => (u j).1))
      (tidy_then (tidy_map _ (tidy_H S z (x := .dealDraw ..) trivial)) fun _ => tidy_pure (by rintro _ ⟨⟩; exact fun j => (u j).1))
  · have := sent_lt z.few j i; have := t.2.1 j m; show _ < _; omega
  · have a := above_len z.few j; have b := led_lt z.few j; obtain ⟨c, f⟩ := u j
    have k (y) (m : y ∈ (e j).images) : dealtBy j ≠ [] ∧ y.2.length = (dealtBy j).length := by
      rw [Option.mem_def.1 m] at f; split_ifs at f with l
      · cases f
      · exact ⟨l, Option.some.inj f⟩
    refine small_three (by rw [t.1]; exact a) (Eq.trans c ?_) fun y m =>
      ⟨fun l => (k y m).1 (List.length_eq_zero_iff.1 (by rw [← (k y m).2, l]; rfl)), by have := (k y m).2; omega⟩
    cases q : (e j).images with
    | some y => exact (k y q).2.symm
    | none =>
      by_cases l : dealtBy j = []
      · rw [l]; rfl
      · rw [q, if_neg l] at f; cases f
omit h in
theorem tidy_lead (rs : Dig) (c : PieceSet G) (f : Party G → Key) : Tidy C (match dealer c with
    | some j => if j = i then H (.dealDraw rs (.seed c)) else pure (f j) | none => failure) fun _ => True := by
  split
  · exact tidy_ite (tidy_H S z (x := .dealDraw ..) trivial) (tidy_pure trivial)
  · exact tidy_fail
theorem tidy_four (t : Tagged C) (σ rs V V' rho sid e₃ k got mine e) (l : ∀ j, Listed j (ThirdEntry.pairIds (e₃ j))) :
    Tidy C ((Run.four σ rs V V' rho sid e₃ k got mine).step p x i (.four e)) fun r => ∀ a ∈ r.2, Shaped a := by
  have n := num_lt z.few
  simp only [Run.step]
  refine tidy_then (tidy_any _) fun _ => tidy_then (tidy_mapM fun _ _ => tidy_elim (tidy_pure trivial) fun _ =>
      tidy_then (tidy_H S z (x := .image ..) trivial) fun _ => tidy_then (tidy_any _) fun _ => tidy_pure trivial) fun _ =>
    tidy_then (tidy_any _) fun _ => tidy_then (tidy_view S z _ (by omega) fun _ => trivial) fun _ =>
    tidy_then (tidy_H S z (x := .description _) h) fun _ => tidy_then (tidy_H S z (x := .publicValues _) l) fun _ =>
    tidy_then (tidy_H S z (x := .group ..) trivial) fun _ => tidy_bind (tidy_length fun c _ => tidy_lead S z i rs c _) fun y hy =>
    tidy_then (tidy_H S z (x := .mac ..) ⟨n _, ?_⟩) fun _ => tidy_then (tidy_H S z (x := .box ..) trivial) fun _ =>
    tidy_then (tidy_unbox S z _ _ (n _) _) fun _ => tidy_then (tidy_discard (tidy_load S z t ..)) fun _ => tidy_then (tidy_any _) fun _ =>
    tidy_then (tidy_H S z (x := .certify ..) ⟨n _, (xor_lt z.few ..).trans (by norm_num)⟩) fun _ =>
    tidy_then (tidy_H S z (x := .draw _ _ .sig) trivial) fun _ => tidy_then (tidy_hostSign S z ..) fun _ => tidy_pure (by rintro _ ⟨⟩)
  have := held_lt z.few i
  rw [keys_len, hy]; omega
theorem tidy_step (t : Tagged C) {a : Run G} (s : Shaped a) (r) : Tidy C (a.step p x i r) fun r => ∀ a ∈ r.2, Shaped a := by
  cases a <;> cases r <;> first
    | exact tidy_fail | exact tidy_one S z h .. | exact tidy_two S z h .. | exact tidy_three S z h .. | exact tidy_four S z h _ _ t _ _ _ _ _ _ _ _ _ _ _ s
omit h in
theorem tidy_spill (a : Run G) (r) : Tidy C (a.spill i r) fun _ => True := by
  have n := num_lt z.few
  cases a <;> cases r <;> simp only [Run.spill] <;> repeat' first
    | with_reducible first | exact tidy_pure trivial | apply tidy_then | apply tidy_mapM | intro _
    | exact tidy_view S z _ (by omega) fun _ => trivial
    | refine tidy_H S z ?_; first | trivial | exact n _
theorem tidy_unboxed (r) : Tidy C (unboxed p x i r) fun _ => True :=
  tidy_then (tidy_mono (tidy_check S z h r) fun _ _ => trivial) fun _ => tidy_unbox S z _ _ (num_lt z.few i) _
end Rime.Estimates.Repair.Whole
