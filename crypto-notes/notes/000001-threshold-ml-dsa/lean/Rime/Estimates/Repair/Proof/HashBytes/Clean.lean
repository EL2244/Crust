import Rime.Estimates.Proof.HashBytes.Clean
import Rime.Estimates.Repair.Proof.HashBytes.CleanSize
import Rime.Estimates.Repair.Proof.HashBytes.OrderBase
noncomputable section
namespace Rime.Estimates.Repair.Whole
open Rime.Estimates.Whole
open Classical Finset Function Shared.Games Common Rime.Estimates.Repair.Encoding
variable {Q α β : Type} {R : Q → Type}
export Rime.Estimates.Whole (Safe safe_then safe_call safe_each safe_map)
theorem plainly_of {G : Setting} {l : List (Note G)} (h : ∀ ct pts, .answer ct pts ∉ l) : Plainly l := fun ct pts e => (h ct pts e).elim
theorem plainly_give {G : Setting} {ct pts} (h : ∀ x ∈ pts, ¬ Headed (Prod.snd x)) : Plainly [(.answer ct pts : Note G)] := fun _ _ e => by
  obtain ⟨-, rfl⟩ := Note.answer.inj (List.mem_singleton.1 e); exact h

variable {ρ : Row} {W : World ρ.n} (w : Wire (Masked.setting ρ W)) (hn : ρ.n ≤ 10) (hk : ρ.K ≤ 1000)
abbrev Safe9 (p : Masked.Z ρ W α) : Prop := Safe (GoodAsk (codeFlags w)) RareAsk p
def ok9 (s : Masked.Link ρ W) : Prop := ∀ k c, s.other = some (k, .revealed c) → Bare c.mu
theorem own9 (u : Use) : Safe9 w (Masked.own u) := safe_call trivial
include hn hk
theorem h9 (x : Masked.Point ρ W) (s : SizedFlags x) (h : ∀ gid mu S cms sealed, x = .session gid mu S cms sealed → mu.length = 64) :
    Safe9 w (Masked.H x) := safe_call ⟨s, sizeFlags hn hk x s h⟩
theorem taggedFlags (sid : Dig) : (codeFlags w).Own (.s (.estimate sid)) := ⟨trivial, sizeFlags (W := W) hn hk (.estimate sid) trivial nofun⟩
theorem noise9 (sid : Dig) (i) : Safe9 w (noise (.estimate sid) id i) :=
  safe_then (safe_call (taggedFlags w hn hk sid)) fun _ => safe_each fun _ =>
    proper_ite (fun _ => safe_call trivial) fun _ => proper_ite (fun _ => safe_call trivial) fun _ => trivial
theorem offer9 : Safe9 w Masked.offer := safe_then (proper_sample _) fun _ => h9 w hn hk _ trivial nofun
theorem values9 (g a u salt) : Safe9 w (Masked.values g a u salt) :=
  safe_then (h9 w hn hk _ trivial nofun) fun _ => safe_then (safe_each fun _ => safe_then (h9 w hn hk _ trivial nofun)
    fun _ => safe_map _ (own9 w _)) fun _ => safe_then (own9 w _) fun _ => safe_then (h9 w hn hk _ trivial nofun) fun _ => trivial
theorem share9 (a S v X k c) : Safe9 w (Masked.share a S v X k c) := by
  unfold Masked.share
  refine safe_then (h9 w hn hk _ trivial nofun) fun _ => safe_then ?_ fun _ => trivial
  exact safe_then (safe_each fun _ => proper_ite (fun _ => safe_map _ (safe_call trivial)) fun _ => trivial) fun _ => trivial
theorem flag9 (R v X k c) : Safe9 w (Masked.flag R v X k c) :=
  safe_then (h9 w hn hk _ trivial nofun) fun _ => safe_then (own9 w _) fun _ => trivial
theorem step9 (g a room x s) (half : ¬ Half g.rho) (ok : ok9 s) :
    Proper (GoodAsk (codeFlags w)) RareAsk (Masked.step g a room x s) fun r => ok9 r.2.1 ∧ Plainly r.2.2 := by
  have same : ok9 s ∧ Plainly (G := Masked.setting ρ W) [] := ⟨ok, plainly_of nofun⟩
  have gone : ok9 (W := W) ⟨s.offer, none⟩ ∧ Plainly (G := Masked.setting ρ W) [] := ⟨nofun, plainly_of nofun⟩
  cases x with
  | offer =>
    rw [Masked.step]
    exact proper_ite (fun _ => safe_then (offer9 w hn hk) fun _ => ⟨ok, plainly_of (by simp)⟩) fun _ => same
  | commit u salt =>
    rw [Masked.step]
    exact proper_ite (fun _ => safe_then (values9 w hn hk ..) fun _ => proper_ite (fun _ => safe_then (offer9 w hn hk)
      fun _ => ⟨nofun, plainly_of (by simp)⟩) fun _ => ⟨ok, plainly_of (by simp)⟩) fun _ => same
  | reveal u S cms sealed ctx M =>
    rw [Masked.step]; split
    · refine proper_ite (fun _ => safe_then (values9 w hn hk ..) fun v => proper_ite (fun _ => ?_) fun _ => gone) fun _ => same
      refine proper_bind (proper_digest (fine_ask (codeFlags w)) half _) fun mu b => safe_then
        (h9 w hn hk _ trivial fun _ _ _ _ _ e => by cases e; exact b.1) fun ct => proper_pure ?_
      split
      · exact ⟨fun _ _ e => by cases e; exact b, plainly_of (by simp)⟩
      · exact gone
    · exact same
  | sign u sd =>
    rw [Masked.step]; split
    · rename_i k c e
      refine proper_ite (fun _ => safe_then (safe_each fun _ => proper_ite (fun _ => h9 w hn hk _ trivial nofun) fun _ => trivial)
        fun o => proper_ite (fun _ => ?_) fun _ => gone) fun _ => same
      refine proper_bind (proper_each fun _ => proper_steer (fine_ask (codeFlags w)) _ _ _ (ok k c e) _) fun p hp =>
        proper_ite (fun _ => safe_then (h9 w hn hk _ (fun m => ?_) nofun) fun X => safe_then (values9 w hn hk ..) fun v =>
          safe_then (noise9 w hn hk ..) fun _ =>
          safe_then (safe_each fun m => proper_elim (fun _ => trivial) fun _ _ => flag9 w hn hk ..) fun z =>
          ⟨nofun, plainly_give fun x hx => ?_⟩) fun _ => gone
      · show List.length ((p m).elim _ _) = 48
        cases e : p m with
        | none => exact List.length_replicate
        | some y => exact (hp m y e).2
      · obtain ⟨m, -, hm⟩ := List.mem_filterMap.1 hx
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hm
        exact (hp m y (Option.filter_eq_some_iff.1 hy).1).1
    · exact same
  | answer u want =>
    rw [Masked.step]; split
    · exact proper_ite (fun _ => safe_then (values9 w hn hk ..) fun _ => safe_then (safe_each fun _ =>
        proper_elim (fun _ => trivial) fun _ _ => safe_map _ (share9 w hn hk ..)) fun _ => gone) fun _ => same
    · exact same
theorem cleanFlags : Clean (codeFlags w) := ⟨taggedFlags w hn hk, ok9, nofun, step9 w hn hk⟩
omit hn hk
export Rime.Estimates.Whole (rows_sized)
theorem cleans : Cleans := fun ρ h _ w => cleanFlags w (rows_sized ρ h).1 (rows_sized ρ h).2
end Rime.Estimates.Repair.Whole
