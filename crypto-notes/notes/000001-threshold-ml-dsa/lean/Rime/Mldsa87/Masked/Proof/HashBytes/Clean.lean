import Rime.Mldsa87.Masked.Proof.HashBytes.One
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Joined
open Classical Finset Function Shared.Games Common Rime.Mldsa87.Encoding Rime.Mldsa87.Whole
variable {Q α β : Type} {R : Q → Type} {good : Q → Prop} {rare : (x : Q) → R x → Prop}
section
variable {hash : Bytes → Prog Q R Out} (F : Fine good rare hash)
include F
theorem proper_steer (A t hidden) {mu : Bytes} (h : Whole.Bare mu) (W) : Proper good rare (steer hash A t hidden mu W)
    fun o => ∀ p ∈ o, ¬ Headed p.point ∧ p.ctilde.length = 64 := by
  refine proper_bind (proper_each (P := fun _ c => List.length c = 64) fun j =>
    proper_map (proper_mono (F _ (h.append _)) fun o _ => take_length o (by omega))) fun ct l => ?_
  refine proper_bind (proper_each (P := fun _ _ => True) fun j =>
    proper_map (proper_mono (F _ (not_headed_short (l j).le)) fun _ _ => trivial)) fun c _ p hp => ?_
  obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 hp
  exact ⟨h.append _, l j⟩
end
variable {ρ : Row} {W : World ρ.n} (w : Wire (Masked.setting ρ W)) (hn : ρ.n ≤ 8) (ht : ρ.t ≤ 8) (hk : ρ.K ≤ 900)
  (hf : w.pre.length ≤ 16)
abbrev Tame (p : Masked.Z ρ W α) : Prop := Safe (GoodAsk (code w)) RareAsk p
def Kept (s : Masked.Link ρ W) : Prop := ∀ k c, s.other = some (k, some c) → Whole.Bare c.mu
theorem tame_own (u : Use) : Tame w (Masked.own u) := safe_call trivial
include hn ht hk hf
theorem tame_H (x : Masked.Point ρ W) (s : Sized x) (h : ∀ gid mu S cms sealed, x = .session gid mu S cms sealed → mu.length = 64) :
    Tame w (Masked.H x) := safe_call ⟨s, input_size hn ht hk hf x s h⟩
theorem tame_offer : Tame w Masked.offer := safe_then (proper_sample _) fun _ => tame_H w hn ht hk hf _ trivial nofun
theorem tame_values (g a u salt) : Tame w (Masked.values g a u salt) :=
  safe_then (tame_H w hn ht hk hf _ trivial nofun) fun _ => safe_then (safe_each fun _ => safe_then (tame_H w hn ht hk hf _ trivial nofun)
    fun _ => safe_map _ (tame_own w _)) fun _ => safe_then (tame_own w _) fun _ => safe_then (tame_H w hn ht hk hf _ trivial nofun) fun _ => trivial
theorem tame_share (a S v X k c) : Tame w (Masked.share a S v X k c) := by
  unfold Masked.share
  refine safe_then (tame_H w hn ht hk hf _ trivial nofun) fun _ => safe_then (tame_own w _) fun u => ?_
  generalize accept _ _ _ _ _ _ _ = b
  cases b
  · trivial
  refine safe_then (tame_H w hn ht hk hf _ trivial nofun) fun _ => safe_then ?_ fun _ => trivial
  exact safe_then (safe_each fun _ => proper_ite (fun _ => safe_map _ (safe_call trivial)) fun _ => trivial) fun _ => trivial
theorem clean : Clean (code w) := ⟨Kept, nofun, fun g a room x s half ok => by
  show Proper _ _ (Masked.step g a room x s) _
  have same : Kept s ∧ Plainly (G := Masked.setting ρ W) [] := ⟨ok, plainly_of nofun⟩
  have gone : Kept (W := W) ⟨s.offer, none⟩ ∧ Plainly (G := Masked.setting ρ W) [] := ⟨nofun, plainly_of nofun⟩
  cases x with
  | offer =>
    rw [Masked.step]
    exact proper_ite (fun _ => safe_then (tame_offer w hn ht hk hf) fun _ => ⟨ok, plainly_of (by simp)⟩) fun _ => same
  | commit u salt =>
    rw [Masked.step]
    exact proper_ite (fun _ => safe_then (tame_values w hn ht hk hf ..) fun _ => proper_ite (fun _ => safe_then (tame_offer w hn ht hk hf)
      fun _ => ⟨nofun, plainly_of (by simp)⟩) fun _ => ⟨ok, plainly_of (by simp)⟩) fun _ => same
  | reveal u S cms sealed ctx M =>
    rw [Masked.step]; split
    · refine proper_ite (fun _ => safe_then (tame_values w hn ht hk hf ..) fun v => proper_ite (fun _ => ?_) fun _ => gone) fun _ => same
      refine proper_bind (proper_digest (fine_ask (code w)) half _) fun mu b => safe_then
        (tame_H w hn ht hk hf _ trivial fun _ _ _ _ _ e => by cases e; exact b.1) fun ct => proper_pure ?_
      split
      · exact ⟨fun _ _ e => by cases e; exact b, plainly_of (by simp)⟩
      · exact gone
    · exact same
  | sign u sd =>
    rw [Masked.step]; split
    · rename_i k c e
      refine proper_ite (fun _ => safe_then (safe_each fun _ => proper_ite (fun _ => tame_H w hn ht hk hf _ trivial nofun) fun _ => trivial)
        fun o => proper_ite (fun _ => ?_) fun _ => gone) fun _ => same
      refine proper_bind (proper_each fun _ => proper_steer (fine_ask (code w)) _ _ _ (ok k c e) _) fun p hp =>
        proper_ite (fun _ => safe_then (tame_H w hn ht hk hf _ (fun m => ?_) nofun) fun X => safe_then (tame_values w hn ht hk hf ..) fun v =>
          safe_then (safe_each fun m => proper_elim (fun _ => trivial) fun _ _ => tame_share w hn ht hk hf ..) fun z =>
          ⟨nofun, plainly_give fun x hx => ?_⟩) fun _ => gone
      · show List.length ((p m).elim _ _) = 64
        cases e : p m with
        | none => exact List.length_replicate
        | some y => exact (hp m y e).2
      · obtain ⟨m, -, hm⟩ := List.mem_filterMap.1 hx
        obtain ⟨_, -, hm⟩ := Option.bind_eq_some_iff.1 hm
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hm
        exact (hp m y hy).1
    · exact same⟩
end Rime.Mldsa87.MaskedForm.Joined
