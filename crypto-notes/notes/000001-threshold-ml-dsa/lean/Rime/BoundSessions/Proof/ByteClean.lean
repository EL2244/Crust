import Rime.BoundSessions.Proof.ByteRead
import Rime.BoundSessions.Proof.HashBytes.Clean
import Rime.BoundSessions.Proof.HashBytes.CleanRare
import Rime.Proof.HashBytes.Clean
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (SizedMasked Wire)
end Rime.BoundSessions.Encoding
namespace Rime.BoundSessions.Whole

end Rime.BoundSessions.Whole
namespace Rime.BoundSessions.Whole
export Rime.Whole (Proper Safe proper_bind proper_each proper_elim proper_ite proper_sample safe_call safe_each safe_map safe_then)
end Rime.BoundSessions.Whole
noncomputable section
namespace Rime.BoundSessions.Whole
open Classical Finset Function Shared.Games Common Rime.BoundSessions.Encoding Rime.BoundSessions.Whole
variable {ρ : Row} {W : World ρ.n} {α : Type} (w : Wire (Masked.setting ρ W)) (hn : ρ.n ≤ 5) (ht : ρ.t ≤ 5) (hk : ρ.K ≤ 900)
  (hf : w.pre.length ≤ 16)
abbrev Safe7 (p : Masked.Z ρ W α) : Prop := Safe (GoodAsk (codeMasked w)) RareAsk p
def ok7 (s : Masked.Link ρ W) : Prop := ∀ u v c, s.revealed u = some (v, c) → Bare c.mu
theorem ok_drop {s : Masked.Link ρ W} (h : ok7 s) (u : Dig) : ok7 { s with revealed := update s.revealed u none } := fun u' v c e => by
  by_cases q : u' = u
  · subst q; simp at e
  · exact h _ _ _ (by simpa [update_of_ne q] using e)
theorem own7 (u : Use) : Safe7 w (Masked.own u) := safe_call trivial
theorem pair7 (j : Fin ρ.n) (u : Use) : Safe7 w (Masked.pair j u) := safe_call trivial
theorem tag7 (j : Fin ρ.n) (c : ℕ) (lab : Dig) : Safe7 w (Masked.tag (Masked.pair (ρ := ρ) (W := W) j) c lab) := by
  refine safe_then (pair7 w _ _) fun _ => ?_
  split_ifs
  · exact safe_map _ (pair7 w _ _)
  · exact safe_map _ (pair7 w _ _)
  · trivial
theorem tags7 (i : Fin ρ.n) (S : SignerSet (Masked.setting ρ W)) (f : Fin ρ.n → ℕ) (lab : Dig) :
    Safe7 w (Masked.tags (Masked.pair (ρ := ρ) (W := W)) i S f lab) :=
  safe_each fun j => proper_ite (fun _ => tag7 w j _ _) fun _ => trivial
include hn ht hk hf
theorem h7 (x : Masked.Point ρ W) (s : SizedMasked x) (h : ∀ gid mu S cms sealed hds, x = .session gid mu S cms sealed hds → mu.length = 64) :
    Safe7 w (Masked.H x) := safe_call ⟨s, sizeMasked hn ht hk hf x s h⟩
theorem offer7 : Safe7 w Masked.offer := safe_then (proper_sample _) fun _ => h7 w hn ht hk hf _ trivial nofun
theorem values7 (g a u salt) : Safe7 w (Masked.values g a u salt) :=
  safe_then (h7 w hn ht hk hf _ trivial nofun) fun _ => safe_then (safe_each fun _ => safe_then (h7 w hn ht hk hf _ trivial nofun)
    fun _ => safe_map _ (own7 w _)) fun _ => safe_then (own7 w _) fun _ => safe_then (h7 w hn ht hk hf _ trivial nofun) fun _ => trivial
theorem share7 (a S v X k c) : Safe7 w (Masked.share a S v X k c) := by
  unfold Masked.share
  refine safe_then (h7 w hn ht hk hf _ trivial nofun) fun _ => safe_then (own7 w _) fun u => ?_
  generalize accept _ _ _ _ _ _ _ = b
  cases b
  · trivial
  refine safe_then (h7 w hn ht hk hf _ trivial nofun) fun _ => safe_then ?_ fun _ => trivial
  exact safe_then (safe_each fun _ => proper_ite (fun _ => safe_map _ (safe_call trivial)) fun _ => trivial) fun _ => trivial
theorem cleanMasked : Clean (codeMasked w) := ⟨ok7, fun _ _ _ e => by simp [Masked.Link.empty] at e, fun g a room x s half ok => by
  show Proper _ _ (Masked.step g a room x s) _
  have same : ok7 s ∧ Plainly (G := Masked.setting ρ W) [] := ⟨ok, plainly_of nofun⟩
  cases x with
  | offer =>
    rw [Masked.step]
    exact proper_ite (fun _ => safe_then (offer7 w hn ht hk hf) fun _ => ⟨ok, plainly_of (by simp)⟩) fun _ => same
  | commit u salt S hds =>
    rw [Masked.step]
    exact proper_ite (fun _ => safe_then (proper_sample _) fun _ => safe_then (values7 w hn ht hk hf ..) fun _ => proper_ite
      (fun _ => safe_then (h7 w hn ht hk hf _ trivial nofun) fun _ => ⟨ok, plainly_of (by simp)⟩)
      fun _ => ⟨ok, plainly_of (by simp)⟩) fun _ => same
  | reveal u S cms sealed ctx M =>
    rw [Masked.step]; split
    · refine proper_ite (fun _ => proper_ite (fun _ => ?_) fun _ => ⟨ok, plainly_of nofun⟩) fun _ => same
      refine proper_bind (proper_digest (fine_ask (codeMasked w)) half _) fun mu b => safe_then
        (h7 w hn ht hk hf _ trivial fun _ _ _ _ _ _ e => by cases e; exact b.1) fun ct => proper_ite (fun _ => ?_)
          fun _ => ⟨ok, plainly_of nofun⟩
      refine safe_then (tags7 w _ _ _ _) fun _ => safe_then (tags7 w _ _ _ _) fun _ => ⟨fun u' v' c' e => ?_, plainly_of (by simp)⟩
      by_cases q : u' = u
      · subst q; simp only [update_self, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨-, rfl⟩ := e; exact b
      · exact ok _ _ _ (by simpa [update_of_ne q] using e)
    · exact same
  | sign u sd t =>
    rw [Masked.step]; split
    · rename_i v c e
      have gone : ok7 { s with revealed := update s.revealed u none } ∧ Plainly (G := Masked.setting ρ W) [] :=
        ⟨ok_drop ok u, plainly_of nofun⟩
      refine safe_then (safe_each fun _ => proper_ite (fun _ => h7 w hn ht hk hf _ trivial nofun) fun _ => trivial)
        fun o => proper_ite (fun _ => ?_) fun _ => gone
      refine safe_then (tags7 w _ _ _ _) fun _ => proper_ite (fun _ => ?_) fun _ => gone
      refine proper_bind (proper_each fun _ => proper_steer (fine_ask (codeMasked w)) _ _ _ (ok u v c e) _) fun p hp =>
        proper_ite (fun _ => safe_then (h7 w hn ht hk hf _ (fun m => ?_) nofun) fun X =>
          safe_then (safe_each fun m => proper_elim (fun _ => trivial) fun _ _ => share7 w hn ht hk hf ..) fun z =>
          ⟨ok_drop ok u, plainly_give fun x hx => ?_⟩) fun _ => gone
      · show List.length ((p m).elim _ _) = 48
        cases e : p m with
        | none => exact List.length_replicate
        | some y => exact (hp m y e).2
      · obtain ⟨m, -, hm⟩ := List.mem_filterMap.1 hx
        obtain ⟨_, -, hm⟩ := Option.bind_eq_some_iff.1 hm
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hm
        exact (hp m y hy).1
    · exact same⟩
end Rime.BoundSessions.Whole
