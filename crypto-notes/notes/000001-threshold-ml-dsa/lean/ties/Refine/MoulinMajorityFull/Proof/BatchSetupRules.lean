import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.CoordinatorLocal
import Refine.MoulinMajorityFull.Proof.Draw
import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.Landed
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.LocalRulesMeets
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.QuorumWeight
import Refine.MoulinMajorityFull.Proof.Round
import Refine.MoulinMajorityFull.Proof.Task
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext]

omit X in
theorem meets_of_ok {T L β : Type} {X₀ : Tables} {line : L → Line} {kind : T → Halt → Prop} {c c' : Result (T × L)}
    {p : Prg β} {l : Line} {R : T → L → β → Prop} (h : ∀ z, c' = ok z → c = ok z) (hm : Meets X₀ line kind c' p l R) :
    Meets X₀ line kind c p l R := by
  intro hg
  have hm := hm hg
  rcases hE : exec X₀ p.run l with ⟨ex, l'⟩
  rw [hE] at hm
  rcases ex with (b | e) | _ | _
  · obtain ⟨t, L', e1, h1, h2⟩ := hm; exact ⟨t, L', h _ e1, h1, h2⟩
  · obtain ⟨t, L', e1, h1, h2⟩ := hm; exact ⟨t, L', h _ e1, h1, h2⟩
  · intro ho; obtain ⟨t, L', e1, h1, h2⟩ := hm ho; exact ⟨t, L', h _ e1, h1, h2⟩
  · trivial

omit X in
theorem meets_exec_bind' {T L γ β : Type} {X₀ : Tables} {line : L → Line} {kind : T → Halt → Prop}
    {R : T → L → β → Prop} {c : Result (T × L)} {x : Prg γ} {f : γ → Prg β} {l l' : Line} {a : γ}
    (he : exec X₀ x.run l = (.ok (.ok a), l')) (h : Meets X₀ line kind c (f a) l' R) :
    Meets X₀ line kind c (x >>= f) l R := by
  unfold Meets at h ⊢
  intro hg
  rw [exec_prg_bind, he]
  exact h fun z hz => hg z (by rw [pointsAsked_prg_bind, he]; exact List.mem_append_right _ hz)

omit X in
theorem meets_exec_halt {T L γ β : Type} {X₀ : Tables} {line : L → Line} {kind : T → Halt → Prop}
    {R : T → L → β → Prop} {c : Result (T × L)} {x : Prg γ} {f : γ → Prg β} {l l' : Line} {h : Halt}
    (he : exec X₀ x.run l = (.ok (.error h), l')) (hc : ∃ t L', c = .ok (t, L') ∧ line L' = l' ∧ kind t h) :
    Meets X₀ line kind c (x >>= f) l R := by
  unfold Meets
  intro _
  rw [exec_prg_bind, he]
  exact hc

omit X in
theorem meets_exec_stop {T L γ β : Type} {X₀ : Tables} {line : L → Line} {kind : T → Halt → Prop}
    {R : T → L → β → Prop} {c : Result (T × L)} {x : Prg γ} {f : γ → Prg β} {l l' : Line}
    (he : exec X₀ x.run l = (.stop, l')) (hc : ∃ t L', c = .ok (t, L') ∧ line L' = l' ∧ ∃ h, kind t h) :
    Meets X₀ line kind c (x >>= f) l R := by
  unfold Meets
  intro _
  rw [exec_prg_bind, he]
  exact fun _ => hc

end Refine.MoulinMajorityFull.Batch
