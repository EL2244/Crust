import Rime.BoundSessions.Proof.ByteClean
import Rime.BoundSessions.Proof.HashBytes.Laws
import Rime.BoundSessions.Statement.Inner
import Rime.Proof.HashBytes.Laws
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (SizedMasked noMasked sess)
end Rime.BoundSessions.Encoding
namespace Rime.BoundSessions.Bound
export Rime.Bound (row_sizes)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Whole
export Rime.Whole (Sizes quorum short)
end Rime.BoundSessions.Whole
namespace Rime.BoundSessions.Whole

end Rime.BoundSessions.Whole
noncomputable section
namespace Rime.BoundSessions.Whole
open Classical Finset Shared.Games Common Rime.BoundSessions.Encoding Rime.BoundSessions.Whole Rime.BoundSessions.Bound
theorem laws : Laws := by
  have a' : ∀ ρ ∈ allowed, ρ.n ≤ 5 ∧ ρ.t ≤ 5 ∧ ρ.K ≤ 900 := by decide +kernel
  refine fun ρ hl W C' ld _ _ _ w i => ⟨read_law (sound hl w i.1 i.2.2), fun k hk => ?_⟩
  have z : Sizes w := ⟨i.1, i.2.1, (a' ρ hl).1, i.2.2.short⟩
  rcases (show (k < 16 ∨ role w.pre ≤ k ∧ k < role w.pre + 10 ∨ k = 44) ∨ sess w.pre ≤ k ∧ k < sess w.pre + 8 by
      rcases hk with h | h | h | h; exacts [.inl (.inl h), .inl (.inr (.inl h)), .inl (.inr (.inr h)), .inr h]) with hk | hk
  · obtain ⟨x, s, rfl⟩ := tagged ld C' _ k hk
    obtain ⟨p, e⟩ := (framedMasked i.2.2 x (small_ne s)).2
    exact ⟨.h x, p, ⟨small_sized s, small_length z s⟩, e⟩
  · obtain ⟨S⟩ := quorum (G := Masked.setting ρ W) (row_sizes ρ hl).2.1
    have j : Fin ρ.K := ⟨0, (row_sizes ρ hl).2.2⟩
    have : ∃ x : Masked.Point ρ W, noMasked (sess w.pre) x = k ∧ SizedMasked x ∧
        ∀ gid mu S cms sealed hds, x = .session gid mu S cms sealed hds → mu.length = 64 := by
      obtain ⟨m, _, rfl⟩ : ∃ m < 8, k = sess w.pre + m := ⟨k - sess w.pre, by omega, by omega⟩
      interval_cases m
      exacts [⟨.handle 0, rfl, trivial, nofun⟩, ⟨.token 0 ld 0 (⟨0, S, fun _ => 0⟩, 0), rfl, trivial, nofun⟩,
        ⟨.nonce 0 j, rfl, trivial, nofun⟩, ⟨.coin 0 0 j, rfl, trivial, nofun⟩, ⟨.mask 0 j, rfl, trivial, nofun⟩,
        ⟨.commit 0 ld 0, rfl, trivial, nofun⟩, ⟨.session 0 (List.replicate 64 0) S 0 0 0, rfl, trivial, by rintro _ _ _ _ _ _ ⟨⟩; simp⟩,
        ⟨.challenges 0 fun _ => List.replicate 48 0, rfl, fun _ => by simp, nofun⟩]
    obtain ⟨x, rfl, s, m⟩ := this
    obtain ⟨p, e⟩ := (sessionMasked i.2.2 x).2
    exact ⟨.s x, p, ⟨s, sizeMasked (a' ρ hl).1 (a' ρ hl).2.1 (a' ρ hl).2.2 z.pre x s m⟩, e⟩
end Rime.BoundSessions.Whole
