import Refine.Freshet.Witness.SoundRun.KnownKey
/-! # A mark of zeros lets a party vote twice -/
noncomputable section
namespace Refine.Freshet.Whole.Trio
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Prepare Classical Function
open Refine.RangeKeys.Spec (zeros)
open Refine.RangeKeys.Witness (Reach reach_pure update_all)
open Refine.Freshet.Prepare.Witness (one)
variable [Lock] {grp : prepare.shape.Group} {L : List (String × Bytes)} {s : State trio} {l : Fin 4} {τ : Table} {h h' : Holding}

theorem twice0 (k : Voter τ h) (f : h.first[0]! = zeros 64) (x : Bytes) :
    ∃ v h', h.notarize loud τ (M0 ++ x) = .ok (v, h') ∧ Voter τ h' ∧ h'.first[0]! = zeros 64 := by
  obtain ⟨y, e⟩ := k.parts 0 3 (by omega)
  have v : τ.terms.viewOf (M0 ++ x) = τ.terms.viewOf M0 := by
    rw [k.terms, Terms.viewOf, if_neg (by
      rintro (c | c | c)
      · simp [M0, one, Shape.terms] at c; omega
      · exact c rfl
      · exact c rfl)]; rfl
  have place : τ.placeOf (M0 ++ x) = .ok 0 := by rw [Table.placeOf, v]; exact k.place
  simp only [Holding.notarize, Holding.on, if_pos k.own, place, e, mark, f, ne_eq, not_true_eq_false, false_and, if_false, Bind.bind, Except.bind,
    Spec.digest, bytes_mute "freshet/digest"]
  refine ⟨_, _, rfl, ⟨k.tab, k.terms, k.place, k.own, k.second, k.parts⟩, ?_⟩
  revert f
  cases h.first with
  | nil => exact id
  | cons => exact fun _ => rfl

theorem zeroMarkWins : ZeroMarkWins := fun hw => by
  obtain ⟨grp, out, s, G, l7, b, h⟩ := opened hw
  obtain ⟨x, hx, k⟩ := h 0 (by decide)
  obtain ⟨M, hM, fit⟩ := small hw (M0 ++ []) (by simp [M0])
  obtain ⟨M', hM', fit'⟩ := small hw (M0 ++ [0]) (by simp [M0])
  obtain ⟨s₁, τ, u, a1, a2, a3, f, f', ⟨-, a4, -⟩, -⟩ := vouch_step G b (by decide) hx k
  obtain ⟨_, u₁, n1, f1, z1⟩ := twice0 f f' []
  obtain ⟨_, u₂, n2, -⟩ := twice0 f1 z1 [0]
  obtain ⟨s₂, b1, b2, b3, -, b4, -⟩ := casts G a2 (by decide) fit a3 (hM ▸ n1)
  obtain ⟨s₃, c1, c2, -, -, c4, -⟩ := casts G b2 (by decide) fit' b3 (hM' ▸ n2)
  rw [b4, a4, (silent l7 fun l hl _ _ c => let ⟨_, d, _⟩ := h l hl; nomatch d.symm.trans c).1, hM, hM'] at c4
  have all := l7.trans (a1.trans (b1.trans c1))
  have mk := marked all
  obtain ⟨xs, go⟩ := all
  have v : (κ0, 0, false, M0 ++ []) ∈ s₃.votes := c4 ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have v' : (κ0, 0, false, M0 ++ [0]) ∈ s₃.votes := c4 ▸ List.mem_cons_self
  have same := (view0 []).trans (view0 [0]).symm
  have twice : s₃.Twice := ⟨κ0, 0, false, M0 ++ [0], v', .inr ⟨M0 ++ [], by decide, v, same⟩⟩
  exact ⟨trio, T0, a0, k0, xs ++ [], s₃, trio_ok hw, k0_drawn, fun _ => rfl, (go [] _ (reach_pure _)).fixed, c2.sound, c2.whole,
    fun c => by simpa [c4] using mk.1 (.inl c), fun c => mk.2 c c2.tried, c2.fair,
    ⟨κ0, 0, (by decide : (0 : Fin 4) ∉ ({3} : Finset (Fin 4))), _, _, by decide, same, by rw [view0]; exact Nat.one_pos, v, v'⟩, twice, fun _ => .inl (.inr (.inr (.inl twice)))⟩

end Refine.Freshet.Whole.Trio
