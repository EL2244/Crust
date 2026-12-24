import RimeCapped.Witness.Any.Controls
import RimeCapped.Witness.Any.Wins
import RimeCapped.Witness.Any.Toy
/-! # The two wins differ, and a release needs all honest signers -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row RimeCapped.Wit
variable {G : Sharing} {D : Draws G} {O : Ora D} {x : Pair} {gid : Dig} {S : Signers G} {msg : Bytes} {skip : Finset (Party G)}

/-- The plan of a session under the key t = 0. -/
def View.zero (v : View G Forgery) (gid : Dig) (S : Signers G) : Plan G := ⟨v.a, v.key.shown, 0, gid, S, 0⟩
theorem approved_ends (St : Steady D 1) (e : D.piece = pure (some x)) (F : O.Fits) {v} (k : Ends O (answer D) (approved D x gid S msg skip) v) :
    v.out = O.blank v.a msg ∧ v.state.key = some 0 ∧ msg ∈ v.state.approved ∧ ∃ B : Begun O (v.zero gid S), let mu := O.mu (.of v.a 0) msg
      ∀ f, f ∈ v.state.flags ↔ ∃ n, (S.at n ∉ G.C.1 ∧ S.at n ∉ skip) ∧ f ∈ flagsOf (S.at n) (B.revealed 0 mu ∅ n) (B.ready mu ∅ n v.key) := by
  have c := can_dealt k.2
  rw [piece_of_pure e k.1, add_neg_cancel] at c
  simp only [Functor.discard, map_const, comp_apply, serve_seq, serve_map, can_bind, can_map] at c
  obtain ⟨_, ⟨u, c, rfl⟩, c'⟩ := c
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj ((reads_blank v.a msg).eq _ _ _ _ c')
  obtain ⟨B, -, key, ap, -, fl⟩ := signed_steady (P := v.zero gid S) (W' := (u.2, u.1.2)) St le_rfl F rfl rfl (fun B n _ => B.tagged _ n) c
  exact ⟨e₁, e₂ ▸ key, e₂ ▸ ap, B, e₂ ▸ fl⟩
/-- With nonces, refinements and offsets at 0, each holder outside skip flags each attempt at the input with w₁ = 0. -/
theorem zero_flags (St : Steady D 1) (h₀ : ∀ A v, D.nonce A v = some 0) (h₁ : ∀ A I v, D.finer A 0 I v = some 0) (h₂ : G.ρ.offset = 0)
    {P : Plan G} (B : Begun O P) (mu n key j) : ∃ r, B.ready mu ∅ n key j = some r ∧ r.1.input = mu ++ w1Encode 0 := by
  obtain ⟨e, I, r, L, k⟩ := B.steady St j
  have Y n : B.Y n j = 0 := Option.some.inj ((B.hY n j).symm.trans (h₀ ..))
  have R n : r n = 0 := Option.some.inj ((L.2.2 n).symm.trans (Y n ▸ h₁ ..))
  refine ⟨_, k _ _ _ _ (notMem_empty _), ?_⟩
  simp only [Begun.set, Begun.w, Y, R, image_zero, index_zero, steps_zero, sum_const_zero, highs_zero (congrFun h₂ e)]

theorem apart : Apart := by
  refine ⟨fun G D x gid S msg St e => ⟨fun l hl => ?_, fun h₀ h₁ h₂ => ⟨fun l => odds_one fun O F v k b c => ?_, ?_⟩⟩, toy_zero⟩
  · rw [tied, tied]
    refine ⟨odds_one fun O F v k b c => ?_, odds_zero fun O F v k c => ?_⟩ <;> obtain ⟨e₁, e₂, ap, B, fl⟩ := approved_ends St e F k
    · refine (verified_blank e₁ e₂ c).2 ⟨fun _ _ _ _ => St.tests.2.2.1 .., ?_⟩
      rintro ⟨f, m, -, all⟩
      obtain ⟨n, -, m⟩ := (fl f).1 m
      obtain ⟨j, r, -, rfl⟩ := mem_flagsOf.1 m
      obtain ⟨n', ⟨-, ne⟩, m'⟩ := (fl _).1 (all l hl)
      obtain ⟨j', r', -, e'⟩ := mem_flagsOf.1 m'
      exact ne (mem_singleton.2 (congrArg (·.1) e').symm)
    · exact ((verified_blank e₁ e₂ c).1 trivial).2 (e₁ ▸ ap)
  · obtain ⟨e₁, e₂, -, B, fl⟩ := approved_ends St e F k
    refine (verified_blank e₁ e₂ c).2 fun i hi => ?_
    obtain ⟨ne, hi⟩ := mem_erase.1 hi
    obtain ⟨n, rfl, hn⟩ := exists_at_honest hi
    obtain ⟨r, rd, inp⟩ := zero_flags St h₀ h₁ h₂ B (O.mu (.of v.a 0) msg) n v.key ⟨0, St.room.2.2.2.1.trans St.room.2.2.2.2.1⟩
    exact ⟨_, (fl _).2 ⟨n, ⟨hn, notMem_singleton.2 ne⟩, mem_flagsOf.2 ⟨_, r, rd, rfl⟩⟩, rfl, inp⟩
  rw [tied]
  refine odds_zero fun O F v k c => ?_
  obtain ⟨e₁, e₂, -, B, fl⟩ := approved_ends St e F k
  refine ((verified_blank e₁ e₂ c).1 trivial).2 ?_
  let j : Fin G.ρ.K := ⟨0, St.room.2.2.2.1.trans St.room.2.2.2.2.1⟩
  have flag i (hi : i ∈ S.honest) : (i, S, O.C (.view3 (O.C (.view2 B.vw B.sd B.es)) (O.mu (.of v.a 0) msg) B.live), j,
      O.mu (.of v.a 0) msg ++ w1Encode 0) ∈ v.state.flags := by
    obtain ⟨n, rfl, hn⟩ := exists_at_honest hi
    obtain ⟨r, rd, inp⟩ := zero_flags St h₀ h₁ h₂ B (O.mu (.of v.a 0) msg) n v.key j
    refine (fl _).2 ⟨n, ⟨hn, notMem_empty _⟩, mem_flagsOf.2 ⟨j, r, rd, ?_⟩⟩
    simp only [inp, Begun.revealed, Begun.last, Begun.told, notMem_empty, if_false]; rfl
  obtain ⟨i, hi⟩ := honest_nonempty St.room.2.1 S
  exact ⟨_, flag i hi, rfl, flag⟩
end RimeCapped.Any.Wit
