import MoulinUnaided.Carries.Proof.EngineWire.MidInv
import MoulinUnaided.Proof.EngineWire.MidHear
/-! # What a reply that passed the tests gives on both sides -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α : Type} {Γ : Suite G} {K : Rest G α} {ρ : Rules G} {s : Crs G} {L : Limits} {u : St K Γ} {D : Desk G}
  {c : ℕ} {a : Run G} {e : Echo} {w : World G} {d : Digest G}

theorem tri_hearC (hG : G.Ok) (I : Inv L (u.core D)) (r₀ : u.w.runs[c]? = some a) {e f} (hw : a.wait = some (e, f)) (r sum tags) :
    TriC ρ s L u (hear a.party a.dg r sum tags e) (hear a.party a.dg r sum tags e) fun p p' u' => ∃ z, u' = { u with toss := z } ∧
      Tosses.Keeps u.toss z ∧ (p = none ∧ p' = none ∨ ∃ v y y', p = some (v, y) ∧ p' = some (v, y') ∧ Heard u c a e v y y') := by
  have R := I.runs c a r₀
  rcases e with _ | e
  · exact .pure ⟨_, rfl, ⟨rfl, rfl, rfl⟩, .inr ⟨_, _, _, rfl, rfl, nofun, nofun, nofun, by simp, nofun, nofun⟩⟩
  obtain ⟨k, nx, -, -, h4⟩ := R.shape _ _ hw
  obtain ⟨fin, ne, own⟩ := h4 e rfl
  refine TriC.bind (tri_testedC a.party e a.dg r.aux tags) ?_
  rintro ok _ u' ⟨rfl, eu, h⟩
  subst u'
  by_cases o : ok
  swap
  · rw [if_neg o]; exact .pure ⟨_, rfl, ⟨rfl, rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
  rw [if_pos o]
  obtain ⟨T, N⟩ := tests I R.filled (fun h => (own h).imp fun τ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) (h o)
  have hc := (mem_sdiff.1 R.mem).2
  have read : TriC ρ s L u (if e = .four ∨ a.party ∈ a.dg.1.old then readToss e a.dg r else pure (some .none))
      (if e = .four ∨ a.party ∈ a.dg.1.old then readToss e a.dg r else pure (some .none)) fun p p' u' => p = p' ∧
      ∃ z, u' = { u with toss := z } ∧ Tosses.Keeps u.toss z ∧ ∀ v ∈ p, ∀ v', (e = .four ∨ a.party ∈ a.dg.1.old) →
        u.toss.done (nameOf a.dg, e) = some (view e a.dg, v') → v = v' := by
    split_ifs with q
    · refine (tri_tossC _ (by rintro _ _ _ _ ⟨⟩)).mono ?_
      rintro p _ _ ⟨rfl, z, rfl, m⟩
      exact ⟨rfl, z, rfl, (Tosses.mem_reading m).1, fun v hv v' _ h => (Tosses.mem_reading m).2 v' h v hv⟩
    · exact .pure ⟨rfl, _, rfl, ⟨rfl, rfl, rfl⟩, fun _ _ _ h => absurd h q⟩
  refine TriC.ite read ?_
  rintro (_ | v) _ _ ⟨rfl, z, rfl, kz, hv⟩
  · exact .pure ⟨_, rfl, kz, .inl ⟨rfl, rfl⟩⟩
  have lead (o : a.party ∈ a.dg.1.old) (he : e ∈ [Echo.one, .two, .three]) := by
    have := coin_eq I (mem_sdiff.2 ⟨o, hc⟩) he (by rwa [World.Tests, if_pos o] at T)
    exact this
  have heard (y y') (hy : e = .one → a.party ∈ a.dg.1.new → y + (if a.party ∈ a.dg.1.old then u.own c else 0) =
      y' + ∑ i ∈ a.dg.1.old \ G.C, (u.w.nearTag .one a.dg i).elim 0 (·.dealing a.party)) : Heard u c a (some e) v y y' := by
    have vw (he : e ∈ [Echo.one, .two, .three]) : view e a.dg = a.dg := if_neg (by rintro rfl; simp at he)
    refine ⟨by rintro _ ⟨⟩; exact T, by rintro ⟨⟩; exact N, ?_, fun ⟨o, he⟩ => ?_, fun h => hy (Option.some.inj h), ?_⟩
    · rintro ⟨⟩
      obtain ⟨h, e⟩ := Option.ne_none_iff_exists'.1 fun h => (nx.2 h).1 rfl
      obtain ⟨j, hj⟩ : a.dg.1.new.Nonempty := by
        rw [Task.new, e, ← card_pos]; exact lt_of_lt_of_le (lt_of_lt_of_le two_pos (hG.2 h).2.1) (R.ok.1 h e)
      obtain ⟨v', h1, h2⟩ := four_eq I (honest_new hG R.ok hj) N
      rw [hv v rfl v' (.inl rfl) (view_four _ ▸ h2), h1]
    · have he : e ∈ [Echo.one, .two, .three] := by simpa using he
      obtain ⟨v', h1, h2, -⟩ := lead o he
      rw [hv v rfl v' (.inr o) ((vw he).symm ▸ h1)]; exact h2
    · rintro ⟨⟩ l
      have o := (mem_sdiff.1 (head_mem l)).1
      obtain ⟨v', h1, -, h3⟩ := lead o (by simp)
      obtain ⟨ns, n, nm⟩ := R.named ne
      rw [hv v rfl v' (.inr o) ((vw (by simp)).symm ▸ h1)]
      exact h3 c l (by rw [nm]; exact (R.nonce ns n).1) rfl
  refine TriC.ite (Q := fun y y' u' => u' = { u with toss := z } ∧ Heard u c a (some e) v y y') ?_ ?_
  · split_ifs with q
    · obtain ⟨rfl, q⟩ := q
      obtain ⟨h1, h2⟩ := given_eq I (mem_sdiff.2 ⟨q, hc⟩) N (own (mem_union_right _ q))
      refine (tri_receiveC (u := { u with toss := z }) (nameOf a.dg) a.party sum _ h1).mono ?_
      rintro _ y _ ⟨rfl, rfl⟩
      exact ⟨rfl, heard _ _ fun _ _ => by rw [add_assoc]; exact congrArg _ h2⟩
    · exact .pure ⟨rfl, heard _ _ fun h h' => absurd ⟨h, h'⟩ q⟩
  · rintro y y' _ ⟨rfl, h⟩
    exact .pure ⟨_, rfl, kz, .inr ⟨_, _, _, rfl, rfl, h⟩⟩
end MoulinUnaided.EngineWire
