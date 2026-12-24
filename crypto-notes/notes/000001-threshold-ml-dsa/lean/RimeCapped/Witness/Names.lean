import RimeCapped.Witness.ControlLone
import RimeCapped.Witness.Algebra
/-! # The caller names the challenge input if the top bits are not closed -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row
variable {ρ : Row} {D : Draws ρ} {O : Ora D} {r : Rule} {i : Fin ρ.T} {a : Rho × Mat} {x : Pair} {gid : Dig} {s : State ρ}

/-- If the guess of the second seed is right, the input of a flagged attempt is the one that the caller named. -/
theorem Trace.named (τ : Trace O r i a gid s) (guess : r = .tops ∨ τ.u.sd' = τ.u.sd) {t msg e j v} (h : τ.ready x t msg e j = some v) :
    ∃ w, O.aimed a.2 (τ.asked e) j = some w ∧ v.input = O.mu (.of a t) msg ++ w1Encode w.2 := by
  have hi : every (fun l => (O.C (.high gid l ((τ.asked e).sds' l))).2) = some τ.pads := by
    rw [← τ.high, Trace.asked]
    rcases guess with rfl | g
    · rfl
    · rw [g]
  simp only [Trace.ready, Ora.ready, Trace.revealed, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, ⟨k, hk, rfl⟩, _, ⟨k', hk', rfl⟩, _, -, h⟩ := h
  cases hk.symm.trans hk'
  cases h
  have hk₀ := hk
  simp only [Trace.kept, Ora.kept, Option.bind_some, Option.bind_eq_some_iff] at hk
  obtain ⟨I, hI, z, -, hk⟩ := hk
  cases hk
  refine ⟨(e, _), ?_, rfl⟩
  have lo : every (fun l => (O.C (.low (τ.asked e).gid l ((τ.asked e).sds l))).2) = some τ.lows := τ.low
  have hi : every (fun l => (O.C (.high (τ.asked e).gid l ((τ.asked e).sds' l))).2) = some τ.pads := hi
  have hI : places a.2 (Row.low ((τ.asked e).S j) - ∑ l, τ.lows l j)
    (O.C (.order (O.C (.view (τ.asked e).gid (τ.asked e).list (τ.asked e).S)) (τ.asked e).sds j)) e = some I := hI
  have lv : (τ.asked e).live j = some (steps I z + τ.opened.fine j) := by simp only [Trace.asked, hk₀, Option.map_some]
  have es : (τ.asked e).es j = some e := rfl
  simp only [Ora.aimed, Ora.placed, lo, hi, hI, lv, es, Option.bind_some, Option.map_some]
  rfl
theorem ends_one {msg e j v} (hr : r ∈ [Rule.tops, .seeds]) (f : O.Fits) (k : Ends O (without D i r) (sessions D i r gid [msg] e j) v) :
    (∀ y ∈ v.state.flagged, Early v.log y) ∧
      (Steady D 1 → (∀ A x keys e, (places (ρ := ρ) A x keys e).isSome) → v.state.flagged ≠ []) := by
  obtain ⟨l, -, c⟩ := k.wire
  obtain ⟨_, u1, c1, c2⟩ := Runs.bind (O := O.wire r) (r := r) c
  obtain ⟨rfl, rfl⟩ := c1.deal
  obtain ⟨_, u2, c3, c4⟩ := Runs.bind c2
  cases c3.name
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil, Option.getD_some, pure_bind] at c4
  obtain ⟨o, u3, c5, c6⟩ := Runs.bind c4
  obtain ⟨-, e6⟩ := Runs.pure c6
  obtain ⟨e7, e8⟩ := Prod.mk.inj e6
  rcases c5.lone (t := image v.a.2 (whole v.x)) (by rintro rfl; simp at hr) rfl (by simp) rfl with ⟨-, fl, st⟩ | ⟨τ, e9, k, n, sub, named⟩
  · exact ⟨by simp [e7, fl], fun S _ => absurd st (S.not_stuck (f.wire r) S.one)⟩
  have fl : v.state.flagged = (List.ofFn (τ.ready v.x (image v.a.2 (whole v.x)) msg e)).filterMap (·.map (·.input)) ++ [] :=
    (congrArg (·.flagged) (e7.trans (congrArg (·.2) e9))).trans (τ.flagged_last ..)
  simp only [fl, List.append_nil, List.mem_filterMap, List.mem_ofFn, Option.map_eq_some_iff]
  refine ⟨?_, fun S p c => ?_⟩
  · rintro _ ⟨_, ⟨j', rfl⟩, w, hw, rfl⟩
    obtain ⟨w', e', e''⟩ := τ.named (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      refine hr.imp_right ?_
      rintro rfl
      have := (commit_facts τ.commit).2.2.2.1
      exact (congrArg (·.2) this).trans ((wire_seeds _).trans (congrArg (·.1) this).symm)) hw
    obtain ⟨l₁, l₂, e₁⟩ := List.append_of_mem (named j' w' e')
    obtain ⟨l₀, e₀⟩ := sub
    refine ⟨l₀ ++ l₁, l₂, by rw [e8, ← e₀, e₁, e'', List.append_assoc], fun h msg live m => ?_⟩
    have : Move.reveal h msg live ∈ k ++ _ := e₁ ▸ List.mem_append_right _ (List.mem_cons_of_mem _ m)
    exact (n.append (by simp [NoReveal])) h msg live this
  · obtain ⟨w, hw, -⟩ := τ.ready_some v.x (image v.a.2 (whole v.x)) msg e S p j
    have := List.filterMap_eq_nil_iff.1 c _ (List.mem_ofFn.2 ⟨j, rfl⟩)
    simp [hw] at this
theorem names : Names := ⟨fun _ _ _ _ _ _ _ _ hr =>
  ⟨odds_zero fun _ f _ k c => by obtain ⟨y, m, n⟩ := of_eq_true (can_pure.1 c).symm; exact n ((ends_one hr f k).1 y m),
    fun S p => odds_one S.search fun _ f _ k _ c => can_pure.1 c ▸ ⟨(ends_one hr f k).2 S p, (ends_one hr f k).1⟩⟩, highs_pad⟩
end RimeCapped.Wit
