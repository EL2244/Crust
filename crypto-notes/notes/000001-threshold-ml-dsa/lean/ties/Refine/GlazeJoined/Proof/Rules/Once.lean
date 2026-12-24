import Refine.GlazeJoined.Proof.Rules.Plays
/-! # Single use, with replies and with refusals -/
noncomputable section
namespace Refine.GlazeJoined.Rules
open Aeneas Aeneas.Std Rust glaze_joined Classical
open Common (Bytes)
open Glaze (cshake)

variable {Γ : Setting} {κ : Key}
theorem no_pool {σ h σ'} (a : Plays Γ κ σ h σ') (t : ∀ x ∈ h, ¬ x.Takes) (hp : σ.pool = none) : σ'.pool = none ∧ ∀ x ∈ h, ∃ e, x.2 = .error e := by
  induction a with
  | nil => exact ⟨hp, nofun⟩
  | snoc a s ih =>
    obtain ⟨hq, i⟩ := ih fun x hx => t x (List.mem_append_left _ hx)
    rcases step_pool s (t _ (by simp)) with ⟨-, e, f⟩ | ⟨_, _, e, -⟩
    · exact ⟨e, fun x hx => (List.mem_append.1 hx).elim (i x) fun m => List.mem_singleton.1 m ▸ f⟩
    · rw [hq] at e; cases e
theorem error_reply {x : Event} {e} (h : x.2 = .error e) : x.reply = none := by
  obtain ⟨c, r⟩ := x
  obtain rfl : r = .error e := h
  cases c <;> rfl
/-- The steps that replied on block b. -/
def served (h : List Event) (b : ℕ) : List ℕ := ((h.filterMap Event.reply).filter (·.2 = b)).map (·.1)
theorem served_none (h : List Event) {e : Event} (n : e.reply = none) (b : ℕ) : served (h ++ [e]) b = served h b := by simp [served, n]
theorem served_some (h : List Event) {e : Event} {i c} (n : e.reply = some (i, c)) (b : ℕ) :
    served (h ++ [e]) b = served h b ++ if c = b then [i] else [] := by
  by_cases q : c = b <;> simp [served, n, q]
theorem rank_le (x : Phase) : rank x ≤ 5 := by cases x <;> simp [rank]
/-- After a take, the steps that replied on a block are those below its phase, or some first ones if it is spent. -/
theorem counted {σ h σ'} (a : Plays Γ κ σ h σ') (t : ∀ x ∈ h, ¬ x.Takes) {r k n} (hp : σ.pool = some ⟨r, k, .replicate n .fresh⟩) (b : ℕ) :
    served h b <+: [0, 1, 2, 3, 4] := by
  have pre (j : ℕ) (hj : j ≤ 5) : List.range j <+: [0, 1, 2, 3, 4] := by interval_cases j <;> decide
  obtain ⟨p, -, j, hj, e, -⟩ := invariant a t hp
    (fun h p => ∃ j ≤ 5, served h b = List.range j ∧ (rank p.state[b]! < 5 → j = rank p.state[b]!)) ⟨0, by omega, rfl, fun q => by
      by_cases lt : b < n
      · simp [lt, rank]
      · rw [getElem!_neg _ b (by simpa using lt)] at q; exact absurd q (by decide)⟩
    fun h p c r p' ⟨j, hj, e, q⟩ s => by
      obtain ⟨-, -, ⟨u, v⟩ | ⟨d, u, v⟩ | ⟨d, lt, x, u, v, w⟩⟩ := shape s
      · exact ⟨j, hj, (served_none h v b).trans e, u ▸ q⟩
      · refine ⟨j, hj, (served_none h v b).trans e, ?_⟩
        rw [u, get_set]; split_ifs
        · exact fun z => absurd z (by decide)
        · exact q
      · rw [served_some h v, u, get_set, e]
        by_cases z : d = b
        · subst z
          have := rank_le x
          rw [if_pos rfl, if_pos ⟨rfl, lt⟩, q (by omega)]
          exact ⟨_, by omega, List.range_succ.symm, fun _ => w.symm⟩
        · rw [if_neg z, if_neg fun y => z y.1]
          exact ⟨j, hj, List.append_nil _, q⟩
  exact e ▸ pre j hj
theorem approved {σ h σ'} (a : Plays Γ κ σ h σ') {m g set M x} (e : (Call.reveal m g set M, Except.ok x) ∈ h) : g = κ.group ∧ set = κ.set := by
  obtain ⟨h₁, h₂, rfl⟩ := List.append_of_mem e
  obtain ⟨_, -, a⟩ := a.split _ _ rfl
  obtain ⟨_, a, -⟩ := a.split [_] _ rfl
  rcases step_pool a.one nofun with ⟨-, -, _, f⟩ | ⟨_, _, -, -, s⟩
  · cases f
  · simp only [onPool] at s
    split_ifs at s with q
    · exact q
    · cases (Prod.mk.inj (Option.some.inj s)).1
theorem once_of (signs : Signs) : Once := by
  intro _ g A Φ K P h₀ e h s hs tk t
  have a := plays_after signs P hs
  refine ⟨fun b => ?_, fun _ _ _ _ _ m => approved a (List.mem_append_right _ (List.mem_cons_of_mem _ m))⟩
  obtain ⟨_, -, a⟩ := a.split _ _ rfl
  obtain ⟨_, a₁, a₂⟩ := a.split [e] h rfl
  obtain ⟨c, r⟩ := e
  cases c <;> cases r <;> first | exact tk.elim | exact counted a₂ t (step_take a₁.one) b

/-- An event that uses a block up leaves it spent. -/
theorem uses {σ σ' : Signer} {c r b} (s : σ.step cshake Γ κ c = some (r, σ')) (u : Uses Γ σ b (c, r)) :
    σ'.pool = none ∨ ∃ p', σ'.pool = some p' ∧ p'.state[b]! = .spent := by
  have t : ¬ Event.Takes (c, r) := by cases c <;> cases r <;> first | exact u.elim | exact fun z => z.elim
  rcases step_pool s t with ⟨-, e, -⟩ | ⟨p, p', e, e', s⟩
  · exact .inl e
  refine .inr ⟨p', e', ?_⟩
  have mine {q} (h : q ∈ σ.pool) : q = p := Option.some.inj (Eq.trans (Eq.symm h) e)
  cases c <;> simp only [onPool] at s
  · cases r <;> exact u.elim
  · rcases r with _ | x
    · exact u.elim
    · obtain rfl : _ = b := u
      split_ifs at s <;> obtain ⟨a, rfl⟩ := Prod.mk.inj (Option.some.inj s)
      · exact set_spent _ _
      · cases a
  · cases r <;> exact u.elim
  · cases r <;> exact u.elim
  · rcases r with (_ | _ | _ | _ | _ | _) | x <;> try exact u.elim
    obtain ⟨q, hq, hb⟩ := u
    obtain rfl := mine hq
    rcases score_cases s with ⟨_, a, n, -⟩ | ⟨d, hd, _, _, _, -, ⟨_, -, rfl⟩ | ⟨_, -, a, -⟩⟩
    · exact absurd (Except.error.inj a).symm n
    · obtain rfl := Except.ok.inj (hd.symm.trans hb); exact set_spent _ _
    · cases a
  · rcases r with _ | x
    · obtain ⟨q, hq, hb⟩ := u
      obtain rfl := mine hq
      rcases prove_cases s with ⟨_, -, -, n⟩ | ⟨d, hd, _, _, _, _, _, -, -, _, _, _, _, -, ⟨_, -, rfl⟩ | ⟨_, a, -⟩⟩
      · exact absurd ⟨b, hb⟩ n
      · obtain rfl := Except.ok.inj (hd.symm.trans hb.1); exact set_spent _ _
      · cases a
    · exact u.elim
  · obtain ⟨q, hq, hb⟩ : ∃ q ∈ σ.pool, q.block _ = .ok b ∧ ∃ c, q.state[b]! = .proved c := by cases r <;> exact u
    obtain rfl := mine hq
    rcases answer_cases s with ⟨_, -, -, n⟩ | ⟨d, hd, _, -, rfl, -⟩
    · exact absurd ⟨b, hb⟩ n
    · obtain rfl := Except.ok.inj (hd.symm.trans hb.1); exact set_spent _ _
theorem spent_of (signs : Signs) : Spent := by
  intro _ g A Φ K P Γ h₀ s e h s' hs hg t b u
  obtain ⟨σ, a₁, a⟩ := (plays_goes signs P hs hg).split [e] h rfl
  obtain ⟨c, r⟩ := e
  rcases uses a₁.one u with n | ⟨p, hp, sp⟩
  · exact fun x hx i q => ((no_pool a t n).2 x hx).elim fun _ z => by rw [error_reply z] at q; cases q
  · obtain ⟨_, -, -, i⟩ := invariant a t hp (fun h p => p.state[b]! = .spent ∧ ∀ x ∈ h, ∀ i, x.reply ≠ some (i, b)) ⟨sp, nofun⟩
      fun h p c r p' ⟨sp, n⟩ s => by
        have more {e : Event} (z : ∀ i, e.reply ≠ some (i, b)) : ∀ x ∈ h ++ [e], ∀ i, x.reply ≠ some (i, b) :=
          fun x hx => (List.mem_append.1 hx).elim (n x) fun m => List.mem_singleton.1 m ▸ z
        obtain ⟨-, -, ⟨u, v⟩ | ⟨d, u, v⟩ | ⟨d, lt, x, u, v, w⟩⟩ := shape s
        · exact ⟨u ▸ sp, more fun i => by rw [v]; nofun⟩
        · refine ⟨?_, more fun i => by rw [v]; nofun⟩
          rw [u, get_set]; split_ifs
          · rfl
          · exact sp
        · have z : d ≠ b := by
            rintro rfl
            have := rank_le x
            rw [sp] at w; simp only [rank] at w this; omega
          exact ⟨by rw [u, get_set, if_neg fun y => z y.1]; exact sp, more fun i q => z (Prod.mk.inj (Option.some.inj (v.symm.trans q))).2⟩
    exact i

end Refine.GlazeJoined.Rules
