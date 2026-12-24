import KeyMoves.Proof.BlameBase

/-! # No good place stores a sharing while the runs of all good new roles are alive -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {X : Type} {D : Design T} {C : Picks T} {A : Cheats T X} {z : Move T} {y : Talk T} {e₁ e₂ e₃ : ℝ} {q q' : ℕ}
  {t : Pos T → Val T} {s s' : State T} {p n : ℕ} {r : Run T} {j : Role}
variable {k : ℕ → T.V} {tr : List (State T)} {x : Act T} {K : Com T} {G : Finset ℕ} {sh : Sheet T}

theorem Did.storedBy (d : Did D C k s x s') {e} (h : e ∈ s'.past.stored) : e ∈ s.past.stored ∨ (∃ g v, (s.place e.1).firsts e.2.2.2.1 = some (g, v)) ∨
    ∃ sh, e.2.2.2.1 = D.H (.sheet sh) ∧ ((∃ n r, (s.place e.1).runs n = some r ∧ r.step = 7 ∧ r.me = ⟨true, e.2.2.1⟩ ∧ sh.rid = r.rid ∧ (s'.place e.1).runs n = none) ∨
      ∃ X g, e.2.1.f + 1 ≤ #X ∧ ∀ j ∈ X, (e.2.1, j, e.2.2.2.1, g) ∈ (s.place e.1).claims) := by
  cases d <;> first | exact .inl h | (rcases List.mem_cons.1 h with rfl | h <;> first | exact .inl h | refine .inr ?_)
  case genesisFirst first => exact .inl ⟨_, _, first⟩
  case store live step _ _ me _ _ _ sheet _ => exact .inr ⟨_, rfl, .inl ⟨_, _, live.run, step, by rw [← me], by rw [sheet], by simp [State.withRow]⟩⟩
  case mend many claims _ _ _ => exact .inr ⟨_, rfl, .inr ⟨_, _, many, claims⟩⟩
theorem Trace.unstored (hH : Injective D.H) (h : Trace D C k (s :: tr)) (many : K.N - K.f ≤ #G) (alive : ∀ j ∈ G, (s.place (K.owner j)).seat = some (K, j) ∧
    ∃ n r, (s.place (K.owner j)).runs n = some r ∧ r.me = ⟨true, j⟩ ∧ r.rid = sh.rid ∧ 2 ≤ r.step) {j} (hj : j ∈ G) :
    (s.place (K.owner j)).rows.lookup (D.H (.sheet sh)) = none := by
  have ok {j} (hj : j ∈ G) := h.seat_ok (.head _) (alive j hj).1
  have := h.all (P := fun s => ∀ j ∈ G, ∀ g, (K.owner j, K, j, D.H (.sheet sh), g) ∉ s.past.stored) nofun (fun s₀ pre x s₁ sub h₀ d ih j hj g e => ?_) (.head _)
  · refine Option.eq_none_iff_forall_ne_some.2 fun y e => ?_
    obtain ⟨K', j', G', a, -, b, -⟩ := h.rows_stored hH (.head _) (mem_of_lookup e)
    cases (alive j hj).1.symm.trans a
    exact this j hj _ b
  have i : StepIn D C k (s :: tr) s₀ x s₁ pre := ⟨sub, h.suffix sub (by simp), d⟩
  obtain e | ⟨_, _, e⟩ | ⟨sh', name, ⟨n, r, run, step, me, rid, gone⟩ | ⟨X, g', size, claims⟩⟩ := d.storedBy e
  · exact ih j hj g e
  · obtain ⟨_, _, -, _, -, e, -⟩ := h₀.first_point hH (.head _) e; cases hH e
  · cases hH name
    obtain ⟨-, n', r', run', me', rid', two⟩ := alive j hj
    obtain ⟨-, rfl⟩ := (h.same_rid hH ⟨s₀, i.old, run⟩ (.head run') (by omega) two (rid.symm.trans rid'.symm)).2.2.2 (me.trans me'.symm)
    cases run'.symm.trans (i.ended h run gone)
  · have all : X ⊆ K.all := fun l hl => (h₀.claim_true hH (.head _) (claims l hl)).1
    obtain ⟨l, hl⟩ : (X ∩ G).Nonempty := card_pos.1 (by
      have := card_le_card (union_subset all fun j hj => Com.mem_all_of_line (ok hj).2.1); have := card_union_add_card_inter X G; have := K.card_all
      have := (ok hj).2.2.2.1.2.2.1; dsimp only at size; omega)
    obtain ⟨a, b⟩ := mem_inter.1 hl
    obtain ⟨q, line, e⟩ := (h₀.claim_true hH (.head _) (claims l a)).2 (by simp [Com.bad, (ok b).2.1, (ok b).1])
    cases (ok b).2.1.symm.trans line
    exact ih l b _ e

end KeyMoves
