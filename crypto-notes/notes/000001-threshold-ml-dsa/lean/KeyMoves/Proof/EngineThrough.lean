import KeyMoves.Proof.EngineLaidAsks

/-! # The gates let holders through -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Finset Function Classical

theorem gatesOpen : GatesOpen := fun T D C g π k most ε ok s w j st κ x h named gone seat gen setup adm xK xk xL held real' => by
  obtain ⟨G, gen⟩ := Option.isSome_iff_exists.1 gen
  have act {a : Act T} (ha : a.handed κ = κ) (e : Leaves (fun r => ∃ o, r = some (o, st)) (step D C κ a st).run) :
      Leaves (fun r => r.1.isSome ∧ r.2 = (st, κ)) ((π.act a).serve h (st, κ)) := by
    rw [Plan.act, serve_call, real', keyed_eq, ha]
    refine leaves_fmap (L := fun r => r.1.isSome ∧ r.2 = st) (leaves_fmap e ?_) fun r e => ⟨e.1, by rw [e.2, ite_self]⟩
    rintro _ ⟨o, rfl⟩; exact ⟨rfl, rfl⟩
  have all (a : Finset ℕ → (π.at' w).G.Sets → Act T) (ha : ∀ U, j ∉ U.1 → Leaves (fun r => r.1.isSome ∧ r.2 = (st, κ)) ((π.act (a ((π.at' w).lines U) U)).serve h (st, κ))) :
      Leaves (fun r => r.1.isSome ∧ r.2 = (st, κ)) ((π.all w j a).serve h (st, κ)) := by
    unfold Plan.all
    have m (U) (hU : U ∈ (π.at' w).without j) : j ∉ U.1 := ((π.at' w).mem_without j U).1 hU
    generalize (π.at' w).without j = l at m
    generalize (fun _ => [] : (π.at' w).G.Sets → List (Val T)) = f
    induction l generalizing f with
    | nil => exact ⟨rfl, rfl⟩
    | cons U l ih =>
      rw [List.foldlM_cons, serve_seq, serve_map]
      refine leaves_seq (leaves_fmap (L' := fun r => (∃ f', r.1 = some f') ∧ r.2 = (st, κ)) (ha U (m U (.head _))) ?_) ?_
      · rintro ⟨_ | y, _⟩ ⟨a, rfl⟩
        · cases a
        · exact ⟨⟨_, rfl⟩, rfl⟩
      · rintro ⟨_, _⟩ ⟨⟨f', rfl⟩, rfl⟩
        exact ih (fun U hU => m U (.tail _ hU)) f'
  have sm {α : Type} (a : α) : (some? (some a) : Code T α) = pure a := rfl
  have seat' : st.seat D (π.place w j) = pure (w.1.K, j.val + 1) := by simp [State.seat, named, gone, seat, guard]; rfl
  have member : st.member D (π.place w j) = pure (w.1.K, j.val + 1, G) := by simp only [State.member, seat', pure_bind, gen]; rfl
  have seed (U) (hU : j ∉ U.1) : st.seed D (π.place w j) (w.1.su D) ((π.at' w).lines U) = pure (x, D.forest x.K x.kind x.L) := by
    have : (π.at' w).lines U ∈ (D.forest x.K x.kind x.L).family ∧ j.val + 1 ∉ (π.at' w).lines U := by
      rw [xK, xk, xL, Plan.mem_lines]; exact ⟨(ok.family w _).2 ⟨U, rfl⟩, hU⟩
    have a : st.admitted D (π.place w j) (w.1.su D) = pure (x, j.val + 1, D.forest x.K x.kind x.L) := by
      simp only [State.admitted, seat', pure_bind, setup, sm, adm, guard, if_true]
    simp only [State.seed, a, pure_bind, guard, this, not_false_eq_true, and_self, if_true]
  rw [Plan.load, serve_seq]
  refine leaves_seq (all _ fun U hU => act rfl ?_) ?_
  · simp only [step, seed U hU, pure_bind, Readable, guard, if_true]; exact fun _ => ⟨_, rfl⟩
  rintro ⟨_ | f, _⟩ ⟨a, rfl⟩
  · cases a
  simp only [Option.isNone_some, Bool.false_eq_true, if_false]
  split
  · rename_i e
    rw [if_pos e] at held
    obtain ⟨row, a⟩ := Option.isSome_iff_exists.1 held.1
    obtain ⟨n, b⟩ := Option.isSome_iff_exists.1 held.2
    rw [serve_map]
    refine leaves_fmap (act rfl (by simp only [step, member, pure_bind, a]; exact ⟨_, rfl⟩)) ?_
    rintro ⟨_ | y, _⟩ ⟨c, rfl⟩
    · cases c
    · exact ⟨by simp [b], rfl⟩
  · rename_i e
    rw [if_neg e] at held
    obtain ⟨u, a, b⟩ := held
    rw [serve_map]
    refine leaves_fmap (all _ fun U hU => act rfl ?_) fun r c => ⟨by simpa using c.1, c.2⟩
    simp only [step, pure_bind, Option.mem_def.1 a, sm, b, seed U hU]; exact fun _ => ⟨_, rfl⟩

end KeyMoves.OnEngine
