import Graupel.Keygen.Whole.Witness.RelayCheck
import Graupel.Keygen.Whole.Witness.RelayRound
import Graupel.Keygen.Whole.Witness.RelayShares
import Graupel.Keygen.Whole.Witness.RelayValues
/-! # Key generation: a whole run of the coordinator, for fixed answers of the oracles -/
noncomputable section
namespace Graupel.Keygen.Whole.Relay
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind)
open _root_.Graupel.Keygen.Whole.Control
open Graupel.Release (Entry)
attribute [local irreducible] rowsUnderSk rowsUnderOk places group Group.read phi
variable {T N : ℕ} {C : Finset Party} {E : Evaluator} {F : Primitives E} {tests : Tests}
  {g : (z : Oracle ⊕ Stream) → Two Oracle.Ans Stream.Ans z} {ρ : Path} {edit : ℕ → View → Reply → Party → Reply}

/-- The oracles give the public values at the coins of the path. -/
structure Gives (g : (z : Oracle ⊕ Stream) → Two Oracle.Ans Stream.Ans z) (P : Public) : Prop where
  (a : g (.inl (.expandA P.table.ρ)) = P.A) (sk : g (.inl (.halvesSk P.table.seed)) = P.halves.1)
  (ok : g (.inl (.halvesOk P.table.seed)) = P.halves.2) (bits : g (.inr (.projection (P.coin 1))) = P.bits)
  (weights : g (.inr (.claims (P.coin 2))) = P.weights) (factors : g (.inr (.forms (P.coin 3))) = P.factors)
/-- What the coordinator changes along the path. -/
structure Edits (ρ : Path) (edit : ℕ → View → Reply → Party → Reply) : Prop where
  begin : ∀ v j, edit 22 v .begin j = .begin
  opened : ∀ v y j, edit 23 v (.opened y (ρ.d.coin 0) 0) j = .opened y (ρ.P.coin 0) 0
  sums : ∀ v y t j, edit 24 v (.sums y t 0) j = .sums y (t + ρ.δ) (ρ.e j)
  second : ∀ v j, edit 25 v (.coin (ρ.d.coin 1)) j = .coin (ρ.P.coin 1)
  lengths : ∀ v y a b j, edit 26 v (.lengths y a b) j = .lengths y a b
  third : ∀ v j, edit 27 v (.coin (ρ.d.coin 2)) j = .coin (ρ.P.coin 2)
  digits : ∀ v J j, edit 28 v (.digits J) j = .digits (ρ.sums v J)
  lists : ∀ v y j, edit 29 v (.lists (ρ.d.coin 3) y) j = .lists (ρ.P.coin 3) (ρ.lists v y)
  commits : ∀ v c j, edit 30 v (.commits c) j = .commits c
  store : ∀ v j, edit 31 v (.store 0 0) j = .store 0 0
theorem total_eq (fit : Fit T N C) {ι v} {m : Party → Message}
    (h : ∑ j, (m j).padded = ∑ j ∈ honest N C, (ρ.base N C).share T j v ι) : total C ι (v, m) = v.share ρ.d.whole (ρ.own T N C) 1 ι := by
  unfold total; dsimp only; rw [h]; exact Path.total_share fit v ι
theorem sum_if {M : Type} [AddCommMonoid M] (S : Finset Party) {a b : Party → M} {p : Prop} [Decidable p] (hp : p)
    (h : ∀ j, a j = if p ∧ j ∈ S then b j else 0) : ∑ j, a j = ∑ j ∈ S, b j := by
  simp only [h, hp, true_and, sum_ite_mem, univ_inter]
theorem points_eq (fit : Fit T N C) {m : Party → Message} {v} (h : ∀ j, Said T N C (ρ.base N C) 24 v j (m j)) {c} (hc : c ∈ C) :
    ∑ i, (m i).points c = ρ.point T N C c := by
  refine sum_if (p := True) _ trivial fun i => ((h i).points c).trans ?_
  by_cases u : i ∈ uploaders T N C
  · by_cases k : c ∈ follows T N i
    · rw [if_neg fun e => e.2.2.2 k, if_pos ⟨trivial, u⟩, Run.dealing, through_node k, if_pos hc]; rfl
    · rw [if_pos ⟨⟨rfl, u⟩, hc, fit.inside c hc, k⟩, if_pos ⟨trivial, u⟩]
  · rw [if_neg fun e => u e.1.2, if_neg fun e => u e.2]
theorem notes_plain {a : Run} {ι i x} (hι : ι ≠ 24) (h : ∀ s : Run, (s.note i x).named = s.named ∧ (s.note i x).extra = s.extra) :
    Notes a ι i x := fun s e => ⟨(h s).1.trans e, (h s).2.trans (if_neg hι).symm⟩

theorem moves_pure {v ι x v'} (h : v.take ι x = some (pure v')) : Moves g v ι x v' := ⟨_, h, Graupel.Control.sure_pure.2 rfl⟩
theorem sure_relay (fit : Fit T N C) (gives : Gives g ρ.P) (edits : Edits ρ edit) (c : Config (scheme F T N))
    (pass : ∀ ι, 22 ≤ ι → ι ≤ 31 → ∀ s, Mid T N C (ρ.base N C) ι (ρ.view T N C ι) s → ∀ j ∈ honest N C,
      tests s j (ρ.view T N C ι) (ρ.view T N C (ι + 1)) ι) :
    Sure g ((Control.relay T N C F edit).serve (answers T N C F tests ρ.d.whole) (false, Early.opening ρ.f ρ.x ρ.K, c, [])) fun y =>
      y.1 = ρ.v31 T N C ∧ y.2.2.1.stored.isSome ∧ y.2.2.2.1.log = { c.log with pub := (ρ.v31 T N C).table } ∧ y.2.2.2.2 = [] ∧
      ∀ j ∈ honest N C, y.2.2.1.round j = 32 ∧ (State.secrets (y.2.2.2.1.state j)).share = ρ.share T N C j := by
  unfold Control.relay
  refine sure_serve_bind.2 (show Sure g (Prog.serve _ _ (true, { Early.opening ρ.f ρ.x ρ.K with
    held := handed N C 0 ρ.d.whole, round := fun _ => 22 }, c, [])) _ from ?_)
  have e (ι v r r') (h : ∀ j, edit ι v r j = r' j) : edit ι v r = r' := funext h
  dsimp only
  rw [e _ _ _ _ (edits.begin _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (a := ρ.base N C) (v := .start) (v' := .start) (s := { Early.opening ρ.f ρ.x ρ.K with
    held := handed N C 0 ρ.d.whole, round := fun _ => 22 }) fit (by decide)
    ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd h (by decide)⟩, fun _ _ => ⟨rfl, rfl⟩⟩
    (fun _ => moves_pure rfl) (fun _ => notes_plain (by decide) fun _ => ⟨rfl, rfl⟩) (pass 22 le_rfl (by decide))) ?_)
  rintro _ ⟨s, m, rfl, ready, sum, -⟩
  dsimp only
  rw [total_eq fit sum, show View.start.share ρ.d.whole (ρ.own T N C) 1 23 = (ρ.came T N C, ρ.d.coin 0, 0, 0) from rfl]
  dsimp only
  rw [e _ _ _ _ (edits.opened _ _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (v' := ρ.v24 T N C) fit (by decide) ready (fun _ => ⟨_, rfl, ?_⟩)
    (fun i s h => ⟨(congrArg (update · i 0) h).trans (update_eq_self i _), rfl⟩) (pass 23 (by decide) (by decide))) ?_)
  · show _ = _
    rw [show g (.inl (.expandA ((ρ.P.coin 0).bytes 10))) = _ from gives.a, show g (.inl (.halvesSk ((ρ.P.coin 0).bytes 12))) = _ from gives.sk,
      show g (.inl (.halvesOk ((ρ.P.coin 0).bytes 12))) = _ from gives.ok]
    rfl
  rintro _ ⟨s, m₄, rfl, ready, -, said₄⟩
  dsimp only
  have rows := sum_if (uploaders T N C) rfl fun j => (said₄ j).rows
  rw [← Prod.fst_sum, ← Prod.snd_sum, rows, e _ _ _ _ (edits.sums _ _ _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (v' := ρ.v25 T N C) fit (by decide) ready (fun _ => moves_pure rfl)
    (fun i s h => ⟨h, rfl⟩) (pass 24 (by decide) (by decide))) ?_)
  rintro _ ⟨s, m, rfl, ready, sum, -⟩
  dsimp only
  rw [total_eq fit sum, show ((ρ.v25 T N C).share ρ.d.whole (ρ.own T N C) 1 25).2.1 = ρ.d.coin 1 from rfl, e _ _ _ _ (edits.second _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (v' := ρ.v26 T N C) fit (by decide) ready (fun _ => ⟨_, rfl, ?_⟩)
    (fun _ => notes_plain (by decide) fun _ => ⟨rfl, rfl⟩) (pass 25 (by decide) (by decide))) ?_)
  · show _ = _
    rw [gives.bits]; rfl
  rintro _ ⟨s, m, rfl, ready, sum, said⟩
  dsimp only
  rw [total_eq fit sum, sum_if (uploaders T N C) rfl fun j => (said j).shown, e _ _ _ _ (edits.lengths _ _ _ _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (v' := ρ.v27 T N C) fit (by decide) ready (fun _ => ⟨_, rfl, ?_⟩)
    (fun _ => notes_plain (by decide) fun _ => ⟨rfl, rfl⟩) (pass 26 (by decide) (by decide))) ?_)
  · show _ = _
    simp only [View.share, one_smul]; rfl
  rintro _ ⟨s, m, rfl, ready, sum, -⟩
  dsimp only
  rw [total_eq fit sum, show ((ρ.v27 T N C).share ρ.d.whole (ρ.own T N C) 1 27).2.1 = ρ.d.coin 2 from rfl, e _ _ _ _ (edits.third _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (v' := ρ.v28 T N C) fit (by decide) ready (fun _ => ⟨_, rfl, ?_⟩)
    (fun _ => notes_plain (by decide) fun _ => ⟨rfl, rfl⟩) (pass 27 (by decide) (by decide))) ?_)
  · show _ = _
    rw [gives.weights]; rfl
  rintro _ ⟨s, m, rfl, ready, sum, -⟩
  dsimp only
  rw [total_eq fit sum, e _ _ _ _ (edits.digits _ _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (v' := ρ.v29 T N C) fit (by decide) ready (fun _ => ⟨_, rfl, ?_⟩)
    (fun _ => notes_plain (by decide) fun _ => ⟨rfl, rfl⟩) (pass 28 (by decide) (by decide))) ?_)
  · show _ = _
    simp only [View.share, one_smul]; rfl
  rintro _ ⟨s, m, rfl, ready, sum, said⟩
  dsimp only
  have lists : (fun j => if j ∈ C then (ρ.v29 T N C).list (∑ i, (m₄ i).points j) else (m j).list) = ρ.listed T N C := by
    funext j
    unfold Path.listed
    dsimp only
    by_cases u : j ∈ C
    · rw [if_pos u, if_pos u, points_eq fit said₄ u]
    · rw [if_neg u, if_neg u, (said j).list]
      exact if_congr (by simp only [mem_honest, u, true_and, not_false_iff, and_true]) rfl rfl
  rw [total_eq fit sum, show ((ρ.v29 T N C).share ρ.d.whole (ρ.own T N C) 1 29).2.1 = ρ.d.coin 3 from rfl, lists,
    e _ _ _ _ (edits.lists _ _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (v' := ρ.v30 T N C) fit (by decide) ready (fun _ => ⟨_, rfl, ?_⟩)
    (fun _ => notes_plain (by decide) fun _ => ⟨rfl, rfl⟩) (pass 29 (by decide) (by decide))) ?_)
  · show _ = _
    rw [gives.factors]; rfl
  rintro _ ⟨s, m, rfl, ready, -, -⟩
  dsimp only
  rw [e _ _ _ _ (edits.commits _ _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (v' := ρ.v31 T N C) fit (by decide) ready (fun _ => moves_pure rfl)
    (fun _ => notes_plain (by decide) fun _ => ⟨rfl, rfl⟩) (pass 30 (by decide) (by decide))) ?_)
  rintro _ ⟨s, m, rfl, ready, -, -⟩
  dsimp only
  rw [e _ _ _ _ (edits.store _)]
  exact sure_serve_bind.2 ((sure_store fit ready (pass 31 (by decide) le_rfl)).mono fun _ h => h)

/-- The parties' own tests pass in each round, but for the three that a control may cut. -/
theorem passes (sizes : ρ.Sizes T N C) (k4 : (ρ.v29 T N C).K4 T) {ι} {s : Run}
    (mid : Mid T N C (ρ.base N C) ι (ρ.view T N C ι) s) {j} (hj : j ∈ honest N C) (low : 22 ≤ ι) (high : ι ≤ 31)
    (bits : ι = 23 → ρ.d.made.bit = 1)
    (lists : ι = 29 → (ρ.v30 T N C).lists j = (ρ.v29 T N C).list (ρ.point T N C j + ρ.e j) ∧ (ρ.v30 T N C).K5 T N)
    (check : ι = 31 → ∑ j ∈ honest N C, (ρ.v31 T N C).check ((ρ.base N C).held j) = 0) :
    s.Passes T N C (fun _ => True) j (ρ.view T N C ι) (ρ.view T N C (ι + 1)) ι := by
  interval_cases ι
  · trivial
  · intro b
    show ρ.d.made.bit b - (ρ.own T N C (.bit b) : ℤ) = 1
    rw [bits rfl, Path.own, Finset.sum_apply, sum_eq_zero (f := fun i => (ρ.f i).own (.bit b)) fun _ _ => rfl, Int.cast_zero, sub_zero]; rfl
  · trivial
  · exact fun h => mid.draws ▸ sizes.2.1 j (mem_uploaders.2 ⟨hj, h⟩)
  · exact Path.lengths sizes
  · trivial
  · exact ⟨mid.echo (by decide), k4⟩
  · exact ⟨(lists rfl).1.trans (congrArg _ (mid.toLike.points (mid.extra (by decide) j hj)).symm), (lists rfl).2⟩
  · exact mid.echo (by decide)
  · refine ⟨mid.echo (by decide), ?_⟩
    have := congrArg (·.2.2.2) (mid.pads (by decide))
    simp only [Prod.snd_sum] at this
    rw [this]
    exact (congrArg₂ (· + ·) (check rfl) (sum_eq_zero fun _ _ => rfl)).trans (add_zero _)
end Graupel.Keygen.Whole.Relay
