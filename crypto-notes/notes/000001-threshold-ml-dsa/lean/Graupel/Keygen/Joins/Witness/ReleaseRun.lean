import Graupel.Keygen.Joins.Witness.EngineClaims
/-! # Over ideal channels: all that an honest run stores -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins.Relay
open Classical Finset Function Common _root_.Graupel.Keygen.Joins Whole.Relay _root_.Graupel.Keygen.Whole.Order
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind)
open _root_.Graupel.Keygen.Whole.Joins.Control (Player asks deliver under)
open Whole.Control (Tests)
attribute [local irreducible] rowsUnderSk rowsUnderOk places group Group.read phi
variable {T N : ℕ} {C : Finset Party} {D α : Type} {F : After D α} {d : D} {tests : Tests} {w : Held}
  {g : (z : Oracle ⊕ Stream) → Two Oracle.Ans Stream.Ans z}

variable {s a : Run} {v : View} {b : Bool}
variable (T N C) in
/-- Each honest party below k has stored, and each store has the table t, the record f, the party's share in X, the handle and the keys that
y names, and the keys K of honest pairs. -/
def Full (t : Table) (f : Formed) (X : Party → RQ) (y : Digest × (Party × Party → Key)) (K : Party × Party → Key) (k : ℕ)
    (l : List (Stored D)) : Prop :=
  (∀ z ∈ l, z.formed = f ∧ ∃ i ∈ honest N C, z.secrets =
    inside N ⟨i, T, N, t, y.1, X i, fun j => if j ∈ C then y.2 (min i j, max i j) else K (min i j, max i j)⟩) ∧
    ∀ j ∈ honest N C, j.val < k → ∃ y ∈ l, y.secrets.id = j
/-- All honest parties take the last reply and store. -/
theorem sure_stores (fit : Whole.Relay.Fit T N C) (hs : Ready T N C a 31 v s) (pass : ∀ s, Mid T N C a 31 v s → ∀ j ∈ honest N C, tests s j v v 31)
    {f o} : Sure g ((deliver F d 31 v fun _ => .store 0 0).serve (answers T N C F tests w) (b, s, f, o, F.init)) fun y =>
      y.1.1 = v ∧ y.2.2.1.stored.isSome ∧ ∃ l, y.2.2.2.2.2 = l.foldr F.store F.init ∧ Full T N C v.table f (formed T N C a v) (s.stored.getD (0, 0)) a.keys 128 l := by
  generalize e₀ : s.stored.getD (0, 0) = y₀
  let I (k : ℕ) (u : State F) : Prop := Mid T N C a 31 v u.2.1 ∧ (u.2.2.1 = f ∧ u.2.1.stored.getD (0, 0) = y₀) ∧
    (∃ l, u.2.2.2.2 = l.foldr F.store F.init ∧ Full T N C v.table f (formed T N C a v) y₀ a.keys k l) ∧
    ∀ j ∈ honest N C, if j.val < k then u.2.1.stored.isSome = true else u.2.1.round j = 31 ∧ u.2.1.view j = v
  have moves : Whole.Relay.Moves g v 31 (.store 0 0) v := ⟨_, rfl, rfl⟩
  refine sure_serve_bind.2 ((sure_each (I := I) (P := fun _ _ _ => True) ?_ (s := (b, s, f, o, F.init))
    ⟨hs.toMid, ⟨rfl, e₀⟩, ⟨[], rfl, nofun, fun _ _ => nofun⟩, fun j m => (if_neg (Nat.not_lt_zero _)).mpr (hs.wait j m)⟩).mono ?_)
  · rintro i ⟨b, s, _, o, _⟩ ⟨mid, ⟨rfl, e₀⟩, ⟨l, rfl, la, lb⟩, now⟩
    rw [serve_call]
    have less {j : Party} (e : j ≠ i) : j.val < i.val + 1 ↔ j.val < i.val := by have := Fin.val_ne_of_ne e; omega
    by_cases hi : i ∈ honest N C
    swap
    · have e (j) (m : j ∈ honest N C) := less (j := j) fun e => hi (e ▸ m)
      exact sure_other hi ⟨⟨mid, ⟨rfl, e₀⟩, ⟨l, rfl, la, fun j m u => lb j m ((e j m).1 u)⟩, fun j m => by simpa only [e j m] using now j m⟩,
        trivial, fun _ _ _ => id⟩
    have me := now i hi
    rw [if_neg (lt_irrefl _)] at me
    refine sure_step hi me.1 me.2 moves (pass s mid i hi) (fun e => absurd rfl e) fun _ =>
      ⟨⟨⟨⟨mid.draws, mid.streams, mid.keys, mid.held, mid.named⟩, mid.echo, mid.pads, mid.extra⟩, ⟨rfl, e₀⟩,
        ⟨_ :: l, rfl, List.forall_mem_cons.2 ⟨⟨rfl, i, hi, ?_⟩, la⟩, fun j m u => ?_⟩, fun j m => ?_⟩, trivial, fun _ _ _ => id⟩
    · rw [formed, ← mid.points (mid.extra (by omega) i hi), ← mid.keys, ← show s.stored.getD (0, 0) = y₀ from e₀]
      unfold Run.secrets
      rfl
    · by_cases e : j = i
      · exact ⟨_, List.mem_cons_self, e.symm⟩
      · exact (lb j m ((less e).1 u)).imp fun _ v => ⟨List.mem_cons_of_mem _ v.1, v.2⟩
    · by_cases e : j = i
      · rw [e, if_pos (Nat.lt_succ_self _)]; rfl
      · have was := now j m
        simp only [less e, Run.view, update_of_ne e, note_round, note_sent] at was ⊢
        split_ifs at was ⊢
        exacts [rfl, was]
  rintro ⟨m, u⟩ ⟨⟨-, -, rest, now⟩, -⟩
  exact sure_view moves _ _ ⟨rfl, (if_pos (lead N C).isLt).mp (now _ fit.lead_mem), rest⟩

/-! ## The whole run -/
variable {ρ : Path} {edit : ℕ → View → Reply → Party → Reply}
theorem sure_relays (fit : Whole.Relay.Fit T N C) (gives : Gives g ρ.P) (edits : Edits ρ edit)
    (pass : ∀ ι, 22 ≤ ι → ι ≤ 31 → ∀ s, Mid T N C (ρ.base N C) ι (ρ.view T N C ι) s → ∀ j ∈ honest N C,
      tests s j (ρ.view T N C ι) (ρ.view T N C (ι + 1)) ι) :
    Sure g ((Control.relay C F d edit).serve (answers T N C F tests ρ.d.whole) (false, Early.opening ρ.f ρ.x ρ.K, firstRest F)) fun y =>
      y.1 = ρ.v31 T N C ∧ y.2.2.1.stored.isSome ∧ ∃ l f y₀, y.2.2.2.2.2 = l.foldr F.store F.init ∧
        Full T N C (ρ.v31 T N C).table f (ρ.share T N C) y₀ ρ.K 128 l ∧ ∀ j ∈ honest N C, f j = some (ρ.share T N C j) := by
  unfold Control.relay
  refine sure_serve_bind.2 (show Sure g (Prog.serve _ _ (true, { Early.opening ρ.f ρ.x ρ.K with
    held := handed N C 0 ρ.d.whole, round := fun _ => 22 }, firstRest F)) _ from ?_)
  have e (ι v r r') (h : ∀ j, edit ι v r j = r' j) : edit ι v r = r' := funext h
  dsimp only
  rw [e _ _ _ _ (edits.begin _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (a := ρ.base N C) (v := .start) (v' := .start) (s := { Early.opening ρ.f ρ.x ρ.K with
    held := handed N C 0 ρ.d.whole, round := fun _ => 22 }) fit (by decide)
    ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd h (by decide)⟩, fun _ _ => ⟨rfl, rfl⟩⟩
    (fun _ => moves_pure rfl) (fun _ => notes_plain (by decide) fun _ => ⟨rfl, rfl⟩) (pass 22 le_rfl (by decide))) ?_)
  rintro _ ⟨s, m, _, rfl, ready, sum, -⟩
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
  rintro _ ⟨s, m₄, _, rfl, ready, -, said₄, -⟩
  dsimp only
  have rows := sum_if (uploaders T N C) rfl fun j => (said₄ j).rows
  rw [← Prod.fst_sum, ← Prod.snd_sum, rows, e _ _ _ _ (edits.sums _ _ _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (v' := ρ.v25 T N C) fit (by decide) ready (fun _ => moves_pure rfl)
    (fun i s h => ⟨h, rfl⟩) (pass 24 (by decide) (by decide))) ?_)
  rintro _ ⟨s, m, _, rfl, ready, sum, -⟩
  dsimp only
  rw [total_eq fit sum, show ((ρ.v25 T N C).share ρ.d.whole (ρ.own T N C) 1 25).2.1 = ρ.d.coin 1 from rfl, e _ _ _ _ (edits.second _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (v' := ρ.v26 T N C) fit (by decide) ready (fun _ => ⟨_, rfl, ?_⟩)
    (fun _ => notes_plain (by decide) fun _ => ⟨rfl, rfl⟩) (pass 25 (by decide) (by decide))) ?_)
  · show _ = _
    rw [gives.bits]; rfl
  rintro _ ⟨s, m, _, rfl, ready, sum, said, -⟩
  dsimp only
  rw [total_eq fit sum, sum_if (uploaders T N C) rfl fun j => (said j).shown, e _ _ _ _ (edits.lengths _ _ _ _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (v' := ρ.v27 T N C) fit (by decide) ready (fun _ => ⟨_, rfl, ?_⟩)
    (fun _ => notes_plain (by decide) fun _ => ⟨rfl, rfl⟩) (pass 26 (by decide) (by decide))) ?_)
  · show _ = _
    simp only [View.share, one_smul]; rfl
  rintro _ ⟨s, m, _, rfl, ready, sum, -⟩
  dsimp only
  rw [total_eq fit sum, show ((ρ.v27 T N C).share ρ.d.whole (ρ.own T N C) 1 27).2.1 = ρ.d.coin 2 from rfl, e _ _ _ _ (edits.third _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (v' := ρ.v28 T N C) fit (by decide) ready (fun _ => ⟨_, rfl, ?_⟩)
    (fun _ => notes_plain (by decide) fun _ => ⟨rfl, rfl⟩) (pass 27 (by decide) (by decide))) ?_)
  · show _ = _
    rw [gives.weights]; rfl
  rintro _ ⟨s, m, _, rfl, ready, sum, -⟩
  dsimp only
  rw [total_eq fit sum, e _ _ _ _ (edits.digits _ _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (v' := ρ.v29 T N C) fit (by decide) ready (fun _ => ⟨_, rfl, ?_⟩)
    (fun _ => notes_plain (by decide) fun _ => ⟨rfl, rfl⟩) (pass 28 (by decide) (by decide))) ?_)
  · show _ = _
    simp only [View.share, one_smul]; rfl
  rintro _ ⟨s, m, f, rfl, ready, sum, said, rec⟩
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
  rintro _ ⟨s, m, f', rfl, ready, -, -, rec'⟩
  dsimp only
  rw [e _ _ _ _ (edits.commits _ _)]
  refine sure_serve_bind.2 (Sure.mono (sure_round (v' := ρ.v31 T N C) fit (by decide) ready (fun _ => moves_pure rfl)
    (fun _ => notes_plain (by decide) fun _ => ⟨rfl, rfl⟩) (pass 30 (by decide) (by decide))) ?_)
  rintro _ ⟨s, m, f'', rfl, ready, -, -, rec''⟩
  dsimp only
  rw [e _ _ _ _ (edits.store _)]
  exact sure_serve_bind.2 ((sure_stores fit ready (pass 31 (by decide) le_rfl)).mono fun _ ⟨a, b, l, c, e⟩ =>
    ⟨a, b, l, f'', _, c, e, fun j m => (rec'' j m).trans ((rec' j m).trans (rec j m))⟩)
end Graupel.Keygen.Whole.Joins.Relay
