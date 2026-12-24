import Graupel.Adaptive.Keygen.Witness.NetMoves
/-! # The rounds of the engine, the falls and the pass along one run -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure May)
open Moulin.Engine (Crs Echo Got Steps Coins)
variable {T N : ℕ} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {s : Crs (Base N)} {g : Fixed N}
  {w : World N} {u : Later T N D F c} {r : ℕ → Seat N → Stop (Base N) (Option (Ends N))} {τ : ℕ → Coins (Base N)} {a : Seat N → Ends N}

variable (s) in
/-- The one run of party j stands at the stop y on the digest d, it has tagged, and its coins lead there through the replies xs. -/
structure Sits (w : World N) (j : Seat N) (d : Digest N) (y : Stop (Base N) (Option (Ends N))) (xs : List (Got (Base N))) : Prop where
  run : w.runs j = [landed d y]
  tag : ∀ e ∈ mark y, (j, e, d) ∈ w.tags
  tape : ∃ l, w.tape j = l.reverse ∧ Traced (code N s j) l xs y
theorem tags_grow (j i d y) : w.tags ⊆ (stepped w j i d y).tags := List.subset_append_right ..
theorem Sits.other {j k : Seat N} {d y xs} (h : Sits s w j d y xs) (ne : j ≠ k) (i d' y') : Sits s (stepped w k i d' y') j d y xs :=
  ⟨(update_of_ne ne ..).trans h.run, fun e m => tags_grow _ _ _ _ (h.tag e m),
    h.tape.imp fun _ q => ⟨(update_of_ne ne ..).trans q.1, q.2⟩⟩
theorem tag_stepped (j i d y) : ∀ e ∈ mark y.1, (j, e, d) ∈ (stepped w j i d y).tags := fun e m =>
  List.mem_append_left _ (List.mem_map.2 ⟨e, Option.mem_toList.2 m, by rw [landed_dg]⟩)
variable (s r) in
/-- The board z and the network w before the replies to message i, where the coordinator plays S and L has answered. -/
structure Placed (L S : Finset (Seat N)) (i : ℕ) (z : Board N) (w : World N) : Prop where
  len : z.d.length = i
  m : ∀ j, j ∈ L ∨ j ∈ S → z.m j = bodies (r i) j
  own : ∀ j ∈ S, z.own j = r i j
  sits : ∀ j ∈ L, j ∉ S → Sits s w j z.d (r i j) (z.past.map (· j))
  one : ∀ j, (w.runs j).length = 1
  fresh : w.passed = false

theorem may_starts (h : Course s r τ a) (room : 1 ≤ n) (none : down u = ∅) :
    May g ((starts T N D F).serve (served c n s) (⟨fun _ => [], [], fun _ => [], false⟩, u)) fun y =>
      y.2.2 = u ∧ Placed s r univ ∅ 0 y.1 y.2.1 := by
  refine may_serve (may_mono (may_each (I := fun k y => y.2 = u ∧ y.1.passed = false ∧ ∀ j : Seat N, k ≤ j.val → y.1.runs j = [] ∧ y.1.tape j = [])
    (P := fun j m y => m = said N (r 0 j) ∧ Sits s y.1 j [] (r 0 j) []) ?_ ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩) ?_)
  · rintro j ⟨w, _⟩ ⟨rfl, fresh, rest⟩
    obtain ⟨runs, tape⟩ := rest j le_rfl
    dsimp only at runs tape fresh rest
    obtain ⟨l, m⟩ := advance_of_hops (h.first j) (w.tape j)
    rw [move, serve_call, start_eq (by rw [none]; exact notMem_empty _) (by rw [runs]; exact room)]
    refine ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, ⟨rfl, fresh, fun k lt => ?_⟩, ⟨rfl, ?_, tag_stepped _ _ _ (_, l), ?_⟩, fun k _ ne q => ⟨q.1, ?_⟩⟩
    · have ne : k ≠ j := fun e => by subst e; omega
      exact ⟨((update_of_ne ne ..).trans (update_of_ne ne ..)).trans (rest k (by omega)).1, (update_of_ne ne ..).trans (rest k (by omega)).2⟩
    · simp [stepped, World.put, World.fresh, runs]
    · obtain ⟨l', e, q⟩ := resume_advance m
      exact ⟨l', (update_self ..).trans (e.trans (by rw [tape, List.append_nil])), q⟩
    · exact Sits.other (w := w.fresh j) ⟨(update_of_ne ne ..).trans q.2.run, q.2.tag, q.2.tape⟩ ne ..
  · rintro ⟨m, w, _⟩ ⟨⟨rfl, fresh, -⟩, all⟩
    exact ⟨rfl, rfl, fun j _ => congrArg (Option.getD · {}) (all j).1, nofun, fun j _ _ => (all j).2,
      fun j => by rw [(all j).2.run]; rfl, fresh⟩
theorem opens_opens {i e} (h : opens i = some e) : Opens e := by
  unfold opens at h; unfold Opens; split_ifs at h <;> cases h <;> simp
/-- The number of the message that carries an echo. -/
def place : Echo → ℕ | .one => 1 | .two => 17 | _ => 19
theorem place_opens {i e} (h : opens i = some e) : place e = i := by
  unfold opens at h; split_ifs at h <;> cases h <;> simp [place, *]
theorem filter_opens (i) : (opens i).filter Opens = opens i := by
  rcases e : opens i with _ | e'
  exacts [rfl, Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true (opens_opens e)⟩]
variable {L S : Finset (Seat N)} {i : ℕ} {z : Board N}
theorem may_round (h : Course s r τ a) (hi : i < 21) (toss : ∀ e d, g (.inr (e, d)) = τ (place e))
    (fell : ∀ j, Seat.party j ∈ down u ↔ j ∈ S) (ready : Placed s r univ S i z w) :
    May g ((round T N D F L S z i).serve (served c n s) (w, u)) fun y => y.2.2 = u ∧ Placed s r L S (i + 1) y.1 y.2.1 ∧ w.tags ⊆ y.2.1.tags := by
  have all : z.m = bodies (r i) := funext fun j => ready.m j (.inl (mem_univ j))
  have tagged {w' : World N} (sub : w.tags ⊆ w'.tags) : ∀ e ∈ opens i, w'.Tagged (down u) e z.d := fun e m j good => by
    obtain ⟨x, k, e1, e2, -⟩ := h.next i hi j
    exact sub ((ready.sits j (mem_univ j) (mt (fell j).2 good)).tag e (by rw [e1]; exact e2.trans m))
  let x := (opens i).map fun _ => τ i
  refine may_serve (may_mono (P := (· = (x, w, u))) ?_ ?_)
  · rcases e : opens i with _ | e'
    · simp only [x, e]; rfl
    · simp only [x, e, Option.elim_some, move, serve_call, coin_open (opens_opens e) (opened_of (tagged (List.Subset.refl _) e' e))]
      exact congrArg (fun y => (some y, w, u)) ((toss ..).trans (congrArg τ (place_opens e)))
  rintro _ rfl
  refine may_serve (may_mono (may_each (I := fun k y => y.2 = u ∧ y.1.passed = false ∧ w.tags ⊆ y.1.tags ∧ (∀ j, (y.1.runs j).length = 1) ∧
      ∀ j : Seat N, k ≤ j.val → y.1.runs j = w.runs j ∧ y.1.tape j = w.tape j)
    (P := fun j m y => (j ∈ L ∨ j ∈ S → m.1 = said N (r (i + 1) j)) ∧ (j ∈ S → m.2 = r (i + 1) j) ∧ (j ∈ L → j ∉ S →
      Sits s y.1 j (summed N z.m :: z.d) (r (i + 1) j) (z.past.map (· j) ++ [reply z.m x j]))) ?_
    ⟨rfl, ready.fresh, List.Subset.refl _, ready.one, fun _ _ => ⟨rfl, rfl⟩⟩) ?_)
  · rintro j ⟨w', _⟩ ⟨rfl, fresh, sub, one, rest⟩
    dsimp only at fresh sub one rest
    obtain ⟨m, k, e1, e2, go⟩ := h.next i hi j
    rw [← all] at go
    by_cases hS : j ∈ S
    · obtain ⟨l, q⟩ := advance_of_hops go []
      rw [if_pos hS, ready.own j hS, e1]
      exact ⟨_, q, ⟨rfl, fresh, sub, one, fun k lt => rest k (by omega)⟩, ⟨fun _ => rfl, fun _ => rfl, fun _ b => absurd hS b⟩, fun _ _ _ => id⟩
    rw [if_neg hS]
    by_cases hL : j ∈ L
    swap
    · rw [if_neg hL]
      exact ⟨⟨rfl, fresh, sub, one, fun k lt => rest k (by omega)⟩, ⟨fun b => (b.elim hL hS).elim, fun b => absurd b hS, fun b => absurd b hL⟩,
        fun _ _ _ => id⟩
    obtain ⟨run, -, l₀, tape, traced⟩ := ready.sits j (mem_univ j) hS
    obtain ⟨runs, tapes⟩ := rest j le_rfl
    obtain ⟨l, q⟩ := advance_of_hops go (w'.tape j)
    rw [if_pos hL, serve_map, move, serve_call]
    refine may_bind (may_reply (d := z.d) (e := m.echo) (k := k) (y := (r (i + 1) j, l)) (mt (fell j).1 hS) (by rw [runs, run, e1]; rfl)
      ⟨fun _ => ⟨rfl, fun b v e => by cases e; rw [one]; exact Nat.one_pos⟩, e2 ▸ tagged sub⟩ ?_ ⟨⟨rfl, fresh, List.Subset.trans sub (tags_grow _ _ _ _),
        fun b => ?_, fun b lt => ?_⟩, ⟨fun _ => rfl, fun b => absurd b hS, fun _ _ => ⟨?_, tag_stepped _ _ _ (_, l), ?_⟩⟩,
        fun b _ ne p => ⟨p.1, p.2.1, fun b₁ b₂ => (p.2.2 b₁ b₂).other ne ..⟩⟩)
    · have same : ((opens i).map fun e => τ (place e)) = x := Option.map_congr fun e m => congrArg τ (place_opens m)
      simp only [e2, filter_opens, toss, same]
      exact q
    · by_cases e : b = j
      · subst e; simp [stepped, World.put, one]
      · exact (congrArg List.length (update_of_ne e ..)).trans (one b)
    · have ne : b ≠ j := fun e => by subst e; omega
      exact ⟨(update_of_ne ne ..).trans (rest b (by omega)).1, (update_of_ne ne ..).trans (rest b (by omega)).2⟩
    · simp [stepped, World.put, runs, run]
    · obtain ⟨l', e, p⟩ := resume_advance q
      exact ⟨l₀ ++ l', (update_self ..).trans (e.trans (by rw [tapes, tape, List.reverse_append])), Traced.snoc (e1 ▸ traced) p⟩
  · rintro ⟨y, w', _⟩ ⟨⟨rfl, fresh, sub, one, -⟩, got⟩
    exact ⟨rfl, ⟨congrArg (· + 1) ready.len, fun j m => congrArg (Option.getD · {}) ((got j).1 m), fun j m => (got j).2.1 m,
      fun j m m' => by rw [List.map_append]; exact (got j).2.2 m m', one, fresh⟩, sub⟩
theorem may_rounds (h : Course s r τ a) (toss : ∀ e d, g (.inr (e, d)) = τ (place e)) (fell : ∀ j, Seat.party j ∈ down u ↔ j ∈ S) :
    ∀ k i z w, i + k ≤ 21 → Placed s r univ S i z w →
    May g (((List.range' i k).foldlM (round T N D F univ S) z).serve (served c n s) (w, u)) fun y =>
      y.2.2 = u ∧ Placed s r univ S (i + k) y.1 y.2.1 := by
  intro k
  induction k with
  | zero => exact fun _ _ _ _ ready => ⟨rfl, ready⟩
  | succ k ih =>
    intro i z w le ready
    rw [List.range'_succ, List.foldlM_cons]
    refine may_serve (may_mono (may_round h (by omega) toss fell ready) fun y q => ?_)
    obtain ⟨z', w', u'⟩ := y
    obtain rfl : u = u' := q.1.symm
    exact may_mono (ih (i + 1) z' w' (by omega) q.2.1) fun _ q => ⟨q.1, Nat.add_right_comm i 1 k ▸ q.2⟩

/-! ## The falls -/
/-- The later game after the parties of S have fallen, and nothing else has happened since the state u. -/
structure Fell (S : Finset (Seat N)) (u u' : Later T N D F c) : Prop where
  (coins : u'.1 = u.1) (run : u'.2.1 = u.2.1) (record : u'.2.2.2 = u.2.2.2)
  events : ∀ e, e ∈ u'.2.2.1.log.events ↔ ∃ j ∈ S, e = .corrupt (Seat.party j)
  short : u'.2.2.1.log.events.length ≤ #S
theorem Fell.down {u' : Later T N D F c} (h : Fell S u u') : down u' = S.image Seat.party := by
  ext i
  rw [mem_down, h.events, mem_image]
  exact exists_congr fun j => and_congr_right fun _ => ⟨fun e => (Event.corrupt.inj e).symm, fun e => congrArg _ e.symm⟩
theorem may_falls (most : N ≤ 128) (few : #S < T) (none : u.2.2.1.log.events = []) (ready : Placed s r univ ∅ i z w) :
    May g ((falls T N D F s S z).serve (served c n s) (w, u)) fun y => y.2.1 = w ∧ Fell S u y.2.2 ∧ Placed s r univ S i y.1.2 w ∧
      ∀ j ∈ S, y.1.1 j = u.2.1.given (Seat.party j) := by
  refine may_serve (may_mono (may_each (I := fun k y => y.1 = w ∧ Fell {j ∈ S | j.val < k} u y.2)
    (P := fun j m _ => j ∈ S → m = (u.2.1.given (Seat.party j), r i j)) ?_
    ⟨rfl, rfl, rfl, rfl, fun e => by simp [none], by simp [none]⟩) ?_)
  · rintro j ⟨_, u'⟩ ⟨rfl, f⟩
    by_cases hS : j ∈ S
    swap
    · rw [if_pos hS]
      refine ⟨⟨rfl, ?_⟩, fun b => absurd b hS, fun _ _ _ => id⟩
      convert f using 1
      exact filter_congr fun k m => by have : k.val ≠ j.val := fun e => hS (Fin.ext e ▸ m); omega
    have step : ({k ∈ S | k.val < j.val + 1} : Finset _) = insert j {k ∈ S | k.val < j.val} := by
      ext k
      simp only [mem_filter, mem_insert, Fin.ext_iff]
      exact ⟨fun b => (Nat.lt_succ_iff_lt_or_eq.1 b.2).elim (.inr ⟨b.1, ·⟩) .inl,
        fun b => b.elim (fun e => ⟨Fin.ext e ▸ hS, by omega⟩) fun b => ⟨b.1, by omega⟩⟩
    have out : j ∉ ({k ∈ S | k.val < j.val} : Finset _) := fun m => (mem_filter.1 m).2.false
    have card : #{k ∈ S | k.val < j.val} + 1 ≤ #S := by rw [← card_insert_of_notMem out, ← step]; exact card_filter_le ..
    have good : Seat.party j ∉ down u' := by rw [f.down, (party_inj most).mem_finset_image]; exact out
    obtain ⟨-, -, l, tape, traced⟩ := ready.sits j (mem_univ j) (notMem_empty j)
    rw [if_neg (not_not.2 hS)]
    refine may_serve ?_
    rw [move, serve_call, fall_eq most good (by rw [f.down]; exact (Nat.succ_le_succ card_image_le).trans_lt (card.trans_lt few))]
    refine may_serve ?_
    rw [move, serve_call, tape_eq, if_pos (by rw [down_fell]; exact mem_insert_self ..)]
    refine ⟨⟨rfl, f.coins, f.run, f.record, fun e => ?_, ?_⟩, fun _ => ?_, fun _ _ _ => id⟩
    · rw [step]
      simp only [mem_insert, exists_eq_or_imp, ← f.events]
      exact List.mem_cons
    · rw [step, card_insert_of_notMem out]; exact Nat.succ_le_succ f.short
    · rw [tape, List.reverse_reverse, traced.replay, ← f.run]; rfl
  · rintro ⟨y, _, u'⟩ ⟨⟨rfl, f⟩, got⟩
    rw [filter_true_of_mem fun j _ => j.2] at f
    exact ⟨rfl, f, ⟨ready.len, fun j _ => ready.m j (.inl (mem_univ j)), fun j m => congrArg Prod.snd (got j m),
      fun j m _ => ready.sits j m (notMem_empty j), ready.one, ready.fresh⟩, fun j m => congrArg Prod.fst (got j m)⟩

/-! ## The pass -/
theorem pass_eq (h : Course s r τ a) (fell : ∀ j, Seat.party j ∈ down u ↔ j ∈ S) (ready : Placed s r univ S 21 z w) :
    served c n s (.pass z.d) (w, u) = pure ((), { w with passed := true }, u.1,
      { u.2.1 with held := w.rows s z.d, round := fun _ => 22 }, u.2.2) :=
  if_pos ⟨by rw [ready.fresh]; nofun, fun j good => (ready.sits j (mem_univ j) (mt (fell j).2 good)).tag _ (by rw [h.last]; rfl)⟩
theorem rows_eq (most : N ≤ 128) (h : Course s r τ a) (ready : Placed s r univ S 21 z w) {j} (good : j ∉ S) :
    w.rows s z.d (Seat.party j) = rows N s j (.inl (some (a j))) := by
  rw [World.rows, party_val most, Moulin.Engine.nth, dif_pos j.2, (ready.sits j (mem_univ j) good).run, h.last,
    List.find?_cons_of_pos (by simp [landed])]
  rfl
end Graupel.Adaptive.Keygen.Net.Control
