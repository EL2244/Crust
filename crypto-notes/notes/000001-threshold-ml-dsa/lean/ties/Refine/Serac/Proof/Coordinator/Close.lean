import Refine.Serac.Proof.Coordinator.Lists
/-! # Closing attempts -/
noncomputable section
namespace Refine.Serac.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open serac.coordinator (Coordinator Want)
open serac.profile (Profile)
open Refine.NunatakCores (Ident Stand out Due head Sizes tagSums Serves byPlace)
open Refine.NunatakCores.Proof.Coord (cout_length cout_mem cout_map cswap_spec Shorter head_length le_cast le_mod2 array_iff empties_spec)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)

theorem _root_.Refine.Serac.FitCoordinator.noCurrent {c : Coordinator} (h : FitCoordinator c) : FitCoordinator { c with current := none } :=
  { h with current := by simp }
theorem _root_.Refine.Serac.FitCoordinator.noAhead {c : Coordinator} (h : FitCoordinator c) : FitCoordinator { c with ahead := none } :=
  { h with ahead := by simp }
theorem _root_.Refine.Serac.FitCoordinator.counted {c : Coordinator} (h : FitCoordinator c) (k) : FitCoordinator { c with counts := k } :=
  { h with }

/-- close changes the items and the list of attempts to close alone. -/
@[step] theorem close_spec (c : Coordinator) (x : coordinator.Live) (hc : FitCoordinator c) (h : c.closing.val.length < Usize.max) :
    Coordinator.close c x ⦃ c' => Becomes c c' ((board c).close (live x)) ∧ c'.closing.val.length = c.closing.val.length + 1 ∧
      c' = { c with items := c'.items, closing := c'.closing } ⦄ := by
  unfold Coordinator.close
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step as ⟨s, hs, hr⟩
  step as ⟨v, hv⟩
  refine ⟨⟨same_refl c, { hc with items := red_of hr hc.items }, ?_⟩, by simp [hv]⟩
  simp only [board, Board.close, live, due, hv, List.map_append, List.map_cons, List.map_nil]
  congr 1
@[step] theorem gone_spec (l : Slice coordinator.Known) (xs : Slice order.Name) (list : Names)
    (h : list.val.length + xs.val.length < Usize.max) : coordinator.gone l xs list ⦃ r =>
      r.val.map nameId = list.val.map nameId ++ (xs.val.map nameId).filter (fun x => placeOf (l.val.map known) x = none) ∧
      list.val.length ≤ r.val.length ∧ r.val.length ≤ list.val.length + xs.val.length ⦄ := by
  unfold coordinator.gone coordinator.gone_loop
  refine index_loop _ (fun k (r : Names) => r.val.map nameId = list.val.map nameId ++
    ((xs.val.map nameId).take k).filter (fun x => placeOf (l.val.map known) x = none) ∧
    list.val.length ≤ r.val.length ∧ r.val.length ≤ list.val.length + k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2, h3⟩
    have hi : i.val < xs.val.length := by simpa using hi
    simp only [coordinator.gone_loop.body, e, bind_tc_ok]
    step as ⟨n, hn⟩
    step as ⟨o, ho, _⟩
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.filter_append, ← List.append_assoc, ← h1, List.getElem_map, ← hn]
    rcases o with _ | j
    · simp only [Option.isNone_none, if_true]
      step as ⟨n', hn'⟩
      step as ⟨r', hr⟩
      exact ⟨_, rfl, by simp [hr, hn', ← hn, ← ho], by simp [hr]; omega, by simp [hr]; omega⟩
    · simp only [Option.isNone_some, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 ⟨_, rfl, by simp [← ho], h2, by omega⟩
  · rintro it it' r e ⟨h1, h2, h3⟩
    simp only [coordinator.gone_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp)], h2, by simpa using h3⟩
theorem names_le {c : Coordinator} (hc : FitCoordinator c) {x : coordinator.Live} (h : FitDue c.group.profile (due x.of)) : x.of.names.val.length ≤ 4 := by
  have := hc.group.row.stages
  have : x.of.names.val.length = 1 + stages c.group.profile := by simpa [due] using h.1
  omega
theorem cut_live_spec (c : Coordinator) (x : coordinator.Live) (hc : FitCoordinator c) (hx : x.of.names.val.length ≤ 4)
    (h : c.closing.val.length < Usize.max) (hd : c.dropped.val.length ≤ 2 ^ 31) :
    Coordinator.cut c x ⦃ c' => Becomes c c' ((board c).cut (live x)) ∧ c'.closing.val.length = c.closing.val.length + 1 ⦄ := by
  have big := usize_big
  unfold Coordinator.cut
  step with gone_spec c.items.deref x.of.names.deref c.dropped (by simp; omega) as ⟨v, e, l, _⟩
  have fit : FitCoordinator { c with dropped := v } := { hc with asked := ⟨hc.asked.1, hc.asked.2.trans l⟩ }
  refine spec_mono (close_spec _ x fit h) fun d ⟨⟨a, b, k⟩, n, _⟩ => ⟨⟨a, b, ?_⟩, n⟩
  rw [k, Board.cut]
  simp only [deref_val] at e
  simp only [board, e, live, due]
  congr
theorem retell_spec (c : Coordinator) (hc : FitCoordinator c) (h : c.closing.val.length + c.told.val.length < Usize.max)
    (hd : c.dropped.val.length < 2 ^ 31) : Coordinator.retell c ⦃ c' => Becomes c c' (board c).retell ∧
      c'.closing.val.length = c.closing.val.length + c.told.val.length ∧ c'.dropped.val.length ≤ c.dropped.val.length + 1 ⦄ := by
  have big := usize_big
  unfold Coordinator.retell
  simp only [core.option.Option.take]
  refine spec_bind (Pₘ := fun w : Names => w.val = c.dropped.val ++ c.named.toList) ?_ fun w ew => ?_
  · rcases c.named with _ | κ
    · simp
    · step as ⟨w, hw⟩
      simp [hw]
  have fits : (c.closing.val ++ c.told.val).length ≤ Usize.max := by simp; omega
  simp only [alloc.vec.Vec.append, dif_pos fits, bind_tc_ok, uncurry_apply_pair, spec_ok]
  refine ⟨⟨same_refl c, { hc with asked := ⟨hc.asked.1, hc.asked.2.trans (by simp [ew])⟩ }, ?_⟩, by simp, by rw [ew]; cases c.named <;> simp⟩
  simp only [board, Board.retell, ew, List.map_append]
  cases c.named <;> simp
@[step] theorem close_flights_spec (c₀ : Coordinator) (hc₀ : FitCoordinator c₀) (h : c₀.closing.val.length + c₀.told.val.length + 1 < Usize.max)
    (hd : c₀.dropped.val.length < 2 ^ 31) : Coordinator.close_flights c₀ ⦃ c' => Becomes c₀ c' (board c₀).closeFlights ⦄ := by
  unfold Coordinator.close_flights
  refine spec_bind (retell_spec c₀ hc₀ (by omega) hd) fun c ⟨⟨s₀, hc, e₀⟩, l₁, l₂⟩ => ?_
  rw [show (board c₀).closeFlights = { ({ board c with current := none, ahead := none }.cutIf (board c).current).closeIf (board c).ahead with
    waits := false } by rw [e₀]; rfl]
  refine spec_mono (P₀ := fun c' => Becomes c c' _) ?_ fun _ k => ⟨s₀.trans k.1, k.2⟩
  simp only [core.option.Option.take]
  have first : (match c.current with
      | none => ok { c with current := none }
      | some x => Coordinator.cut { c with current := none } x : Result Coordinator) ⦃ d =>
        Becomes c d ({ board c with current := none }.cutIf (board c).current) ∧ d.closing.val.length ≤ c.closing.val.length + 1 ⦄ := by
    rcases e : c.current with _ | x
    · simp only [spec_ok]
      exact ⟨⟨same_refl c, hc.noCurrent, by simp [board, Board.cutIf, e]⟩, by omega⟩
    · refine spec_mono (cut_live_spec _ x hc.noCurrent (names_le hc (hc.current x e).of) (by simp; omega) (by simp only; omega))
        fun d ⟨⟨a, b, k⟩, l⟩ => ⟨⟨a, b, ?_⟩, by simp at l; omega⟩
      rw [k]; simp [board, Board.cutIf, e]
  refine spec_bind first fun d ⟨⟨a, b, k⟩, l⟩ => ?_
  have ha : (board d).ahead = (board c).ahead := by
    rw [k]; rcases (board c).current with _ | x <;> rfl
  have : board { d with ahead := none } = { board d with ahead := none } := rfl
  have last (d' : Coordinator) : board { d' with waits := false } = { board d' with waits := false } := rfl
  rcases e : d.ahead with _ | x
  · refine (spec_ok _).mpr ⟨a, { b.noAhead with }, ?_⟩
    have h0 : (board c).ahead = none := by rw [← ha]; simp [board, e]
    rw [last { d with ahead := none }, this, k, h0]
    rcases (board c).current with _ | x <;> rfl
  · refine spec_bind (close_spec _ x b.noAhead (by simp; omega)) fun d' ⟨⟨a', b', k'⟩, _⟩ => (spec_ok _).mpr ⟨a.trans a', { b' with }, ?_⟩
    have h0 : (board c).ahead = some (live x) := by rw [← ha]; simp [board, e]
    rw [last, k', this, k, h0]
    rcases (board c).current with _ | x <;> rfl
/-- What closing the flights leaves as it was. -/
theorem closeFlights_eq (b : Board) : ∃ items dropped closing told named, items.length = b.items.length ∧
    dropped.length ≤ b.dropped.length + (b.current.elim 0 (·.of.names.length)) + 1 ∧ closing.length ≤ b.closing.length + b.told.length + 2 ∧
    b.closeFlights = { b with items, dropped, closing, told, lastKit := named, current := none, ahead := none, waits := false } := by
  obtain ⟨_, _, _, _, _, _, _, _, _, current, ahead, _, _, _, _, named, _⟩ := b
  have one : named.toList.length ≤ 1 := by cases named <;> simp
  rcases current with _ | x <;> rcases ahead with _ | y <;>
    refine ⟨_, _, _, _, _, by simp [restate, Board.closeIf, Board.cutIf, Board.cut, Board.close, Board.retell], ?_, ?_, rfl⟩ <;>
    simp only [Board.closeIf, Board.cutIf, Board.cut, Board.close, Board.retell, Option.elim, List.length_append, List.length_singleton] <;>
    first | omega | exact (Nat.add_le_add_left (List.length_filter_le _ _) _).trans (by omega)

end Refine.Serac.Proof.Coord
