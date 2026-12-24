import Rime.Estimates.Repair.Proof.Forgery.End
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Model.Caps
open Rime.Model.End (avg_bind' avg_map' avg_pure' avg_mono ind_le)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {O α β : Type} {Rep : O → Type} {g : Table ρ W} {k : Counts}

theorem avg_run (p : Y (signer ρ W) α) (f : α → Y (signer ρ W) β) (F : Option β → ℝ≥0∞) :
    avg (fixed g (p >>= f).run) F = avg (fixed g p.run) fun o => o.elim (F none) fun a => avg (fixed g (f a).run) F :=
  (avg_bind' g p.run _ F).trans (congrArg _ (funext fun o => by cases o; exacts [avg_pure' .., rfl]))
theorem avg_need (o : Option α) (F : Option α → ℝ≥0∞) : avg (fixed g (need (T := signer ρ W) o).run) F = F o := avg_pure' ..
theorem avg_test (c : Prop) (F : Option Unit → ℝ≥0∞) : avg (fixed g (test (T := signer ρ W) c).run) F = F (if c then some () else none) := by
  unfold test; split <;> exact avg_pure' ..
theorem avg_ret (a : α) (F : Option α → ℝ≥0∞) : avg (fixed g (pure a : Y (signer ρ W) α).run) F = F (some a) := avg_pure' ..
theorem avg_lift (p : X (signer ρ W) α) (F : Option α → ℝ≥0∞) :
    avg (fixed g (OptionT.lift p : Y (signer ρ W) α).run) F = avg (fixed g p) fun a => F (some a) :=
  (avg_bind' g p _ F).trans (congrArg _ (funext fun _ => avg_pure' ..))
theorem within_once {l : List β} {x : β} {room : Prop} (h : x ∉ l → room) : within l x room = some (once l x) := by
  unfold within once
  split
  · rfl
  · next e => rw [if_pos (h e)]
theorem once_length {l : List β} {x : β} (e : x ∉ l) : once l x = l ++ [x] := if_neg e
theorem avg_top {p : PMF α} {F : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a, F a ≤ c) : avg p F ≤ c := (avg_mono h).trans (avg_const _ _).le
theorem within_full {l : List β} {x : β} {room : Prop} (h : ¬ (x ∉ l → room)) : within l x room = none := by
  push Not at h
  rw [within, if_neg h.1, if_neg h.2]
theorem pairs_room {s : State ρ W} {l x least} (n : x ∉ l) (w : Within k least { s with keys := once l x }) : l.length < k.keys := by
  have := w.2.2.2.1; dsimp only at this; rw [once_length n, List.length_append] at this; exact this
theorem gifts_room {s : State ρ W} {l : List (Gift (setting ρ W))} {x least} (n : x ∉ l) (w : Within k least { s with helped := once l x }) :
    l.length < k.messages ∧ l.countP (fun y => (y.2.1, y.2.2.2) = (x.2.1, x.2.2.2)) < k.perKey := by
  have a := w.2.2.2.2.1; have b := w.2.2.2.2.2.1 x.2.1 x.2.2.2.1 x.2.2.2.2
  dsimp only at a b; rw [once_length n] at a b
  rw [List.length_append] at a; rw [List.countP_append, List.countP_singleton, if_pos (decide_eq_true rfl)] at b
  exact ⟨a, b⟩
namespace Plan
theorem ask : Ask := fun ρ W g k _ d r q O Rep γ s L b F F' h hF out => by
  obtain ⟨lk, l, rfl⟩ := h.shape
  obtain ⟨seed, vk, pa, runs, procs, kept, log, more, homes, pairs, shown, gifts, takes⟩ := s
  refine le_of_le_of_eq ?_ (avg_send γ (.publish d r q) (·, L) _ F').symm
  rw [Plain.answer.eq_def (M := k.caps)]; dsimp only; rw [Repair.answer.eq_def (M := k.caps)]; dsimp only
  simp only [answer, avg_map', avg_run, avg_need, avg_test, avg_ret]
  cases pa with
  | none => exact hF _ _ _ _ h
  | some p =>
    simp only [Option.elim_some]
    by_cases c : d < k.devices ∧ q ∉ W.C
    swap
    · rw [if_neg c, if_neg (show ¬ (d < k.caps.devices ∧ Honest (G := setting ρ W) q) from c)]; exact hF _ _ _ _ h
    rw [if_pos c, if_pos (show d < k.caps.devices ∧ Honest (G := setting ρ W) q from c)]
    refine avg_mono fun o => ?_
    cases o with
    | none => exact hF _ _ _ _ h
    | some gr =>
      simp only [Option.elim_some]
      by_cases room : (d, gr.gid, q) ∉ pairs → pairs.length < k.keys
      · rw [show addPair (G := setting ρ W) (M := k.caps) pairs (d, gr.gid, q) = _ from within_once room, Option.elim_some]
        exact avg_mono fun e => by cases e; exacts [hF _ _ _ _ h, hF _ _ _ _ { h with pairs := rfl, shown := rfl }]
      · rw [show addPair (G := setting ρ W) (M := k.caps) pairs (d, gr.gid, q) = _ from within_full room, Option.elim_none]
        refine (avg_mono fun e => ?_).trans (avg_const _ _).le
        cases e with
        | none => exact hF _ _ _ _ h
        | some e => exact (out _ _ fun w => room fun n => pairs_room (s := ⟨seed, vk, some p, runs, procs, kept, log, more,
            homes, pairs, (gr.gid, q, e.1) :: shown, gifts, takes⟩) n w).le.trans zero_le
theorem help : Help := fun ρ W g k _ m q ek O Rep γ s L b F F' h hF out => by
  have places := h.places
  obtain ⟨lk, l, rfl⟩ := h.shape
  simp only [relay, answer, places, List.getElem?_map]
  have low := avg_send (g := g) (k := k) γ (.give m q ek) (·, L)
    ⟨s.seed, s.vk, s.description, [], s.runs, s.processes, lk, l, s.devices, s.homes, s.keys, s.shown, s.helped, s.restores⟩ F'
  rw [Plain.answer.eq_def (M := k.caps)] at low; dsimp only at low
  rcases hP : s.processes[m]? with _ | ⟨gr, a⟩
  · rw [Option.map_none, if_neg nofun, low]; simp only [hP, avg_pure']; exact hF _ _ _ _ h
  rw [Option.map_some]
  by_cases own : a.i = q
  · rw [if_pos (congrArg some own)]
    refine le_of_le_of_eq ?_ (avg_pure _ F').symm
    cases s.homes[m]? with
    | none => exact (avg_pure' ..).trans_le (hF _ _ _ _ h)
    | some x => dsimp only; rw [if_neg fun c => c.1 own.symm]; exact (avg_pure' ..).trans_le (hF _ _ _ _ h)
  rw [if_neg fun e => own (Option.some.inj e), low]
  simp only [hP]
  cases s.homes[m]? with
  | none => simp only [avg_pure']; exact hF _ _ _ _ h
  | some x =>
    dsimp only
    by_cases c : q ∉ W.C
    swap
    · rw [if_pos ⟨Ne.symm own, fun e => (c e).elim⟩, if_neg c, if_neg (show ¬ Honest (G := setting ρ W) q from c)]
      simp only [avg_map']
      exact avg_mono fun o => hF _ _ _ _ h
    rw [if_pos c, if_pos (show Honest (G := setting ρ W) q from c)]
    by_cases sh : (gr.gid, q, ek) ∈ s.shown
    swap
    · rw [if_neg fun e => sh (e.2 c), show Option.filter _ _ = none by simp [sh]]
      simp only [avg_pure']; exact hF _ _ _ _ h
    rw [if_pos ⟨Ne.symm own, fun _ => sh⟩]
    by_cases room : (x, gr.gid, a.i, q, ek) ∉ s.helped → s.helped.length < k.messages ∧
      s.helped.countP (fun y => (y.2.1, y.2.2.2) = (gr.gid, q, ek)) < k.perKey
    · rw [show addGift (M := k.caps) s.helped (x, gr.gid, a.i, q, ek) = _ from within_once room]
      simp only [Option.filter, sh, decide_true, if_true, avg_map']
      exact avg_mono fun o => hF _ _ _ _ { h with gifts := rfl }
    · rw [avg_map']
      exact (avg_mono fun o => (out _ _ fun w => room fun n => gifts_room n w).le).trans ((avg_const _ 0).le.trans zero_le)
theorem restore : Restore := fun ρ W g k _ d r q ps O Rep γ s L b F F' h hF out => by
  obtain ⟨lk, l, rfl⟩ := h.shape
  obtain ⟨seed, vk, pa, runs, procs, kept, log, more, homes, pairs, shown, gifts, takes⟩ := s
  simp only [relay, answer, avg_map', avg_run, avg_need, avg_test, avg_ret, avg_lift]
  by_cases few : ps.length ≤ ρ.n
  swap
  · rw [if_neg few, if_neg fun c : d < k.devices ∧ q ∉ W.C ∧ _ => few c.2.2]
    refine le_of_le_of_eq ?_ (avg_pure _ F').symm
    cases pa <;> exact hF _ _ _ _ h
  rw [if_pos few]
  refine le_of_le_of_eq ?_ (avg_send γ (.take d r q (ps.filter (·.1 ≠ q)))
    (fun r : Option Box × List Bool × List Key => (r.1, L)) _ F').symm
  rw [Plain.answer.eq_def (M := k.caps)]; dsimp only
  simp only [avg_map', avg_run, avg_need, avg_test]
  cases pa with
  | none => exact hF _ _ _ _ h
  | some p =>
    simp only [Option.elim_some]
    by_cases c : d < k.devices ∧ q ∉ W.C
    swap
    · rw [if_neg fun e : _ ∧ _ ∧ _ => c ⟨e.1, e.2.1⟩,
        if_neg (show ¬ (d < k.caps.devices ∧ Honest (G := setting ρ W) q) from c)]; exact hF _ _ _ _ h
    rw [if_pos ⟨c.1, c.2, few⟩, if_pos (show d < k.caps.devices ∧ Honest (G := setting ρ W) q from c)]
    refine avg_mono fun o => ?_
    cases o with
    | none => exact hF _ _ _ _ h
    | some gr =>
      simp only [Option.elim_some]
      by_cases room : takes < k.restores ∧ ((d, gr.gid, q) ∉ pairs → pairs.length < k.keys)
      · rw [if_pos ⟨(List.length_filter_le ..).trans few, room.1⟩, Option.elim_some,
          show addPair (G := setting ρ W) (M := k.caps) pairs (d, gr.gid, q) = _ from within_once room.2, Option.elim_some]
        refine avg_mono fun e => ?_
        cases e with
        | none => exact hF _ _ _ _ h
        | some e =>
        refine avg_mono fun x => ?_
        cases x with
        | none => exact hF _ _ _ _ h
        | some x =>
        refine avg_mono fun ok => ?_
        cases ok with
        | none => exact hF _ _ _ _ h
        | some ok =>
        simp only [Option.elim_some]
        cases found q (passed x ok) with
        | none =>
          refine le_of_le_of_eq ?_ (avg_ret ..).symm
          exact hF _ _ _ _ { h with pairs := rfl, takes := rfl }
        | some y =>
          simp only [Option.elim_some, avg_lift, avg_map']
          exact avg_mono fun b => hF _ _ _ _ { h with pairs := rfl, takes := rfl }
      · let b : Low ρ W := ⟨seed, vk, some p, [], runs, procs, lk, l, more, homes, pairs, shown, gifts, takes⟩
        refine le_trans (b := F' ((none, L), b)) ?_ (le_of_eq ?_)
        · refine avg_top fun e => ?_
          cases e with
          | none => exact hF _ _ _ _ h
          | some e =>
          refine avg_top fun x => ?_
          cases x with
          | none => exact hF _ _ _ _ h
          | some x =>
          refine avg_top fun ok => ?_
          cases ok with
          | none => exact hF _ _ _ _ h
          | some ok =>
          have dead (y) : F (y, ⟨seed, vk, some p, runs, procs, kept, log, more, homes, once pairs (d, gr.gid, q), shown, gifts,
              takes + 1⟩) ≤ F' ((none, L), b) :=
            (out _ _ fun w => room ⟨by exact w.2.2.2.2.2.2, fun n => pairs_room (s := ⟨seed, vk, some p, runs, procs, kept, log, more, homes,
              pairs, shown, gifts, takes + 1⟩) n w⟩).le.trans zero_le
          simp only [Option.elim_some]
          cases found q (passed x ok) with
          | none => exact dead _
          | some y => exact avg_top fun b => dead _
        · by_cases full : takes < k.restores
          · rw [if_pos ⟨(List.length_filter_le ..).trans few, full⟩, Option.elim_some,
              show addPair (G := setting ρ W) (M := k.caps) pairs (d, gr.gid, q) = _ from within_full fun e => room ⟨full, e⟩]
            rfl
          · rw [if_neg fun e => full e.2]; rfl
theorem reload : Reload := fun ρ W g k _ d r q bx O Rep γ s L b F F' h hF _ => by
  obtain ⟨lk, l, rfl⟩ := h.shape
  obtain ⟨seed, vk, pa, runs, procs, kept, log, more, homes, pairs, shown, gifts, takes⟩ := s
  refine le_of_le_of_eq ?_ (avg_send γ (.reload d r q bx) (fun r : Bool × Bytes => (r.1, L.placed q r.1)) _ F').symm
  rw [Plain.answer.eq_def (M := k.caps)]; dsimp only; rw [Repair.answer.eq_def (M := k.caps)]; dsimp only
  simp only [answer, avg_map', avg_run, avg_need, avg_test, avg_ret, avg_lift]
  cases pa with
  | none => exact hF _ _ _ _ h
  | some p =>
    simp only [Option.elim_some]
    by_cases c : d < k.devices ∧ q ∉ W.C
    swap
    · rw [if_neg c, if_neg (show ¬ (d < k.caps.devices ∧ Honest (G := setting ρ W) q) from c)]; exact hF _ _ _ _ h
    rw [if_pos c, if_pos (show d < k.caps.devices ∧ Honest (G := setting ρ W) q from c)]
    refine avg_mono fun o => ?_
    cases o with
    | none => exact hF _ _ _ _ h
    | some x =>
      refine avg_le_avg fun a ha => ?_
      cases a with
      | none => exact hF _ _ _ _ (by simpa [Links.placed] using h)
      | some a => exact hF _ _ _ _ (h.made (some (x.1, a)) q _ (by rintro _ ⟨⟩; exact fixed_leaves g (load_place ..) _ ha a rfl))
end Plan
end Rime.Estimates.Repair.Model
