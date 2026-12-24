import AllLive.Proof.Sessions.StartMap
import AllLive.Proof.Tools.Leaves
/-! # Reveal, Flag and Respond in the two games, and what the session game keeps tidy -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
open Finset hiding image
open Rime (Key gaussianSample)
variable {G : Setting} {seeds : G.Party → Dig} {v : Vals G} {M : Mat} {g : (z : Low G) → z.Ans}

theorem state_at (fr : Front G) (n : ℕ) : (toState seeds v M g fr).states[n]? = (fr.states[n]?).map (entryOf seeds v M g) :=
  List.getElem?_map
theorem both_put {ρ : Type} (y : ρ) (fr : Front G) (n i gid ph) : both seeds v M g (y, fr.put n i gid ph) = (y,
    { toState seeds v M g fr with states := (toState seeds v M g fr).states.set n (entryOf seeds v M g (i, gid, ph)) }) :=
  congrArg (y, ·) (toState_put ..)
theorem tr_session (gid mu cms sum) : Tr v M g id (noted mK (fixB seeds v M) (.session gid mu cms sum) id) (H (.session gid mu cms sum)) :=
  (Tr.noted (.session gid mu cms sum) id).congr rfl
theorem tr_label (ssid cts) : Tr v M g id (noted mK (fixB seeds v M) (.label ssid cts) id) (H (.label ssid cts)) :=
  (Tr.noted (.label ssid cts) id).congr rfl
theorem matched_reveal (n ctx msg cms sum) (fr : Front G) : Matched seeds v M g (.reveal n ctx msg cms sum) fr := by
  unfold Matched replied; rw [step, answer, state_at]
  rcases fr.states[n]? with _ | ⟨i, gid, a | _ | _ | _⟩ <;> try exact .pure' rfl
  dsimp only [Option.map_some, entryOf, stageOf]
  simp only [reveal, _root_.map_bind, apply_ite (Functor.map _), LawfulApplicative.map_pure]
  refine .ite .rfl (fun _ => .ite .rfl (fun _ => ?_) fun _ => .pure' (both_put ..)) fun _ => .pure' rfl
  refine Tr.bind ((Tr.onF _).congr (congrArg _ (via_digest ..))) fun mu => .bind (tr_session _ _ _ _) fun ssid =>
    .right (a := a) (.up rfl) (.modify' (.pure' ?_))
  simp only [both, toState, Front.put, List.map_set]; rfl
theorem acceptAt_pad (r : Row) (x y c) (P : Fin r.padDraws → Pair) (k u) :
    acceptAt r x y c (padOf r P k, u) = r.accept x y c (r.padValues P k) u := by
  simp [acceptAt, Row.accept, padOf]
theorem matched_flag (n sds) (fr : Front G) : Matched seeds v M g (.flag n sds) fr := by
  unfold Matched replied; rw [step, answer, state_at]
  rcases fr.states[n]? with _ | ⟨i, gid, _ | ⟨a, e⟩ | _ | _⟩ <;> try exact .pure' rfl
  dsimp only [Option.map_some, entryOf, stageOf]
  simp only [flag, _root_.map_bind, apply_ite (Functor.map _), LawfulApplicative.map_pure]
  refine .bind (.each fun _ => .opens _ _ _) fun _ => .ite .rfl (fun _ => ?_) fun _ => .pure' (both_put ..)
  refine .bind (.each fun _ => .each fun _ => .ask _) fun pads => .bind (.each fun _ => .up (fix_steer ..)) fun picks =>
    .bind (tr_label _ _) fun lb => ?_
  let tk := tokenAt seeds v M g i gid a.fresh
  let P (n : Fin G.r.padDraws) := gaussianSample (2 ^ 31, 1) (1, 1) (g (.s (.scorePad tk lb n)))
  refine .right (a := (whole P).map fun P k => (padOf G.r P k, g (.s (.coin tk lb)) k))
    (.up (fix_then g (a := P) (fix_each_pure g fun _ => rfl) _)) (.left (b := P) (fix_each_pure _ fun _ => rfl) (.left rfl ?_))
  cases whole P with
  | none => exact .pure' (both_put ..)
  | some P => refine .modify' (.pure' ((both_put ..).trans ?_)); simp only [acceptAt_pad]; rfl
/-- The masks with corrupt parties and those with honest parties make up all masks. -/
theorem masks_split {i : G.Party} (hi : i ∉ G.C) (x : G.Party → Vec 5 Fq) :
    (∑ j, if i < j then (if j ∈ G.C then x j else 0) else -(if j ∈ G.C then x j else 0)) +
      (∑ j, if i < j then (if j ≠ i ∧ j ∉ G.C then x j else 0) else -(if j ≠ i ∧ j ∉ G.C then x j else 0)) =
      ∑ j, if i < j then (if j = i then 0 else x j) else -(if j = i then 0 else x j) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : j = i
  · subst e; simp [hi]
  · by_cases c : j ∈ G.C <;> simp [e, c]
theorem matched_respond (n want) {fr : Front G} (tidy : Tidy v M fr) : Matched seeds v M g (.respond n want) fr := by
  unfold Matched replied; rw [step, answer, state_at]
  have hs := fun s (h : fr.states[n]? = some s) => tidy.states s (List.mem_of_getElem? h)
  generalize fr.states[n]? = o at hs
  rcases o with _ | ⟨i, gid, _ | _ | ⟨a, e, lb, picks, bits⟩ | _⟩ <;> try exact .pure' rfl
  have hi : i ∉ G.C := hs _ rfl
  dsimp only [Option.map_some, entryOf, stageOf]
  simp only [respond, apply_ite (Functor.map _), LawfulApplicative.map_pure, Functor.map_map]
  refine .ite .rfl (fun _ => .bind (.each fun k => ?_) fun _ => .pure' (both_put ..)) fun _ => .pure' (both_put ..)
  cases picks k with
  | none => exact .pure' rfl
  | some p =>
    refine .ite .rfl (fun _ => ?_) fun _ => .pure' rfl
    let x (j : G.Party) := maskOf (g (.s (.mask ((fixB seeds v M).key i j) lb k)))
    refine .right (a := ∑ j, if i < j then (if j ∈ G.C then x j else 0) else -(if j ∈ G.C then x j else 0)) ?_ ?_
    · refine .right (a := fun j => if j ∈ G.C then x j else 0) ((Tr.each (k := fun j => pure (if j ∈ G.C then x j else 0))
        fun j => ?_).congr (fix_each_pure _ fun _ => rfl)) (.pure' rfl)
      split_ifs
      · exact .rmap ((Tr.lmap (.ask _) fun _ => rfl).congr rfl)
      · exact .pure' rfl
    · refine .rmap fun K => ?_
      have e1 : fixed g (each G.r.N fun j => if j ≠ i ∧ j ∉ G.C then pairMask true (fixB seeds v M) i j lb k else pure 0) =
          PMF.pure fun j => if j ≠ i ∧ j ∉ G.C then x j else 0 := fix_each_pure g fun j => by split_ifs <;> rfl
      have e2 : fixed (gL v M g) (each G.r.N fun j => if j = i then pure 0 else maskOf <$> H (.mask ((fixB seeds v M).key i j) lb k)) =
          PMF.pure fun j => if j = i then 0 else x j := fix_each_pure _ fun j => by split_ifs <;> rfl
      refine (congrArg (PMF.map _) (fix_then g e1 _)).trans ((PMF.pure_map ..).trans (Eq.symm ?_))
      refine (fix_map ..).trans ((congrArg (PMF.map _) (fix_then _ e2 _)).trans ((PMF.pure_map ..).trans (congrArg _ ?_)))
      exact congrArg some ((congrArg (_ + ·) (masks_split hi x).symm).trans (add_assoc ..).symm)
theorem matched (whole : ∀ i, (v.x i).isSome) (x : Req G) {fr : Front G} (tidy : Tidy v M fr) : Matched seeds v M g x fr := by
  cases x with
  | deal ek => exact matched_deal whole ek tidy
  | load i p => exact matched_load i p tidy
  | commit i => exact matched_commit i fr
  | reveal n ctx msg cms sum => exact matched_reveal n ctx msg cms sum fr
  | flag n sds => exact matched_flag n sds fr
  | respond n want => exact matched_respond n want tidy

/-! ## Tidy states stay tidy -/
theorem Tidy.put {fr : Front G} (tidy : Tidy v M fr) {n i gid ph} (h : fr.states[n]? = some (i, gid, ph)) (ph') :
    Tidy v M (fr.put n i gid ph') := ⟨tidy.head, tidy.fresh, tidy.loaded, fun s hs =>
  (List.mem_or_eq_of_mem_set hs).elim (tidy.states s) fun e => by
    rw [e]; exact tidy.states (i, gid, ph) (List.mem_of_getElem? h)⟩
theorem Tidy.add {fr : Front G} (tidy : Tidy v M fr) {i gid} (h : fr.loaded i = some gid) (ph) :
    Tidy v M { fr with states := fr.states ++ [(i, gid, ph)] } := ⟨tidy.head, tidy.fresh, tidy.loaded, fun s hs =>
  (List.mem_append.1 hs).elim (tidy.states s) fun e => List.mem_singleton.1 e ▸ tidy.loaded i (by rw [h]; rfl)⟩
/-- Each result meets `P`, whatever the records hold. -/
structure Ends {α : Type} (P : α → Prop) (p : OnLow G α) : Prop where run : ∀ K, Leaves (fun y => P y.1) (p K)
theorem Ends.pure' {α : Type} {P : α → Prop} {a : α} (h : P a) : Ends (G := G) P (pure a) := ⟨fun _ => h⟩
theorem Ends.bind {α β : Type} {P : β → Prop} {p : OnLow G α} {f : α → OnLow G β} (h : ∀ a, Ends P (f a)) : Ends P (p >>= f) :=
  ⟨fun K => leaves_bind' (p := p K) fun r => (h r.1).run r.2⟩
theorem tidy_step (x : Req G) {fr : Front G} (tidy : Tidy v M fr) :
    Ends (fun y => Tidy v M y.2) (step mK (fixB seeds v M) x fr) := by
  cases x with
  | deal ek =>
    rw [step]; split_ifs with a f
    · exact .pure' tidy
    · refine ⟨fun K => leaves_then (P := fun y => y.1.1.toHead = ⟨v.rho, high (startOf v M).t, low (startOf v M).t⟩) ?_
        fun y h => ⟨?_, nofun, tidy.loaded, tidy.states⟩⟩
      · refine Ends.run (P := fun y : Record G.r × _ => y.1.toHead = _) ?_ K
        unfold dealing; refine .bind fun _ => .bind fun _ => .pure' ?_; rfl
      · rintro _ ⟨⟩; exact h
    · exact .pure' ⟨tidy.head, nofun, tidy.loaded, tidy.states⟩
  | load i p =>
    rw [step]; split
    · split_ifs with c
      · refine ⟨fun K => leaves_bind' (p := ask mK _ _ K) fun _ => ⟨tidy.head, tidy.fresh, fun j hj => ?_, tidy.states⟩⟩
        by_cases e : j = i
        · exact e ▸ c.1
        · exact tidy.loaded j (by simpa [update_of_ne e] using hj)
      · exact .pure' tidy
    · exact .pure' tidy
  | commit i =>
    rw [step]; split
    · split_ifs
      · refine .bind fun y => ?_
        cases y
        · exact .pure' (tidy.add ‹_› _)
        · exact .bind fun _ => .pure' (tidy.add ‹_› _)
      · exact .pure' tidy
    · exact .pure' tidy
  | reveal n ctx msg cms sum =>
    rw [step]; split
    · split_ifs
      · exact .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ =>
          .pure' ⟨tidy.head, tidy.fresh, tidy.loaded, (tidy.put ‹_› _).states⟩
      · exact .pure' (tidy.put ‹_› _)
      · exact .pure' tidy
    · exact .pure' tidy
  | flag n sds =>
    rw [step]; split
    · refine .bind fun y => ?_
      split_ifs
      · refine .bind fun _ => .bind fun _ => .bind fun _ => .bind fun y => ?_
        cases y
        · exact .pure' (tidy.put ‹_› _)
        · exact .bind fun _ => .pure' (tidy.put ‹_› _)
      · exact .pure' (tidy.put ‹_› _)
    · exact .pure' tidy
  | respond n want =>
    rw [step]; split
    · split_ifs
      · exact .bind fun _ => .pure' (tidy.put ‹_› _)
      · exact .pure' (tidy.put ‹_› _)
    · exact .pure' tidy
end AllLive.Proof
