import MoulinMajority.Adaptive.OnBytes.Proof.LinkStepMoves
/-! # The fall of a place, on both sides -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Linking.Step
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {tabs : Tabs G} {names : ℕ → Party G → Prop} {z z' : Stand G} {j : Party G} {n : ℕ → ℕ}

theorem serve_bare {σ Z : Type} {V : Z → Type} (h : (y : StepCall G ⊕ SecretCall G) → σ → Prog Z V (Beneath G y × σ)) (y : StepCall G) (t : σ) :
    (bare y).serve h t = h (.inl y) t := bind_pure (h (.inl y) t)
theorem fallen_without (z : Stand G) (j : Party G) : (z.without j).fallen = insert j z.fallen := by
  ext i; simp [Stand.without, Stand.fallen, or_comm]
/-- Run a after the fall of j. -/
def felled (F : Finset (Party G)) (w : World G) (j : Party G) (a : PrepRun G) : PrepRun G := letI := Bad.of F
  let named (i : Party G) := if a.transcript.past ≠ [] ∧ (i = j ∨ a.party = j) then some ((w.own a).streams i) else a.own.1.named i
  { a with own := ({ a.own.1 with named := named }, a.own.2), wait := if a.party = j then none else a.wait }
theorem without_runs (z : Stand G) (j : Party G) : (z.without j).w = { z.w with runs := z.w.runs.map (felled z.fallen z.w j) } := rfl
theorem RunRel.felled {F : Finset (Party G)} {nm : Party G → Prop} {w w' : World G} {a a' : PrepRun G} (u : @RunRel (Bad.of F) G tabs nm a a')
    (ht : w'.tables = tabs) : @RunRel (Bad.of (insert j F)) G tabs nm (felled F w j a) (felled F w' j a') := by
  have seat := @RunRel.seat (Bad.of F) _ _ _ _ _ u
  have dg := @RunRel.dg (Bad.of F) _ _ _ _ _ u
  have wt := @RunRel.wait (Bad.of F) _ _ _ _ _ u
  obtain ⟨eq, ok, handed, dith, flow, keys, nms, sent, stands⟩ := u
  have live (h : (Step.felled F w j a).wait.isSome) : a.party ≠ j ∧ a.wait.isSome := by
    by_cases c : a.party = j
    · simp [Step.felled, c] at h
    · exact ⟨c, by simpa [Step.felled, c] using h⟩
  refine @RunRel.mk (Bad.of (insert j F)) G tabs nm _ _ ?_ ok handed dith (fun κ hκ => flow κ ?_) (fun I hI => ?_) (fun i hi => ?_)
    (fun h => sent (live h).2) fun h m => ?_
  · simp only [Step.felled, seat, wt]; rw [eq]
  · by_cases c : a.party = j
    · simp [Step.felled, c] at hκ
    · simpa [Step.felled, c] using hκ
  · obtain ⟨T, hT, x, hx, al⟩ := keys I hI
    have hI' : a.transcript.sid = some I := hI
    have np : a.transcript.past ≠ [] := fun c => by simp [Transcript.sid, c] at hI'
    refine ⟨T, hT, x, fun i hi => ?_, fun i hi => ?_⟩
    · have := hx i hi
      simp only [Step.felled, World.own, this, Option.getD_some, ite_self]
    · have := al i hi
      by_cases c : i = j ∨ a.party = j
      · simp only [Step.felled, dg, seat, np, c, ne_eq, not_false_eq_true, and_self, if_true, Option.getD_some, World.own, hI', ht, Option.bind_some,
          Option.mem_def.1 hT] at this ⊢
        exact this
      · have e : i ∈ @Setup.corrupt (Bad.of (insert j F)) G ↔ i ∈ @Setup.corrupt (Bad.of F) G := by
          rw [mem_bad, mem_bad, mem_insert]; exact or_iff_right fun q => c (.inl q)
        simp only [Step.felled, dg, seat, c, and_false, if_false, e] at this ⊢
        exact this
  · simp only [mem_bad, mem_insert] at nms ⊢
    by_cases c : i = j ∨ a.party = j
    · exact .inr (c.imp .inl .inl)
    · simp only [Step.felled, seat, c, and_false, if_false] at hi
      exact (nms i hi).imp_right (Or.imp .inr .inr)
  · rw [mem_bad, mem_insert] at m
    exact m.elim (live h).1 fun m => stands (live h).2 (mem_bad.2 m)
theorem SRel.fallen (h : SRel names tabs z z') : z'.fallen = z.fallen := by rw [h.eq]; rfl
theorem SRel.s (h : SRel names tabs z z') : z'.s = z.s := by rw [h.eq]
theorem SRel.may (h : SRel names tabs z z') : z'.May j ↔ z.May j := by unfold Stand.May; rw [h.fallen]
theorem SRel.without (h : SRel names tabs z z') (may : z.May j) : SRel names tabs (z.without j) (z'.without j) := by
  refine ⟨by rw [h.eq]; rfl, fallen_without z j ▸ may.2, ?_⟩
  obtain ⟨tb, tg, ps, ln, rn⟩ := h.w
  rw [fallen_without, without_runs, without_runs, h.fallen]
  refine @WRel.mk (Bad.of (insert j z.fallen)) G names tabs _ _ tb tg ps (by simp [ln]) fun e b b' hb hb' => ?_
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hb hb'
  obtain ⟨a, ha, rfl⟩ := hb; obtain ⟨a', ha', rfl⟩ := hb'
  exact RunRel.felled (rn e a a' ha ha') tb

/-- The number of seeds of run e. -/
def cnt (z : Stand G) (e : ℕ) : ℕ := z.w.runs[e]?.elim 0 fun a => seedCount a.transcript.task a.party
theorem cnt_without (z : Stand G) (j : Party G) : cnt (z.without j) = cnt z := by
  funext e; unfold cnt; rw [without_runs, List.getElem?_map]; cases z.w.runs[e]? <;> rfl
/-- Equal but for dithers that no seed gives. -/
def Kin (n : ℕ → ℕ) (y y' : Held G) : Prop := y' = { y with dither := y'.dither } ∧ ∀ e c, c < n e → y.dither e c = y'.dither e c
theorem SRel.kin (h : SRel names tabs z z') : Kin (cnt z) { held z j with rows := rowsOf tabs j } (held z' j) := by
  obtain ⟨tb, -, -, ln, rn⟩ := h.w
  refine ⟨by simp only [held, Stand.history, h.s, tb, rowsOf], fun e c hc => ?_⟩
  unfold cnt at hc
  rcases ha : z.w.runs[e]? with _ | a
  · simp [ha] at hc
  have l : e < z'.w.runs.length := ln ▸ (List.getElem?_eq_some_iff.1 ha).1
  have u := rn e a _ ha (List.getElem?_eq_getElem l)
  have seat := @RunRel.seat (Bad.of z.fallen) _ _ _ _ _ u
  rw [ha] at hc
  simp only [held, ha, List.getElem?_eq_getElem l, Option.filter, seat]
  split_ifs
  exacts [@RunRel.dith (Bad.of z.fallen) _ _ _ _ _ u c hc, rfl]
variable (k : Kit G) (g : (z : Ora ⊕ Cell) → Two Ora.Ans Cell.Ans z)
theorem fall_le (h : SRel names tabs z z') (x : Vault G) (sh : HiddenStore G) {F F'}
    (hF : ∀ y y' z₁ z₁', SRel names tabs z₁ z₁' → cnt z₁ = cnt z → Kin (cnt z) y y' → F (y, z₁, sh, tabs) ≤ F' (y', z₁', sh)) :
    avg (fixed g ((bare (.fall j)).serve (filled k x) (z, sh, tabs))) F ≤ avg (fixed g ((bare (.fall j)).serve (lowI k) (z', sh))) F' := by
  rw [serve_bare, serve_bare]
  simp only [filled, lowI, stepI, StepCall.answer, fixed_map, avgM, fixed_ora, fixed_pure, avg_pure, h.may]
  by_cases c : z.May j
  · simp only [if_pos c]; exact hF _ _ _ _ (h.without c) (cnt_without ..) h.kin
  · simp only [if_neg c]; exact hF _ _ _ _ h rfl ⟨rfl, fun _ _ _ => rfl⟩
abbrev Kins (n : ℕ → ℕ) (L L' : List (Party G × Held G)) : Prop := List.Forall₂ (fun a b => a.1 = b.1 ∧ Kin n a.2 b.2) L L'
theorem falls_le (x : Vault G) (sh : HiddenStore G) (P : List (Party G)) : ∀ {z z'}, SRel names tabs z z' → ∀ {F F'},
    (∀ L L' z₁ z₁', SRel names tabs z₁ z₁' → Kins (cnt z) L L' → F (L, z₁, sh, tabs) ≤ F' (L', z₁', sh)) →
    avg (fixed g ((P.mapM fun j => (j, ·) <$> bare (.fall j)).serve (filled k x) (z, sh, tabs))) F ≤
      avg (fixed g ((P.mapM fun j => (j, ·) <$> bare (.fall j)).serve (lowI k) (z', sh))) F' := by
  induction P with
  | nil => exact fun h F F' hF => (avg_pure ..).trans_le ((hF _ _ _ _ h .nil).trans_eq (avg_pure (([] : List (Party G × Held G)), _, sh) F').symm)
  | cons j P ih =>
    intro z z' h F F' hF
    simp only [List.mapM_cons, serve_bind', fixed_bind, avgB, serve_map, fixed_map, avgM]
    refine fall_le k g h x sh fun y y' z₁ z₁' r e kin => ih r fun L L' z₂ z₂' r' kins => ?_
    exact (avg_pure ..).trans_le ((hF ((j, y) :: L) ((j, y') :: L') _ _ r' (.cons ⟨rfl, kin⟩ (e ▸ kins))).trans_eq (avg_pure ((j, y') :: L', z₂', sh) F').symm)

variable {L L' : List (Party G × Held G)}
theorem lookup_kin (h : Kins n L L') (i : Party G) :
    L.lookup i = none ∧ L'.lookup i = none ∨ ∃ y y', L.lookup i = some y ∧ L'.lookup i = some y' ∧ Kin n y y' := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons a b _ _ e _ ih =>
    obtain ⟨a, y⟩ := a; obtain ⟨b, y'⟩ := b; obtain ⟨rfl, e⟩ := e
    by_cases q : i = a
    · exact .inr ⟨y, y', by simp [q], by simp [q], e⟩
    · simpa only [List.lookup_cons, beq_eq_false_iff_ne.2 q] using ih
theorem rows_eq (h : Kins n L L') (l : Link G) (I F) : l.rows I F L = l.rows I F L' := by
  have row (i j : Party G) : (L.lookup i).map (fun y => (y.rows.lookup I).getD 0 j) = (L'.lookup i).map fun y => (y.rows.lookup I).getD 0 j := by
    rcases lookup_kin h i with ⟨a, b⟩ | ⟨y, y', a, b, e, -⟩ <;> rw [a, b]
    rw [e]; rfl
  simp only [Link.rows, row]
theorem fixes_eq (h : Kins n L L') (l : Link G) (F) (hl : l.rid.isSome → l.seeds.length ≤ n l.first) : l.fixes F L = l.fixes F L' := by
  unfold Link.fixes
  rcases hI : l.rid with _ | I
  · rfl
  simp only [Option.elim_some, rows_eq h]
  rcases lookup_kin h l.party with ⟨a, b⟩ | ⟨y, y', a, b, e, d⟩ <;> rw [a, b]
  have w : y'.wide = y.wide := by rw [e]
  have m (f : ℕ → List Bytes) : l.seeds.zipIdx.map (fun x : ℕ × ℕ => (x.1, Disclosure.dither (f x.2) I.1.roundingRow (y.dither l.first x.2))) =
      l.seeds.zipIdx.map fun x : ℕ × ℕ => (x.1, Disclosure.dither (f x.2) I.1.roundingRow (y'.dither l.first x.2)) :=
    List.map_congr_left fun x hx => by rw [d _ _ ((by simpa using List.snd_lt_of_mem_zipIdx hx : x.2 < l.seeds.length).trans_le (hl (by simp [hI])))]
  simp only [Option.elim_some, w]
  rw [m]
theorem shown_eq (h : Kins n L L') : L.map (fun y => (y.1, y.2.online, y.2.stored)) = L'.map fun y => (y.1, y.2.online, y.2.stored) := by
  induction h with
  | nil => rfl
  | cons e _ ih => rw [List.map_cons, List.map_cons, ih, e.1, e.2.1]
end MoulinMajority.Adaptive.OnBytes.Linking.Step
