import RobustTables.Proof.Ahead.Fixed
import RobustTables.Proof.Ahead.Diag

/-! # Two modes of the caller whose records differ in the Commits formed or in the leaves set -/
noncomputable section
namespace RobustTables.Ahead.Modes
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (coupled_maps)
open MoulinCores.Wire.Locks (Reads)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {ν : Shares → PMF Pair} {C C' : Finset p.Party} {Q : ℕ} {g : Values X} {τ : Type}
  {h : (x : Bytes) → τ → PMF (Out × τ)} {key : Key} {one two one' two' : Bool} {mode mode' : Mode}

/-- Operations that both hosts on cells answer alike. -/
def Quiet : Op X → Prop | .draw .. | .wire .. | .fresh .. => False | _ => True
theorem law_quiet {α : Type} {q : Ops X α} (r : Reads Quiet q) (S : Side X) :
    lawWith (cellsOn ν C g one two) q S = lawWith (cellsOn ν C g one' two') q S := by
  induction q generalizing S with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b (r b) S)
  | ask x k ih =>
    have e : cellsOn ν C g one two x S = cellsOn ν C g one' two' x S := by cases x <;> first | rfl | exact r.1.elim
    simp only [lawWith, e]
    exact congrArg _ (funext fun y => ih y.1 (r.2 _) y.2)
theorem quiet_rear {β : Type} (c : X.Rear β) (t : τ) : Reads Quiet (rear h c t) := by
  unfold rear
  induction c generalizing t with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b t
  | ask x k ih =>
    refine Reads.bind ?_ fun r => ih r.1 r.2
    rcases x with (x | z) | z
    exacts [fun _ => trivial, ⟨trivial, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩]
/-- Salts that were sent stay so. -/
theorem sent_grows {α : Type} (q : Ops X α) (S : Side X) : ∀ r ∈ (lawWith (cellsOn ν C g one two) q S).support, S.sent ⊆ r.2.sent :=
  lawWith_inv (h := cellsOn ν C g one two) (Inv := fun S' : Side X => S.sent ⊆ S'.sent) (fun x S' e r hr => by
    refine e.trans ?_
    cases x with
    | ask z =>
      rw [cellsOn_ask] at hr
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
      unfold askAt; cases place z <;> simp only [Option.elim]
      · exact subset_rfl
      · split_ifs <;> exact subset_rfl
    | salt j a =>
      simp only [cellsOn, onCells, fixed_map] at hr
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact Set.subset_insert _ _
    | _ =>
      simp only [cellsOn, onCells, fixed_map] at hr
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact subset_rfl) q subset_rfl

/-- The record with other Commits and other leaves set. -/
def dress (u : (p.Party → Name → Salt × Sent) → p.Party → Name → Salt × Sent) (w : ((z : X.Early) → Option z.Val) → (z : X.Early) → Option z.Val)
    (G : X.Grove) : X.Grove := { G with front := { G.front with formed := u G.front.formed }, set := w G.set }
/-- The moves whose code reads neither the mode, nor the Commits formed, nor the leaves set. -/
def Plain : X.Move → Prop | .ask _ | .lock .. | .commit .. | .audit .. => False | _ => True
variable {u : (p.Party → Name → Salt × Sent) → p.Party → Name → Salt × Sent} {w : ((z : X.Early) → Option z.Val) → (z : X.Early) → Option z.Val}
theorem note_dress (F : X.Front) (made : Set Item) (x : X.Move) :
    Front.note { F with formed := u F.formed } made x = { F.note made x with formed := u (F.note made x).formed } := by
  unfold Front.note
  split <;> first | rfl | (split_ifs <;> rfl)
theorem host_plain {x : X.Move} (hx : Plain x) (G : X.Grove) (s : X.Held × Vault p × τ) :
    host C C' Q h mode key x (dress u w G, s) = (fun r => (r.1, dress u w r.2.1, r.2.2)) <$> host C C' Q h mode' key x (G, s) := by
  obtain ⟨W, V, t⟩ := s
  cases x with
  | ask | lock | commit | audit => exact hx.elim
  | keys a | shown y => rfl
  | hold j y =>
    have e : (dress u w G).front.MayHold j y = G.front.MayHold j y := rfl
    simp only [host, e]; split_ifs
    · rw [Functor.map_map]; rfl
    · rfl
  | sums j a s =>
    have e : (dress u w G).front.Audits j a = G.front.Audits j a := rfl
    have e' : (dress u w G).front.summed = G.front.summed := rfl
    simp only [host, e, e']; split_ifs <;> rfl
  | single j a =>
    have e : (dress u w G).front.Audits j a = G.front.Audits j a := rfl
    simp only [host, e]; split_ifs <;> rfl
  | judge j c => simp only [host]; split_ifs; cases c <;> rfl; rfl
  | late x =>
    have (x : X.Step) : (fun r : (x.Reply × X.Held × Vault p) × τ => (r.1.1, ({ dress u w G with front := (dress u w G).front.note ∅ (.late x) } : X.Grove),
          r.1.2.1, r.1.2.2, r.2)) <$> rear h (step C C' Q key x (W, V)) t = (fun r : x.Reply × St X τ => (r.1, dress u w r.2.1, r.2.2)) <$>
        (fun r => (r.1.1, { G with front := G.front.note ∅ (.late x) }, r.1.2.1, r.1.2.2, r.2)) <$> rear h (step C C' Q key x (W, V)) t := by
      rw [Functor.map_map]; simp only [dress, note_dress]
    cases x with
    | call y named => cases y <;> first | exact this _ | rfl
    | _ => exact this _
  | name y m n | spoil b | ready j b | pass j b K | dismiss j b => simp only [host, dress, note_dress]; rfl
theorem quiet_plain {x : X.Move} (hx : Plain x) (s : St X τ) : Reads Quiet (host C C' Q h mode key x s) := by
  obtain ⟨G, W, V, t⟩ := s
  cases x with
  | ask | lock | commit | audit => exact hx.elim
  | keys a => exact ⟨trivial, fun _ => trivial⟩
  | shown | name | spoil | ready | pass | dismiss => trivial
  | hold j y => simp only [host]; split_ifs; exacts [(quiet_rear _ _).map _, trivial]
  | sums j a s => simp only [host]; split_ifs; exacts [⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩, trivial]
  | single j a => simp only [host]; split_ifs; exacts [⟨trivial, fun _ => trivial⟩, trivial]
  | judge j c => simp only [host]; split_ifs; cases c; exacts [⟨trivial, fun _ => trivial⟩, trivial, trivial]
  | late x =>
    cases x with
    | call y named => cases y <;> first | exact (quiet_rear _ _).map _ | trivial
    | _ => exact (quiet_rear _ _).map _
/-- The result of a move, with the record dressed. -/
def dressed (f : X.Grove → X.Grove) {β : Type} (r : (β × St X τ) × Side X) : (β × St X τ) × Side X := ((r.1.1, f r.1.2.1, r.1.2.2), r.2)
theorem law_plain {x : X.Move} (hx : Plain x) (s : St X τ) (S : Side X) :
    lawWith (cellsOn ν C g one two) (host C C' Q h mode key x (dress u w s.1, s.2)) S =
      (lawWith (cellsOn ν C g one' two') (host C C' Q h mode' key x s) S).map (dressed (dress u w)) := by
  rw [host_plain (mode' := mode') hx, lawWith_map, law_quiet (one' := one') (two' := two') (quiet_plain hx _)]; rfl

/-- A mode whose run is the run of another mode with the record dressed has the same value. -/
theorem good_dress {α : Type} (A : X.Player α) (test : X.Test α) (t : τ) (f : X.Grove → X.Grove) (f₀ : f {} = {})
    (Inv : Values X → X.Grove → X.Held → Vault p → Side X → Prop) (start : ∀ g, Inv g {} {} {} {})
    (law : ∀ g x (s : St X τ) S, Inv g s.1 s.2.1 s.2.2.1 S → lawWith (cellsOn ν C g one two) (host C C' Q h mode key x (f s.1, s.2)) S =
      (lawWith (cellsOn ν C g one' two') (host C C' Q h mode' key x s) S).map (dressed f))
    (keep : ∀ g x (s : St X τ) S, Inv g s.1 s.2.1 s.2.2.1 S → ∀ r ∈ (lawWith (cellsOn ν C g one' two') (host C C' Q h mode' key x s) S).support,
      Inv g r.1.2.1 r.1.2.2.1 r.1.2.2.2.1 r.2) :
    good ν C one two (caller C C' Q h mode key A test t) = good ν C one' two' (caller C C' Q h mode' key A test t) := by
  have both (g : Values X) (x : Bytes ⊕ X.Move) (s : St X τ) (S : Side X) (i : Inv g s.1 s.2.1 s.2.2.1 S) :
      lawWith (cellsOn ν C g one two) (Ahead.beside C C' Q h mode key x (f s.1, s.2)) S =
        (lawWith (cellsOn ν C g one' two') (Ahead.beside C C' Q h mode' key x s) S).map (dressed f) ∧
      ∀ r ∈ (lawWith (cellsOn ν C g one' two') (Ahead.beside C C' Q h mode' key x s) S).support, Inv g r.1.2.1 r.1.2.2.1 r.1.2.2.2.1 r.2 := by
    rcases x with z | x
    · simp only [Ahead.beside, lawWith_map, lawWith_sample, PMF.map_comp]
      refine ⟨rfl, fun r hr => ?_⟩
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact i
    · exact ⟨law g x s S i, keep g x s S i⟩
  refine le_antisymm
    (good_le ν C h C' Q key A test t (fun g s s' => s = ((f s'.1.1, s'.1.2), s'.2) ∧ Inv g s'.1.1 s'.1.2.1 s'.1.2.2.1 s'.2)
      (fun g => ⟨by rw [f₀], start g⟩) (fun g s s' e => by rw [e.1]; exact ⟨rfl, rfl⟩) ?_)
    (good_le ν C h C' Q key A test t (fun g s' s => s = ((f s'.1.1, s'.1.2), s'.2) ∧ Inv g s'.1.1 s'.1.2.1 s'.1.2.2.1 s'.2)
      (fun g => ⟨by rw [f₀], start g⟩) (fun g s s' e => by rw [e.1]; exact ⟨rfl, rfl⟩) ?_)
  · rintro g x _ ⟨s, S⟩ ⟨rfl, i⟩
    obtain ⟨a, b⟩ := both g x s S i
    rw [under, under, a, PMF.map_comp]
    exact coupled_maps _ fun r hr => ⟨rfl, rfl, b r hr⟩
  · rintro g x ⟨s, S⟩ _ ⟨rfl, i⟩
    obtain ⟨a, b⟩ := both g x s S i
    rw [under, under, a, PMF.map_comp]
    exact coupled_maps _ fun r hr => ⟨rfl, rfl, b r hr⟩

/-- The start meets the invariant. -/
theorem base_start : Base C ({} : X.Front) {} :=
  ⟨fun _ _ b => (by rcases b with b | b | b <;> cases b), fun _ e => absurd rfl e, fun _ _ b => (by rcases b with b | b <;> cases b), nofun, nofun, nofun⟩
/-- A member that may send its Commit or is audited has locked. -/
theorem busy_of_passed {F : X.Front} {j b} (e : F.stage j b = .passed) : Busy (F.stage j b) := .inr (.inr e)

/-- The Commit on fixed cells. -/
def formAt (C' : Finset p.Party) (g : Values X) (key : Key) (F : X.Front) (V : Vault p) (a : Name) (j : p.Party) : Sent :=
  shaped C' key F V a j (g (.noise (centres C' F V a j), .noise j a)) fun l => if l ∈ (members a).erase j then g (.pad, .pad a s(j, l)) else 0
theorem law_op (x : Op X) (S : Side X) : lawWith (cellsOn ν C g one two) (op x) S = cellsOn ν C g one two x S := lawWith_call _ _ _
theorem law_leave (G : X.Grove) (j a m) (S : Side X) : lawWith (cellsOn ν C g one two) (leave mode G j a m) S = .pure
    ((secretAt g (.salt j a), match mode with | .real => G | _ => { G with set := update G.set (.leaf a j (secretAt g (.salt j a)) m) (some (G.leaf j a)) }),
      { S with sent := insert (j, a) S.sent }) := by
  rw [leave, lawWith_map, law_op, show cellsOn ν C g one two (.salt j a) S = .pure (_, _) from rfl, PMF.pure_map]
  cases mode <;> rfl
theorem law_ask (z : X.Early) (S : Side X) : lawWith (cellsOn ν C g one two) (op (.ask z)) S = .pure (askAt C g z S) := (law_op _ _).trans (cellsOn_ask ..)
theorem pure_dressed {β γ : Type} {k k' : (x : Op X) → Side X → PMF (x.Val × Side X)} {f : β × Side X → γ × Side X} {a : β} {b : γ} {S S' : Side X}
    (e : (b, S') = f (a, S)) : lawWith k (pure b : Ops X γ) S' = (lawWith k' (pure a : Ops X β) S).map f := by
  rw [lawWith_pure, lawWith_pure, PMF.pure_map, e]
theorem law_form (F : X.Front) (V : Vault p) (a j) (S : Side X) :
    lawWith (cellsOn ν C g one two) (form C' key F V a j) S = .pure (formAt C' g key F V a j, S) := by
  rw [form, lawWith_seq, law_op, show cellsOn ν C g one two (.noise j a _) S = .pure (_, S) from rfl, PMF.pure_bind, lawWith_seq,
    Locks.each_drawn _ (fun l => if l ∈ (members a).erase j then g (.pad, .pad a s(j, l)) else 0) S fun l => ?_, PMF.pure_bind]
  · rfl
  · split_ifs
    · exact law_op _ _
    · rfl
theorem law_feign (F : X.Front) (V : Vault p) (a j) (S : Side X) :
    lawWith (cellsOn ν C g true two) (feign C C' key F V a j) S = .pure (formAt C' g key F V a j, S) := by
  rw [feign, lawWith_seq, law_op, show cellsOn ν C g true two (.draw j a _) S = .pure (_, S) from rfl, PMF.pure_bind, lawWith_seq,
    Locks.each_drawn _ (fun l => if l ∈ (members a).erase j then g (.pad, .pad a s(j, l)) else 0) S fun l => ?_, PMF.pure_bind]
  · rfl
  · split_ifs
    · exact law_op _ _
    · exact law_op _ _
    · rfl
/-- The Commit reads the named points and the nonce of its attempt alone. -/
theorem formAt_congr {F F' : X.Front} {V V' : Vault p} {a} (j) (e : F'.names (some (.attempt a)) = F.names (some (.attempt a)))
    (e' : V'.nonces a = V.nonces a) : formAt C' g key F' V' a j = formAt C' g key F V a j := by
  unfold formAt shaped centres Front.at'
  rw [e, e']
/-- Updates in a row by values that depend on the place alone. -/
theorem foldl_at {γ β : Type} (k : γ → Name) (v : γ → β) (φ : Name → β) (l : List γ) (e : ∀ x ∈ l, v x = φ (k x)) (f : Name → β) (a : Name) :
    l.foldl (fun f x => update f (k x) (v x)) f a = if a ∈ l.map k then φ a else f a := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, ih fun y m => e y (List.mem_cons_of_mem _ m)]
    by_cases m : a ∈ l.map k
    · rw [if_pos m, if_pos (by simp only [List.map_cons, List.mem_cons, m, or_true])]
    · rw [if_neg m]
      by_cases c : a = k x
      · subst c; rw [update_self, if_pos (by simp), e x List.mem_cons_self]
      · rw [update_of_ne c, if_neg (by simp only [List.map_cons, List.mem_cons, m, c, or_self, not_false_iff])]
theorem mem_leaves {ε : ℝ} (ok : X.Ok ε) {a j} (m : j ∈ members a) : a ∈ X.leaves (X.batch (.attempt a)) j :=
  List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨.attempt a, ((ok.items _).2 _).2 rfl, rfl⟩, decide_eq_true m⟩

end RobustTables.Ahead.Modes
