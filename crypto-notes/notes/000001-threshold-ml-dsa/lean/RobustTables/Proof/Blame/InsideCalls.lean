import RobustTables.Proof.Blame.InsidePeeps
import RobustTables.Proof.Sworn.Truth
import RobustTables.Proof.Sworn.Rows
import RobustTables.Proof.Sworn.RowWide
import RobustTables.Proof.Sworn.OnPoint

/-! # One call that fits gets one reply from the simulator and from the cheaters of the ideal run -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
open MoulinCores (coupled_maps coupled_binds)
namespace Peeping
variable (Y C) in
/-- What the cheaters hold, the record of their calls, the counts and the holders. -/
abbrev Below := Y.Oath C × Log Y C × Keys Y × X.Asked × Ideal X
variable (C' : Finset p.Party) (Q : ℕ) (key : Key) (g : Fns Y C) (M : Set Item) (F : X.Front) (told : p.Party → Prop)
/-- The host of the code that the cheaters run. -/
def inHost : (x : Bytes ⊕ Y.Deed C) → Below Y C → PMF (Two (fun _ => Out) Ledger.Deed.Reply x × Below Y C) :=
  under (tower (fun z => pure (extras g z)) (onPeep C' Q key g M)) (inside C' (extras g) F told)
/-- A bound on the moves that a call costs. -/
def cost : Bytes ⊕ Y.Deed C → Count | .inl _ => (1, 0, 0) | .inr x => if x.Tries then (0, 1, 0) else (0, 1, Y.most)
/-- Both sides hold one record, and the counts are at most `k`. -/
structure Same (s : X.State) (k : Count) (a : Right Y C) (a' : Below Y C) : Prop where
  oath : a.1.2 = a'.1
  log : a.2.1 = a'.2.1
  book : a.2.2.1 = a'.2.2.1
  state : bare a.2.2.2.2.1 = bare a'.2.2.2.2.2
  count : a'.2.2.2.2.1 ≤ k
  calm : Calm s a.2.2.2.2.1
  front : a.1.1.1 = F
variable {C' Q key g M F told} {s s₁ w : X.State} {ε : ℝ} {u : X.Front × Set Item × Prop} {O : Y.Oath C} {L : Log Y C} {b : Keys Y} {N : Note Y C} {T : X.Asked} {n : Count}
theorem in_deed {x : Y.Deed C} (hx : ∀ y, x ≠ .move y) (O : Y.Oath C) (v) : inHost C' Q key g M F told (.inr x) (O, v) =
    (lawWith (tower (fun z => pure (extras g z)) (onPeep C' Q key g M)) (deed C' (ports (extras g) F told) F O True x) v).map fun r => (r.1.1, r.1.2, r.2) := by
  have e : inside C' (extras g) F told (.inr x) O = deed C' (ports (extras g) F told) F O True x := by
    cases x with
    | move y => exact (hx y rfl).elim
    | _ => rfl
  rw [inHost, under, e]
theorem told_calm (h : Calm s s₁) (j c) : Sworn.Told s₁ j c ↔ Sworn.Told s j c := by
  obtain ⟨A, h⟩ := h
  have a : s₁.1 = s.1 := congrArg (·.1) h
  have e : s₁.2.1.told = s.2.1.told := congrArg (·.2.1.told) h
  cases c <;> simp only [Sworn.Told, Sum.elim_inl, Sum.elim_inr, a, e]
theorem holding_calm (h : Calm s s₁) (j k l) : Sworn.Holding s₁ j k l ↔ Sworn.Holding s j k l := by
  obtain ⟨A, h⟩ := h
  have a : s₁.2.1.answered = s.2.1.answered := congrArg (·.2.1.answered) h
  have e : s₁.2.1.holds = s.2.1.holds := congrArg (·.2.1.holds) h
  simp only [Sworn.Holding, a, e]
theorem le_plus (n : Count) {a b c a' b' c' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') : n + (a, b, c) ≤ n + (a', b', c') :=
  add_le_add le_rfl ⟨ha, hb, hc⟩
theorem le_cost (n k : Count) : n ≤ n + k := le_add_of_nonneg_right ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
/-- The claim for one call. -/
abbrev Twin (C' : Finset p.Party) (Q : ℕ) (key : Key) (g : Fns Y C) (M : Set Item) (told : p.Party → Prop) (s : X.State) (x : Bytes ⊕ Y.Deed C)
    (u : X.Front × Set Item × Prop) (O : Y.Oath C) (L : Log Y C) (b : Keys Y) (N : Note Y C) (s₁ : X.State) (T : X.Asked) (n : Count) (w : X.State) : Prop :=
  Coupled (fun r r' => r.1 = r'.1 ∧ Same u.1 s (n + cost x) r.2 r'.2) 1 0
    (right C' Q key g x ((u, O), L, b, N, s₁, ())) (inHost C' Q key g M u.1 told x (O, L, b, T, n, w))

section Calls
variable (calm : Calm s s₁) (eq : bare s₁ = bare w)
include calm eq
theorem twin_hash (z) : Twin C' Q key g M told s (.inl z) u O L b N s₁ T n w := by
  simp only [Twin, Sworn.right, inHost, under, inside, feigned']
  rw [tower_port_map _ _ _ _ _ (inner_hash C' Q key g N s₁ z), tower_port_map _ _ _ _ _ (peer_hash z), PMF.pure_map, PMF.pure_map]
  exact .pure ⟨rfl, rfl, rfl, rfl, eq, le_rfl, calm, rfl⟩
theorem twin_move (ok : Y.Ok C) {x : X.Move} (fit : Fitting (Y := Y) (C := C) M s u.1 told (.inr (.move x))) :
    Twin C' Q key g M told s (.inr (.move x)) u O L b N s₁ T n w := by
  by_cases hx : Gone x
  · simp only [Twin, Sworn.right, inHost, under, inside, feigned', if_pos hx, peeping_gone hx, lawWith_pure, PMF.pure_map]
    rw [tower_port_map (v := none) (t' := (T, n, w)) _ _ _ _ _ rfl, PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, eq, le_cost .., calm, rfl⟩
  obtain ⟨e', ⟨t, law⟩, -⟩ := law_peeping (C' := C') (Q := Q) (key := key) (g := g) (T := T) (n := n) (w := w) fit hx
  have still := (law_peeping (C' := C') (Q := Q) (key := key) (g := g) (T := T) (n := n) (w := s₁) fit hx).2.2
  have c : feigned' C' (.inr (.move x)) (u, O) = (fun r => (some r, (u.1, seenBy u.2 x r), O)) <$> port (Ledger.play x) := by
    cases x <;> first | exact if_neg hx | exact (e' _ _ _ rfl).elim
  simp only [Twin, Sworn.right, inHost, under, inside, c, lawWith_map, tower_port, inner_play, law, PMF.map_comp]
  refine Coupled.map ((coupled_supp (move_coupled (Sworn.low g) hx eq)).mono (fun r r' h => ⟨congrArg some h.1.1, rfl, rfl, rfl, h.1.2, ?_,
    calm_trans calm (still r h.2.1), rfl⟩) le_rfl le_rfl)
  show n + moveFee (.inr x) ≤ n + cost (.inr (.move x))
  by_cases t : x.Tries = true
  · simp only [moveFee, cost, Ledger.Deed.Tries, t, if_true, le_refl]
  · simp only [moveFee, cost, Ledger.Deed.Tries, t]
    exact le_plus n le_rfl zero_le_one ok.room.2.2.1
theorem twin_ask (z : Y.More C) : Twin C' Q key g M told s (.inr (.ask z)) u O L b N s₁ T n w := by
  rw [Twin, right_deed (fun _ e => by cases e), in_deed (fun _ e => by cases e)]
  simp only [deed]
  by_cases e : ∃ l e u, z = .pad l e u
  · obtain ⟨l, e, v, rfl⟩ := e
    by_cases c : Meets C e ∧ v = keysIn g e
    · have a : lawWith (inner C' Q key g) ((falsePorts u.1).extra (.inl (.pad l e v))) (N, s₁, ()) = .pure (latesOf (Sworn.low g) (.inl (.known l)) e, N, s₁, ()) := by
        simp only [falsePorts]
        rw [lawWith_seq, inner_keys, PMF.pure_bind, if_pos c, lawWith_map]
        erw [false_late]; exact PMF.pure_map _ _
      have a' : lawWith (onPeep C' Q key g M) ((ports (extras g) u.1 told).extra (.inl (.pad l e v))) (T, n, w) =
          .pure (latesOf (Sworn.low g) (.inl (.known l)) e, T, n + (0, 1, 0), w) := by
        simp only [ports]
        rw [if_pos (by exact c), lawWith_map]
        erw [peer_late (z := .known l) trivial]; exact PMF.pure_map _ _
      rw [tower_port_map _ _ _ _ _ a, tower_port_map _ _ _ _ _ a', PMF.pure_map, PMF.pure_map]
      exact .pure ⟨rfl, rfl, rfl, rfl, eq, le_rfl, calm, rfl⟩
    · have a : lawWith (inner C' Q key g) ((falsePorts u.1).extra (.inl (.pad l e v))) (N, s₁, ()) =
          .pure (more g (.pad l e v), ⟨.pad l e v, more g (.pad l e v)⟩ :: N, s₁, ()) := by
        simp only [falsePorts]
        rw [lawWith_seq, inner_keys, PMF.pure_bind, if_neg c]
        exact inner_more ..
      have a' : lawWith (onPeep C' Q key g M) ((ports (extras g) u.1 told).extra (.inl (.pad l e v))) (T, n, w) = .pure (more g (.pad l e v), T, n, w) := by
        simp only [ports]
        rw [if_neg (by exact c)]; rfl
      rw [tower_port_map _ _ _ _ _ a, tower_port_map _ _ _ _ _ a', PMF.pure_map, PMF.pure_map]
      exact .pure ⟨rfl, rfl, rfl, rfl, eq, le_cost .., calm, rfl⟩
  · have e' : ∀ l e u, z ≠ .pad l e u := fun l w u c => e ⟨l, w, u, c⟩
    rw [tower_port_map _ _ _ _ _ (false_more u.1 e' N s₁), tower_port_map _ _ _ _ _ (port_more e' _), PMF.pure_map, PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, eq, le_cost .., calm, rfl⟩
theorem twin_small {x : Y.Deed C} (hx : x = .pairs ∨ x = .keys ∨ (∃ j, x = .secret j) ∨ ∃ a k, x = .fix a k) :
    Twin C' Q key g M told s (.inr x) u O L b N s₁ T n w := by
  rcases hx with rfl | rfl | ⟨j, rfl⟩ | ⟨a, k, rfl⟩ <;> rw [Twin, right_deed (fun _ e => by cases e), in_deed (fun _ e => by cases e)] <;> simp only [deed]
  · erw [tower_port_map _ _ _ _ _ (inner_keys C' Q key g N s₁), tower_port_map (v := keysIn g) (t' := (T, n, w)) _ _ _ _ _ rfl, PMF.pure_map, PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, eq, le_cost .., calm, rfl⟩
  · rw [lawWith_map, lawWith_map, tower_keys, tower_keys]
    simp only [PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, eq, le_cost .., calm, rfl⟩
  · split_ifs with e
    · rw [lawWith_map, lawWith_map, tower_show, tower_show]
      simp only [PMF.pure_map]
      exact .pure ⟨rfl, rfl, rfl, rfl, eq, le_cost .., calm, rfl⟩
    · simp only [lawWith_pure, PMF.pure_map]
      exact .pure ⟨rfl, rfl, rfl, rfl, eq, le_cost .., calm, rfl⟩
  · simp only [lawWith_pure, PMF.pure_map]
    exact .pure ⟨trivial, rfl, rfl, rfl, eq, le_cost .., calm, rfl⟩
theorem twin_answer (l z σ) : Twin C' Q key g M told s (.inr (.answer l z σ)) u O L b N s₁ T n w := by
  rw [Twin, right_deed (x := .answer l z σ) fun _ => nofun, in_deed (x := .answer l z σ) fun _ => nofun]
  refine Coupled.map ?_
  simp only [deed, lawWith_map]
  refine Coupled.map ?_
  unfold answering
  cases hk : O.fixed with
  | none => exact .pure ⟨rfl, rfl, rfl, rfl, eq, le_cost .., calm, rfl⟩
  | some k =>
    simp only [Option.elim_some]
    split_ifs with c
    swap
    · exact .pure ⟨rfl, rfl, rfl, rfl, eq, le_cost .., calm, rfl⟩
    rw [tower_port_seq _ _ _ _ _ (false_more u.1 (z := .summary z) (fun _ _ _ => nofun) N s₁),
      tower_port_seq _ _ _ _ _ (port_more (z := .summary z) (fun _ _ _ => nofun) _), Pointing.check_seq, Pointing.check_seq]
    split_ifs with pass
    swap
    · exact .pure ⟨rfl, rfl, rfl, rfl, eq, le_cost .., calm, rfl⟩
    rw [tower_port_seq _ _ _ _ _ (false_world C' Q key g _ s₁ u.1 z.sources k.1), tower_port_seq _ _ _ _ _ (port_world z.sources k.1),
      lawWith_map, lawWith_map, tower_answer, tower_answer, PMF.map_comp, PMF.map_comp]
    exact coupled_maps _ fun v _ => ⟨rfl, rfl, rfl, rfl, eq, le_plus n le_rfl zero_le_one c.2.1.2.2, calm, rfl⟩
theorem twin_point (ok : Y.Ok C) (i j l d ψ ψ' σ σ') : Twin C' Q key g M told s (.inr (.point i j l d ψ ψ' σ σ')) u O L b N s₁ T n w := by
  rw [Twin, right_deed (x := .point ..) fun _ => nofun, in_deed (x := .point ..) fun _ => nofun]
  simp only [deed, lawWith_map, PMF.map_comp, pointing]
  rcases O.fixed with _ | f
  · simp only [Option.elim_none, lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, eq, le_cost .., calm, rfl⟩
  simp only [Option.elim_some]
  split_ifs with c
  swap
  · simp only [lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, eq, le_cost .., calm, rfl⟩
  rw [tower_port_seq _ _ _ _ _ (false_more u.1 (z := .sketch s(j, l) d) (fun _ _ _ => nofun) N s₁),
    tower_port_seq _ _ _ _ _ (port_more (z := .sketch s(j, l) d) (fun _ _ _ => nofun) _), Pointing.check_seq, Pointing.check_seq, Pointing.check_seq, Pointing.check_seq]
  split_ifs
  · rw [tower_port_map _ _ _ _ _ (false_world C' Q key g _ s₁ u.1 _ _), tower_port_map _ _ _ _ _ (port_world _ _), PMF.pure_map, PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, eq, le_plus n le_rfl zero_le_one ok.room.2.2.1, calm, rfl⟩
  · simp only [lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, eq, le_cost .., calm, rfl⟩
theorem twin_sign (kept : Kept C C' key (Sworn.low g) s₁) {j l d mine ψ} (fit : Fitting (Y := Y) (C := C) M s u.1 told (.inr (.sign j l d mine ψ))) :
    Twin C' Q key g M told s (.inr (.sign j l d mine ψ)) u O L b N s₁ T n w := by
  rw [Twin, right_deed (x := .sign ..) fun _ => nofun, in_deed (x := .sign ..) fun _ => nofun]
  simp only [deed, lawWith_map, PMF.map_comp, signing]
  by_cases hj : j ∈ C
  · simp only [if_pos hj, lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, eq, le_cost .., calm, rfl⟩
  obtain ⟨S, e⟩ := fixed_sign C' Q key g s₁ j d.view.list.coin l
  have e' : lawWith (inner C' Q key g) ((falsePorts u.1).holds j d.view.list.coin l) (N, s₁, ()) =
      .pure (Sworn.Holding s₁ j d.view.list.coin l, N, (s₁.1, { s₁.2.1 with signed := S }, s₁.2.2), ()) :=
    (inner_play C' Q key g N s₁ _).trans (by rw [e, PMF.pure_map])
  have same : (Sworn.Told s₁ j (.inr (.row d mine ψ)) ∧ Sworn.Holding s₁ j d.view.list.coin l) ↔ (told j ∧ told j) := by
    rw [told_calm calm, holding_calm calm, and_self]; exact (fit hj).symm
  simp only [if_neg hj]
  rw [tower_port_seq _ _ _ _ _ (false_told C' Q key g N kept hj u.1 _), tower_port_seq _ _ _ _ _ e',
    tower_port_seq (v := told j) (t' := (T, n, w)) _ _ _ _ _ rfl, tower_port_seq (v := told j) (t' := (T, n, w)) _ _ _ _ _ rfl]
  by_cases c : told j ∧ told j
  swap
  · simp only [if_neg c, if_neg (same.not.2 c), lawWith_pure, PMF.pure_map]
    exact .pure ⟨rfl, rfl, rfl, rfl, eq, le_cost .., calm, rfl⟩
  rw [if_pos c, if_pos (same.2 c), tower_port_seq _ _ _ _ _ (false_more u.1 (z := .sketch s(j, l) d) (fun _ _ _ => nofun) N _),
    tower_port_seq _ _ _ _ _ (port_more (z := .sketch s(j, l) d) (fun _ _ _ => nofun) _), tower_sign, tower_sign, PMF.map_comp, PMF.map_comp]
  exact coupled_maps _ fun σ _ => ⟨rfl, rfl, rfl, rfl, eq, le_cost .., calm, rfl⟩
theorem twin_prove (fine : X.Fine C C' ε) (ok : Y.Ok C) (kept : Kept C C' key (Sworn.low g) s₁) (names : u.1.names = s₁.1.names)
    (named : ∀ y, u.1.names (some y) ≠ none → y ∈ M) {j c} (fit : Fitting (Y := Y) (C := C) M s u.1 told (.inr (.prove j c))) :
    Twin C' Q key g M told s (.inr (.prove j c)) u O L b N s₁ T n w := by
  obtain ⟨fix, done⟩ := O
  rw [Twin, right_deed (x := .prove j c) fun _ => nofun, in_deed (x := .prove j c) fun _ => nofun]
  refine Coupled.map ?_
  simp only [deed, proving]
  cases fix with
  | none => exact .pure ⟨rfl, rfl, rfl, rfl, eq, le_cost .., calm, rfl⟩
  | some k =>
  cases old : done j c with
  | some r => exact .pure ⟨rfl, rfl, rfl, rfl, eq, le_cost .., calm, rfl⟩
  | none =>
  simp only [Option.elim_some, Option.elim_none]
  by_cases hj : j ∈ C
  · simp only [if_pos hj]; exact .pure ⟨rfl, rfl, rfl, rfl, eq, le_cost .., calm, rfl⟩
  simp only [if_neg hj]
  have same : Sworn.Told s₁ j c ↔ told j := (told_calm calm j c).trans (fit hj).symm
  rw [tower_port_seq _ _ _ _ _ (false_told C' Q key g N kept hj u.1 c), tower_port_seq (v := told j) (t' := (T, n, w)) _ _ _ _ _ rfl]
  by_cases t : told j
  swap
  · simp only [if_neg t, if_neg (same.not.2 t)]; exact .pure ⟨rfl, rfl, rfl, rfl, eq, le_cost .., calm, rfl⟩
  simp only [if_pos t, if_pos (same.2 t)]
  have known := ((truth_of (rowsExact_of rowKey rowWide) p X Y C C' ε key (Sworn.low g) (keysIn g) s₁ j fine ok kept).1 c (same.2 t)).1
  obtain ⟨T', i, hi, st⟩ := port_statement (C' := C') (Q := Q) (key := key) (g := g) (M := M) (T := T) (n := n + (0, 0, (sourcesOf c).disputes.length)) (w := w)
    (F := u.1) (told := told) (j := j) (c := c) fun y hy => named y (names ▸ known.2 y hy)
  have le : n + (0, 0, (sourcesOf c).disputes.length) + (0, i, 0) ≤ n + cost (Y := Y) (C := C) (.inr (.prove j c)) := by
    rw [add_assoc]
    refine le_plus n le_rfl (by simpa using hi) (le_trans ?_ ok.room.2.2.1)
    rcases c with (_ | _) | _ | _ <;> simp [sourcesOf]
  rw [tower_port_seq _ _ _ _ _ (false_world C' Q key g N s₁ u.1 _ _), tower_port_seq _ _ _ _ _ (false_statement C' Q key g N s₁ rfl j c),
    tower_port_seq _ _ _ _ _ (false_more u.1 (z := .name j c) (fun _ _ _ => nofun) N s₁),
    tower_port_seq _ _ _ _ _ (port_world _ _), tower_port_seq _ _ _ _ _ st, tower_port_seq _ _ _ _ _ (port_more (z := .name j c) (fun _ _ _ => nofun) _),
    lawWith_seq, lawWith_seq, false_prove, port_prove, PMF.bind_map, PMF.bind_map]
  refine coupled_binds _ fun t _ => ?_
  cases t with
  | none => exact .pure ⟨rfl, rfl, rfl, rfl, eq, le, calm, rfl⟩
  | some t =>
    simp only [comp_apply, Option.elim_some, LawfulMonad.bind_assoc]
    rw [tower_port_seq _ _ _ _ _ (false_more u.1 (z := .summary _) (fun _ _ _ => nofun) _ s₁),
      tower_port_seq _ _ _ _ _ (port_more (z := .summary _) (fun _ _ _ => nofun) _),
      lawWith_seq, lawWith_seq, lawWith_map, lawWith_map, tower_sign, tower_sign]
    simp only [PMF.map_comp, PMF.bind_map]
    exact coupled_binds _ fun σ _ => .pure ⟨rfl, rfl, rfl, rfl, eq, le, calm, rfl⟩
end Calls
theorem twin (fine : X.Fine C C' ε) (ok : Y.Ok C) (kept : Kept C C' key (Sworn.low g) s₁) (names : u.1.names = s₁.1.names)
    (named : ∀ y, u.1.names (some y) ≠ none → y ∈ M) (calm : Calm s s₁) (eq : bare s₁ = bare w) {x} (fit : Fitting (Y := Y) (C := C) M s u.1 told x) :
    Twin C' Q key g M told s x u O L b N s₁ T n w := by
  rcases x with z | x
  · exact twin_hash calm eq z
  cases x with
  | move y => exact twin_move calm eq ok fit
  | ask z => exact twin_ask calm eq z
  | prove => exact twin_prove calm eq fine ok kept names named fit
  | answer => exact twin_answer calm eq _ _ _
  | sign => exact twin_sign calm eq kept fit
  | point => exact twin_point calm eq ok _ _ _ _ _ _ _ _
  | _ => exact twin_small calm eq (by simp)
end Peeping

end RobustTables.Blame
