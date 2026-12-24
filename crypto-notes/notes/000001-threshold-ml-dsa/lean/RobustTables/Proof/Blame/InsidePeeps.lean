import RobustTables.Proof.Blame.Bare
import RobustTables.Proof.Sound.Small

/-! # The calls of the cheaters of the ideal run, under fixed functions -/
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
namespace Peeping
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C} {M : Set Item} {T : X.Asked} {n : Count} {w : X.State}

theorem law_play (x : X.Move) : lawWith (onMove C' Q key g) (Firm.play x) (n, w) =
    (fixed (Sworn.low g) (Firm.move C C' Q key x w)).map fun r => (r.1, n + moveFee (.inr x), r.2) := lawWith_call _ _ _
theorem law_still {x : X.Move} {a} (h : fixed (Sworn.low g) (Firm.move C C' Q key x w) = .pure (a, w)) :
    lawWith (onMove C' Q key g) (Firm.play x) (n, w) = .pure (a, n + moveFee (.inr x), w) := by rw [law_play, h, PMF.pure_map]
theorem law_peer (x : X.Peep) : lawWith (onPeep C' Q key g M) (peer x) (T, n, w) =
    (lawWith (onMove C' Q key g) (Firm.peep M (.inr x) T) (n, w)).map fun r => (r.1.1, r.1.2, r.2) := lawWith_call _ _ _
/-- A call that is one move. -/
theorem law_move {x : X.Peep} {y : X.Move} {f : y.Reply → x.Reply} {t : y.Reply → X.Asked} (e : Firm.peep M (.inr x) T = (fun a => (f a, t a)) <$> Firm.play y) :
    lawWith (onPeep C' Q key g M) (peer x) (T, n, w) =
      (fixed (Sworn.low g) (Firm.move C C' Q key y w)).map fun r => (f r.1, t r.1, n + moveFee (.inr y), r.2) := by
  rw [law_peer, e, lawWith_map, law_play, PMF.map_comp, PMF.map_comp]; rfl
theorem peer_hash (z : Bytes) : lawWith (onPeep C' Q key g M) (call (R := Two (fun _ => Out) (Firm.Peep.Reply (X := X))) (.inl z)) (T, n, w) =
    .pure (g (.inl (.inl (.inl (.inl z)))), T, n + (1, 0, 0), w) := by
  refine (lawWith_call _ _ _).trans ?_
  simp only [under, Firm.peep, lawWith_map, lawWith_call, onMove, PMF.map_comp]
  exact PMF.pure_map _ _
theorem peer_early (z : X.Early) : lawWith (onPeep C' Q key g M) (peer (.early z)) (T, n, w) =
    .pure (Sworn.low g (.inr (.inl z)), update T z (some (Sworn.low g (.inr (.inl z)))), n + (0, 1, 0), w) :=
  (law_move (y := .ask z) (f := id) (t := fun a => update T z (some a)) rfl).trans (PMF.pure_map _ _)
/-- The call on the oracle is answered. -/
def Open' (M : Set Item) : X.Late → Prop
  | .tag v .. => ∀ y ∈ .coin v.list.coin :: v.list.items, y ∈ M
  | .weights d => ∀ y ∈ .coin d.view.list.coin :: d.view.list.items, y ∈ M
  | _ => True
theorem peep_late {z : X.Late} (h : Open' M z) : Firm.peep M (.inr (.late z)) T = (fun a => (a, T)) <$> Firm.play (.late (.ask z)) := by
  cases z with
  | tag v i j k => simp only [Firm.peep]; rw [if_pos (by exact h)]
  | weights d => simp only [Firm.peep]; rw [if_pos (by exact h)]
  | _ => rfl
theorem peer_late {z : X.Late} (h : Open' M z) : lawWith (onPeep C' Q key g M) (peer (.late z)) (T, n, w) =
    .pure (latesOf (Sworn.low g) (.inl z), T, n + (0, 1, 0), w) :=
  (law_move (y := .late (.ask z)) (f := id) (t := fun _ => T) (peep_late h)).trans (PMF.pure_map _ _)
theorem peer_masks (d : X.Dispute) : lawWith (onPeep C' Q key g M) (peer (.masks d)) (T, n, w) =
    .pure (fun e => if Meets C e then latesOf (Sworn.low g) (.inr d) e else 0, T, n + (0, 0, 1), w) :=
  (law_move (y := .late (.masks d)) (f := id) (t := fun _ => T) rfl).trans (PMF.pure_map _ _)

/-! ## The ports -/
variable {F : X.Front} {told : p.Party → Prop}
theorem port_world (src : X.Sources) (side) : lawWith (onPeep C' Q key g M) ((ports (extras g) F told).world src side) (T, n, w) =
    .pure (falseOf (Sworn.low g) (keysIn g) C F src side, T, n + (0, 0, src.disputes.length), w) := by
  have fold (l : List X.Dispute) (W : X.World) (n : Count) : lawWith (onPeep C' Q key g M)
      (l.foldlM (fun (W : X.World) d => (fun r => { W with masks := update W.masks d r }) <$> peer (.masks d)) W) (T, n, w) =
      .pure (l.foldl (fun (W : X.World) d => { W with masks := update W.masks d fun e => if Meets C e then latesOf (Sworn.low g) (.inr d) e else 0 }) W,
        T, n + (0, 0, l.length), w) := by
    induction l generalizing W n with
    | nil => exact congrArg (fun m => PMF.pure (W, T, m, w)) (add_zero n).symm
    | cons d l ih =>
      rw [List.foldlM_cons, lawWith_seq, lawWith_map, peer_masks, PMF.pure_map, PMF.pure_bind, ih]
      refine congrArg (fun m => PMF.pure (_, T, m, w)) ?_
      rw [add_assoc, List.length_cons]
      exact congrArg (n + ·) (Prod.ext rfl (Prod.ext rfl (Nat.add_comm _ _)))
  simp only [ports]
  rw [fold, foldl_masks]
  rfl
theorem port_statement {j c} (h : ∀ y ∈ (sourcesOf c).items, y ∈ M) : ∃ T' k, k ≤ 1 ∧ lawWith (onPeep C' Q key g M)
    (statement (ports (Y := Y) (extras g) F told).early (ports (extras g) F told).late F j c) (T, n, w) =
      .pure (statementOf Y (Sworn.low g) F j c, T', n + (0, k, 0), w) := by
  rcases c with (⟨a, K, s, y⟩ | _) | _ | _
  · refine ⟨update T (.blend a K s) (some (Sworn.low g (.inr (.inl (.blend a K s))))), 1, le_rfl, ?_⟩
    simp only [statement, ports, lawWith_map]
    erw [peer_early]; exact PMF.pure_map _ _
  · exact ⟨T, 0, zero_le_one, congrArg (fun m => PMF.pure (_, T, m, w)) (add_zero n).symm⟩
  · refine ⟨T, 1, le_rfl, ?_⟩
    simp only [statement, ports, lawWith_map]
    erw [peer_late (z := .lanes ..) trivial]; exact PMF.pure_map _ _
  · refine ⟨T, 1, le_rfl, ?_⟩
    simp only [statement, ports, lawWith_map]
    erw [peer_late (z := .weights _) h]; exact PMF.pure_map _ _
theorem port_more {z : Y.More C} (h : ∀ l e k, z ≠ .pad l e k) (u) :
    lawWith (onPeep C' Q key g M) ((ports (extras g) F told).extra (.inl z)) u = .pure (more g z, u) := by
  cases z with
  | pad l e k => exact (h l e k rfl).elim
  | _ => rfl
theorem port_prove (L b u j st S h) : lawWith (tower (fun z => pure (extras g z)) (onPeep C' Q key g M)) (act (.prove j st S h)) (L, b, u) =
    (talked (fun r d e => more g (.step r d e)) S st).map fun m => (m, proved L j st S h m, b, u) :=
  tower_prove _ _ L b u (fun _ _ _ => rfl) ..

/-! ## Moves -/
/-- A shift is drawn with no message. -/
theorem plus_quiet {κ l i r} (h : r ∈ (fixed (Sworn.low g) (Firm.move C C' Q key (.late (.call (.plus κ l i) fun _ => {})) w)).support) : r.1.2 = none := by
  obtain ⟨F, W, V⟩ := w
  obtain ⟨-, h⟩ := (plays_late (g := Sworn.low g) (x := .call (.plus κ l i) fun _ => {}) (r := r.1) (t := r.2) (by simp) (by simp)).1 (plays_play.2 h)
  obtain ⟨a, B, V', -, h2⟩ := (mem_step_call (x := .plus κ l i) (W := W) ⟨trivial, trivial⟩).1 h
  have e : (W.toCore.note (fun _ => {}) B (.plus κ l i) a).2 = none := by simp [Core.note, Desk.note]
  simp only [e] at h2
  rw [(Prod.mk.inj h2).1]
theorem calm_trans {s t t' : X.State} (h : Calm s t) (e : t'.1 = t.1 ∧ t'.2.1 = t.2.1 ∧ ∃ A, t'.2.2 = { t.2.2 with shifts := A }) : Calm s t' := by
  obtain ⟨A, h⟩ := h
  obtain ⟨e₁, e₂, B, e₃⟩ := e
  refine ⟨B, ?_⟩
  have v := bare_vault h
  have f := bare_front h
  refine Prod.ext (e₁.trans f) (Prod.ext ?_ ?_)
  · show _ = (bare (s.1, s.2.1, { s.2.2 with shifts := A })).2.1
    rw [← h]; simp only [bare, e₂]
  · show t'.2.2 = _
    rw [e₃, v]; rfl
/-- A move that fits is a call of the cheaters, and changes the table of shifts alone. -/
theorem law_peeping {s : X.State} {x : X.Move} (fit : Fitting (Y := Y) (C := C) M s F told (.inr (.move x))) (hx : ¬ Gone x) :
    (∀ y m k, x ≠ .name y m k) ∧ (∃ t : x.Reply → X.Asked, lawWith (onPeep C' Q key g M) (peeping x) (T, n, w) =
      (fixed (Sworn.low g) (Firm.move C C' Q key x w)).map fun r => (some r.1, t r.1, n + moveFee (.inr x), r.2)) ∧
    ∀ r ∈ (fixed (Sworn.low g) (Firm.move C C' Q key x w)).support, r.2.1 = w.1 ∧ r.2.2.1 = w.2.1 ∧ ∃ A, r.2.2.2 = { w.2.2 with shifts := A } := by
  have same {r : x.Reply × X.State} (e : r.2 = w) : r.2.1 = w.1 ∧ r.2.2.1 = w.2.1 ∧ ∃ A, r.2.2.2 = { w.2.2 with shifts := A } := e ▸ ⟨rfl, rfl, _, rfl⟩
  have one (z : X.Peep) (y : X.Move) (f : y.Reply → z.Reply) (t : y.Reply → X.Asked) (f' : z.Reply → Option y.Reply)
      (e : Firm.peep M (.inr z) T = (fun a => (f a, t a)) <$> Firm.play y)
      (k : ∀ r ∈ (fixed (Sworn.low g) (Firm.move C C' Q key y w)).support, f' (f r.1) = some r.1) :
      ∃ t : y.Reply → X.Asked, lawWith (onPeep C' Q key g M) (f' <$> peer z) (T, n, w) =
        (fixed (Sworn.low g) (Firm.move C C' Q key y w)).map fun r => (some r.1, t r.1, n + moveFee (.inr y), r.2) := by
    refine ⟨t, ?_⟩
    rw [lawWith_map, law_move e, PMF.map_comp]
    exact ext_mean fun φ => by rw [mean_map, mean_map]; exact mean_congr _ fun r hr => by rw [comp_apply, k r hr]
  cases x with
  | ask z => exact ⟨nofun, one (.early z) (.ask z) id (fun a => update T z (some a)) some rfl fun _ _ => rfl, fun r h => same (plays_ask.1 (plays_play.2 h)).2⟩
  | keys a => exact ⟨nofun, one (.keys a) (.keys a) id (fun _ => T) some (by simp only [Firm.peep]; rw [if_pos (by exact fit)]; rfl) fun _ _ => rfl,
      fun r h => same (plays_keys (plays_play.2 h))⟩
  | shown y => exact ⟨nofun, one (.shown y) (.shown y) id (fun _ => T) some rfl fun _ _ => rfl, fun r h => same (plays_shown (plays_play.2 h))⟩
  | late y =>
    refine ⟨nofun, ?_⟩
    cases y with
    | hash z => exact ⟨one (.hash z) (.late (.hash z)) id (fun _ => T) some rfl fun _ _ => rfl, fun r h => same (plays_stream (plays_play.2 h)).2⟩
    | ask z =>
      refine ⟨?_, fun r h => same (plays_asked (plays_play.2 h)).2⟩
      cases z with
      | known l => exact (hx trivial).elim
      | tag v i j k => exact one (.late (.tag v i j k)) (.late (.ask (.tag v i j k))) id (fun _ => T) some (peep_late (z := .tag v i j k) fit) fun _ _ => rfl
      | weights d => exact one (.late (.weights d)) (.late (.ask (.weights d))) id (fun _ => T) some (peep_late (z := .weights d) fit) fun _ _ => rfl
      | lanes v i t => exact one (.late (.lanes v i t)) (.late (.ask (.lanes v i t))) id (fun _ => T) some rfl fun _ _ => rfl
    | masks d => exact ⟨one (.masks d) (.late (.masks d)) id (fun _ => T) some rfl fun _ _ => rfl, fun r h => same (plays_masks (plays_play.2 h))⟩
    | probe v i j k => exact ⟨one (.probe v i j k) (.late (.probe v i j k)) id (fun _ => T) some rfl fun _ _ => rfl, fun r h => same (plays_probe (plays_play.2 h))⟩
    | pads => exact (hx trivial).elim
    | call y named =>
      obtain ⟨⟨κ, l, i, rfl⟩, rfl⟩ := fit
      refine ⟨one (.plus κ l i) (.late (.call (.plus κ l i) fun _ => {})) Prod.fst (fun _ => T) (fun r : Plus => some (r, none)) rfl fun r h => ?_, fun r h => ?_⟩
      · exact congrArg some (Prod.ext rfl (plus_quiet h).symm)
      · obtain ⟨a, b, ⟨A, c, -⟩, -⟩ := plays_plus (g := Sworn.low g) (plays_play.2 h)
        exact ⟨a, b, A, c⟩
    | _ => exact fit.elim
  | _ => exact fit.elim
theorem peeping_gone {x : X.Move} (hx : Gone x) : peeping x = pure none := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | y <;> try first | rfl | exact hx.elim
  cases y with
  | ask z => cases z <;> first | rfl | exact hx.elim
  | call z => exact hx.elim
  | _ => first | rfl | exact hx.elim
end Peeping

end RobustTables.Blame
