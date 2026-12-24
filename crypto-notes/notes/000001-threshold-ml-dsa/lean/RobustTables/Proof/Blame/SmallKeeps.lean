import RobustTables.Proof.Blame.SmallPair
import RobustTables.Proof.Blame.SmallTold
import RobustTables.Proof.Sworn.Keeps
import RobustTables.Proof.Sworn.Rows
import RobustTables.Proof.Sworn.RowWide
import RobustTables.Proof.Sworn.Fits
import RobustTables.Proof.Sound.Keeps

/-! # Moves and short calls keep the invariant of the simulated run -/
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
namespace Small
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C} {u u' : Sim Y C} {ε : ℝ}

/-- Once a source is named, the streams stay. -/
theorem streams_stay (up : Upheld C' key g u) (gr : Grows u u') {src} (n : Sworn.Named u.state.1 src) : streams u'.oath = streams u.oath := by
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 (up.first (up.tracks.1 ▸ n.1))
  simp only [streams, e, gr.fixed k e]
theorem trueVal_stays (up : Upheld C' key g u) (gr : Grows u u') (st : Stays key (low g) u.state u'.state) {x : Named' X}
    (n : Sworn.Named u.state.1 (sourcesOf x.2)) (k : Proper' x.2) : trueVal C' key g u' x = trueVal C' key g u x := by
  simp only [trueVal, streams_stay up gr n, statement_stays _ gr.later.names _ n k, (st _ n).2]
theorem Passes.mono (gr : Grows u u') {j m σ} (h : Passes u.book j m σ) : Passes u'.book j m σ :=
  ⟨gr.key ▸ h.1, h.2.imp (fun a => gr.shown a) fun a => gr.signed a⟩
theorem given_stays (gr : Grows u u') {j c t σ} (n : Sworn.Named u.state.1 (sourcesOf c)) (k : Proper' c) (h : Given g u j c t σ) : Given g u' j c t σ := by
  have e := statement_stays (Y := Y) (low g) gr.later.names j n k
  refine ⟨h.leads, e ▸ h.goes, e ▸ h.length, ?_⟩
  rw [summaryAt, e]
  exact Passes.mono gr h.passes
theorem pointsOf_stays (up : Upheld C' key g u) (gr : Grows u u') (tr : Tracks u'.up.1.1 u'.state) {z : Y.Summary C} (n : Sworn.Named u.state.1 z.sources) :
    pointsOf C' g u' z = pointsOf C' g u z := by
  have e (side) : Ledger.named u'.front z.sources side = Ledger.named u.front z.sources side :=
    (Fitting.named_congr tr.1 tr.2.1 _ _).trans ((named_stays gr.later n side).trans (Fitting.named_congr up.tracks.1 up.tracks.2.1 _ _).symm)
  simp only [pointsOf, streams_stay up gr n, falseOf, e]
/-- A step that gives no account and no answer. -/
theorem upheld_of (fine : X.Fine C C' ε) (ok : Y.Ok C) (up : Upheld C' key g u) (gr : Grows u u') (st : Stays key (low g) u.state u'.state)
    (kept : Kept C C' key (low g) u'.state) (sane : Sane C key u'.state) (tr : Tracks u'.up.1.1 u'.state) (first : u'.front.names none ≠ none → u'.oath.fixed ≠ none)
    (table : ∀ z a, u'.chains.1 z = some a → full g z = some a)
    (vals : ∀ x v, u'.chains.2 x = some v → u.chains.2 x = some v ∨ Sworn.Named u.state.1 (sourcesOf x.2) ∧ v = trueVal C' key g u x)
    (proved : u'.oath.proved = u.oath.proved) (said : u'.log.said = u.log.said) : Upheld C' key g u' := by
  refine ⟨kept, sane, tr, first, table, fun x v e => ?_, fun j => gr.key ▸ up.keys j, fun j c r e => ?_, fun j sm l e => ?_⟩
  · obtain ⟨n, w⟩ : Sworn.Named u.state.1 (sourcesOf x.2) ∧ (Proper' x.2 → v = trueVal C' key g u x) :=
      (vals x v e).elim (up.vals x v) fun a => ⟨a.1, fun _ => a.2⟩
    exact ⟨(st _ n).1, fun k => (w k).trans (trueVal_stays up gr st n k).symm⟩
  · obtain ⟨a, b, t, σ, rfl, w⟩ := up.proved j c r (proved ▸ e)
    have n := ((truth_of (rowsExact_of rowKey rowWide) p X Y C C' ε key (low g) (keysIn g) u.state j fine ok up.kept).1 c b).1
    exact ⟨a, gr.told j c b, t, σ, rfl, given_stays gr n (proper_of_told up.kept b) w⟩
  · rw [said] at e ⊢
    obtain ⟨z, a, b, c, n, w⟩ := up.said j sm l e
    exact ⟨z, a, gr.note b, c, (st _ n).1, by rw [pointsOf_stays up gr tr n]; exact w⟩

/-- The form of `Recorded` that all calls share. -/
structure Notes (u u' : Sim Y C) : Prop where
  count : u.count ≤ u'.count
  table : ∀ z a, u.chains.1 z = some a → u'.chains.1 z = some a
  vals : ∀ y v, u.chains.2 y = some v → u'.chains.2 y = some v
/-- A step of the holders by one move, with a larger record, book of signatures and oath. -/
theorem by_move (fine : X.Fine C C' ε) (ok : Y.Ok C) (up : Upheld C' key g u) (nt : Notes u u') {x : X.Move} {a}
    (mv : (a, u'.state) ∈ (fixed (low g) (Firm.move C C' Q key x u.state)).support) (hx : ∀ y m n, x = .name y m n → Residues m)
    (tr : Tracks u'.up.1.1 u'.state) (first : u'.front.names none ≠ none → u'.oath.fixed ≠ none) (ch : u'.chains = u.chains) (oath : u'.oath = u.oath)
    (log : u'.log = u.log) (note : u.note ⊆ u'.note) (k : u'.book.key = u.book.key) (signed : u.book.signed ⊆ u'.book.signed) (shown : u.book.shown ⊆ u'.book.shown) :
    Grows u u' ∧ Upheld C' key g u' := by
  obtain ⟨a₁, a₂⟩ := (Sworn.keeps p X C C' Q ε key (low g) fine).2 x _ up.kept hx _ mv
  obtain ⟨b₁, b₂⟩ := (Sound.keeps p X C C' Q ε key (low g) fine).2 (.inr x) _ a _ mv up.sane
  have gr : Grows u u' := ⟨nt.count, b₂, told_stays mv, note, nt.table, nt.vals, k, signed, shown, by rewrite [oath]; exact fun _ => id, by rw [log]; exact fun _ _ _ _ => id⟩
  exact ⟨gr, upheld_of fine ok up gr a₂ a₁ b₁ tr first (ch ▸ up.table) (fun _ _ e => .inl (ch ▸ e)) (by rw [oath]) (by rw [log])⟩
/-- A step that leaves the holders alone. -/
theorem by_still (fine : X.Fine C C' ε) (ok : Y.Ok C) (up : Upheld C' key g u) (nt : Notes u u') {O b N}
    (e : u'.up = ((u.up.1.1, O), u.log, b, N, u.state)) (fixed : ∀ k, u.oath.fixed = some k → O.fixed = some k) (proved : O.proved = u.oath.proved)
    (note : u.note ⊆ N) (k : b.key = u.book.key) (signed : u.book.signed ⊆ b.signed) (shown : u.book.shown ⊆ b.shown)
    (table : ∀ z a, u'.chains.1 z = some a → full g z = some a)
    (vals : ∀ x v, u'.chains.2 x = some v → u.chains.2 x = some v ∨ Sworn.Named u.state.1 (sourcesOf x.2) ∧ v = trueVal C' key g u x) :
    Grows u u' ∧ Upheld C' key g u' := by
  obtain ⟨n', R, f, up'⟩ := u'
  cases e
  have gr : Grows u ⟨n', R, f, (u.up.1.1, O), u.log, b, N, u.state⟩ :=
    ⟨nt.count, (Grows.refl u).later, fun _ _ => id, note, nt.table, nt.vals, k, signed, shown, fixed, fun _ _ _ _ => id⟩
  refine ⟨gr, upheld_of fine ok up gr (.refl _ _) up.kept up.sane up.tracks (fun h => ?_) table vals proved rfl⟩
  obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 (up.first h)
  exact (fixed w e).trans_ne nofun
/-- The same, where the chains stay. -/
theorem by_quiet (fine : X.Fine C C' ε) (ok : Y.Ok C) (up : Upheld C' key g u) (nt : Notes u u') (ch : u'.chains = u.chains) {N}
    (e : u'.up = (u.up.1, u.log, u.book, N, u.state)) (note : u.note ⊆ N) : Grows u u' ∧ Upheld C' key g u' :=
  by_still fine ok up nt e (fun _ => id) rfl note rfl (List.Subset.refl _) subset_rfl (ch ▸ up.table) fun _ _ e => .inl (ch ▸ e)
theorem table_update {T : Tb (Named' X) Y.Dg (Y.accounting C).Part (Y.accounting C).Coins} (h : ∀ z a, T z = some a → full g z = some a) (y) :
    ∀ z a, update T y (T y <|> full g y) z = some a → full g z = some a := fun z a e => by
  by_cases c : z = y
  · subst c
    rw [update_self] at e
    cases w : T z with
    | none => rw [w] at e; exact e
    | some v => rw [w] at e; exact h z a (w.trans e)
  · rw [update_of_ne c] at e; exact h z a e
theorem note_none (F : X.Front) (made) {y m n} (h : (F.note made (.name y m n)).names none ≠ none) : F.names none ≠ none ∨ y = none := by
  simp only [Front.note] at h
  split_ifs at h
  · by_cases c : y = none
    · exact .inr c
    · exact .inl fun e => h ((update_of_ne (Ne.symm c) ..).trans e)
  · exact .inl h
theorem moving (fine : X.Fine C C' ε) (ok : Y.Ok C) (m : Lowers C' Q key g) (up : Upheld C' key g u) (nt : Notes u u') (ch : u'.chains = u.chains) {x : X.Move} {r}
    (fair : Fair u (.inr (.move x))) (h : Step C' Q key g (.inr (.move x)) u r u') : Grows u u' ∧ Upheld C' key g u' := by
  by_cases hx : Gone x
  · exact by_quiet fine ok up nt ch (gone_move m h hx).2 (List.Subset.refl _)
  have tr := follows p X C C' Q key (low g)
  by_cases e : ∃ y k n, x = .name y k n
  · obtain ⟨y, k, n, rfl⟩ := e
    obtain ⟨a, c, -, b⟩ := moved m h (named_move y k n _)
    obtain ⟨n', R, _, w', L', b', N', s'⟩ := u'
    cases b
    refine by_move fine ok up nt c ?_ ((tr _ _ _ up.tracks _ c).1 _ _ _ rfl) (fun w => ?_) ch rfl rfl (List.Subset.refl _) rfl (List.Subset.refl _) subset_rfl
    · rintro _ _ _ ⟨⟩
      exact ⟨fun _ _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
    · rcases note_none _ _ w with w | rfl
      exacts [up.first w, fair]
  · have e' : ∀ y k n, x ≠ .name y k n := fun y k n c => e ⟨y, k, n, c⟩
    obtain ⟨a, c, -, b⟩ := moved m h (passed_move hx e' _)
    obtain ⟨n', R, _, w', L', b', N', s'⟩ := u'
    cases b
    exact by_move fine ok up nt c (fun y k n c => (e' y k n c).elim) ((tr _ _ _ up.tracks _ c).2 e') up.first ch rfl rfl (List.Subset.refl _) rfl
      (List.Subset.refl _) subset_rfl
theorem signing' (fine : X.Fine C C' ε) (ok : Y.Ok C) (m : Lowers C' Q key g) (up : Upheld C' key g u) (nt : Notes u u') (ch : u'.chains = u.chains)
    {j l d mine ψ r} (h : Step C' Q key g (.inr (.sign j l d mine ψ)) u r u') : Grows u u' ∧ Upheld C' key g u' := by
  by_cases hj : j ∈ C
  · refine by_quiet fine ok up nt ch (sure m h (a := none) ?_).2 (List.Subset.refl _)
    erw [right_deed (x := .sign ..) fun _ => nofun]
    simp only [deed, signing, if_pos hj, lawWith_map, lawWith_pure, PMF.pure_map]
  obtain ⟨S, c, w⟩ := signing_step m up.kept hj h
  obtain ⟨n', R, _, w', L', b', N', s'⟩ := u'
  dsimp only at w
  split_ifs at w <;> obtain ⟨-, e⟩ := w <;> cases e
  · exact by_move fine ok up nt c nofun up.tracks up.first ch rfl rfl (subset_noted (.sketch s(j, l) d) (more g (.sketch s(j, l) d)) u.note) rfl (List.subset_cons_self _ u.book.signed) subset_rfl
  · exact by_move fine ok up nt c nofun up.tracks up.first ch rfl rfl (List.Subset.refl _) rfl (List.Subset.refl _) subset_rfl
theorem mem_each {α : Type} {n : ℕ} {f : Fin n → PMF α} {v : Fin n → α} (h : v ∈ (each n f).support) : ∀ i, v i ∈ (f i).support := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨w, hw, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact Fin.cases ha (ih hw)
end Small
open Small

theorem keepsRest_of (marginal : Marginal) (recorded : Recorded) : KeepsRest := fun p X Y C C' Q ε key g fine ok x u r u' hx up fair h => by
  have m : Lowers C' Q key g := marginal p X Y C C' Q ε key g fine ok
  obtain ⟨n, -, t, v, ch⟩ := recorded p X Y C C' Q ε key g fine ok x u r u' h
  have nt : Notes u u' := ⟨n ▸ le_self_add, t, v⟩
  refine And.imp_right .inr ?_
  rcases x with z | x
  · exact by_quiet fine ok up nt ch ((onMoves_of marginal p X Y C C' Q ε key g fine ok u u' up).1 z r h).2 (List.Subset.refl _)
  cases x with
  | move x => exact moving fine ok m up nt ch fair h
  | ask z =>
    cases z with
    | pad l e k => obtain ⟨⟨N, a, b⟩, -⟩ := pad_step m h; exact by_quiet fine ok up nt ch b a
    | summary z => exact by_quiet fine ok up nt ch (ask_step m (fun _ _ _ e => by cases e) h).2 (subset_noted ..)
    | sketch e d => exact by_quiet fine ok up nt ch (ask_step m (fun _ _ _ e => by cases e) h).2 (subset_noted ..)
    | step n d e =>
      refine by_still fine ok up nt (ask_step m (fun _ _ _ e => by cases e) h).2 (fun _ => id) rfl (subset_noted ..) rfl (List.Subset.refl _) subset_rfl ?_ ?_ <;> rw [ch]
      exacts [table_update up.table _, fun _ _ => .inl]
    | name j c =>
      refine by_still fine ok up nt (ask_step m (fun _ _ _ e => by cases e) h).2 (fun _ => id) rfl (subset_noted ..) rfl (List.Subset.refl _) subset_rfl ?_ ?_ <;> rw [ch]
      · exact table_update up.table _
      · intro y w e
        dsimp only at e
        by_cases a : y = (j, c)
        · subst a
          rw [update_self] at e
          cases k : u.chains.2 (j, c) with
          | none => rw [k] at e; exact .inr ⟨⟨up.tracks.1 ▸ fair.1, up.tracks.1 ▸ fair.2.1⟩, (Option.some.inj e).symm⟩
          | some _ => rw [k] at e; exact .inl e
        · rw [update_of_ne a] at e; exact .inl e
  | pairs => exact by_quiet fine ok up nt ch (pairs_step m h) (List.Subset.refl _)
  | keys => exact by_quiet fine ok up nt ch (keys_step m h).2 (List.Subset.refl _)
  | secret j =>
    refine by_still fine ok up nt (secret_step m h) (fun _ => id) rfl (List.Subset.refl _) ?_ ?_ ?_ (ch ▸ up.table) fun _ _ e => .inl (ch ▸ e)
    all_goals split_ifs
    exacts [rfl, rfl, List.Subset.refl _, List.Subset.refl _, Set.subset_insert _ _, subset_rfl]
  | fix a k =>
    exact by_still fine ok up nt (fix_step m h) (fun w e => by simp only [e, Option.getD_some]) rfl (List.Subset.refl _) rfl (List.Subset.refl _) subset_rfl
      (ch ▸ up.table) fun _ _ e => .inl (ch ▸ e)
  | prove j c => exact (hx.1 j c rfl).elim
  | answer l s σ => exact (hx.2 l s σ rfl).elim
  | sign => exact signing' fine ok m up nt ch h
  | point => obtain ⟨⟨N, a, b⟩, -⟩ := pointing_step m h; exact by_quiet fine ok up nt ch b a

theorem starts : Starts := fun p X Y C C' Q ε key g fine _ b hb => by
  refine ⟨(Sworn.keeps p X C C' Q ε key _ fine).1, (Sound.keeps p X C C' Q ε key (low g) fine).1, ⟨rfl, rfl, rfl, by simp [Sim.start, Sim.state]⟩,
    fun h => (h rfl).elim, nofun, nofun, fun j => ?_, nofun, fun _ _ _ h => (h rfl).elim⟩
  obtain ⟨k, hk, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  exact mem_each hk j

end RobustTables.Blame
