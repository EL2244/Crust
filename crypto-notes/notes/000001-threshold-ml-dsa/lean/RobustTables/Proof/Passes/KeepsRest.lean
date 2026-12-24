import RobustTables.Proof.Passes.KeepsRuns
import RobustTables.Proof.Passes.KeepsSteps

/-! # Moves and short calls keep the invariant of the simulated run -/
noncomputable section
namespace RobustTables.Passes
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Both (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
set_option linter.unusedSectionVars false
open Staying
namespace Resting
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {u u' : Sim J C} {ε : ℝ}

/-- The form of `Recorded` that all calls share. -/
structure Notes (u u' : Sim J C) : Prop where
  count : u.count ≤ u'.count
  table : ∀ z a, u.chains.1 z = some a → u'.chains.1 z = some a
  vals : ∀ y v, u.chains.2 y = some v → u'.chains.2 y = some v
/-- A step of the holders by one move, with a larger record and book of signatures. -/
theorem by_move (fine : X.Fine C U.1 ε) (ok : J.Ok C) (up : Upheld U w key g u) (nt : Notes u u') {x : X.Move} {a s}
    (mv : (a, s) ∈ (fixed (low g) (Firm.move C U.1 Q key x u.state)).support) (hx : ∀ y m n, x = .name y m n → Residues m)
    (hs : ∀ i m n, x = .name (some (.attempt i)) m n → m.slot = J.R.slotOf i) {t b N}
    (e : u'.up = ((t, u.oath), u.log, b, N, ((s, u.inside.1.2), u.seats), u.trail)) (tr : Tracks t ((s, u.inside.1.2), u.seats)) (records : t.1.records = u.board.records)
    (first : t.1.front.names none ≠ none → u.oath.fixed ≠ none ∧ u.board.known ≠ none) (ch : u'.chains = u.chains)
    (note : u.note ⊆ N) (k : b.key = u.book.key) (signed : u.book.signed ⊆ b.signed) (shown : u.book.shown ⊆ b.shown) : Grows u u' ∧ Upheld U w key g u' := by
  obtain ⟨a₁, -⟩ := (Sworn.keeps p X C U.1 Q ε key (low g) fine).2 x _ up.kept hx _ mv
  obtain ⟨b₁, b₂⟩ := (Sound.keeps p X C U.1 Q ε key (low g) fine).2 (.inr x) _ a _ mv up.sane
  have rs := runs_move up.runs hs mv
  obtain ⟨n', T, f, up'⟩ := u'
  cases e
  have gr : Grows u ⟨n', T, f, (t, u.oath), u.log, b, N, ((s, u.inside.1.2), u.seats), u.trail⟩ :=
    ⟨nt.count, b₂, Blame.Small.told_stays mv, note, nt.table, nt.vals, k, signed, shown, fun _ => id, fun _ _ _ _ => id, fun _ => id, fun _ _ => id, fun _ _ => id⟩
  refine ⟨gr, upheld_of fine ok up gr a₁ b₁ (records ▸ rs) tr (fun h => ⟨(first h).1, ?_⟩) (ch ▸ up.table) (fun _ _ e => .inl (ch ▸ e)) rfl rfl⟩
  exact (tr.2.1.trans up.tracks.2.1.symm).trans_ne (first h).2
/-- A step that leaves the game below alone. -/
theorem by_still (fine : X.Fine C U.1 ε) (ok : J.Ok C) (up : Upheld U w key g u) (nt : Notes u u') {O b N}
    (e : u'.up = ((u.up.1.1, O), u.log, b, N, u.low)) (fixed : ∀ k, u.oath.fixed = some k → O.fixed = some k) (proved : O.proved = u.oath.proved)
    (note : u.note ⊆ N) (k : b.key = u.book.key) (signed : u.book.signed ⊆ b.signed) (shown : u.book.shown ⊆ b.shown)
    (table : ∀ z a, u'.chains.1 z = some a → full g z = some a)
    (vals : ∀ x v, u'.chains.2 x = some v → u.chains.2 x = some v ∨ Named u.inside (sourcesOf x.2).1 (sourcesOf x.2).2 ∧ v = trueVal U g u x) :
    Grows u u' ∧ Upheld U w key g u' := by
  obtain ⟨n', T, f, up'⟩ := u'
  cases e
  have gr : Grows u ⟨n', T, f, (u.up.1.1, O), u.log, b, N, u.low⟩ :=
    ⟨nt.count, later_refl _, fun _ _ => id, note, nt.table, nt.vals, k, signed, shown, fixed, fun _ _ _ _ => id, fun _ => id, fun _ _ => id, fun _ _ => id⟩
  refine ⟨gr, upheld_of fine ok up gr up.kept up.sane up.runs up.tracks (fun h => ⟨?_, (up.first h).2⟩) table vals proved rfl⟩
  obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 (up.first h).1
  exact (fixed v e).trans_ne nofun
/-- The same, where the chains stay. -/
theorem by_quiet (fine : X.Fine C U.1 ε) (ok : J.Ok C) (up : Upheld U w key g u) (nt : Notes u u') (ch : u'.chains = u.chains) {N}
    (e : u'.up = (u.up.1, u.log, u.book, N, u.low)) (note : u.note ⊆ N) : Grows u u' ∧ Upheld U w key g u' :=
  by_still fine ok up nt e (fun _ => id) rfl note rfl (List.Subset.refl _) subset_rfl (ch ▸ up.table) fun _ _ e => .inl (ch ▸ e)
theorem moving (fine : X.Fine C U.1 ε) (ok : J.Ok C) (m : Lowers U w Q key g) (up : Upheld U w key g u) (nt : Notes u u') (ch : u'.chains = u.chains) {x : X.Move} {r}
    (fair : Fair u (.inr (.move (.inl x)))) (h : Step U w Q key g (.inr (.move (.inl x))) u r u') : Grows u u' ∧ Upheld U w key g u' := by
  by_cases hx : Ledger.Gone x
  · exact by_quiet fine ok up nt ch (gone_move m h hx).2 (List.Subset.refl _)
  have refl := List.Subset.refl u.note
  have refl' := List.Subset.refl u.book.signed
  by_cases e : ∃ y k n, x = .name y k n
  · obtain ⟨y, k, n, rfl⟩ := e
    obtain ⟨a, s, c, -, b⟩ := moved m h (y := .name y (trim k) n) (f := fun _ => some ()) rfl
    have res : Residues (trim k) := ⟨fun _ _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
    rcases y with _ | i | i | i
    case some.attempt =>
      refine by_move (Q := Q) fine ok up nt (x := .name (some (.attempt i)) { trim k with slot := J.R.slotOf i } n) c (by rintro _ _ _ ⟨⟩; exact res) (by rintro _ _ _ ⟨⟩; rfl) b
        (Both.Passing.tracks_name (U := U) (Q := Q) (key := key) up.tracks _ _ _ c) rfl (fun v => ?_) ch refl rfl refl' subset_rfl
      exact up.first ((Blame.Small.note_none _ _ v).resolve_right nofun)
    case none =>
      exact by_move (Q := Q) fine ok up nt (x := .name none (trim k) n) c (by rintro _ _ _ ⟨⟩; exact res) nofun b
        (Both.Passing.tracks_name (U := U) (Q := Q) (key := key) up.tracks _ _ _ c) rfl (fun _ => fair) ch refl rfl refl' subset_rfl
    all_goals
      refine by_move (Q := Q) fine ok up nt (x := .name _ (trim k) n) c (by rintro _ _ _ ⟨⟩; exact res) nofun b
        (Both.Passing.tracks_name (U := U) (Q := Q) (key := key) up.tracks _ _ _ c) rfl (fun v => ?_) ch refl rfl refl' subset_rfl
      exact up.first ((Blame.Small.note_none _ _ v).resolve_right nofun)
  have e' : ∀ y k n, x ≠ .name y k n := fun y k n c => e ⟨y, k, n, c⟩
  obtain ⟨a, s, c, -, b⟩ := moved m h (y := x) (f := some) ((code_plain e' _).trans (if_neg hx))
  rcases Both.Passing.plain_cases (J := J) (C := C) (U := U) (Q := Q) (key := key) x with ⟨j, n, K, rfl⟩ | ⟨y, k, n, rfl⟩ | ⟨i, k, n, rfl⟩ | ⟨e₁, -, f⟩
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Pairs.mem_pure.1 c)
    exact by_quiet fine ok up nt ch b refl
  · exact (e' _ _ _ rfl).elim
  · obtain ⟨v, hv, e₂⟩ := Pairs.mem_map.1 c
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₂
    have tr := Both.Passing.tracks_other (U := U) (Q := Q) (key := key) (x := .late (.call (.nonce i k) n)) up.tracks e' hv
    refine by_move fine ok up nt (a := v.1) (s := v.2) hv nofun nofun b ?_ rfl up.first ch refl rfl refl' subset_rfl
    obtain ⟨⟨_ | z, z'⟩, s'⟩ := v <;> exact tr
  · rw [e₁] at c
    have tr := Both.Passing.tracks_other (U := U) (Q := Q) (key := key) up.tracks e' c
    rw [upAfter, f] at b
    exact by_move fine ok up nt c (fun y k n c => (e' y k n c).elim) (fun y k n c => (e' _ k n c).elim) b tr rfl up.first ch refl rfl refl' subset_rfl
theorem signing' (fine : X.Fine C U.1 ε) (ok : J.Ok C) (m : Lowers U w Q key g) (up : Upheld U w key g u) (nt : Notes u u') (ch : u'.chains = u.chains)
    {j l d mine ψ r} (h : Step U w Q key g (.inr (.sign j l d mine ψ)) u r u') : Grows u u' ∧ Upheld U w key g u' := by
  rcases signing_step m up.kept h with e | ⟨a, s, N, b, c, e₁, e₂, n, k, sg, sh, e⟩
  · exact by_quiet fine ok up nt ch e (List.Subset.refl _)
  · refine by_move fine ok up nt c nofun nofun e ⟨?_, up.tracks.2⟩ rfl up.first ch n k sg sh.ge
    have := up.tracks.1
    simp only [Sworn.Tracks] at this ⊢
    rw [e₁, show s.2.1.desk = u.state.2.1.desk from congrArg (·.desk) e₂]
    exact this
end Resting
open Resting

theorem keepsRest_of (marginal : Marginal) (recorded : Recorded) : KeepsRest := fun p X J _ _ C U w Q ε key g fine ok x u r u' hx up fair h => by
  have m : Lowers U w Q key g := marginal p X J C U w Q ε key g fine ok
  obtain ⟨n, -, t, v, ch⟩ := recorded p X J C U w Q ε key g fine ok x u r u' h
  have nt : Notes u u' := ⟨n ▸ le_self_add, t, v⟩
  refine And.imp_right .inr ?_
  rcases x with z | x
  · exact by_quiet fine ok up nt ch (hash_step m h) (List.Subset.refl _)
  cases x with
  | move x =>
    cases x with
    | inl x => exact moving fine ok m up nt ch fair h
    | inr x => exact (hx.2.2 x rfl).elim
  | ask z =>
    cases z with
    | pad l e k => obtain ⟨N, a, b⟩ := pad_step m h; exact by_quiet fine ok up nt ch b a
    | summary z => exact by_quiet fine ok up nt ch (ask_step m (fun _ _ _ e => by cases e) h) (Both.subset_noted ..)
    | sketch e d => exact by_quiet fine ok up nt ch (ask_step m (fun _ _ _ e => by cases e) h) (Both.subset_noted ..)
    | step n d e =>
      refine by_still fine ok up nt (ask_step m (fun _ _ _ e => by cases e) h) (fun _ => id) rfl (Both.subset_noted ..) rfl (List.Subset.refl _) subset_rfl ?_ ?_ <;> rw [ch]
      exacts [table_update up.table _, fun _ _ => .inl]
    | name j c =>
      refine by_still fine ok up nt (ask_step m (fun _ _ _ e => by cases e) h) (fun _ => id) rfl (Both.subset_noted ..) rfl (List.Subset.refl _) subset_rfl ?_ ?_ <;> rw [ch]
      · exact table_update up.table _
      · intro y v e
        dsimp only at e
        by_cases a : y = (j, c)
        · subst a
          rw [update_self] at e
          cases k : u.chains.2 (j, c) with
          | none => rw [k] at e; exact .inr ⟨named_of_stands up.tracks fair, (Option.some.inj e).symm⟩
          | some _ => rw [k] at e; exact .inl e
        · rw [update_of_ne a] at e; exact .inl e
  | pairs => exact by_quiet fine ok up nt ch (pairs_step m h) (List.Subset.refl _)
  | keys => exact by_quiet fine ok up nt ch (keys_step m h) (List.Subset.refl _)
  | secret j =>
    refine by_still fine ok up nt (secret_step m h) (fun _ => id) rfl (List.Subset.refl _) ?_ ?_ ?_ (ch ▸ up.table) fun _ _ e => .inl (ch ▸ e)
    all_goals split_ifs
    exacts [rfl, rfl, List.Subset.refl _, List.Subset.refl _, Set.subset_insert _ _, subset_rfl]
  | fix a k =>
    exact by_still fine ok up nt (fix_step m h) (fun v e => by simp only [e, Option.getD_some]) rfl (List.Subset.refl _) rfl (List.Subset.refl _) subset_rfl
      (ch ▸ up.table) fun _ _ e => .inl (ch ▸ e)
  | prove j c => exact (hx.1 j c rfl).elim
  | answer l s σ => exact (hx.2.1 l s σ rfl).elim
  | sign => exact signing' fine ok m up nt ch h
  | point => obtain ⟨N, a, b⟩ := pointing_step m h; exact by_quiet fine ok up nt ch b a

theorem starts : Starts := fun p X J _ _ C U w Q ε key g fine _ b hb => by
  refine ⟨(Sworn.keeps p X C U.1 Q ε key _ fine).1, (Sound.keeps p X C U.1 Q ε key (low g) fine).1, runs_first _,
    ⟨⟨rfl, rfl, rfl, by simp [Sim.start, Sim.inside, first, Both.first]⟩, rfl, rfl⟩, fun h => (h rfl).elim, nofun, nofun, fun j => ?_, nofun, fun _ _ _ h => (h rfl).elim⟩
  obtain ⟨k, hk, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  exact Blame.Small.mem_each hk j

end RobustTables.Passes
