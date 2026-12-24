import Graupel.Witness.Resharing.ReleaseCounts
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: a run with the record in the game of signing is one at a committee of the line -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_bind sure_skip sure_all sure_pure sure_serve_bind sure_leaves Dealt Kept' Noted Prepared forged)
open Graupel.Reshare.Release (Entry entries)
open Graupel.Live (dealtBy)
set_option maxRecDepth 100000
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {g : (z : Oracles) → z.Ans}
  {α : Type} {κ : Keys} {a : Fin (L.t 0 - 1) → RQ} {W : Conf F} {l' : List (Entry L)} {S : Finset Party} {c : L.Place} {n m : ℕ}
  {v : Graupel.Control.Conf F.base (L.t c) (L.n c)} {l : List Graupel.Release.Entry} {D : Dealt} {old : List (Event (scheme F))} {own : Own F}
attribute [local irreducible] rings

variable (C c S W own) in
/-- U is a run in which the game holds all signers, with the states of W and of the adversary. -/
structure Shadow (U : Conf F) : Prop where
  state : ∀ j ∈ S, U.state (c, j) = cur C W own.1 (c, j)
  started : ∀ j ∈ S, ∀ run, (∃ x, U.log.Started (c, j) (run + 1) x) ↔
    if (c, j) ∈ C then (j, run) ∈ own.2 else ∃ x, W.log.Started (c, j) (run + 1) x
variable (C κ a c S n D old v l W l' own) in
/-- The two games side by side, with their logs and records. -/
structure Tied : Prop where
  beside : ∃ U, Beside c S n v U ∧ Shadow C W S c own U
  short : (taken W.log).length + n < 2 ^ 30
  corrupt : ∀ s, W.log.Corrupt s ↔ s ∈ C
  held : Kept' D v
  kept : Release.Kept κ a fun s => (W.state s).1
  record : ∀ e ∈ l, (c, e.1) ∉ C → ((c, e.1), e.2.1 + 1, e.2.2) ∈ l'
  up : ∀ j run x o n, .step j run x o n ∈ v.log.events → n = Graupel.notes o ∧ ((c, j) ∉ C → ∃ o' pk,
    .step (c, j) (run + 1) (raised c x) o' (notes pk o') ∈ W.log.events ∧ (o ≠ Output.refused → o' = .inl o))
  down : ∀ s run q, W.log.Started s run (.sign q) → ∃ j ∈ S, s = (c, j)
  grow : old ⊆ W.log.events
theorem does_of_answer {U : Conf F} {i run x Q} (ok : ¬ U.log.Corrupt i ∧ (model F).allows U.log i run x ∧ (x.isLeft → ∀ t, ¬ U.log.Started i run t))
    (h : Sure g ((model F).answer (.step i run x) U) Q) : DoesAt g run (U.state i) x fun z => ∃ U' : Conf F,
      Q (some (z.1, notes (U.state i).1.table.pk z.1), U') ∧ U'.log = U.log.add (.step i run x z.1 (notes (U.state i).1.table.pk z.1)) ∧
        U'.state i = z.2 ∧ ∀ j, j ≠ i → U'.state j = U.state j := by
  rw [Model.answer, if_pos ok] at h
  have h := sure_of_serve (a := fun | .inl z => g z | .inr e => e.elim)
    (by rintro (_ | e); exacts [rfl, e.elim]) (sure_bind.1 (h () ((PMF.mem_support_pure_iff ..).2 rfl)))
  exact (sure_map.1 (sure_of_via (a := g) (fun _ => by exact rfl) h)).mono fun y u => ⟨_, u, rfl, dif_pos rfl, fun _ ne => dif_neg ne⟩
theorem said_below (v : Graupel.Control.Conf F.base (L.t c) (L.n c)) (j run x) :
    Sure (inner g) ((Graupel.model F.base (L.t c) (L.n c)).answer (.step j run x) v) fun r => r.1 = none ∧ r.2.log = v.log ∨
      ∃ o, r.1 = some (o, Graupel.notes o) ∧ r.2.log = v.log.add (.step j run x o (Graupel.notes o)) := by
  by_cases ok : ¬ v.log.Corrupt j ∧ (Graupel.model F.base _ _).allows v.log j run x ∧ (x.isLeft → ∀ t, ¬ v.log.Started j run t)
  swap; · rw [Model.answer, if_neg ok]; exact .inl ⟨rfl, rfl⟩
  cases e : input (v.state j).secrets x with
  | some x' =>
    exact (Graupel.Control.answer_step (Q := fun _ => True) ok e (sure_all _ fun _ => trivial)).mono
      fun r ⟨o, _, said, log, _⟩ => .inr ⟨o, said, log⟩
  | none =>
    rw [Model.answer, if_pos ok]
    refine sure_skip fun _ => ?_
    simp only [Graupel.scheme, e, Option.elim]
    exact .inr ⟨_, rfl, rfl⟩
variable {F' : Primitives E} {b : Fin (L.t c - 1) → RQ} {K : Party × Party → Key}
theorem entry_up (fits : Fits C) (h : Tied C κ a W l' S c n v l (dealtBy F' (L.t c) (L.n c) κ b K) old own) {j run x} (m : j ∈ S)
    (honest : (c, j) ∉ C)
    {y : Option ((Output ⊕ Reply kem.CT) × List (Note (types L kem.EK)))} {e} (mem : e ∈ Graupel.Release.entries F.base _ _ v (.step j run x)
      (y.map fun y => let o := y.1.elim id fun _ => Output.refused; (o, Graupel.notes o))) :
    ((c, e.1), e.2.1 + 1, e.2.2) ∈ entries F (fun s => (W.state s).1) (.step (c, j) (run + 1) (raised c x)) y := by
  obtain ⟨_, _, vs, t, rid, view, live, b', k, v', same, told, ⟨mk, value⟩, o, rfl⟩ := Graupel.Control.Inside.mem_entries' mem
  cases same
  obtain ⟨u, n', rfl⟩ : ∃ u n', y = some (.inl (.responseShares u), n') := by
    rcases y with _ | ⟨(_ | _ | _ | _ | _ | _ | _ | _ | _) | _, _⟩ <;> first | exact ⟨_, _, rfl⟩ | cases mem
  obtain ⟨U, near, shadow⟩ := h.beside
  obtain ⟨st, held, state, -⟩ := near.state j m
  rw [shadow.state j m, cur, if_neg honest] at held state
  have many := (h.held j).run run
  rw [told] at many
  have sum := Graupel.Release.phase_sum (state := v.state) (S := t.signers) (c := b) (ok := κ.ok) (fits.2 c).1 many.1
    fun i _ => (h.held i).secrets ▸ ⟨rfl, rfl⟩
  rw [state] at told o ⊢
  unfold Graupel.Release.Opens Graupel.Release.plaintext at o
  rw [sum, sum] at o
  simp only [raised, entries, held, Option.elim, show st.run (run + 1) = _ from told]
  refine List.mem_filterMap.2 ⟨b', List.mem_finRange _, ?_⟩
  rw [mk, value, Option.bind_some, Option.bind_some]
  exact if_pos ⟨(reads_key fits h.kept ..).trans o.1, (reads_key fits h.kept ..).trans o.2⟩
theorem noted_played (fits : Fits C) {p : Graupel.Control.Player F.base (L.t c) (L.n c) α} {P} (tame : Tame S p n)
    (h : Tied C κ a W l' S c (n + m) v l (dealtBy F' (L.t c) (L.n c) κ b K) old own) (run : Noted (inner g) p v l P) :
    Sure g ((p.serve (playing F C c) own).serve (host F) (W, l')) fun r => ∃ v' l₁,
      Tied C κ a r.2.1 r.2.2 S c m v' l₁ (dealtBy F' (L.t c) (L.n c) κ b K) old r.1.2 ∧ P (r.1.1, v', l₁) := by
  induction p generalizing v W n l l' own with
  | ret => exact ⟨v, l, { h with
      beside := h.beside.imp fun _ u => ⟨u.1.less (Nat.le_add_left ..), u.2⟩, short := by have := h.short; dsimp only; omega }, run⟩
  | draw _ _ ih => exact fun x mx => ih x (tame x) h (run x mx)
  | ask x k ih => cases x with
    | oracle z => exact ih _ (tame _) h run
    | corrupt | ideal => exact tame.elim
    | step j ρ x =>
      obtain ⟨mj, names, pos, tame⟩ := tame
      obtain ⟨U, near, shadow⟩ := h.beside
      have short := h.short
      have both := Beside.step (n := n - 1 + m) (near.less (by omega)) mj names (((sure_map.1 (sure_bind.1 run)).and
        (said_below v j ρ x)).and (h.held.move _))
      show Sure g ((playing F C c (.step j ρ x) own >>= fun y => (k y.1).serve (playing F C c) y.2).serve (host F) (W, l')) _
      rw [playing]
      by_cases new : (raised (kem := kem) c x).isLeft → ∀ t, ¬ U.log.Started (c, j) (ρ + 1) t
      swap
      · rw [answer_refused new] at both
        obtain ⟨v', near', ⟨next, below⟩, held⟩ := both
        obtain ⟨left, began⟩ := Classical.not_imp.1 new
        have began := (shadow.started j mj ρ).1 (by simpa using began)
        have log : v'.log = v.log := below.elim (·.2) fun ⟨_, e, _⟩ => nomatch e
        have tied : Tied C κ a W l' S c (n - 1 + m) v' l (dealtBy F' (L.t c) (L.n c) κ b K) old own :=
          ⟨⟨U, near', shadow⟩, by omega, h.corrupt, held, h.kept, h.record, log ▸ h.up, h.down, h.grow⟩
        have empty : Graupel.Release.entries F.base _ _ v (.step j ρ x) none = [] := by unfold Graupel.Release.entries; split <;> simp_all
        dsimp only [Option.map_none] at next
        rw [empty] at next
        by_cases bad : (c, j) ∈ C
        · rw [if_neg (not_not.2 bad), if_pos ⟨(left_raised x).symm.trans left, (if_pos bad).mp began⟩]
          exact ih _ (tame _) tied next
        rw [if_pos bad]
        refine sure_bind.2 (sure_map.2 ?_)
        rw [answer_refused fun u => let ⟨t, s⟩ := (if_neg bad).mp began; u left t s]
        have empty' : entries F (fun s => (W.state s).1) (.step (c, j) (ρ + 1) (raised c x)) none = [] := by unfold entries; split <;> simp_all
        show Sure g (((k none).serve (playing F C c) own).serve (host F) 
          (W, entries F (fun s => (W.state s).1) (.step (c, j) (ρ + 1) (raised c x)) none ++ l')) _
        rw [empty']
        exact ih _ (tame _) tied next
      have does := does_of_answer ⟨(near.clean j mj).2, allows_any (by have := near.short.2; omega) .., new⟩ both
      rw [shadow.state j mj] at does
      have other {i} (ne : i ≠ j) : ((c, i) : Seat L) ≠ (c, j) := fun e => ne (congrArg Prod.snd e)
      by_cases bad : (c, j) ∈ C
      · rw [if_neg (not_not.2 bad), if_neg fun u => let ⟨t, s⟩ := (shadow.started j mj ρ).2 ((if_pos bad).mpr u.2)
          new ((left_raised x).trans u.1) t s, bind_map_left]
        rw [cur, if_pos bad] at does
        refine sure_serve_bind.2 ((hosted_oracles does).mono ?_)
        rintro ⟨y, _⟩ ⟨⟨U', ⟨v', near', ⟨next, below⟩, held⟩, log, mine, rest⟩, ⟨⟩⟩
        dsimp only at near' next below held log mine rest ⊢
        refine ih _ (tame _) ⟨⟨U', near', fun i mi => ?_, fun i mi run => ?_⟩, by omega, h.corrupt, held, h.kept,
          fun e u honest => (List.mem_append.1 u).elim (fun u => ?_) fun u => h.record e u honest, ?_, h.down, h.grow⟩ next
        · by_cases e : i = j
          · subst e; rw [mine, cur, if_pos bad]; exact (update_self (c, i) _ own.1).symm
          · rw [rest _ (other e), shadow.state i mi]; exact congrArg (ite _ · _) (update_of_ne (other e) _ own.1).symm
        · rw [log]
          refine started_iff.trans ?_
          erw [shadow.started i mi run, left_raised]
          dsimp only
          by_cases e : i = j
          · subst e
            simp only [if_pos bad]
            split_ifs with left
            · exact ⟨fun u => u.elim (.tail _) fun e => Nat.succ.inj e.2.1 ▸ .head _, fun u => (List.mem_cons.1 u).elim
                (fun e => .inr ⟨trivial, congrArg (·.2 + 1) e, left⟩) .inl⟩
            · exact or_iff_left fun e => left e.2.2
          · have : ((c, i) : Seat L) ≠ (c, j) := other e
            split_ifs <;> simp [e, this]
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, same, -, -, -, rfl⟩ := Graupel.Control.Inside.mem_entries' u
          cases same
          exact (honest bad).elim
        · rcases below with ⟨⟨⟩, -⟩ | ⟨o, said, log'⟩
          rw [log']
          intro i ρ' x' o₁ n₁ ev
          rcases List.mem_cons.1 ev with e | ev
          · cases e; exact ⟨rfl, fun u => (u bad).elim⟩
          · exact h.up _ _ _ _ _ ev
      rw [if_pos bad]
      rw [cur, if_neg bad] at does
      refine sure_bind.2 (sure_map.2 (((answer_stepAt ⟨(h.corrupt _).not.2 bad, allows_any (by omega) .., fun l t s =>
        let ⟨t', s'⟩ := (shadow.started j mj ρ).2 ((if_neg bad).mpr ⟨t, s⟩); new l t' s'⟩ does).and
          (sure_leaves (Release.stays F _ W h.kept))).mono ?_))
      rintro ⟨y, W'⟩ ⟨⟨o', ⟨U', ⟨v', near', ⟨next, below⟩, held⟩, log, mine, rest⟩, said, log', same⟩, kept⟩
      obtain ⟨⟨_, n'⟩, rfl, rfl⟩ := Option.map_eq_some_iff.1 said
      dsimp only at near' next below held log mine rest log' same kept
      refine ih _ (tame _) ⟨⟨U', near', fun i mi => ?_, fun i mi run => ?_⟩, by
          have : (taken W'.log).length = (taken W.log).length + 1 := (congrArg (taken · |>.length) log').trans (taken_add ..)
          show (taken W'.log).length + _ < _
          omega,
        fun s => by rw [log']; exact corrupt_add.trans (h.corrupt s), held, kept, fun e u honest => (List.mem_append.1 u).elim
          (fun u => List.mem_append_left _ (entry_up (y := some (_, n')) fits h mj bad u)) fun u => List.mem_append_right _ (h.record e u honest),
        ?_, fun s ρ' q u => (started_add (log' ▸ u)).elim (h.down _ _ _) fun e => ⟨j, mj, e.1⟩, log' ▸ List.subset_cons_of_subset _ h.grow⟩ next
      · by_cases e : i = j
        · subst e; rw [mine, cur, if_neg bad]
        · rw [rest _ (other e), shadow.state i mi]; unfold cur; split_ifs; exacts [rfl, (same _ (other e)).symm]
      · rw [log]
        refine started_iff.trans ?_
        rw [shadow.started i mi run, log']
        split_ifs with u
        · exact or_iff_left fun e => bad (e.1 ▸ u)
        · exact started_iff.symm
      · rcases below with ⟨⟨⟩, -⟩ | ⟨o, said', log''⟩
        rw [log'', log']
        intro i ρ' x' o₁ n₁ ev
        rcases List.mem_cons.1 ev with e | ev
        · cases e
          refine ⟨rfl, fun _ => ⟨_, _, .head _, fun ne => ?_⟩⟩
          cases said'
          rename_i o₂ _
          cases o₂
          exacts [rfl, (ne rfl).elim]
        · exact (h.up _ _ _ _ _ ev).imp_right fun u honest => let ⟨o₂, pk', ev, e⟩ := u honest; ⟨o₂, pk', .tail _ ev, e⟩

/-! ## The committee that holds the key -/
variable {r : L.Place} {t : Task} {I : Finset Attempt}
theorem plays_hosted {p : Player F α} {P} (h : Plays g p W P) : Sure g (p.serve (host F) (W, l')) fun r => P (r.1, r.2.1) := by
  induction p generalizing W l' with
  | ret => exact h
  | draw q f ih => exact fun b m => ih b (h b m)
  | ask x f ih => exact sure_bind.2 (sure_map.2 ((sure_bind.1 h).mono fun r u => ih r.1 u))
variable (C) in
/-- The states of the game and of the adversary, with an empty log. -/
def joint (W : Conf F) (loc : Seat L → (scheme F).State) : Conf F := ⟨⟨W.log.pub, []⟩, cur C W loc, ()⟩
variable (κ r t) in
/-- The signers in committee r stand as the parties of the dealer's sharing D of the same key. -/
def Stands (W : Conf F) (D : Dealt) : Prop := (∃ hd b K, D = dealtBy (Live.named F.base hd) (L.t r) (L.n r) κ b K) ∧
  Beside r t.signers 2048 (D.start F.base ∅) W
variable (C κ a r t) in
structure Reached (W : Conf F) (loc : Seat L → (scheme F).State) : Prop where
  stands : ∃ D, Stands κ r t (joint C W loc) D
  kept : Release.Kept κ a fun s => (W.state s).1
  shape : ∃ pub cmd, Shape pub C 2048 cmd W.log ∧ ∀ q, ¬ cmd (.sign q)
  free : ∀ s run, Free W.log s (run + 1)
  line : ∀ W' : Conf F, W.log.events ⊆ W'.log.events → (model F).Line W'.log true ⟨κ.table.pk, committee 0⟩ ⟨κ.table.pk, committee r⟩
theorem beside_start {loc} (state : ∀ j ∈ S, ∃ st, (cur C W loc (c, j)).1.held = some st ∧
    D.state E (L.t c) (L.n c) j = lowered (cur C W loc (c, j)).2.1.held st ∧ (cur C W loc (c, j)).1.seat = (c, j) ∧
      (cur C W loc (c, j)).1.table = st.secrets.table ∧ st.secrets.T = L.t c ∧ st.secrets.N = L.n c)
    (table : D.table = W.log.pub.1) : Beside c S 2048 (D.start F.base ∅) (joint C W loc) :=
  ⟨state, fun i mi => ⟨by simp [Dealt.start, Log.Corrupt], List.not_mem_nil⟩,
    fun i _ run => iff_of_false (fun ⟨_, _, _, z⟩ => by simp [Dealt.start] at z) fun ⟨_, _, _, z⟩ => List.not_mem_nil z,
    ⟨by simp [Dealt.start], by show 0 + 2048 < _; norm_num⟩, table⟩
theorem some_honest (tol : Tolerated C r) (many : L.t r ≤ #t.signers) (good : ∀ i ∈ t.signers, i.val < L.n r) : ∃ i ∈ t.signers, (r, i) ∉ C := by
  by_contra! all
  exact (many.trans (card_le_card fun i m => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, r, rfl, all i m⟩, good i m⟩)).not_gt tol
theorem sure_reached (fits : Fits C) (tol : Tolerated C r) (h : Signing C S r t I) {k} (m : Matched k) (short : Short κ) :
    Sure g ((reaching F C S r κ.table fun s => (shown C (start F C k κ a).state s).getD (dflt F κ.table)).serve (host F) (start F C k κ a, []))
      fun y => Reached C κ a r t y.2.1 y.1 := by
  obtain ⟨move, many, -, good, -⟩ := h
  refine Sure.mono (Sure.and (noted_moves (c := Asks r t False) (K := fun _ => True) (fun _ _ _ u => u.1 _ _ _ rfl) (fun _ _ _ _ _ _ _ => trivial)
    (asks_reaching ..) (steady_start k) fun _ _ => trivial) (plays_hosted (P := fun y => (∃ D, Stands κ r t (joint C y.2 y.1) D) ∧
      (∃ pub cmd, Shape pub C 2048 cmd y.2.log ∧ ∀ q, ¬ cmd (.sign q)) ∧ (∀ s run, Free y.2.log s (run + 1)) ∧
        ∀ W' : Conf F, y.2.log.events ⊆ W'.log.events → (model F).Line W'.log true ⟨κ.table.pk, committee 0⟩ ⟨κ.table.pk, committee r⟩) ?_))
    fun _ u => ⟨u.2.1, u.1.1.2, u.2.2.1, u.2.2.2.1, u.2.2.2.2⟩
  unfold reaching
  split_ifs with zero
  · subst zero
    have sh := shape_start (F := F) (C := C) k κ a
    have first (s) : cur C (start F C k κ a) (fun s => (shown C (start F C k κ a).state s).getD (dflt F κ.table)) s = (start F C k κ a).state s := by
      unfold cur; split_ifs with u; exacts [by simp [shown, u], rfl]
    refine ⟨⟨_, ⟨Reshare.first F κ.table, a, fun p => (k.2 (0, p.1)).held p.2, rfl⟩, beside_start (fun i mi => (first _).symm ▸ ⟨_, by
      simp only [start, cores]; exact if_pos trivial, ?_, rfl, rfl, rfl, rfl⟩) rfl⟩, ⟨_, _, sh.more (by omega) fun _ => id, fun _ => id⟩,
      fun _ _ _ => sh.started _ _ _, fun _ _ => .first⟩
    have keys : (fun j => (k.2 (0, min i j)).held (max i j)) = (k.2 (0, i)).held := funext fun j => by
      rcases le_total i j with u | u
      · rw [min_eq_left u, max_eq_right u]
      · rw [min_eq_right u, max_eq_left u, m.2 i j]
    show Dealt.state E _ _ _ i = lowered (k.2 (0, i)).held _
    rw [← keys]
    rfl
  obtain ⟨enough, most, old⟩ := move zero
  have h : FairL C S r := ⟨fits, Fin.pos_iff_ne_zero.2 zero, enough, old⟩
  refine Sure.mono (Sure.and (plays_stored h m 0 fun s m => by simp [shown, m]) movingL_later) ?_
  rintro ⟨loc, w⟩ ⟨⟨sh, u, e, stored⟩, free⟩
  let s : Scene F := ⟨k, κ, a, S, r, u⟩
  obtain ⟨i₀, m₀, honest⟩ := some_honest tol many good
  have first := e.holds h (.inl short) most i₀ (good i₀ m₀) honest
  have zero' : (marked (·.val < L.n r) fun j => s.list g (point j) + (0 : Party → Values) j) = marked (·.val < L.n r) fun j => s.list g (point j) :=
    funext fun j => by unfold marked; split_ifs <;> simp
  have hold i (m : i ∈ t.signers) := stored i (good i m) ⟨by rw [zero']; exact marked_pos (good i m), by_contra fun no => by
    have := (if_neg fun u => no u.2).mp (e.new i₀ (good i₀ m₀) honest)
    unfold share at this
    rw [first.2.1] at this
    cases this⟩
  obtain ⟨b, poly⟩ := low_coefficients ((s.total_low' h).map (LinearMap.fst ZQ _ _)) (h.pos r) ((h.fits.2 r).2.1.trans (h.fits.2 r).2.2)
  let held (i : Party) := (cur C w loc (r, i)).2.1.held
  let K (p : Party × Party) : Key := if p.1 ≠ p.2 ∧ p.2.val < L.n r then
    F.prf (s.key (newNo p.1) (newNo p.2)) (.stored s.rid p.1 p.2) else held p.1 p.2
  have keys i (mi : i ∈ t.signers) : (fun j => K (min i j, max i j)) = held i := funext fun j => by
    have lt := good i mi
    rcases lt_trichotomy i j with l | rfl | l
    · simp only [K, min_eq_left l.le, max_eq_right l.le]
      split_ifs with c
      · exact Eq.symm (((hold i mi).2.2.2 j l.ne' c.2).trans (by rw [min_eq_left l.le, max_eq_right l.le]))
      · rfl
    · simp [K]
    · simp only [K, min_eq_right l.le, max_eq_left l.le]
      rw [if_pos ⟨l.ne, lt⟩, Scene.key_symm m fun e => l.ne (by simpa only [party_new] using congrArg Number.party e)]
      exact Eq.symm (((hold i mi).2.2.2 j l.ne (lt_trans l lt)).trans (by rw [min_eq_right l.le, max_eq_left l.le]))
  refine ⟨⟨_, ⟨s.name (marked (·.val < L.n r) fun j => s.list g (point j) + (0 : Party → Values) j), b, K, rfl⟩,
    beside_start (fun i mi => ⟨_, (hold i mi).1, ?_, (hold i mi).2.1, (hold i mi).2.2.1, rfl, rfl⟩) (congrArg (·.1) sh.pub).symm⟩,
    ⟨_, _, sh.more (by omega) fun _ => id, nofun⟩, free, fun w' grow => ?_⟩
  · have share := poly (point i)
    rw [show (LinearMap.fst ZQ _ _) (s.total 0) = ringElement κ.ok from congrArg Prod.fst (s.total_zeroL h)] at share
    show Dealt.state E _ _ _ i = lowered (held i) _
    rw [← keys i mi, show (s.total (point i)).1 = _ from share]
    rfl
  have up {c run x} (z : w.log.Started c run x) : w'.log.Started c run x := z.imp fun _ z => z.imp fun _ z => grow z
  refine .next .first ⟨.inr (S, Reshare.first F κ.table), h.many.trans (card_le_card_of_injOn (Prod.mk 0) (fun j v => mem_coe.2
    (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl, (h.old j v).1⟩, .inl ⟨_, rfl, 0, up ?_⟩⟩)) fun _ _ _ _ x => congrArg (·.2) x)⟩
    (c' := (r, i₀)) (mem_filter.2 ⟨mem_univ _, rfl, good i₀ m₀⟩) ⟨_, rfl, 0, .inr (S, Reshare.first F κ.table), up ?_, ?_⟩
  · exact seat_old (q := s.q) j ▸ e.started _ (.inl (old_iff.2 v)) (by rw [seat_old]; exact (h.old j v).2)
  · exact seat_new (q := s.q) i₀ ▸ e.started _ (.inr (new_iff.2 (good i₀ m₀))) (by rw [seat_new]; exact honest)
  · obtain ⟨_, _, _, z, n⟩ := first.1
    exact ⟨_, _, _, grow z, n⟩
theorem Reached.tied {loc} (h : Reached C κ a r t W loc) (stands : Stands κ r t (joint C W loc) D) :
    Tied C κ a W l' t.signers r 2048 (D.start F.base ∅) [] D W.log.events (loc, []) := by
  obtain ⟨_, _, sh, no⟩ := h.shape
  refine ⟨⟨_, stands.2, fun _ _ => rfl, fun j _ run => iff_of_false (fun ⟨_, _, _, z⟩ => List.not_mem_nil z) ?_⟩, by have := sh.short; omega,
    sh.corrupt, .start, h.kept, nofun, fun _ _ _ _ _ z => by simp [Dealt.start] at z, fun _ _ _ z => (no _ (sh.started _ _ _ z)).elim,
    List.Subset.refl _⟩
  split_ifs
  exacts [List.not_mem_nil, fun ⟨x, z⟩ => h.free _ _ x z]
theorem Tied.same {j} (h : Tied C κ a W l' S c n v l D old own) (m : j ∈ S) : (signersAt F c (joint C W own.1)).state j = v.state j := by
  obtain ⟨U, near, shadow⟩ := h.beside
  obtain ⟨st, hd, e, -⟩ := near.state j m
  rw [shadow.state j m] at hd e
  rw [e]; show Option.elim (cur C W own.1 (c, j)).1.held _ _ = _; rw [hd]; rfl
end Graupel.Reshare.Control
