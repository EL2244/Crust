import Graupel.Witness.IdealKeygen.Resharing.Game
/-! # Graupel across resharing after the ideal key generation: a release at the first committee -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure May sure_map sure_bind sure_skip sure_all sure_pure sure_serve_bind Constant Dealt Kept' Noted stopped)
open Graupel.Reshare.Control (Conf Shape Beside Tame raised carried inner requestAt corrupt_add started_add tame_round tame_asks)
open Graupel.Luck.Tie (Only only_via)
open Graupel.Tamper (Change Short mm mb)
open Graupel.Tamper.Release (Opens)
open Graupel.Release (nearest)
open Graupel.IdealKeygen.Control (passes)
set_option maxRecDepth 100000
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {g : (z : Oracles) → z.Ans} {α β : Type}
  {x y : RQ} {κ : Keys} {c : L.Place} {S : Finset Party} {n m : ℕ} {D : Dealt}
attribute [local irreducible] rings Short

theorem pr_less {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {g : (z : Z) → V z} (full : ∀ z, g z ∈ (ν z).support) (p : Prog Z V β)
    (q : β → Prog Z V Prop) (c : β → Prop) (le : ∀ g a, Sure g (q a) (· → c a)) (h : May g (p >>= fun a => (fun v => c a ∧ ¬ v) <$> q a) id) :
    (Env.random ν).Pr (p >>= q) < (((Env.random ν).law p).toOuterMeasure {a | c a}).toReal := by
  let both := p >>= fun a => (a, ·) <$> q a
  have form (f : β → Prop → Prop) : (Env.random ν).law (p >>= fun a => f a <$> q a) True =
      mean ((Env.random ν).law both) fun r => ind (f r.1 r.2) := by
    rw [show (p >>= fun a => f a <$> q a) = (fun r => f r.1 r.2) <$> both from Eq.symm ((mb ..).trans (bind_congr fun a => mm ..)),
      Env.law_map, ← mean_ind_true, mean_map]
  have whole : ((Env.random ν).law p).toOuterMeasure {a | c a} = mean ((Env.random ν).law both) fun r => ind (c r.1) := by
    rw [← Tamper.Control.law_drop _ p q, ← mean_ind, show (p >>= fun a => (fun _ => a) <$> q a) = Prod.fst <$> both from
      Eq.symm ((mb ..).trans (bind_congr fun a => mm ..)), Env.law_map, mean_map]
  have sure := Graupel.Control.law_sure ν (p := both) (P := fun r => r.2 → c r.1) fun g => sure_skip fun a => sure_map.2 (le g a)
  refine (lt_add_of_pos_right _ (Graupel.Control.chance_pos _ full h)).trans_le ?_
  rw [Env.Pr, Env.Pr, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), form fun a v => c a ∧ ¬ v, whole,
    show p >>= q = p >>= fun a => (fun v => v) <$> q a from bind_congr fun a => (id_map' _).symm, form fun _ v => v, ← mean_add]
  refine ENNReal.toReal_mono ((mean_ind_le_one ..).trans_lt ENNReal.one_lt_top).ne (mean_mono _ fun r m => ?_)
  by_cases v : r.2 <;> by_cases u : c r.1 <;> simp [ind, u, v]
  exact u (sure r m v)
theorem opens_fixed (fixed : Constant E x y) (p a k v) :
    Opens (E := E) κ p a k v ↔ nearest P4 (coefficients x 0) = v ∧ nearest P (coefficients y 0) = 0 := by
  rw [Opens, fixed.1, fixed.2.1]
  simp only [phase, zero_mul, add_zero]

/-! ## The signing game beside the machines of one committee -/
variable (c S n D) in
structure Tied (v : Graupel.Control.Conf F.base (L.t c) (L.n c)) (l : List Graupel.Release.Entry) (W : Books F) : Prop where
  beside : Beside c S n v W.1
  held : Kept' D v
  record : ∀ e ∈ l, ((c, e.1), e.2.1 + 1, e.2.2) ∈ W.2.1
  up : ∀ j run x o n, .step j run x o n ∈ v.log.events → n = Graupel.notes o ∧ ∃ o' pk,
    .step (c, j) (run + 1) (raised c x) o' (notes pk o') ∈ W.1.log.events ∧ (o ≠ Output.refused → o' = .inl o)
  down : ∀ s run q, W.1.log.Started s run (.sign q) → ∃ j ∈ S, s = (c, j)
variable {v : Graupel.Control.Conf F.base (L.t c) (L.n c)} {l : List Graupel.Release.Entry} {W : Books F}
theorem said_above (w : Conf F) (i run z) : Sure g ((model F).answer (.step i run z) w) fun r => r.1 = none ∧ r.2.log = w.log ∨
    ∃ o pk, r.1.map (·.1) = some o ∧ r.2.log = w.log.add (.step i run z o (notes pk o)) := by
  by_cases ok : ¬ w.log.Corrupt i ∧ (model F).allows w.log i run z ∧ (z.isLeft → ∀ t, ¬ w.log.Started i run t)
  · exact (Reshare.Control.answer_stepAt (Q := fun _ => True) ok (sure_all _ fun _ => trivial)).mono
      fun r ⟨o, _, said, log, _⟩ => .inr ⟨o, _, said, log⟩
  · rw [Model.answer, if_neg ok]; exact .inl ⟨rfl, rfl⟩
theorem entry_up (fixed : Constant E x y) (pos : 0 < L.t c) (h : Tied c S n D v l W) {j run z} (mj : j ∈ S)
    {r : Option ((Output ⊕ Reshare.Reply kem.CT) × List (Note (types L kem.EK)))} {e} (mem : e ∈ Graupel.Release.entries F.base _ _ v (.step j run z)
      (r.map fun y => let o := y.1.elim id fun _ => Output.refused; (o, Graupel.notes o))) :
    ((c, e.1), e.2.1 + 1, e.2.2) ∈ entries F Opens κ (fun s => (W.1.state s).1) (.step (c, j) (run + 1) (raised c z)) r := by
  obtain ⟨_, _, vs, t, rid, view, live, b, k, v', same, told, ⟨mk, value⟩, o, rfl⟩ := Graupel.Control.Inside.mem_entries' mem
  cases same
  obtain ⟨u, n', rfl⟩ : ∃ u n', r = some (.inl (.responseShares u), n') := by
    rcases r with _ | ⟨(_ | _ | _ | _ | _ | _ | _ | _ | _) | _, _⟩ <;> first | exact ⟨_, _, rfl⟩ | cases mem
  obtain ⟨st, held, state, -⟩ := h.beside.state j mj
  have many := (h.held j).run run
  rw [told] at many
  have := (Graupel.Control.opens_constant fixed h.held.ids (card_pos.1 (pos.trans_le many.1)) ..).1 o
  rw [state] at told ⊢
  simp only [raised, entries, held, Option.elim, show st.run (run + 1) = _ from told]
  refine List.mem_filterMap.2 ⟨b, List.mem_finRange _, ?_⟩
  rw [mk, value, Option.bind_some, Option.bind_some]
  exact if_pos ((opens_fixed fixed ..).2 this)
theorem noted_carried (fixed : Constant E x y) (pos : 0 < L.t c) {p : Graupel.Control.Player F.base (L.t c) (L.n c) α} {P} (tame : Tame S p n)
    (h : Tied c S (n + m) D v l W) (run : Noted (inner g) p v l P) :
    Runs Opens g κ (carried F c p) W fun r => ∃ v' l', Tied c S m D v' l' r.2 ∧ P (r.1, v', l') := by
  induction p generalizing v W n l with
  | ret => exact ⟨v, l, { h with beside := h.beside.less (Nat.le_add_left ..) }, run⟩
  | draw _ _ ih => exact fun z mz => ih z (tame z) h (run z mz)
  | ask z k ih => cases z with
    | oracle z => exact ih _ (tame _) h run
    | corrupt | ideal => exact tame.elim
    | step j ρ z =>
      obtain ⟨mj, names, pos', tame⟩ := tame
      refine sure_bind.2 (sure_map.2 (((Reshare.Control.Beside.step (n := n - 1 + m) (h.beside.less (by omega)) mj names
        (((sure_map.1 (sure_bind.1 run)).and (Reshare.Control.said_below v j ρ z)).and (h.held.move _))).and (said_above ..)).mono ?_))
      rintro ⟨r, W'⟩ ⟨⟨v', near, ⟨next, below⟩, held⟩, above⟩
      dsimp only at near next below held above
      refine ih _ (tame _) ⟨near, held, fun e u => (List.mem_append.1 u).elim (fun u => List.mem_append_left _ (entry_up fixed pos h mj u))
        fun u => List.mem_append_right _ (h.record e u), ?_, fun s ρ' q u => ?_⟩ next
      · rcases above with ⟨rfl, log⟩ | ⟨o, pk, said, log⟩ <;> rcases below with ⟨none', log'⟩ | ⟨o', said', log'⟩
        · rw [log']; dsimp only; rw [log]; exact h.up
        · cases said'
        · cases r <;> cases said; cases none'
        rw [log']; dsimp only; rw [log]
        intro i ρ' z' o₁ n₁ ev
        rcases List.mem_cons.1 ev with e | ev
        swap; · exact (h.up _ _ _ _ _ ev).imp_right fun ⟨o₂, pk', ev, e⟩ => ⟨o₂, pk', .tail _ ev, e⟩
        cases e
        obtain ⟨⟨o₂, _⟩, rfl, rfl⟩ := Option.map_eq_some_iff.1 said
        cases said'
        refine ⟨rfl, _, pk, .head _, fun ne => ?_⟩
        cases o₂
        exacts [rfl, (ne rfl).elim]
      · rcases above with ⟨-, log⟩ | ⟨o, pk, -, log⟩
        exacts [h.down _ _ _ (log ▸ u), (started_add (log ▸ u)).elim (h.down _ _ _) fun e => ⟨j, mj, e.1⟩]
theorem tame_stopped {F : Primitives E} {T N : ℕ} (lie pk) (t : Task) (I msg) : Tame t.signers (stopped F T N lie pk t I msg t.signers) (768 + 128) := by
  rw [Graupel.Control.stopped_lie]
  exact (Reshare.Control.tame_first ..).bind fun _ => Tame.bind (m := 0) (tame_round (by rintro _ ⟨⟩)) fun _ => trivial
attribute [local irreducible] each in
theorem sure_pairs : Sure g (closed (rings L kem)) fun k => ∀ i j, (k.2 (0, i)).held j = (k.2 (0, j)).held i := by
  refine Sure.via (g := fun e => e.elim) (fun e => e.elim) ?_
  unfold rings
  exact sure_skip fun k _ _ K _ i j => by simp only [if_true, min_comm i j, max_comm i j]
variable (F C) in
/-- The values of committee 0 after the change, as a dealer of the signing game would give them. -/
def dealtAt (d : Change) (κ : Keys) (z : Party → RQ) (k : Rings L kem) : Dealt := ⟨d.table κ.table, F.hash (title d.handle (d.table κ.table)),
  shares C d κ z, fun p => if (0, p.1) ∈ C ∨ (0, p.2) ∈ C then d.keys p else (k.2 (0, p.1)).held p.2⟩
theorem tied_changed {d z} {k : Rings L kem} (pairs : ∀ i j, (k.2 (0, i)).held j = (k.2 (0, j)).held i) (good : ∀ j ∈ S, (0, j) ∉ C) :
    Tied 0 S 896 (dealtAt F C d κ z k) ((dealtAt F C d κ z k).start F.base ∅) [] (changed F C d κ z k, [], []) := by
  have sh := shape_changed (F := F) (C := C) d κ z k
  have nil : ((dealtAt F C d κ z k).start (T := L.t 0) (N := L.n 0) F.base ∅).log.events = [] := congrArg (List.map _) toList_empty
  refine ⟨⟨fun i mi => ⟨_, by simp only [changed, machines, cores]; rw [if_pos trivial]; rfl, ?_, rfl, rfl, rfl, rfl⟩,
    fun i mi => ⟨fun z : _ ∈ _ => List.not_mem_nil (nil ▸ z :), (sh.corrupt _).not.2 (good i mi)⟩,
    fun i _ run => iff_of_false (fun ⟨_, _, _, z⟩ => List.not_mem_nil (nil ▸ z :)) fun ⟨_, z⟩ => sh.started _ _ _ z,
    ⟨by erw [nil]; show 0 + 896 < _; norm_num, by have := sh.short; dsimp only; omega⟩, rfl⟩, .start, nofun, fun _ _ _ _ _ z => (List.not_mem_nil (nil ▸ z :)).elim,
    fun _ _ _ z => (sh.started _ _ _ z).elim⟩
  refine congrArg (fun K => (⟨⟨i, _, _, _, _, _, K⟩, _, _⟩ : State E)) (funext fun j => ?_)
  have mi := good i mi
  rcases le_total i j with u | u <;> by_cases bad : (0, j) ∈ C <;> simp [dealtAt, changed, picked, Picked, u, mi, bad, pairs j i]

/-! ## The claim -/
/-- The move is no part of a resharing, and it reports the value v' alone. -/
def Signs (v' : Fin P4) : Move (scheme F) → Prop
  | .step _ _ (.inl (.reshare ..)) | .step _ _ (.inr (.inr _)) => False
  | .step _ _ (.inr (.inl (.values vs))) => ∀ a, ∀ v ∈ vs a, v = v'
  | _ => True
theorem quiet (fixed : Constant E x y) {v' : Fin P4} (shut : ¬ (nearest P4 (coefficients x 0) = v' ∧ nearest P (coefficients y 0) = 0))
    {z : Move (scheme F)} (u : Signs v' z) (core r) : entries F Opens κ core z r = [] ∧ handles F core z r = [] := by
  refine ⟨List.eq_nil_iff_forall_not_mem.2 fun e m => ?_, by unfold handles; split; exacts [u.elim, rfl]⟩
  unfold entries at m
  split at m
  swap; · cases m
  generalize Core.held _ = held at m
  cases held; · cases m
  dsimp only [Option.elim] at m
  split at m
  swap; · cases m
  obtain ⟨b, -, m⟩ := List.mem_filterMap.1 m
  obtain ⟨k, -, m⟩ := Option.bind_eq_some_iff.1 m
  obtain ⟨v, value, m⟩ := Option.bind_eq_some_iff.1 m
  split_ifs at m with o
  exact shut (u b v value ▸ (opens_fixed fixed ..).1 o)
theorem excused : Excused := fun E L kem F C a I msg fits many good any has pass x y fixed v' c d => by
  dsimp only
  have pos := (fits.2 0).1
  split_ifs with opens
  swap
  · refine (forge_sure F C _ c d _ True (M := fun _ => True) (fun _ => sure_all _ fun _ => trivial) fun g k κ b _ o _ =>
      sure_serve_bind.2 (Runs.acting (w := (_, [], [])) (Sure.mono (Runs.keeps (c := Signs v') (I := fun w => (∃ n, Shape (d.table κ.table, k.1) C n
        (fun q => ∀ h new aux, q ≠ .reshare h new aux) w.1.log) ∧ w.2 = ([], [])) (only_via (fun z u => ?_) (Reshare.Control.only_does
          (Graupel.Control.valued_stopped v' _))) ?_ ⟨⟨0, (shape_changed ..).more le_rfl nofun⟩, rfl⟩) ?_))).trans (if_pos trivial)
    · rcases z with z | ⟨j, run, (_ | _ | _ | _ | _) | z⟩ | _ | ⟨_, z⟩
      case step.inr => cases z <;> first | exact ⟨trivial, fun _ => trivial⟩ | exact ⟨u Output.refused [], fun _ => trivial⟩
      all_goals first | exact ⟨trivial, fun _ => trivial⟩ | exact trivial
    · rintro z ⟨w, _⟩ u ⟨⟨n, sh⟩, ⟨⟩⟩
      have none := quiet (κ := d.moved κ) fixed opens u fun i => (w.state i).1
      rcases z with z | ⟨i, run, z⟩ | i | ⟨_, z⟩
      · exact ⟨⟨n, sh⟩, rfl⟩
      · refine sure_map.2 ((Reshare.Control.answer_log w i run z).mono fun r e => ⟨?_, by simp only [none, List.append_nil]⟩)
        rcases e with e | ⟨o, m, e⟩ <;> dsimp only <;> rw [e]
        exacts [⟨n, sh⟩, ⟨n + 1, sh.pub, Nat.succ_le_succ sh.short, fun j => corrupt_add.trans (sh.corrupt j),
          fun _ _ q s => (started_add s).elim (sh.started _ _ _) fun e _ _ _ e' => by subst e'; rw [e.2] at u; exact u⟩]
      · exact sure_map.2 (sure_pure.2 (by rw [if_neg fun c => c.1]; exact ⟨⟨n, sh⟩, rfl⟩))
      · exact z.elim
    · rintro ⟨_, w, _⟩ ⟨⟨n, sh⟩, ⟨⟩⟩
      exact sure_forger ⟨_, _, _, rfl, (sure_counts (r := 0) sh fits ((card_filter_le ..).trans_lt fits.1) (fun _ _ _ u => (u _ _ _ rfl).elim)
        o (.inl rfl)).mono fun _ v => iff_true_intro ⟨fun _ _ => List.not_mem_nil, v⟩⟩
  intro some
  obtain ⟨κ, short, m⟩ : ∃ κ, Short (d.moved κ) ∧ κ ∈ (keyGenDist.bind c.draw).support := by_contra fun none => some.ne' (by
    rw [passes, (PMF.toOuterMeasure_apply_eq_zero_iff _ {κ | Short (d.moved κ)}).2 (Set.disjoint_left.2 fun κ m u => none ⟨κ, u, m⟩),
      ENNReal.toReal_zero])
  obtain ⟨κ₀, m, m'⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨g₀, lucky, may⟩ := IdealKeygen.Control.may_keys m
  let g : (z : Oracles) → z.Ans := fun | .inl z => g₀ z | .inr _ => 0
  obtain ⟨k, pairs, ring⟩ := (sure_pairs (L := L) (kem := kem) (g := g)).may.exists
  have front : May g (front L kem c) (· = (k, κ₀, 0, κ)) := ring.next ((Reshare.Control.May.via (fun _ => by exact rfl) may).next
    (Live.may_sample (PMF.mem_support_uniformOfFintype 0) ⟨κ, m', rfl⟩))
  obtain ⟨_, rfl, -, -, -, table⟩ := Live.May.meets front (sure_front (M := fun _ => True) c (sure_all _ fun _ => trivial))
  refine (congrArg _ (game_after F C Opens c d _ (goal F))).trans_lt ((pr_less (g := g) _ ?_ _ _ (fun y : Drawn L kem => Short (d.moved y.2.2.2))
    (fun g y => (sure_running F C _ _).bind ?_) (front.next (Sure.may (sure_map.2 (Sure.mono (P := Not) ?_ fun _ u => And.intro short u))))).trans_eq
    (congrArg _ (measure_front c fun κ => Short (d.moved κ))))
  · rintro (z | z); exacts [Graupel.Control.law_full g₀ z, PMF.mem_support_uniformOfFintype _]
  · rintro ⟨_, _⟩ ⟨w, l, f, rfl⟩
    exact sure_map.2 (sure_all _ fun _ u => u.1)
  dsimp only at table ⊢
  rw [table]
  have few : #(∅ : Finset Party) < L.t 0 := by simpa using pos
  have fine j (mj : j ∈ a.signers) : j.val < L.n 0 ∧ j ∉ (∅ : Finset Party) := ⟨(good j mj).1, notMem_empty _⟩
  let D := dealtAt F C d κ (Reshare.Control.shares (L := L) κ₀ 0) k
  refine sure_bind.2 (sure_serve_bind.2 (Runs.acting (w := (_, [], [])) (Sure.mono (noted_carried (m := 0) fixed pos (tame_stopped ..)
    (tied_changed pairs fun j mj => (good j mj).2) (Sure.and (Graupel.Control.Plays.lift (((Graupel.Control.plays_stopped D (fun _ => pass ..)
      few many fine any has _ (Subset.refl _)).and (Graupel.Control.plays_within (Graupel.Control.within_stopped D.table.pk a.signers) _
        fun e m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; trivial)).and (OnRequest.plays_picks D (fun _ => pass ..) few many fine any has
          lucky _)) .start) (Graupel.Control.noted_stopped D (fun _ => pass ..) few many fine any has fixed opens))) ?_)))
  rintro ⟨_, W, l', f⟩ ⟨v, l, tied, ⟨⟨⟨⟨rid, view, o, vs, -, picks, h⟩, placed⟩, picked⟩, -⟩, got⟩
  refine sure_forger (sure_map.2 (sure_skip fun _ u => ?_))
  obtain ⟨b, pick⟩ := any.imp picked
  obtain ⟨z, got⟩ := got b pick
  have did (j) (mj : j ∈ a.signers) : Release.Released l' W.log (view, o, vs) z (0, j) (requestAt D.table.pk 0 a rid I msg) := by
    obtain ⟨⟨_, rfl, run, ⟨_, _, s⟩, _, o', _, ev, note⟩, ⟨_, second⟩, _, third⟩ := h j mj
    obtain rfl : run = 1 := placed _ s
    obtain ⟨-, _, _, s, -⟩ := tied.up _ _ _ _ _ s
    obtain ⟨-, _, _, second, e⟩ := tied.up _ _ _ _ _ second
    obtain rfl := e nofun
    obtain ⟨-, _, _, third, e⟩ := tied.up _ _ _ _ _ third
    obtain rfl := e nofun
    obtain ⟨rfl, _, _, ev, e⟩ := tied.up _ _ _ _ _ ev
    obtain ⟨_, _, rfl⟩ : ∃ k k', o' = Output.openers view k k' := by
      cases o' <;> simp [Graupel.notes] at note
      exact ⟨_, _, by rw [note]⟩
    obtain rfl := e nofun
    exact ⟨⟨⟨b, picks b pick⟩, 2, _, _, ⟨_, _, s⟩, ⟨_, _, _, ev, List.mem_singleton_self _⟩, second, third⟩, 2, ⟨_, _, s⟩,
      tied.record _ (got _ mj)⟩
  refine u.2.2.2 (view, o, vs) z _ .first ⟨requestAt D.table.pk 0 a rid I msg, ⟨rfl, rfl⟩,
    many.trans (card_le_card_of_injOn (Prod.mk 0) (fun j mj => mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl, (good j mj).1⟩,
      .inl (did j mj)⟩)) fun _ _ _ _ e => congrArg Prod.snd e), fun s ms _ => ?_, ?_⟩
  · obtain ⟨j, mj, rfl⟩ := mem_image.1 ms
    exact did j mj
  · rintro - _ - ⟨_, i, rfl, run, s, -⟩
    obtain ⟨j, mj, rfl⟩ := tied.down _ _ _ s
    exact ⟨mem_image_of_mem _ mj, nofun⟩
end Graupel.Reshare.AfterKeygen.Control
