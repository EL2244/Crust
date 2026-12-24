import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreStopCore
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreStop
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (lookup_mem via_mapM)
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ}

theorem Both.Inv.uncrossed (h : w.Inv m) (A : w.s.seen.Apart) {x} (k : Kind w.s.seen x false) : ¬ w.s.Crossed x false := fun c =>
  nomatch (h.names.kinds _ c).unique A k
section
variable {g : Fix G} {K : Lens G} {κ : Ring G} {rid : Dig}
/-- The names that party i adds when it reads its run keys with the parties l. -/
abbrev namesOf (i : Party G) (κ : Ring G) (rid : Dig) (l : List (Party G)) : List ((Dig × Party G × Party G) × Option (Handle G)) :=
  (l.filter (· ∉ G.corrupt)).map fun j => ((rid, pairOf i j), κ j)
/-- The service after these reads. -/
abbrev keyed' (s : Mid G) (K : Lens G) (i : Party G) (κ : Ring G) (rid : Dig) (l : List (Party G)) : Mid G := { s with
  kinds := l.map (fun _ => (rid, false)) ++ s.kinds, names := s.names ++ namesOf i κ rid l
  rks := (l.map fun j => (rid, K.tag i j (κ j) κ.new (.run rid (pairOf i j)))).reverse ++ s.rks }
theorem keys_seen (l : List (Party G)) (s : Mid G) : (lefts W g i (l.mapM fun j => (wish (.old κ (.runKey j rid)) : Acts G Dig)) s).2.seen = s.seen := by
  induction l generalizing s with
  | nil => rfl
  | cons j l ih =>
    rw [List.mapM_cons, lefts, runs_bind, runs_bind, runs_pure]
    refine (ih _).trans ?_
    rw [runs_wish, does_runKey]; split
    · rfl
    · unfold Mid.listed; split <;> rfl
/-- The run keys of party i under rid have their values in the state s₀. -/
structure Settled (W : Gear G) (g : Fix G) (K : Lens G) (s₀ : Mid G) (i : Party G) (κ : Ring G) (rid : Dig) : Prop where
  (fits : Fits W g s₀ K) (shown : ∀ y ∈ s₀.opened, Opened s₀.vault.fallen y.1.1) (uses : Uses s₀.toChest i κ)
  named : ∀ j, (s₀.names.lookup (rid, pairOf i j)).isSome ∨ Opened s₀.vault.fallen (pairOf i j)
theorem left_keys {s₀ : Mid G} (st : Settled W g K s₀ i κ rid) (hi : i ∉ G.corrupt) (nw : κ.new = ∅) (l : List (Party G)) (s : Mid G)
    (gr : Grows s₀.toChest s.toChest) (sd : Steady g s₀ s) (fl : ∀ i, i ∈ s.vault.fallen ↔ i ∈ G.corrupt) (nc : ¬ s.Crossed rid false) :
    lefts W g i (l.mapM fun j => (wish (.old κ (.runKey j rid)) : Acts G Dig)) s =
      (l.map fun j => OnBytes.Core.runKey (seenBy g K i κ) noKeys i j rid, keyed' s K i κ rid l) := by
  induction l generalizing s with
  | nil => simp only [List.map_nil, keyed', namesOf, List.filter_nil, List.nil_append, List.append_nil, List.reverse_nil]; rfl
  | cons j l ih =>
    have g₁ := gr.trans (grows_does (W := W) (g := g) (ideal := true) fl hi (.old κ (.runKey j rid)))
    rw [does_runKey, if_neg fun u => u.2.elim nc (· nw)] at g₁
    have r (rid' p) (e : Keyed.run rid (pairOf i j) = .run rid' p) : (s₀.names.lookup (rid', p)).isSome ∨ Opened s₀.vault.fallen p := by cases e; exact st.named j
    have sd₁ (y) : Steady g s₀ { s.listed i κ j rid with rks := y ++ s.rks } := by
      unfold Mid.listed; split <;> exact ⟨sd.1, sd.2, sd.3, sd.4, List.Subset.trans sd.5 (List.subset_append_right ..)⟩
    have val : (s.listed i κ j rid).runAt W g true i j (κ j) rid κ.new = K.tag i j (κ j) κ.new (.run rid (pairOf i j)) :=
      (using_eq (s := s.listed i κ j rid) (g₁.entered (st.uses j)) _ _).trans ((Grows.val (s' := { s.listed i κ j rid with rks := [] ++ s.rks }) g₁ (sd₁ []) (st.uses j) (u := .run rid _) r).trans
        (st.fits.val (st.uses j) (u := .run rid _) rfl r).symm)
    have one : runs W g true true true i (wish (.old κ (.runKey j rid)) : Acts G Dig) s =
        (K.tag i j (κ j) κ.new (.run rid (pairOf i j)), { s.listed i κ j rid with rks := (rid, K.tag i j (κ j) κ.new (.run rid (pairOf i j))) :: s.rks }) := by
      rw [runs_wish, does_runKey, if_neg fun u => u.2.elim nc (· nw)]; dsimp only; rw [val]
    rw [List.mapM_cons, lefts, runs_bind, one, runs_bind]
    have := ih { s.listed i κ j rid with rks := (rid, K.tag i j (κ j) κ.new (.run rid (pairOf i j))) :: s.rks } g₁ (sd₁ [_]) (by unfold Mid.listed; split <;> exact fl)
      (by unfold Mid.listed; split <;> exact fun u => nc ((List.mem_cons.1 u).resolve_left nofun))
    rw [lefts] at this
    rw [this, runs_pure]
    refine Prod.ext (by rw [List.map_cons, runKey_seen]) ?_
    have turn (n) (a : Dig × Bool) (k) : List.replicate n a ++ a :: k = a :: (List.replicate n a ++ k) := by
      rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ', List.append_assoc]; rfl
    by_cases c : j ∈ G.corrupt <;> simp [keyed', namesOf, Mid.listed, Mid.note, c, turn]
theorem mocks_keys {b : Books W} {σ} (l : List (Party G)) (c : Chest G) : mocks g b i (l.mapM fun j => (wish (.old κ (.runKey j rid)) : Acts G Dig)) c σ =
    .pure ((l.map fun _ => 0, { c with names := c.names ++ namesOf i κ rid l }), σ) := by
  induction l generalizing c with
  | nil => simp only [List.map_nil, namesOf, List.filter_nil, List.append_nil]; exact mocks_pure ..
  | cons j l ih =>
    rw [List.mapM_cons, mocks_then _ ((mocks_wish _).trans (rights_pure ..)), mocks_then _ (ih _)]
    refine (mocks_pure ..).trans ?_
    by_cases c : j ∈ G.corrupt <;> simp [namesOf, c]
theorem mocks_drawn {b : Books W} {σ c u th} : mocks g b i (wish (.old κ (.seeds u th))) c σ = .pure ((0, c), σ) := (mocks_wish _).trans (rights_pure ..)
theorem mocks_closed {b : Books W} {σ c l v S last y} : mocks g b i (wish (.old κ (.close l v S last y))) c σ = .pure ((([], [], []), c), σ) :=
  (mocks_wish _).trans (rights_pure ..)
end
theorem take_stop {a : Seat G} (b : isBatch a.proc.t) (lv : a.proc.live) (wt : a.proc.waits) (ea : ¬ ((a.proc.memory.phases 0).isSome ∨ commits a.proc.memory)) (armed) :
    a.take W i armed (.layer .stop) = (do
      let seeds ← wish (.old a.ring (.seeds a.proc.source a.proc.first))
      let keys ← (partners a.proc.t i).mapM fun j => (wish (.old a.ring (.runKey j a.proc.rid)) : Acts G Dig)
      let z ← wish (.old a.ring (.close .failed a.proc.rid a.proc.t.parties true (disclosure ((places a.proc.t i).map seeds) keys)))
      pure (some (.sealed z, { a with proc.live := false }, none))) := by
  obtain ⟨_, _, _, e⟩ := Both.batch_iff.1 b
  refine (if_pos (by rw [e])).trans ?_
  simp only [Proc.take, Proc.stop, Proc.drop, lv, wt, not_true, if_false, if_true, if_neg ea, old_bind, old_mapM, _root_.map_bind]; rfl
theorem left_stop {g : Fix G} (K : Lens G) {a : Seat G} (hi : i ∉ G.corrupt) (nw : a.ring.new = ∅) (b : isBatch a.proc.t) (lv : a.proc.live) (wt : a.proc.waits)
    (ea : ¬ ((a.proc.memory.phases 0).isSome ∨ commits a.proc.memory)) (armed) (s : Mid G) : ∃ out s',
    lefts W g i (a.take W i armed (.layer .stop)) s = (some (.sealed out, { a with proc.live := false }, none), s') ∧ s'.seen = s.seen ∧
      (¬ s.Crossed a.proc.first false → ¬ s.Crossed a.proc.rid false → Settled W g K s i a.ring a.proc.rid → (∀ i, i ∈ s.vault.fallen ↔ i ∈ G.corrupt) →
        s.Agrees .failed a.proc.rid a.proc.t.parties i a.ring → let y := shownOf g K i a
        let s₁ := (keyed' (s.note a.proc.first false) K i a.ring a.proc.rid (partners a.proc.t i)).closed W g true i a.ring .failed a.proc.rid a.proc.t.parties y
        out = s₁.sealedAt W g true i a.ring .failed a.proc.rid a.proc.t.parties true y ∧ s' = s₁) := by
  obtain ⟨x₁, s₁, e₁⟩ : ∃ (x : Fin 64 → Dig) (s₁ : Mid G), does W g true true true i (.old a.ring (.seeds a.proc.source a.proc.first)) s = (x, s₁) := ⟨_, _, rfl⟩
  obtain ⟨x₂, s₂, e₂⟩ : ∃ x s₂, lefts W g i ((partners a.proc.t i).mapM fun j => (wish (.old a.ring (.runKey j a.proc.rid)) : Acts G Dig)) s₁ = (x, s₂) := ⟨_, _, rfl⟩
  obtain ⟨x₃, s₃, e₃⟩ : ∃ (x : Closed) (s₃ : Mid G), does W g true true true i
    (.old a.ring (.close .failed a.proc.rid a.proc.t.parties true (disclosure ((places a.proc.t i).map x₁) x₂))) s₂ = (x, s₃) := ⟨_, _, rfl⟩
  refine ⟨x₃, s₃, ?_, ?_, fun n₁ n₂ nm fl ag => ?_⟩
  · rw [take_stop b lv wt ea]
    refine (runs_bind ..).trans ?_
    rw [(runs_wish ..).trans e₁]
    refine (runs_bind ..).trans ?_
    rw [show runs W g true true true i _ s₁ = _ from e₂]
    refine (runs_bind ..).trans ?_
    rw [(runs_wish ..).trans e₃]; rfl
  · have u₁ : s₁.seen = s.seen := by rw [does_seeds] at e₁; split at e₁ <;> cases e₁ <;> rfl
    have u₂ : s₂.seen = s₁.seen := by have := keys_seen (W := W) (g := g) (i := i) (κ := a.ring) (rid := a.proc.rid) (partners a.proc.t i) s₁; rwa [e₂] at this
    rw [does_close] at e₃; split at e₃ <;> cases e₃
    exacts [u₂.trans u₁, (closed_seen _).trans (u₂.trans u₁)]
  · rw [does_seeds, if_neg fun u => n₁ u.2] at e₁; cases e₁
    rw [left_keys nm hi nw _ (s.note a.proc.first false) (.refl _) (.same nm.shown rfl rfl rfl rfl (List.Subset.refl _) (List.Subset.refl _)) fl fun u => n₂ ((List.mem_cons.1 u).resolve_left (by simp))] at e₂; cases e₂
    rw [does_close, if_neg fun u => u.2 (by exact ag)] at e₃; cases e₃
    exact ⟨rfl, rfl⟩
/-- The step End (`Proc.stop`) of an honest party. -/
theorem step_stop (hG : G.Ok) (_ : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) : w.Steps i run (.inr (.give p (.layer .stop))) m := by
  by_cases go : ∃ a a', (w.S.desk i).procs p = some a ∧ (w.B.desk i).procs p = some a' ∧ w.ProcOk i a a' ∧ isBatch a.proc.t ∧ a.proc.live ∧ a.proc.waits ∧
      ¬ ((a.proc.memory.phases 0).isSome ∨ commits a.proc.memory)
  swap
  · refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl hr ok => ?_
    have sh := ok.1.mended (i := i) w.B
    obtain ⟨-, p₂, -, p₄, -, p₆⟩ := sh.public
    have lv : (w.B.mended i a').proc.live = a.proc.live := by rw [sh.2.2.1]
    have tk : (w.B.mended i a').proc.t = a.proc.t := by rw [sh.2.2.1]
    have no (b : Seat G) (e₀ : b.proc.t = a.proc.t) (e₁ : b.proc.live = a.proc.live) (e₂ : b.proc.waits = a.proc.waits) (e₃ : commits b.proc.memory = commits a.proc.memory)
        (e₄ : (b.proc.memory.phases 0).isSome = (a.proc.memory.phases 0).isSome) : b.take W i (w.S.desk i).armed (.layer .stop) = pure none := by
      simp only [Seat.take, Proc.take, Proc.stop, e₀, e₁, e₂, e₃, e₄]
      split_ifs with c₀ c₁ c₂ c₃
      any_goals rfl
      exact (go ⟨a, a', hl, hr, ok, isBatch_iff.trans c₀, c₁, c₂, c₃⟩).elim
    exact ⟨[], by rw [no a rfl rfl rfl rfl rfl]; rfl, ⟨nofun, nofun⟩, nofun, fun _ => by dsimp only; rw [no _ tk lv p₂ p₄ p₆, h.static.chest]; exact mocks_pure ..⟩
  obtain ⟨a, a', hl, hr, ok, bt, lv, wt, ea⟩ := go
  obtain ⟨o, H, fo, -, -, at', -, kn, -, ag, st⟩ := (ok.2.2.2.2.2 lv).resolve_left fun e => by rw [e.1] at wt; cases wt
  obtain ⟨em, sn, age, -⟩ := st.resolve_right fun ⟨_, _, _, _, b, _, _, e, _⟩ => ea (.inl (by rw [e]; rfl))
  obtain ⟨ft, fx, fr⟩ := id fo
  have frid : a.proc.rid = o.x.rid := congrArg (·.rid) fx
  have bo : isBatch o.t := ft ▸ bt
  have sh := ok.1.mended (i := i) w.B
  obtain ⟨a'', ea''⟩ : ∃ a'', a'' = w.B.mended i a' := ⟨_, rfl⟩
  rw [← ea''] at sh
  obtain ⟨p₁, p₂, -, p₄, -, p₆⟩ := sh.public
  have et : a''.proc.t = a.proc.t := by rw [sh.2.2.1]
  have er : a''.proc.rid = a.proc.rid := by rw [sh.2.2.1]
  have es : a''.proc.sown i = a.proc.sown i := by rw [sh.2.2.1]; rfl
  have eage : a''.proc.age = a.proc.age := by rw [sh.2.2.1]
  have dp : a.proc.depth ≠ 0 := by
    have := (Sent.stage at'.2.2.1 at'.mem sn).2.2.2.2.1
    rw [Proc.depth, em, if_pos this]; omega
  let y := disclosed w.g w.K o
  let s₀ := keyed' (w.s.note a.proc.first false) w.K i o.ring o.x.rid (partners o.t i)
  let s₁ := s₀.closed W w.g true i o.ring .failed o.x.rid o.t.parties y
  let c : Seat G := { a with proc.live := false }
  obtain ⟨out, s', L, e₁, e₂⟩ := left_stop (W := W) (g := w.g) w.K hi (fr ▸ at'.plain bo) bt lv wt ea (w.S.desk i).armed w.s
  refine Both.steps_some h hl hr L fun A _ ft' bu _ => ?_
  replace A : w.s.seen.Apart := e₁ ▸ A.seen
  have k₁ : Kind w.s.seen a.proc.first false := by have := at'.root.kind.2; rwa [bo, ← fx] at this
  have k₂ : Kind w.s.seen o.x.rid false := by have := at'.kind.1; rwa [bo] at this
  have settled : Settled W w.g w.K w.s i o.ring o.x.rid := ⟨h.static.fits, fun y u => (h.names.opened y u).2, at'.uses, fun j => by
    have := (at'.2.2.2.2.2 j).2; rw [if_pos bo, at'.1] at this; exact this.2.1⟩
  obtain ⟨eo, es'⟩ : out = s₁.sealedAt W w.g true i o.ring .failed o.x.rid o.t.parties true y ∧ s' = s₁ := by
    have := e₂ (h.uncrossed A k₁) (h.uncrossed A (frid ▸ k₂)) (by rw [frid, fr]; exact settled) h.static.fallen (by rw [frid, ft, fr]; exact (h.agrees hG A at').2 bo)
    rwa [shownOf_eq fo, frid, ft, fr] at this
  subst eo es'
  have ch : s₁.toChest = s₀.toChest := closed_chest _
  rw [← ea'']
  have stp : stamp a c = some (o.t, o.x.rid, a.proc.age) := (if_neg dp).trans (by rw [← ft, ← frid])
  let y₀ := spoke' (.sealed (s₁.sealedAt W w.g true i o.ring .failed o.x.rid o.t.parties true y)) a c none
  let e : Event (layered W) := .step i run (.inr (.give p (.layer .stop))) y₀ []
  let c' : Seat G := { a'' with proc.live := false }
  let b := aged a c; let b' := aged a'' c'
  have wide (y) : w.Wider (notes s₀) (w.S.log.add e) (update w.S.desk i (Both.placed (w.S.desk i) p y)) :=
    let V := h.wider (new := []) A ⟨nofun, nofun⟩ (later_step (i := i) (run := run) w.S.log (.inr (.give p (.layer .stop))) y₀ []) (Both.recs_placed _ y none) nofun
    { V with names := fun k x u => by show (w.s.names ++ _).lookup k = some x; rw [List.lookup_append, u]; rfl
             rks := List.subset_append_right .., fits := closed_fits.1 ft'
             fresh := fun k u => by
               obtain ⟨z, mz, ez⟩ := List.lookup_isSome_iff.1 (show ((w.s.names ++ namesOf i o.ring o.x.rid (partners o.t i)).lookup k).isSome from u)
               rcases List.mem_append.1 mz with mz | mz
               · exact .inl (List.lookup_isSome_iff.2 ⟨z, mz, ez⟩)
               · obtain ⟨j, mj, rfl⟩ := List.mem_map.1 mz
                 cases eq_of_beq ez
                 refine .inr fun op => ?_
                 have nj : j ∉ G.corrupt := by simpa using (List.mem_filter.1 mj).2
                 rcases le_total i j with v | v <;> simp only [Opened, pairOf, min_eq_left, max_eq_right, min_eq_right, max_eq_left, v, h.static.fallen] at op <;> tauto }
  have V := wide none
  have h' := h.mono (Nat.le_succ m)
  have h₀ := h'.grow (i := i) (p := p) (y := none) (y' := none) V (h'.names_ext V rfl rfl h.names.single (fun _ => .inl) (fun z u => by
      rcases List.mem_append.1 u with u | u
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 u; exact .inr k₂
      · rcases List.mem_cons.1 u with rfl | u
        exacts [.inr k₁, .inl u]) (fun _ => .inl)
    (fun z u => (List.mem_append.1 u).imp_right fun u => let ⟨j, _, e⟩ := List.mem_map.1 u; ⟨i, j, o, at'.root.ext V, bo, e.symm⟩)
    (fun _ => .inl) fun _ => .inl) (h'.stores_grown V rfl)
  have sh' : Shadow b b' := by
    refine ⟨sh.1, sh.2.1, ?_, sh.2.2.2⟩
    have d₁ : c'.proc.depth ≠ 0 := p₁ ▸ dp
    have d₂ : c.proc.depth ≠ 0 := dp
    simp only [b, b', aged, if_neg d₁, if_neg d₂, c, c']
    rw [sh.2.2.1]
  have h₁ := h₀.seat (p := p) (a := b) (a' := b') A hi ⟨sh', ok.2.1, ok.2.2.1, ok.2.2.2.1, ok.2.2.2.2.1, nofun⟩ fun _ _ _ _ _ _ _ _ _ _ => nofun
  have ages' : ages (w.S.log.add e) i o.x.rid = a.proc.age :: ages w.S.log i o.x.rid := by simp only [e, y₀, spoke', stp]; exact ages_step ..
  obtain ⟨g, mg, ln⟩ := Both.good_party (L := w.S.log.add e) (t := o.t) (rid := o.x.rid) h₀.static.bad bu (Both.ran_step stp)
  have V₁ := wide (some b)
  rw [Both.seated_grown h.static.log] at h₁
  have S : Both.Stops ⟨w.g, ⟨w.S.log.add e, update w.S.desk i (Both.placed (w.S.desk i) p (some b))⟩, noted w.s (notes s₀),
      { w.booked i p b' (noted w.s (notes s₀)).toChest with log := w.B.log.add e }, w.d, w.z, w.u, w.used, w.fedX, w.opened, w.K⟩ i a'' o a.proc.th H := by
    refine ⟨at'.ext (dB := w.B.desk) V₁, bo, ⟨et.trans ft, es.trans fx, sh.1.trans fr⟩, kn, sn,
      em ▸ Option.not_isSome_iff_eq_none.1 fun u => ea (.inl u), em ▸ fun u => ea (.inr u), fun k lt => ?_, fun l v' o' H' gv a₁ e₁ => ?_,
      g, by obtain ⟨_, _, _, e⟩ := Both.batch_iff.1 bo; rw [e] at mg ⊢; exact mg, ln⟩
    · show k ∈ ages (w.S.log.add e) i o.x.rid
      rw [ages']
      by_cases c : k = a.proc.age
      exacts [c ▸ .head _, .tail _ (frid ▸ ag k (by omega))]
    · by_contra! lt
      obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 gv
      obtain ⟨o₀, r, H₀, a₀, -, -, -, -, g₀, -⟩ := h.records.view v' i f hi u
      obtain ⟨rfl, rfl⟩ := Both.At.same A h.static.seen a₀ (h.at_old (dB := w.B.desk) V₁ gv a₁)
      have l' : (ages (w.S.log.add e) i o.x.rid).Nodup := l
      rw [ages'] at l'
      exact (List.nodup_cons.1 l').1 (e₁ ▸ g₀ a.proc.age (by omega))
  obtain ⟨B, E, u, r, I⟩ := Both.Stops.stopping hG h₁ (by exact A) S (w.booked i p b' s₀.toChest).desk w.B.log
  refine ⟨.sealed ([], [], []), c', none, _, _, _, _, _, w.fedX, w.opened, ?_, ?_, ⟨rfl, rfl⟩, (congrArg (fun k => acts w.g _ (w.booked i p b' k) w.σ) ch).trans r, ?_⟩
  · rw [take_stop (et ▸ bt) (by rw [sh.2.2.1]; exact lv) (p₂ ▸ wt) (by rw [p₄, p₆]; exact ea)]
    refine (mocks_then _ mocks_drawn).trans ((mocks_then _ (mocks_keys ..)).trans ((mocks_then _ mocks_closed).trans ((mocks_pure ..).trans ?_)))
    rw [ch, h.static.chest, er, et, sh.1, frid, ft, fr]; simp only [c', er, frid, sh.1, fr]; rfl
  · rw [stp, ← ft, ← frid, ← et, ← er, ← eage]; exact if_neg (p₁ ▸ dp)
  · exact (congrArg (fun s => Both.Inv ⟨w.g, _, s, _, _, _, _, _, w.fedX, w.opened, w.K⟩ m) (show s₁ = _ from closed_eta _)).mpr I
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
