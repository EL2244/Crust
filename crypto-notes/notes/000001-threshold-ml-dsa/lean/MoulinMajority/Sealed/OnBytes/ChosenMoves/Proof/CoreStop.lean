import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreStopCore
import MoulinMajority.Sealed.OnBytes.Proof.CoreStop
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
  Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinMajority.Sealed.OnBytes.Core (lookup_mem via_mapM)
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ}

theorem pair_ends {a b i j : Party G} (h : pairOf a b = pairOf i j) : a = i ∧ b = j ∨ a = j ∧ b = i := by
  rcases le_total a b with u | u <;> rcases le_total i j with v | v <;> simp only [pairOf, u, v, min_eq_left, max_eq_right, min_eq_right, max_eq_left, Prod.mk.injEq] at h
  exacts [.inl h, .inr h, .inr h.symm, .inl h.symm]
/-- The names under which a batch has read run keys are those of each of its parties. -/
theorem Both.Inv.named (h : w.Inv m) (A : w.s.seen.Apart) {o v H} (a : w.At i o v H) (b : isBatch o.t) {j y}
    (e : ((o.x.rid, pairOf i j), y) ∈ w.s.names) : y = o.ring j := by
  obtain ⟨i', j', o', a', -, e'⟩ := h.names.names _ e
  obtain ⟨e₁, rfl⟩ := Prod.mk.inj e'
  obtain ⟨e₂, e₃⟩ := Prod.mk.inj e₁
  by_cases c : i' = i
  · subst c
    rw [(((a.rid A a' e₂).2 rfl).2.2.2 b).1]
    rcases pair_ends e₃ with ⟨-, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases pair_ends e₃ with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
    exacts [(c rfl).elim, (h.ring_batch A a a' e₂.symm b (Ne.symm c)).symm]
theorem Both.Inv.uncrossed (h : w.Inv m) (A : w.s.seen.Apart) {x} (k : Kind w.s.seen x false) : ¬ w.s.Crossed x false := fun c =>
  nomatch (h.names.kinds _ c).unique A k
section
variable {g : Fix G} {κ : Ring G} {rid : Dig}
/-- The service after party i has read its run keys with the parties l. -/
abbrev keyed' (s : Mid G) (i : Party G) (κ : Ring G) (rid : Dig) (l : List (Party G)) : Mid G :=
  { s with kinds := l.map (fun _ => (rid, false)) ++ s.kinds, names := s.names ++ l.map fun j => ((rid, pairOf i j), κ j) }
theorem keys_seen (l : List (Party G)) (s : Mid G) : (lefts g i (l.mapM fun j => (wish (.old κ (.runKey j rid)) : Acts G Dig)) s).2.seen = s.seen := by
  induction l generalizing s with
  | nil => rfl
  | cons j l ih =>
    rw [List.mapM_cons, lefts, runs_bind, runs_bind, runs_pure]
    refine (ih _).trans ?_
    rw [runs_wish, does_runKey]; split <;> rfl
theorem left_keys (hi : i ∉ G.corrupt) (nw : κ.new = ∅) (l : List (Party G)) (s : Mid G) (nc : ¬ s.Crossed rid false) (nm : ∀ j y, ((rid, pairOf i j), y) ∈ s.names → y = κ j) :
    lefts g i (l.mapM fun j => (wish (.old κ (.runKey j rid)) : Acts G Dig)) s =
      (l.map fun j => OnBytes.Core.runKey (narrow g) (keysOf g s.keys i κ) i j rid, keyed' s i κ rid l) := by
  induction l generalizing s with
  | nil => simp only [List.map_nil, keyed', List.nil_append, List.append_nil]; rfl
  | cons j l ih =>
    have nm' (k y) (u : ((rid, pairOf i k), y) ∈ (s.named i κ j rid).names) : y = κ k := (List.mem_append.1 u).elim (nm k y) fun u => by
      obtain ⟨e, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 u)
      rcases pair_ends (Prod.mk.inj e).2 with ⟨-, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have one : runs g true true true i (wish (.old κ (.runKey j rid)) : Acts G Dig) s =
        (OnBytes.Core.runKey (narrow g) (keysOf g s.keys i κ) i j rid, s.named i κ j rid) := by
      rw [runs_wish, does_runKey, if_neg fun u => u.2.elim nc (· nw)]
      refine Prod.ext ?_ rfl
      unfold OnBytes.Core.runKey
      by_cases c : j ∈ G.corrupt
      · rw [if_neg fun u => u.2.1 c, if_pos (.inr c), keysOf_pair, ← key_at]
        simp only [Mid.runAt, Mid.runKey, if_pos c]
        rw [show rising (κ j) κ.new (pairOf i j) = rising none ∅ (pairOf i j) by rw [nw]; exact rising_empty]; exact eval_bind ..
      · obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (show ((s.named i κ j rid).names.lookup (rid, pairOf i j)).isSome by simp [Mid.named, List.lookup_append])
        rw [if_pos ⟨rfl, c, by rw [e, nm' j y (lookup_mem e)]⟩, if_neg (not_or.2 ⟨hi, c⟩)]; rfl
    rw [List.mapM_cons, lefts, runs_bind, one, runs_bind]
    have := ih (s.named i κ j rid) (fun u => nc ((List.mem_cons.1 u).resolve_left nofun)) nm'
    rw [lefts] at this
    rw [this, runs_pure]
    refine Prod.ext rfl ?_
    have turn (n) (a : Dig × Bool) (k) : List.replicate n a ++ a :: k = a :: (List.replicate n a ++ k) := by
      rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ', List.append_assoc]; rfl
    simp only [keyed', Mid.named, Mid.note, List.map_cons, List.append_assoc, List.cons_append, List.nil_append, List.map_const', turn]
end
theorem take_stop {a : Seat G} (b : isBatch a.proc.t) (lv : a.proc.live) (wt : a.proc.waits) (ea : ¬ ((a.proc.memory.phases 0).isSome ∨ commits a.proc.memory)) (armed) :
    a.take i W armed (.layer .stop) = (do
      let seeds ← wish (.old a.ring (.seeds a.proc.source a.proc.first))
      let keys ← (partners a.proc.t i).mapM fun j => (wish (.old a.ring (.runKey j a.proc.rid)) : Acts G Dig)
      let z ← wish (.old a.ring (.close .failed a.proc.rid a.proc.t.parties true (disclosure ((places a.proc.t i).map seeds) keys)))
      pure (some (.sealed z, { a with proc.live := false }, none))) := by
  obtain ⟨_, _, _, e⟩ := Both.batch_iff.1 b
  refine (if_pos (by rw [e])).trans ?_
  simp only [Proc.take, Proc.stop, Proc.drop, lv, wt, not_true, if_false, if_true, if_neg ea, old_bind, old_mapM, _root_.map_bind]; rfl
theorem left_stop {g : Fix G} {a : Seat G} (hi : i ∉ G.corrupt) (nw : a.ring.new = ∅) (b : isBatch a.proc.t) (lv : a.proc.live) (wt : a.proc.waits)
    (ea : ¬ ((a.proc.memory.phases 0).isSome ∨ commits a.proc.memory)) (armed) (s : Mid G) : ∃ out s',
    lefts g i (a.take i W armed (.layer .stop)) s = (some (.sealed out, { a with proc.live := false }, none), s') ∧ s'.seen = s.seen ∧
      (¬ s.Crossed a.proc.first false → ¬ s.Crossed a.proc.rid false → (∀ j y, ((a.proc.rid, pairOf i j), y) ∈ s.names → y = a.ring j) →
        s.Agrees .failed a.proc.rid a.proc.t.parties i a.ring → let y := shownOf g s.keys i a
        let s₁ := (keyed' (s.note a.proc.first false) i a.ring a.proc.rid (partners a.proc.t i)).closed g true i a.ring .failed a.proc.rid a.proc.t.parties y
        out = s₁.sealedAt g true i a.ring .failed a.proc.rid a.proc.t.parties true y ∧ s' = s₁) := by
  obtain ⟨x₁, s₁, e₁⟩ : ∃ (x : Fin 64 → Dig) (s₁ : Mid G), does g true true true i (.old a.ring (.seeds a.proc.source a.proc.first)) s = (x, s₁) := ⟨_, _, rfl⟩
  obtain ⟨x₂, s₂, e₂⟩ : ∃ x s₂, lefts g i ((partners a.proc.t i).mapM fun j => (wish (.old a.ring (.runKey j a.proc.rid)) : Acts G Dig)) s₁ = (x, s₂) := ⟨_, _, rfl⟩
  obtain ⟨x₃, s₃, e₃⟩ : ∃ (x : Closed) (s₃ : Mid G), does g true true true i
    (.old a.ring (.close .failed a.proc.rid a.proc.t.parties true (disclosure ((places a.proc.t i).map x₁) x₂))) s₂ = (x, s₃) := ⟨_, _, rfl⟩
  refine ⟨x₃, s₃, ?_, ?_, fun n₁ n₂ nm ag => ?_⟩
  · rw [take_stop b lv wt ea]
    refine (runs_bind ..).trans ?_
    rw [(runs_wish ..).trans e₁]
    refine (runs_bind ..).trans ?_
    rw [show runs g true true true i _ s₁ = _ from e₂]
    refine (runs_bind ..).trans ?_
    rw [(runs_wish ..).trans e₃]; rfl
  · have u₁ : s₁.seen = s.seen := by rw [does_seeds] at e₁; split at e₁ <;> cases e₁ <;> rfl
    have u₂ : s₂.seen = s₁.seen := by have := keys_seen (g := g) (i := i) (κ := a.ring) (rid := a.proc.rid) (partners a.proc.t i) s₁; rwa [e₂] at this
    rw [does_close] at e₃; split at e₃ <;> cases e₃
    exacts [u₂.trans u₁, (closed_seen _).trans (u₂.trans u₁)]
  · rw [does_seeds, if_neg fun u => n₁ u.2] at e₁; cases e₁
    rw [left_keys hi nw _ (s.note a.proc.first false) (fun u => n₂ ((List.mem_cons.1 u).resolve_left (by simp))) nm] at e₂; cases e₂
    rw [does_close, if_neg fun u => u.2 (by exact ag)] at e₃; cases e₃
    exact ⟨rfl, rfl⟩
/-- The step End (`Proc.stop`) of an honest party. -/
theorem step_stop (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) : w.Steps i run (.inr (.give p (.layer .stop))) m := by
  by_cases go : ∃ a a', (w.S.desk i).procs p = some a ∧ (w.B.desk i).procs p = some a' ∧ w.ProcOk i a a' ∧ isBatch a.proc.t ∧ a.proc.live ∧ a.proc.waits ∧
      ¬ ((a.proc.memory.phases 0).isSome ∨ commits a.proc.memory)
  swap
  · refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl hr ok => ?_
    have sh := ok.1.mended (i := i) w.B
    obtain ⟨-, p₂, -, p₄, -, p₆⟩ := sh.public
    have lv : (w.B.mended i a').proc.live = a.proc.live := by rw [sh.2.2.1]
    have tk : (w.B.mended i a').proc.t = a.proc.t := by rw [sh.2.2.1]
    have no (b : Seat G) (e₀ : b.proc.t = a.proc.t) (e₁ : b.proc.live = a.proc.live) (e₂ : b.proc.waits = a.proc.waits) (e₃ : commits b.proc.memory = commits a.proc.memory)
        (e₄ : (b.proc.memory.phases 0).isSome = (a.proc.memory.phases 0).isSome) : b.take i W (w.S.desk i).armed (.layer .stop) = pure none := by
      simp only [Seat.take, Proc.take, Proc.stop, e₀, e₁, e₂, e₃, e₄]
      split_ifs with c₀ c₁ c₂ c₃
      any_goals rfl
      exact (go ⟨a, a', hl, hr, ok, isBatch_iff.trans c₀, c₁, c₂, c₃⟩).elim
    exact ⟨[], by rw [no a rfl rfl rfl rfl rfl]; rfl, ⟨nofun, nofun⟩, nofun, fun _ => by dsimp only; rw [no _ tk lv p₂ p₄ p₆]; exact rights_pure ..⟩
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
  let s₀ := keyed' (w.s.note a.proc.first false) i o.ring o.x.rid (partners o.t i)
  let s₁ := s₀.closed w.g true i o.ring .failed o.x.rid o.t.parties y
  let c : Seat G := { a with proc.live := false }
  obtain ⟨out, s', L, e₁, e₂⟩ := left_stop (W := W) (g := w.g) hi (fr ▸ at'.plain bo) bt lv wt ea (w.S.desk i).armed w.s
  refine Both.steps_some h hl hr L fun A bu _ => ?_
  replace A : w.s.seen.Apart := e₁ ▸ A.seen
  have k₁ : Kind w.s.seen a.proc.first false := by have := at'.root.kind.2; rwa [bo, ← fx] at this
  have k₂ : Kind w.s.seen o.x.rid false := by have := at'.kind.1; rwa [bo] at this
  obtain ⟨eo, es'⟩ : out = s₁.sealedAt w.g true i o.ring .failed o.x.rid o.t.parties true y ∧ s' = s₁ := by
    have := e₂ (h.uncrossed A k₁) (h.uncrossed A (frid ▸ k₂)) (fun j y u => fr ▸ h.named A at' bo (frid ▸ u)) (by rw [frid, ft, fr]; exact (h.agrees hG A at').2 bo)
    rwa [shownOf_eq fo, frid, ft, fr] at this
  subst eo es'
  rw [← ea'']
  have stp : stamp a c = some (o.t, o.x.rid, a.proc.age) := (if_neg dp).trans (by rw [← ft, ← frid])
  let y₀ := spoke' i (.sealed (s₁.sealedAt w.g true i o.ring .failed o.x.rid o.t.parties true y)) a c none
  let e : Event (layered W) := .step i run (.inr (.give p (.layer .stop))) y₀ []
  let c' : Seat G := { a'' with proc.live := false }
  let b := aged a c; let b' := aged a'' c'
  have V : w.Wider (notes s₀) (w.S.log.add e) (update w.S.desk i (Both.placed (w.S.desk i) p none)) :=
    let V := h.wider (new := []) A ⟨nofun, nofun⟩ (later_step (i := i) (run := run) w.S.log (.inr (.give p (.layer .stop))) y₀ []) (Both.recs_placed _ none none)
    ⟨V.1, V.2, V.3, V.4, V.5, V.6, V.7, V.8, V.9⟩
  have h' := h.mono (Nat.le_succ m)
  have h₀ := h'.grow (i := i) (p := p) (y := none) (y' := none) V (h'.names_ext V rfl rfl (fun _ _ => .inl) (fun _ => id) (fun z u => by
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
  have V₁ : w.Wider (notes s₀) (w.S.log.add e) (update w.S.desk i (Both.placed (w.S.desk i) p (some b))) :=
    ⟨V.1, V.2, V.3, V.4, V.5, V.6, Both.recs_placed _ _ none, V.8, V.9⟩
  rw [Both.seated_grown h.static.log] at h₁
  have S : Both.Stops ⟨w.g, ⟨w.S.log.add e, update w.S.desk i (Both.placed (w.S.desk i) p (some b))⟩, noted w.s (notes s₀),
      { w.booked i p b' with log := w.B.log.add e }, w.d, w.z, w.u, w.used, w.fedX, w.opened⟩ i a'' o a.proc.th H := by
    refine ⟨at'.ext (dB := w.B.desk) (dr := w.B.drawn) V₁, bo, ⟨et.trans ft, es.trans fx, sh.1.trans fr⟩, kn, sn,
      em ▸ Option.not_isSome_iff_eq_none.1 fun u => ea (.inl u), em ▸ fun u => ea (.inr u), fun k lt => ?_, fun l v' o' H' gv a₁ e₁ => ?_,
      g, by obtain ⟨_, _, _, e⟩ := Both.batch_iff.1 bo; rw [e] at mg ⊢; exact mg, ln⟩
    · show k ∈ ages (w.S.log.add e) i o.x.rid
      rw [ages']
      by_cases c : k = a.proc.age
      exacts [c ▸ .head _, .tail _ (frid ▸ ag k (by omega))]
    · by_contra! lt
      obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 gv
      obtain ⟨o₀, r, H₀, a₀, -, -, -, -, g₀, -⟩ := h.records.view v' i f u
      obtain ⟨rfl, rfl⟩ := Both.At.same A h.static.seen a₀ (h.at_old (dB := w.B.desk) (dr := w.B.drawn) V₁ gv a₁)
      have l' : (ages (w.S.log.add e) i o.x.rid).Nodup := l
      rw [ages'] at l'
      exact (List.nodup_cons.1 l').1 (e₁ ▸ g₀ a.proc.age (by omega))
  obtain ⟨B, E, u, r, I⟩ := Both.Stops.stopping hG h₁ (by exact A) S (w.booked i p b').desk w.B.log
  refine ⟨.sealed ([], [], []), c', none, _, _, _, _, _, w.fedX, w.opened, ?_, ?_, ⟨rfl, rfl⟩, r, ?_⟩
  · rw [take_stop (et ▸ bt) (by rw [sh.2.2.1]; exact lv) (p₂ ▸ wt) (by rw [p₄, p₆]; exact ea)]
    simp only [Common.via_bind, via_mapM]
    exact (rights_then (a := 0) _ (rights_pure ..)).trans ((rights_then _ (rights_mapM (v := fun _ => 0) _ fun _ _ => rights_pure ..)).trans
      ((rights_then (a := ([], [], [])) _ (rights_pure ..)).trans (rights_pure ..)))
  · rw [stp, ← ft, ← frid, ← et, ← er, ← eage]; exact if_neg (p₁ ▸ dp)
  · exact (congrArg (fun s => Both.Inv ⟨w.g, _, s, _, _, _, _, _, w.fedX, w.opened⟩ m) (show s₁ = _ from closed_eta _)).mpr I
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Core
