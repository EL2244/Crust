import Refine.Nunatak.Proof.Whole.Quiet
import Refine.Nunatak.Proof.Whole.StartZ
import Refine.Nunatak.Proof.Whole.KeepRuns
import Refine.Nunatak.Proof.Party.Drop
import Refine.Nunatak.Proof.Dealer.FormsPlan
/-! # What the calls of a batch share -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Plan Request Sid B32 RState)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Honest Quiet Shrinks after Alive said Sim)
open nunatak (Abort)

theorem the_eq {α : Type} {P : α → Prop} {a : α} (h : P a) (one : ∀ b, P b → b = a) : the P = some a := by
  unfold the; rw [dif_pos ⟨a, h⟩]; exact congrArg some (one _ (Exists.choose_spec ⟨a, h⟩))
theorem the_none {α : Type} {P : α → Prop} (h : ∀ a, ¬ P a) : the P = none := dif_neg fun ⟨a, y⟩ => h a y
theorem isPlan_inj {r p p'} (h : IsPlan r p) (h' : IsPlan r p') : p = p' := rawOf_inj (h.raw.symm.trans h'.raw)
theorem the_plan {r p} (h : IsPlan r p) : the (IsPlan r) = some p := the_eq h fun _ y => isPlan_inj y h
theorem bytes_seedOf (n : B32) : bytes (seedOf n).val = b32Bytes n := by
  have : ∃ a : Std.Array U8 32#usize, bytes a.val = b32Bytes n :=
    ⟨arr 32#usize (fix _ (b32Bytes n)), by rw [bytes_arr]; exact ofFn_fix _ _ (b32Bytes_length n)⟩
  unfold seedOf the; rw [dif_pos this]; exact this.choose_spec

theorem mapM_ok_mem {α β ε : Type} {f : α → Except ε β} : ∀ {l : List α} {ks}, l.mapM f = .ok ks → ∀ {a}, a ∈ l → ∃ k, f a = .ok k
  | [], _, _, _, h => nomatch h
  | b :: l, _, e, a, h => by
    rw [List.mapM_cons] at e
    cases fb : f b with
    | error _ => rw [fb] at e; cases e
    | ok k =>
      cases fl : l.mapM f with
      | error _ => rw [fb, fl] at e; cases e
      | ok _ => exact (List.mem_cons.1 h).elim (· ▸ ⟨k, fb⟩) (mapM_ok_mem fl)

variable {Y : Scene} {z z' : Z} {p : Party} {x x' : nunatak.party.Party} {B : Books} {n : ℕ} {s : Code.State} {u u' : U}
theorem Opens.frame (o : Opens p z z') : Frame p z z' :=
  ⟨fun i r e d => (o.keep i r e).resolve_right fun y => d y.1, fun r e d => (o.back r e).resolve_right fun y => d y.1,
    fun _ => (o.fixed.1 ▸ ·), fun _ e _ => o.fixed.2.1 ▸ e⟩
theorem Scene.signs (Y : Scene) (m κ) : Y.calling.Signs (Y.C.batch Y.tr Y.T m κ) := Y.C.returns.2 ..
theorem Joint.mono (J : Joint Y n s B u) : Joint Y (n + 1) s B u :=
  { J with count := ⟨J.count.1.trans (Nat.le_succ _), fun q => (J.count.2 q).trans (Nat.le_succ _)⟩ }
theorem Joint.ground (J : Joint Y n s B u) : Ground Y u.1.1 s.names s.link u.1.2.proto :=
  (J.signing.holds _ (Code.exists_honest Y.c).choose_spec).ground
section
variable (J : Joint Y n s B u) (hp : Honest Y.c p) (hx : s.party p = some x)
include J hp hx
theorem Joint.tracks : Tracks Y.C.O Y.K p x B.notes u.1.2.proto := ((J.signing.holds p hp).tracks hx).2
theorem Joint.place : Placed Y p x B u.1.1 := by simpa only [hx] using J.placed p hp
theorem Joint.tr : bytes x.public.tr.val = Y.tr := (J.tracks hp hx).1.key.1.2.1.2.2.2.2
theorem Joint.pair (F : Y.Fair) {q : Party} (d : q ≠ p) : bytes (x.secret.pair.val[q.val]!).val = b32Bytes (Y.key q) :=
  ((J.tracks hp hx).1.pieces q d).2.trans (F.1 q)
/-- The calls are as Statement.Total says. -/
theorem Joint.total (P : Parts) (W : Words64) (small : n < 2 ^ 20) (m κ) :
    @Total (Y.C.batch Y.tr Y.T m κ) (Y.calling.Allows x (Y.C.batch Y.tr Y.T m κ)) x := by
  refine (P.totals W).2.2 _ x (J.reached p x hx) ?_ _ (Y.signs m κ)
  have := congrArg List.length (J.place hp hx).seen
  have := J.count.2 p
  simp only [List.length_map] at *
  unfold Room; omega
theorem Joint.olds_eq (plan : nunatak.engine.Plan) : (olds x plan).map (fun _ => ()) =
    ((plan.old.val.map oldName).mapM (findNonce (B.notes.party p) plan.roles)).map fun _ => () := by
  have e : findNonce (noteIn x) = findNonce (B.notes.party p) := by
    funext roles id; unfold findNonce noteIn; rw [(J.tracks hp hx).1.marks.1]
  unfold olds; rw [e]
  cases (plan.old.val.map oldName).mapM (findNonce (B.notes.party p) plan.roles) <;> rfl
theorem Joint.holdsOld_error {plan e} (h : olds x plan = .error e) :
    semA Y (holdsOld p plan) B u = pure ((.error (some e), B), u) := by
  rw [semA_holdsOld, ← J.olds_eq hp hx, h]; rfl
theorem Joint.holdsOld_ok {plan l} (h : olds x plan = .ok l) : semA Y (holdsOld p plan) B u = pure ((.ok (), B), u) := by
  rw [semA_holdsOld, ← J.olds_eq hp hx, h]; rfl
/-- The model's party takes a plan whose old nonces the party holds. -/
theorem Joint.takes {plan l m} (h : olds x plan = .ok l) (i : IsPlan plan m) (ok : m.Ok) : u.1.1.takes p m := by
  refine ⟨ok, fun y hy => ?_⟩
  have e := J.olds_eq hp hx plan
  rw [h] at e
  obtain ⟨ks, e⟩ : ∃ ks, (plan.old.val.map oldName).mapM (findNonce (B.notes.party p) plan.roles) = .ok ks := by
    revert e; cases (plan.old.val.map oldName).mapM (findNonce (B.notes.party p) plan.roles) <;> intro e
    · cases e
    · exact ⟨_, rfl⟩
  have mem : (b64Bytes y.1, y.2.val) ∈ plan.old.val.map oldName := by
    rw [show plan.old.val.map oldName = _ from i.old]; exact List.mem_map_of_mem hy
  obtain ⟨k, f⟩ := mapM_ok_mem e mem
  obtain ⟨o, ho, a, b, c, -⟩ := findNonce_ok f
  obtain ⟨sid, ρ, g, a₁, a₂, a₃, a₄⟩ := (J.place hp hx).takes o (List.mem_of_getElem? ho) c
  rw [a] at a₁ a₃ a₄
  obtain rfl := b64Bytes_inj a₁
  obtain rfl : ρ = m.roles := by
    rw [b] at a₂
    refine Equiv.ext fun k => Fin.ext ?_
    fin_cases k
    exacts [a₂.1.symm.trans i.roles.1, a₂.2.1.symm.trans i.roles.2.1, a₂.2.2.symm.trans i.roles.2.2]
  exact ⟨⟨g, a₃⟩, a₄⟩
theorem Joint.inWork : InWork x ↔ ¬ (B.stage p = none ∨ ∃ a b c, B.stage p = some (.joined a b c)) := by
  have := (J.place hp hx).stage
  unfold AtStage at this; unfold InWork
  split at this <;> rename_i a b
  · rw [a, b]; exact iff_of_false id fun y => y (.inl rfl)
  · rw [a, b]; exact iff_of_true trivial fun y => y.elim nofun fun ⟨_, _, _, e⟩ => nomatch e
  · rw [a, b]; exact iff_of_true trivial fun y => y.elim nofun fun ⟨_, _, _, e⟩ => nomatch e
  · rw [a, b]; exact iff_of_false id fun y => y (.inr ⟨_, _, _, rfl⟩)
  · rw [a, b]; exact iff_of_true trivial fun y => y.elim nofun fun ⟨_, _, _, e⟩ => nomatch e
  · exact this.elim
theorem Joint.idle_work (h : InWork x) : semA Y (Batch.idle p) B u = pure ((.error (some .Order), B), u) := by
  rw [J.inWork hp hx, not_or, not_exists] at h
  unfold Batch.idle; rw [semA_bind_ok _ _ _ _ (semA_get ..)]
  split
  · exact absurd ‹_› h.1
  · exact absurd ⟨_, _, ‹_›⟩ (h.2 _)
  · rfl
theorem Joint.idle_free (h : ¬ InWork x) : semA Y (Batch.idle p) B u = pure ((.ok (), B), u) := by
  rw [J.inWork hp hx, not_not] at h
  unfold Batch.idle; rw [semA_bind_ok _ _ _ _ (semA_get ..)]
  rcases h with h | ⟨_, _, _, h⟩ <;> rw [h] <;> rfl
theorem Joint.calls_eq {α β : Type} {len} {f : α → β} {g r} (short : len < 2 ^ 30) (run : g x = ok (r, x')) :
    calls Y.c p len s f g = (some (said f r), after s p [] [] x x' (s.approvals p) s.signs) := by
  unfold calls; rw [if_neg (by omega)]
  exact Code.act_eq hp hx (by rw [run, bind_tc_ok]; rfl)
/-- The party enters the stage σ, while the engine's state opens to z'. -/
theorem Joint.enters {w σ} {k : ℕ} (o : Opens p u.1.1 z') (G : Ground Y z' s.names s.link u.1.2.proto ∧ Runs Y z')
    (see : Sees u' z' u.1.2.proto) (work : w.map workOf = σ.map Stage.work) (len : k = z'.runs.length)
    (st : AtStage Y p { x with preparing := w } z' w σ) (reached : Reached Y.calling { x with preparing := w }) :
    Joint Y (n + 1) (after s p [] [] x { x with preparing := w } (s.approvals p) s.signs) (Books.enter { B with runs := k } p σ) u' := by
  have e : (Books.enter { B with runs := k } p σ).notes = B.notes.upd p ({ · with working := w.map workOf }) := by rw [work]; rfl
  have a := see.1
  refine J.quiet hp hx (e ▸ Tracks.work (J.tracks hp hx) w) (e ▸ ⟨fun q d => ⟨upd_party_ne _ _ _ d, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
      by rw [upd_party], fun _ _ _ => by rw [upd_party]; rfl⟩) rfl
    (e ▸ ⟨⟨rfl, rfl⟩, rfl, by rewrite [upd_party]; exact fun _ => id, by rw [upd_party]; exact fun m h => ⟨m, h, rfl⟩⟩) see.2
    (a.ground G.1) (a.ran G.2) (len.trans (by rw [a.runs])) (a.runs ▸ o.full J.full) (o.frame.trans (.alike a))
    (fun q d => ⟨update_of_ne d .., rfl⟩) (a.placed (o.placed (J.place hp hx) Y.h.1 ?_ ⟨rfl, rfl⟩ rfl ?_))
    ((J.count.2 p).trans (Nat.le_succ _)) reached
  · show AtStage Y p _ z' w (update B.stage p σ p); rw [update_self]; exact st
  · rw [e, upd_party]; exact fun _ h _ => h
/-- The party stays as it is, while the engine notes a name or nothing. -/
theorem Joint.stays (o : Opens p u.1.1 z') (G : Ground Y z' s.names s.link u.1.2.proto ∧ Runs Y z')
    (see : Sees u' z' u.1.2.proto) (runs : z'.runs = u.1.1.runs) :
    Joint Y (n + 1) (after s p [] [] x x (s.approvals p) s.signs) B u' := by
  have a := see.1
  refine J.quiet hp hx (J.tracks hp hx) ⟨fun _ _ => ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, fun _ _ _ => rfl⟩ rfl
    ⟨⟨rfl, rfl⟩, rfl, fun _ => id, fun m h => ⟨m, h, rfl⟩⟩ see.2 (a.ground G.1) (a.ran G.2)
    (J.runs.2.trans (by rw [a.runs, runs])) (a.runs ▸ o.full J.full) (o.frame.trans (.alike a)) (fun _ _ => ⟨rfl, rfl⟩)
    (a.placed (o.placed (J.place hp hx) Y.h.1 ?_ ⟨rfl, rfl⟩ rfl fun _ h _ => h)) ((J.count.2 p).trans (Nat.le_succ _))
    (J.reached p x hx)
  have := (J.place hp hx).stage
  unfold AtStage at this ⊢
  rw [runs]; exact this
theorem Joint.still : Joint Y (n + 1) (after s p [] [] x x (s.approvals p) s.signs) B u :=
  J.stays hp hx (.refl ..) ⟨J.ground, J.runs.1⟩ (.refl u) rfl
/-- The batch in work ends with no drop. -/
theorem Joint.idles (reached : Reached Y.calling (Nunatak.idle x)) :
    Joint Y (n + 1) (after s p [] [] x (Nunatak.idle x) (s.approvals p) s.signs) (B.enter p none) u :=
  J.enters hp hx (w := none) (σ := none) (.refl ..) ⟨J.ground, J.runs.1⟩ (.refl u) rfl J.runs.2 trivial reached
/-- **A call out of turn.** -/
theorem Joint.quits (h : Quits x x') (reached : Reached Y.calling x') : Joint Y (n + 1) (after s p [] [] x x' (s.approvals p) s.signs)
    ((B.note p fun n => (n.working.bind (·.drops)).elim id dropPlan n).enter p none) u := by
  have T := J.tracks hp hx
  have drops {plan} (D : Drops x plan x') (w : (B.notes.party p).working.bind (·.drops) = some plan) : Joint Y (n + 1)
      (after s p [] [] x x' (s.approvals p) s.signs) ((B.note p fun n => (n.working.bind (·.drops)).elim id dropPlan n).enter p none) u := by
    have e : ((B.note p fun n => (n.working.bind (·.drops)).elim id dropPlan n).enter p none).notes =
        (B.notes.upd p ({ · with working := none })).upd p (dropPlan plan) := by
      simp only [Books.enter, Books.note, Notes.upd, update_self, update_idem, w]; rfl
    have none' : x'.preparing = none ∧ x'.seen = x.seen := by
      have := D.2; unfold Nunatak.idle at this
      exact ⟨congrArg (·.preparing) this, congrArg (·.seen) this⟩
    refine J.quiet hp hx (e ▸ ((Tracks.work T none).dropPlan D.1 D.2).1) (by
        rw [e, upd_upd]
        exact ⟨fun q d => ⟨upd_party_ne _ _ _ d, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, by rw [upd_party]; rfl,
          fun _ _ _ => by rw [upd_party]; rfl⟩) rfl (by
        rw [e, upd_upd]
        exact ⟨⟨rfl, rfl⟩, rfl, by rewrite [upd_party]; exact fun _ => id, by rw [upd_party]; exact Code.dropPlan_ids plan _⟩) rfl
      J.ground J.runs.1 J.runs.2 J.full .refl (fun q d => ⟨update_of_ne d .., rfl⟩)
      ((Opens.refl p _).placed (J.place hp hx) Y.h.1 ?_ ⟨none'.2, rfl⟩ rfl ?_) ((J.count.2 p).trans (Nat.le_succ _)) reached
    · show AtStage Y p _ _ _ (update B.stage p none p); rw [update_self, none'.1]; trivial
    · rw [e, upd_upd, upd_party]
      intro m' hm sp
      obtain ⟨m, hm₀, rfl⟩ := List.mem_map.1 hm
      clear hm; revert sp; beta_reduce; split
      · nofun
      · exact fun _ => hm₀
  have keeps (e : x' = Nunatak.idle x) (w : (B.notes.party p).working.bind (·.drops) = none) : Joint Y (n + 1)
      (after s p [] [] x x' (s.approvals p) s.signs) ((B.note p fun n => (n.working.bind (·.drops)).elim id dropPlan n).enter p none) u := by
    have : (B.note p fun n => (n.working.bind (·.drops)).elim id dropPlan n) = B := by
      simp only [Books.note, w, Option.elim, id, update_eq_self]
    rw [this]; subst e; exact J.idles hp hx reached
  have w := T.1.marks.2.2
  unfold Quits at h; unfold working at w
  rcases e : x.preparing with _ | _ | _ | _ | _ <;> rw [e] at h w
  exacts [keeps h (by rw [← w]; rfl), drops h (by rw [← w]; rfl), keeps h (by rw [← w]; rfl), keeps h (by rw [← w]; rfl),
    drops h (by rw [← w]; rfl)]
end
/-- A call is played at an honest party that exists, on a short message, or on neither side. -/
theorem Joint.played (J : Joint Y n s B u) (p : Party) (len : ℕ) :
    (len < 2 ^ 30 ∧ Alive Y.K ∧ Honest Y.c p) ∧ (∃ x, s.party p = some x) ∨ ¬ (len < 2 ^ 30 ∧ Alive Y.K ∧ Honest Y.c p) ∧
      ∀ {α β : Type} (f : α → β) g, calls Y.c p len s f g = (none, s) := by
  by_cases c : len < 2 ^ 30 ∧ Alive Y.K ∧ Honest Y.c p
  · have := (J.signing.holds p c.2.2).party
    split at this
    exacts [absurd c.2.1 this.1, .inl ⟨c, _, ‹_›⟩]
  refine .inr ⟨c, fun f g => ?_⟩
  unfold calls
  split
  · rfl
  refine Code.act_none (by_contra fun y => c ?_)
  obtain ⟨a, b⟩ := not_or.1 y
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 a
  exact ⟨by omega, ((J.signing.holds p (not_not.1 b)).tracks hx).1, not_not.1 b⟩
/-- A result with no draw on either side. -/
theorem sim_pure {α : Type} {a : α × Code.State} {b : (α × Books) × U} {k : ℕ}
    (h : ¬ Off b.2 → a.1 = b.1.1 ∧ Joint Y k a.2 b.1.2 b.2) :
    Sim (fun r r' => r.1 = r'.1.1 ∧ Joint Y k r.2 r'.1.2 r'.2) (fun r' => Lost r'.1.2 r'.2) (pure a) (pure b) := by
  by_cases o : Off b.2
  exacts [.bad (.inr o), .ret (h o)]

end Refine.Nunatak.Whole
