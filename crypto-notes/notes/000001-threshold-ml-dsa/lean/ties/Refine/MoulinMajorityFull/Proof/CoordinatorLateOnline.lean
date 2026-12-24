import Refine.MoulinMajorityFull.Proof.CoordinatorLatePair
import Refine.MoulinMajorityFull.Proof.CoordinatorLateStep
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Coordinator.Committed
variable {G : Setup} {α β : Type} {X : Tables}

namespace Committed
def signedBy (p : ReadyBatch) (ts : List ℕ) (m : Bytes) : Last Bool × RunState G → Prg (Ended G)
  | (.done _, _) => pure (.signed [])
  | (.last z, D) => .signed <$> D.signatures p ts m (MoulinMajority.unpack [(true, 1280 * D.l.taken)] z)
theorem online_run (D : RunState G) (p ts m) :
    (Job.session D p ts m).run = (lateP role 0 serve (signingHere D.l.task D.l.party p ts m)).run D >>= signedBy p ts m := by
  rw [Job.run]
  refine congrArg₂ (fun (x : Prg _) f => x >>= f) (by rw [onlineRun, StateT.run_bind, StateT.run_get, pure_bind]) (funext fun y => ?_)
  rcases y with ⟨_ | _, _⟩ <;> rfl
theorem alike_left {γ : Type} {t : MoulinMajority.Task G} {y : Told} {z : Finding G ⊕ γ} (h : Alike t (some y) z.getLeft?) : ∃ u, z = .inl u ∧ y.As t.f (partiesFor t u) u := by
  rcases z with u | u
  · cases h; exact ⟨u, rfl, ‹_›⟩
  · cases h
theorem trk_tail {γ : Type} {log} {p : Host G α} {q : ByteBlame.Coordinator G β} {Q Q'} {φ : α → γ} (h : Trk X log p q Q)
    (u : ∀ l a b, Q l a b → Q' l (φ a) b) : Trk X log (p >>= fun a => pure (φ a)) q Q' := by
  simpa using h.bind (f := fun a => pure (φ a)) (g := pure) fun l a b _ hq => trk_pure (u l a b hq)
theorem attempts_ok {r : Session G} {D p} {ts : List ℕ} (hr : r.ready = some (D, p)) (h : ts <+: r.attempts) :
    ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, p.image τ ≠ none) ∧ ts.length ≤ 32 ∧ r.attempts.take ts.length = ts := by
  have e : r.attempts = (List.range 32).filter (p.image · ≠ none) := by rw [Session.attempts, hr]; rfl
  refine ⟨(e ▸ List.pairwise_lt_range.filter _ : r.attempts.Pairwise _).sublist h.sublist, fun τ m => ?_, ?_, (List.prefix_iff_eq_take.1 h).symm⟩
  · have := h.subset m
    rw [e, List.mem_filter] at this
    exact of_decide_eq_true this.2
  · exact h.length_le.trans (e ▸ (List.length_filter_le _ _).trans (by simp))
end Committed

theorem phases_of (step : Step) (forms : Forms) (closes : Closes) : Phases := by
  intro G k X key U l i c n
  induction n with
  | zero => intro r p signed log hU eU hi R; exact trk_pure ⟨.none, rfl⟩
  | succ n ih =>
    intro r p signed log hU eU hi R
    have S : Indexed k l.task i := eU ▸ hU.after
    erw [signingSessions]
    rw [ByteBlame.signingSessions, ← eU]
    refine (trk_game _).bind ?_
    rintro log₁ a _ - rfl
    rcases a.request with _ | ⟨ts, msg⟩
    · exact trk_pure ⟨.none, rfl⟩
    refine Trk.call (runs_pure _) ?_
    dsimp only
    split_ifs with ok
    swap
    · exact trk_off
    obtain ⟨D, hr, rfl, due⟩ := R.ready
    obtain ⟨t1, t2, t3, t4⟩ := attempts_ok hr ok.2.1
    rw [Option.filter_some, if_pos (decide_eq_true ⟨ok.1, t1, t2⟩)]
    dsimp only
    refine Trk.skip (evals_hashAt _ _) ?_
    set dg := X.hashed "sign" [D.l.digest, counted ts, msg]
    let D₁ : RunState G := { D with l := { D.l with digest := dg, start := D.l.n, attempts := ts.length }, past := [], kept := false }
    let s : Session G := { t := r.t, job := .session D₁ p ts msg, whole := r.whole }
    let p' : ReadyBatch := { p with image := fun τ => if τ ∈ ts then none else p.image τ }
    let r' : Session G := { r with ready := some (D, p') }
    have R' : Ready r' U D.l p' := ⟨R.t, ⟨D, rfl, rfl, due⟩, R.opened, R.round, R.inquiry, R.found, R.noted, R.failed,
      fun τ h => R.few τ fun z => h (by simp only [p', z, ite_self]), R.n, R.whole⟩
    have ne : ts.length ≠ 0 := by simpa using ok.1
    obtain ⟨D₂, cp, el, ed, ek⟩ := computes_serve (X := X) D₁ (.spend p.key p.A msg)
    have A : At D.l.task i 0 D₂ := ⟨el ▸ rfl, el ▸ hi, ⟨(0, 1536 * ts.length), by rw [el]; exact .inr ⟨ne, Nat.zero_add _, by omega, rfl⟩⟩, el ▸ R.n,
      fun z => (z (ed.trans due)).elim, el ▸ fun z => (ne z).elim, el ▸ S.plain, el ▸ t3, nofun, nofun⟩
    have calm : Calm D.l.task U s := ⟨R.t, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, R.t ▸ S.plain, R.whole⟩
    have run := (rest_refl (X := X) s.job.run).of_eq (online_run D₁ p ts msg)
    rw [signingHere_eq] at run
    have zero : stagedBy D₂.l D₂.kept = 0 := by rw [el, ek]; simp [stagedBy, D₁]
    obtain ⟨go, lg, st, wh, W⟩ := waits_of (c₀ := none) A calm zero.symm S.batch S.plain (by omega) nofun
      (rest_ask run cp)
    generalize Session.board _ _ = s₁ at go lg W st wh
    have opens : ∃ L, Runs X ((model k.K key).opens r ts.length msg).run L (some (some (s₁, encode [D.l.sid, counted ts, msg]), r')) := by
      have w : ∃ L, Runs X (r.sign ts msg).run L (some (some (s, encode [D.l.sid, counted ts, msg]), r')) := by
        simp only [Session.sign, hr]
        rw [if_neg (by simp only [R.failed, Bool.false_eq_true, false_or, not_not]; exact ⟨ok.1, t1, t2⟩)]
        exact ⟨_, runs_bind (runs_compute (computes_hashAt _ _)) (runs_pure _)⟩
      have u : Runs X s.turn.run ([] ++ stepped X s none) (some (some none, s₁)) := by
        rw [Session.turn, if_pos ⟨rfl, rfl⟩]
        refine runs_bind go ?_
        simp only [W.round, W.live, not_true, if_false, Option.isSome_some, and_self, if_true]
        exact runs_pure _
      obtain ⟨L, w⟩ := w
      have w' : Runs X (r.sign (r.attempts.take ts.length) msg).run L (some (some (s, encode [D.l.sid, counted ts, msg]), r')) := by
        rw [t4]; exact w
      exact ⟨_, runs_bind w' (runs_map (runs_map u))⟩
    obtain ⟨L, opens⟩ := opens
    refine Trk.call opens ?_
    obtain ⟨_, ev⟩ := evals_serve (X := X) GameState.init.2 ⟨D₁.l.party, ⟨D₁.l.task, []⟩, 0, [], none, none⟩ (.spend p.key p.A msg)
    rw [signing_eq, ByteBlame.coordAfterCommit, LawfulMonad.bind_assoc]
    refine Trk.skip ev ?_
    dsimp only
    have tail (log : List Point) : Trk X log (do
          let a ← game (ByteBlame.askCorrupt {})
          signingSessions ofModel U i (model k.K key) c n r' (signed ∨ a.signed))
        (do let a ← ByteBlame.askCorrupt {}
            ByteBlame.signingSessions D.l U.partyList c n p' (signed ∨ a.signed)) fun _ y z => Alike U y.1 z.1 ∧ y.2 = z.2 :=
      (trk_game _).bind fun l a b _ e => e ▸ ih r' p' _ l hU eU hi R'
    have e₂ : D₂.l = { D.l with digest := dg, start := D.l.n, attempts := ts.length } := el
    rw [show (none : Option Vals) = D₂.due from (ed.trans due).symm]
    refine enters (e := 0) (sn := { echo := D.l.task.parties }) (n := 5) (D := D₂) (log₀ := []) (past₀ := []) step forms ⟨hU, eU, fun n _ => stage_plain S.plain n⟩ ⟨?_, ?_, ?_⟩ (.inl (by omega)) S.batch.1.2.1.ne_empty ⟨nofun, by omega⟩
      (fun _ => nofun) (fun _ _ _ => hi ▸ pair_online S.batch.1.2.1 (indexed_mem S) p ts _) A e₂ List.nil_suffix List.nil_prefix nofun
      ⟨by omega, by omega⟩ st wh lg zero.symm W
    · exact fun log y z c past _ _ h => trk_pure ⟨.some h, rfl⟩
    · intro log o b e D' s' F v c' past m _ _ _ A' _ calm w R₁
      have op : s'.opened ≠ 0 := by rw [w.opened]; omega
      refine landed_sends calm w (indexed_inj S) S.batch.1.2.1 (stage_plain S.plain _) (runOn_signed calm.live R₁) (advance_done op rfl rfl rfl) ?_
      dsimp only
      rw [pure_bind]
      refine (closes G k X key _ o r' U D.l D'.l p' i v c' _ hU eU R' A'.t).bind ?_
      rintro log'' ⟨_ | y, r⟩ z - ⟨h3, h4⟩
      · obtain ⟨rfl, rfl⟩ := h4 rfl
        exact tail _
      · obtain ⟨u, rfl, h5⟩ := alike_left h3
        exact trk_pure ⟨.some h5, rfl⟩
    · intro log z D' s' F l c' past m _ _ _ calm last op R₁
      obtain ⟨y, sg⟩ := closed_signatures (X := X) D' p ts msg (MoulinMajority.unpack [(true, 1280 * D'.l.taken)] z)
      have R₂ : Rest X s'.job.run (tapeOf s' F) (pure (.signed y)) := Rest.computes (f := fun y => pure (Ended.signed y)) R₁ sg
      exact landed_last calm last (runOn_signed calm.live R₂) (advance_done op rfl rfl rfl) (tail _)
end Refine.MoulinMajorityFull.Coordinator
