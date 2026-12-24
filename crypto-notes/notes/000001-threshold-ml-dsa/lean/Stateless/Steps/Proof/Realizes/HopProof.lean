import Stateless.Steps.Proof.Realizes.HopPlain
/-! # The operations on views and proofs run in step -/
noncomputable section
namespace Stateless.Steps.Ops.Hop
open Classical Function Common
open Nunatak.Engine (B32 B64)
open Nunatak.Engine.Tools (replay replayHolds replayRecords replayMono replayGrows)
open Nunatak.Engine.Check.Field (pair₁)

variable {P : Setup} {α γ δ : Type} {J : Party} {held : Held P} {Cl : Table P → B64 → Inst P → Prop}
attribute [local irreducible] Fintype.decidablePiFintype

/-- A step whose value the table fixes, against a kept value. -/
theorem after_replay {p : Prog (Plain P) (Plain.Reply P) α} {T : PTab P} {g : Mem P} {β : Tabs P} (h : Tied J held T (g, β)) {a : α}
    {c : Prop} (e : c → replay T p = some a) :
    Cp (After J held) (lawWith (ro (Plain.law P)) p T) (lawWith (base Cl) (pure (a, unless' c g)) β) := by
  unfold unless'
  split_ifs with hc
  · rw [replayHolds _ p T a (e hc)]; exact Coupled.pure (.inr ⟨rfl, h⟩)
  · exact after_clashed _ _ _ _
/-- A value that a run drew may be read again later. -/
theorem lawWith_again {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog Z V α} (hp : NoDraw p) (q : α → Prog Z V γ)
    (f : α → γ → Prog Z V δ) (T : Tab V) : lawWith (ro ν) (p >>= fun a => q a >>= f a) T =
      lawWith (ro ν) ((p >>= q) >>= fun b => p >>= fun a => f a b) T := by
  rw [bind_assoc, lawWith_seq, lawWith_seq]
  refine bind_congr_support _ fun r hr => ?_
  rw [lawWith_seq, lawWith_seq]
  refine bind_congr_support _ fun r' hr' => ?_
  rw [lawWith_replay ν (replayMono _ _ _ _ (replayGrows ν _ _ r' hr') (replayRecords ν p T hp r hr))]

/-! ## Views -/
variable (J held) in
/-- The view of an evaluator's proof under `ahead`. -/
def viewRun (y : Place) (V V₀ : B64) (k : KeyName) (sh : Planes) : Prog (Plain P) (Plain.Reply P) B64 :=
  plainDraw J held (.salt k V₀) >>= fun s => along plainRo (.prover y V (some (s, sh)))
theorem pairs_view (y : Place) (V V₀ : B64) (k : KeyName) (sh : Planes) :
    Pairs J held Cl (viewRun J held y V V₀ k sh) (viewOf J held y V V₀ k sh) := by
  by_cases c : k.HeldBy J
  · rw [viewOf, if_pos c, viewRun, plainDraw_held (x := .salt k V₀) c, pure_bind]
    exact pairs_ro (.prover y V (some (held (.salt k V₀), sh)))
  intro T g β h
  rw [viewOf_run c, viewRun, lawWith_seq, lawWith_seq]
  refine (salt_tied Cl c V₀ h).bind fun r _ r' _ e => ?_
  obtain ⟨s, T⟩ := r
  obtain ⟨_, β⟩ := r'
  obtain ⟨rfl, h, -, hC⟩ := e
  dsimp only at h hC ⊢
  have e := h.piece (.view y V)
  rw [lawWith_map, along, plainRo, lawWith_call]
  swap; · simp
  swap; · simp
  split_ifs with n
  · have h₁ := e.1 n.1 n.2
    have cov (T' : Table P) : Covered (viewed g y V (k, V₀) sh).1.names T' β.C (.prover y V (some (s, sh))) :=
      ⟨s, (k, V₀), hC, .inl ⟨y, V, sh, rfl, update_self ..⟩⟩
    rw [pt_new Cl rfl h₁, PMF.map_comp]
    cases o : β.T (.pub (.prover y V (some (s, sh)))) with
    | some v =>
      refine Cp.right _ fun z hz _ => .inl ?_
      obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
      refine .inr (.inr (.inl (hit_of_covered (cov _) ?_)))
      show put β.T (.vp y V) w _ ≠ none
      rw [put_ne _ (by simp), o]; simp
    | none =>
      have h₂ : T (.inl (.prover y V (some (s, sh)))) = none := (h.pub _ (by simp [Covered, n.1])).trans o
      rw [ro_new _ h₂]
      refine Cp.maps _ fun v => .inr ⟨rfl, ?_⟩
      dsimp only [comp]
      refine h.one (.view y V) (.call h₂ v) (.pt h₁ (fun _ e => (Option.some.inj e).symm) v _) ?_ ?_ ⟨fun a => ?_, fun nm sh' a b => ?_⟩
      · constructor <;> dsimp only [viewed]
        exacts [fun _ _ _ _ => rfl, fun _ _ => rfl, fun y' V' a => ⟨update_of_ne (fun e => a (by cases e; rfl)) _ _,
          update_of_ne (fun e => a (by cases e; rfl)) _ _⟩, fun _ _ => ⟨update_of_ne (by simp) _ _, rfl⟩]
      · refine h.pub.more (Salts.le_update n.1 _) (extends_put h₁ v) (fun _ _ => id) fun x hx => ⟨?_, put_ne _ (by simp) _⟩
        rw [pubOf_call]
        exact put_ne _ (by rintro rfl; exact hx (cov _)) _
      · dsimp only [viewed] at a; exact absurd rfl (update_none a).1
      · dsimp only [viewed] at a b
        rw [update_self] at a b
        cases a; cases b
        exact ⟨s, v, hC, put_self .., put_self ..⟩
  · unfold unless'
    split_ifs with m
    · obtain ⟨s', VP, h₁, h₂, h₃⟩ := e.2 _ _ m.1 m.2
      obtain rfl : s = s' := Option.some.inj (hC.symm.trans h₁)
      rw [pt_old Cl rfl h₂, ro_some _ h₃, PMF.pure_map]
      exact Coupled.pure (.inr ⟨rfl, h.mark _⟩)
    · refine Cp.right _ fun z hz _ => .inl ?_
      obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
      exact dead_clashed g _

/-! ## Proofs -/
theorem pairs_proveD (two : TwoTied) (one : OneTied) (k₁ k₂ : KeyName) (V₀ VP : B64) (T₁ T₂ : Side) :
    Pairs J held Cl (onPlain J held (.proveD k₁ k₂ V₀ VP T₁ T₂)) (proveAt J held k₁ k₂ V₀ VP T₁ T₂) := by
  by_cases c : k₁.HeldBy J ∧ k₂.HeldBy J
  · have := Pairs.calls (J := J) (held := held) (Cl := Cl) (prove (onCalls held) k₁ k₂ (held (.salt k₂ V₀)) VP T₁ T₂)
    rw [proveAt, if_pos c, onPlain, Core.run, plainDraw_held (x := .salt k₂ V₀) c.2, pure_bind]
    convert this using 1
    · simp only [prove, bare, onCalls, via_bind, via_pure, plainDraw_held (x := .proofOne k₁ VP) c.1,
        plainDraw_held (x := .proofTwo k₂ VP) c.2, pure_bind]
      exact congrArg (· >>= _) (chain_via held _ _ _ (causal_honest _ _ _ _))
    · simp only [prove, open', bare, onCalls, via_bind, via_pure, pure_bind]
      exact congrArg (fun p => liftM (p >>= _)) (chain_via held _ _ _ (causal_honest _ _ _ _))
  intro T g β h
  cases e : g.2.prf VP with
  | some ρ =>
    rw [proveAt_kept c e]
    refine after_replay h ?_
    rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ((h.piece (.proof VP)).2 ρ e).prove
  | none =>
    rw [proveAt_new c e]
    split_ifs with a b
    · rw [lawWith_map]
      exact Cp.map_right (two P J held Cl k₁ k₂ V₀ VP T₁ T₂ T g β (fun k => c ⟨k, b⟩) b a.1 a.2.1 h e)
    · rw [lawWith_map]
      exact Cp.map_right (one P J held Cl k₁ k₂ V₀ VP T₁ T₂ T g β (a.2.2.resolve_right b) b a.1 a.2.1 h e)
    · exact after_clashed _ _ _ _
theorem pairs_first (k₁ : KeyName) (VP : B64) (z : Coins P) (T₁ : Side) :
    Pairs J held Cl (onPlain J held (.first k₁ VP z T₁)) (firstAt J held k₁ VP z T₁) := by
  by_cases c : k₁.HeldBy J
  · have := Pairs.calls (J := J) (held := held) (Cl := Cl) (weightsAt (onCalls held) VP z.1 >>= fun w =>
      pure (pair₁ P.F T₁.1 T₁.2.1 T₁.2.2 w (held (.proofOne k₁ VP)) z.2))
    rw [firstAt, if_pos c, onPlain, Core.run, plainDraw_held (x := .proofOne k₁ VP) c, pure_bind, weightsAt_via held,
      weightsAt_via held (open' held)]
    simp only [via_bind, via_pure] at this
    exact this
  intro T g β h
  rw [firstAt_run c]
  cases e : g.2.prf VP with
  | none => exact after_clashed _ _ _ _
  | some ρ =>
    refine after_replay h ?_
    rintro ⟨rfl, rfl, rfl⟩
    exact ((h.piece (.proof VP)).2 ρ e).first c
theorem pairs_secondD (k₂ : KeyName) (V₀ VP : B64) (ms : Levels P) (T₂ : Side) :
    Pairs J held Cl (onPlain J held (.secondD k₂ V₀ VP ms T₂)) (secondAt J held k₂ V₀ VP ms T₂) := by
  by_cases c : k₂.HeldBy J
  · have := Pairs.calls (J := J) (held := held) (Cl := Cl) (verifyTwo (onCalls held) k₂ (held (.salt k₂ V₀)) VP ms T₂)
    rw [secondAt, if_pos c, onPlain, Core.run, plainDraw_held (x := .salt k₂ V₀) c, pure_bind]
    convert this using 1
    · simp only [verifyTwo, bare, onCalls, via_bind, via_pure, plainDraw_held (x := .proofTwo k₂ VP) c, pure_bind]
      exact congrArg (· >>= _) (chain_via held _ _ _ (causal_const _))
    · simp only [verifyTwo, open', bare, onCalls, via_bind, via_pure, pure_bind]
      exact congrArg (fun p => liftM (p >>= _)) (chain_via held _ _ _ (causal_const _))
  intro T g β h
  rw [secondAt_run c]
  cases e : g.2.prf VP with
  | none => exact after_clashed _ _ _ _
  | some ρ =>
    refine after_replay h ?_
    rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ((h.piece (.proof VP)).2 ρ e).second c
theorem pairs_proveE (two : TwoTied) (one : OneTied) (y : Place) (V V₀ : B64) (k₁ k₂ : KeyName) (sh : Planes) (T₁ T₂ : Side) :
    Pairs J held Cl (onPlain J held (.proveE y V V₀ k₁ k₂ sh T₁ T₂)) (answer J held (.proveE y V V₀ k₁ k₂ sh T₁ T₂)) := by
  intro T g β h
  rw [onPlain, Core.run, lawWith_again _ (noDraw_plainDraw _)]
  simp only [← map_bind]
  exact (pairs_view y V V₀ k₂ sh).bind (fun VP => (pairs_proveD two one k₁ k₂ V₀ VP T₁ T₂).map _) (grows_viewOf _ _ _ _ _)
    (fun _ => (grows_proveAt _ _ _ _ _ _).map _) T g β h
theorem pairs_secondE (y : Place) (V V₀ : B64) (k₂ : KeyName) (sh : Planes) (ms : Levels P) (T₂ : Side) :
    Pairs J held Cl (onPlain J held (.secondE y V V₀ k₂ sh ms T₂)) (answer J held (.secondE y V V₀ k₂ sh ms T₂)) := by
  intro T g β h
  rw [onPlain, Core.run, lawWith_again _ (noDraw_plainDraw _)]
  simp only [← map_bind]
  exact (pairs_view y V V₀ k₂ sh).bind (fun VP => (pairs_secondD k₂ V₀ VP ms T₂).map _) (grows_viewOf _ _ _ _ _)
    (fun _ => (grows_secondAt _ _ _ _ _).map _) T g β h

/-! ## The whole run -/
theorem pairs_answer (two : TwoTied) (one : OneTied) (x : Core P) : Pairs J held Cl (onPlain J held x) (answer J held x) := by
  cases x with
  | ro x => exact pairs_ro x
  | stream => exact pairs_stream _ _
  | issue => exact pairs_issue _
  | check => exact pairs_check _ _
  | «seal» => exact (pairs_pad _ _ _ _).map _
  | «unseal» => exact (pairs_pad _ _ _ _).map _
  | etaMac => exact pairs_etaMac _ _ _
  | etaCheck => exact pairs_etaCheck _ _ _ _
  | proveD => exact pairs_proveD two one _ _ _ _ _ _
  | proveE => exact pairs_proveE two one _ _ _ _ _ _ _ _
  | first => exact pairs_first _ _ _ _
  | secondD => exact pairs_secondD _ _ _ _ _
  | secondE => exact pairs_secondE _ _ _ _ _ _ _
theorem idealizes_of (two : TwoTied) (one : OneTied) : Idealizes := by
  intro P J held Cl Memo τ α e p t
  refine (Cp.untilDead (Inv := fun (u : PTab P × τ) (u' : St P × τ) => Tied J held u.1 u'.1 ∧ u.2 = u'.2)
    (Dead := fun u' => Keeps u'.1.1 ∧ u'.1.Dead) (fun x u h r hr => ?_) (fun x u u' h => ?_) p ⟨tied_init, rfl⟩).imp
    fun r r' c => c.imp And.right fun c => ⟨c.1, c.2.2⟩
  · rcases x with x | x <;> obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    · obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
      have := (grows_answer x).le Cl h.1 _ b hb
      exact ⟨this.1.2, dead_mono this.1.1 this.2 h.2⟩
    · exact h
  · obtain ⟨T, t⟩ := u
    obtain ⟨⟨g, β⟩, _⟩ := u'
    obtain ⟨h, rfl⟩ := h
    rcases x with x | x
    · refine Coupled.map (Cp.map_right ((pairs_answer two one x T g β h).weaken fun r _ r' hr' c => ?_))
      exact c.imp (fun c => ⟨((grows_answer x).le Cl h.keeps _ r' hr').1.2, c⟩) fun c => ⟨c.1, c.2, rfl⟩
    · exact Cp.maps _ fun r => .inr ⟨rfl, h, rfl⟩
end Stateless.Steps.Ops.Hop
