import MoulinHelped.Adaptive.Proof.LinkAheadStage
import MoulinHelped.Adaptive.Proof.LinkOldBrief
/-! # The calls that close a round of four -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad] [MoulinHelped.Adaptive.Link.Side]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.UpBrief
variable {G : Setup} {g : Oracles} {w : World G} {s s₂ : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G} {n : Notes G}
  {l l₁ : List Box.KeyState} {C : Crowd G} {key : KeyInfo} {σ V : OutputShares} {τ : ℕ} {a b : OnlineRun G} {S : Finset (Party G)} {K : Size} {y : Moved G}
  {π : Party G → Vals}

omit [Side] in
theorem step_eq (a : OnlineRun G) (o : List ℕ × Bytes) (tot : OutputShares) (x : Step) (M : Mat) : Sim.step key a o tot x M =
    (∑ τ, · τ) <$> each 32 fun τ : Fin 32 => one a.transcript.task.row key a.own.1 o.1 o.2 tot M x τ := by
  rw [map_eq_pure_bind]; cases x <;> rfl
/-- The sum that closes the round, after calls that gave v. -/
def closing (s : State G) (a : OnlineRun G) (f : Outgoing G OutputShares) (n : Notes G) (y : Moved G) (v : OutputShares) : Vals :=
  ∑ i ∈ a.transcript.task.signers \ G.corrupt, (f.body (additiveShares a.transcript.task i
    (s.sharesOf a.own.1 i + vanishing a.transcript.task.committee i • (n.extra a.own.1 + v)))).sum +
      n.mask a.transcript (y.secret + (n.extra a.own.1 + v)) f.step
/-- The notes after these calls. -/
def closed (a : OnlineRun G) (f : Outgoing G OutputShares) (n : Notes G) (y : Moved G) (v : OutputShares) : Notes G := { n with
  extra := update n.extra a.own.1 (n.extra a.own.1 + v)
  sums := update n.sums a.transcript ((f.body (update (y.secret + (n.extra a.own.1 + v)) .part 0)).sum +
    n.mask a.transcript (y.secret + (n.extra a.own.1 + v)) f.step) }
omit [Side] in
theorem close_eq (h : a.transcript.task = .batch S key K) (hy : n.moved[a.own.1]? = some y) (f : Outgoing G OutputShares) (s : State G) :
    onBox G g (Sim.close a f s n) l = (onBox G g (Sim.step key a (a.transcript.past.headD {}).request (y.secret + n.extra a.own.1) f.step
      (if f.step matches .accept _ then g (.a key.rho) else 0)) l).map fun r => ((closing s a f n y r.1, closed a f n y r.1), r.2) := by
  obtain ⟨j, ⟨t, past⟩, ⟨no, own⟩, log, wait, kept⟩ := a
  obtain rfl : t = _ := h
  dsimp only at hy
  simp only [Sim.close, hy]
  split_ifs with c1 c2 c3
  · simp only [onBox_bind, onBox_pure, onBox_boxed, PMF.pure_bind, Up.fixed_call, PMF.pure_map]; rfl
  · exact absurd c1 (by revert c2; cases f.step <;> exact id)
  · exact absurd c3 (by revert c1; cases f.step <;> exact id)
  · simp only [onBox_bind, onBox_pure, PMF.pure_bind]; rfl

section
variable (hG : G.Ok) (W : Well w g s ds) (hC : (w.crowds ds)[C.no]? = some C) (ht : C.t = .batch S key K) (ha : a ∈ s.runs)
  (na : a.own.1 = C.no) (sh : C.Short a.transcript) (dn : s.Done a.transcript) (eγ : γ C.no = fun j => vanishing key.committee j • σ + Pi.single .pad (π j))
  (M : Mid g w s ds p γ l C key σ π V l₁) (pre : TryMeets C key (Before g C a.transcript key) τ l₁)
include hG W hC ht ha na sh dn eγ M pre
theorem turns_done (h5 : C.at a.transcript = 5) (ts msg tot A) : Turns g w s ds p γ l C key σ π (After g C a.transcript key) τ V l₁
    (one C.t.row key C.no ts msg tot A (.accept (gvOf (C.live' g a.transcript key) (C.rep a.transcript 5).sum)) τ) := by
  have need {n} (h : τ ∈ C.live' g a.transcript key → C.c' g a.transcript key τ = C.c g a.transcript key τ → n = 3) : After g C a.transcript key τ n :=
    ⟨by omega, by omega, fun _ => h⟩
  have self : a.transcript.upto (C.len + 5) = a.transcript := h5 ▸ Crowd.upto_at (W.tidy.fine hC ha na).under.1
  unfold one; dsimp only
  by_cases lv : τ ∈ C.live' g a.transcript key
  swap
  · rw [gvOf, List.idxOf?_eq_none_iff.2 lv]
    exact turns_none M rfl fun _ _ _ _ => need fun h' => absurd h' lv
  have h := (live'_ts lv).1
  obtain ⟨hτ, k, T, hk, row, live, hT, H⟩ := M.try hG W hC ht ha na sh h
  have l2 := (pre k hk T hT).2.2 h5 lv
  obtain ⟨gv, hgv⟩ : ∃ gv, gvOf (C.live' g a.transcript key) (C.rep a.transcript 5).sum τ = some gv := ⟨_, by rw [gvOf, (idxOf?_get lv).1]; rfl⟩
  rw [hgv, Option.elim]
  rcases e : T.stage with _ | _ | ⟨mu, v, q, c, y⟩ | _ <;> rw [e] at l2 <;> try cases l2
  obtain ⟨hy, -, cm⟩ := H.gated _ _ _ _ _ e
  obtain ⟨hq, hc⟩ := (shut_pre W hC ha na sh (cm.resolve_left (not_came W hC ha na sh (by decide) h)) h).2
  have a4 : C.at (a.transcript.upto (C.len + 4)) = 4 := Crowd.at_upto (by omega)
  rw [Crowd.pick_congr g key (Crowd.rep_pre (a.transcript.pre_upto _) (by omega) (by decide))] at hq
  rw [c'_pre (a.transcript.pre_upto _) a4.ge] at hc
  by_cases same : q.map (·.c) = some c
  · obtain ⟨q₀, rfl, rfl⟩ := Option.map_eq_some_iff.1 same
    have bk : (σ - (γ.extra C.no + V)) .key = keyAndGram k.cls.row k.s := by
      have z : (γ.extra C.no + V) .key = 0 := by_contra fun n => by obtain ⟨_, e | e, -⟩ := M.2.1.calm _ n <;> cases e
      rw [Pi.sub_apply, z, sub_zero, M.2.1.whole, boxKey, hk]; rfl
    refine turns_stage W M hC ht eγ (shut_at W hC ha na sh dn le_rfl (by omega) (by omega) h trivial) hτ hk hT ?_ (by decide)
      (by rw [e]; show 2 ≤ 3; decide)
      (done_addY (to_done H e bk (shut_at W hC ha na sh dn (by decide) h5.ge (by omega) h (by rw [self]; exact ⟨hc, hgv⟩))) rfl A)
      (.inl rfl) ?_ (need fun _ _ => rfl)
    · split_ifs
      exacts [onTry_addY _ _ _ _, onTry_zero]
    · rw [onBox_map, box_next3 hk live hT e, PMF.pure_map, row]
      split_ifs <;> rfl
  · refine turns_none M (by rw [onBox_map, next3_other hk live hT e same, PMF.pure_map]; rfl) (meets_of hk hT (need fun _ t => ?_))
    exact absurd (by rw [hq]; exact t.symm.trans hc) same
end

theorem calls (hG : G.Ok) (A : At g w s s₂ ds C key a b S K) (J : Joined g w s₂ ds p γ l) (Y : Sided g s₂ (w.crowds ds) γ l)
    (mk : s.fast.marks.map (·.1) = (a.party, a.transcript) :: s₂.fast.marks.map (·.1)) (up : s₂.Later s) (tags : s.tags = s₂.tags)
    (eγ : γ C.no = fun j => vanishing key.committee j • σ + Pi.single .pad (π j)) (H : HidesBatch g s C key σ π (γ.extra C.no) l)
    (h3 : 3 ≤ C.at a.transcript) (last : s₂.Last a) {tot : OutputShares}
    (htot : ∀ τ, tot (.nonce τ) = C.tot (.nonce τ) - (σ - γ.extra C.no) (.nonce τ)) (B : Mat) :
    ∃ V l', onBox G g (Sim.step key (a.less γ) (a.transcript.past.headD {}).request tot (C.briefSent g a.party a.transcript key).step B) l =
      PMF.pure (V, l') ∧ Mid g w s ds p γ l C key σ π V l' ∧ ∀ τ < 32, TryMeets C key (After g C a.transcript key) τ l' := by
  have dn := done_of mk last
  have J' := J.grow up fun _ _ j d hj _ => .inl (State.Tagged.more hj (tags ▸ fun _ m => m))
  have M : Mid g w s ds p γ l C key σ π 0 l := ⟨(more_zero _).symm ▸ J', (add_zero (γ.extra C.no)).symm ▸ H, .refl⟩
  obtain ⟨e1, e2, -⟩ := A.same
  rw [step_eq, show (a.less γ).transcript.task = C.t from A.t, show (a.less γ).own.1 = C.no from A.no]
  refine loop M _ (fun τ _ => A.before J Y mk up dn τ) fun τ h32 V l₁ M z pre => ?_
  rw [e2] at dn pre ⊢
  unfold Crowd.briefSent
  rcases hn : C.at b.transcript with _ | _ | _ | _ | _ | _ | n
  iterate 3 rw [e2] at h3; omega
  · have o : b.transcript.past.headD {} = C.rep b.transcript 3 := by
      have := past_rep (e2 ▸ A.under) (show 0 < C.at b.transcript by omega)
      rw [hn] at this; rw [← this]; cases b.transcript.past <;> rfl
    rw [o]
    exact turns_w hG A.well A.crowd A.task A.run.1 A.run.2.1 A.run.2.2 dn eγ M pre hn h32 z (htot τ)
  · exact turns_gv hG A.well A.crowd A.task A.run.1 A.run.2.1 A.run.2.2 dn eγ M pre hn [] [] 0
  · exact turns_done hG A.well A.crowd A.task A.run.1 A.run.2.1 A.run.2.2 dn eγ M pre hn ..
  · exact turns_none M rfl fun _ _ _ _ => ⟨by omega, by omega, by omega⟩
end MoulinHelped.Adaptive.Link
