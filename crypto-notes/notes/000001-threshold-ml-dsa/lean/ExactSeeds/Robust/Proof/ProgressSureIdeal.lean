import ExactSeeds.Robust.Proof.ProgressSureDefs
/-! Progress: the ideal engine gives out outputs of stock passes only. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
open LowerBounds.Exact (law fixedHash)
open Protocol (topsIn)
open Runs (unmarked_iff honest_eq small_of_valid reply_eq challenges_host step_before grown)
open ExactSeeds.Proof (marks pass_accepted challengeOf_fixed leaves_then leaves_map leaves_mono)
open ExactSeeds.Proof.Runs (here)
open ExactSeeds.Proof.Loop (honest_capped join_range pass_of_capped)

section Engine
variable {E : Runs.Scene} {st st' : E.St}
/-- The pair that is given at Release is the output of the stock pass. -/
theorem release_pass (V : E.Γ.Valid) (hC : #E.C ≤ E.Γ.f) (k₁ : size E.s.1 ≤ 4) (k₂ : size E.s.2 ≤ 4)
    (R : Reach E.C E.cap (Sound.hints E) (fun x h => tops (E.a.2.app (modq (h.nonce x)))) st) (T : Sound.Tied st) {r v a}
    (h : Holds E.C st r v) (e : E.stepAt r v = .release a) :
    pass (fixedHash E.H) E.a.2 E.s (E.mu r.msg) (st.values.nonce (r.name a)) = pure (some (E.sigAt r st.values v a)) := by
  have F := R.facts V hC
  obtain ⟨⟨w, s, φ, s', φ', rest, x, rfl, -, hx, -, z₀, top, e₀, s₀, m₀, -⟩, ⟨_, _, _, _, _, _, x', ev, hx', z₁, e₁, s₁, m₁⟩,
    g, u, L, pre, eu, seen, open', ends⟩ := F.release r _ a h ((Sound.stepAt_hints r _).symm.trans e)
  cases ev
  obtain rfl := name_eq hx
  rw [← name_eq hx'] at e₁
  have l : a < r.attempts.length := (List.getElem?_eq_some_iff.1 hx).1
  obtain ⟨j, hj, sent⟩ := id h
  have live := Sound.live_attempt (R.core V hC) sent.has l
  have a₀ : E.φ0 r st.values a = 0 := by
    have := Sound.mark_true (u := []) (side := false) T l top rfl e₀ s₀ m₀
    simpa only [Runs.Scene.φ0, Runs.Scene.s0, if_pos l] using this.symm.trans z₀
  have a₁ : E.φ1 r st.values a = 0 := by
    have := Sound.mark_true (u := [.shifts s, .marks φ]) (side := true) T l top rfl e₁ s₁ m₁
    simpa only [Runs.Scene.φ1, Runs.Scene.s1, if_pos l, if_pos a₀] using this.symm.trans z₁
  have c := (unmarked_iff marks l (T.wired live.1 live.2)).1 (by simp [a₀, a₁])
  have low {u L} (p : u <+: .tops w :: .shifts s :: .marks φ :: .shifts s' :: .marks φ' :: rest)
      (eu : stepAt (Sound.hints E) r u = .low a g) (seen : (r, u, a, .residues L) ∈ st.seen) :
      L = E.lowAt r st.values (E.five r st.values) a g := by
    rcases u with _ | ⟨y, u⟩
    · cases eu
    · obtain rfl := (List.cons_prefix_cons.1 p).1
      exact Sound.low_true T l top ((Sound.stepAt_hints r _).trans eu) seen
  obtain rfl := low ((List.prefix_append _ _).trans pre) eu seen
  have t₅ : topsIn (E.five r st.values) a = w a := (if_pos l).trans top.symm
  have he := honest_eq (g := g) l k₂ (small_of_valid V) (T.gate _) c
  dsimp only at he
  rw [honest_capped (y := st.values.nonce (r.name a)) k₁ k₂ (join_range (T.kept _).1 (T.fresh _).1) (T.gate _), if_pos] at he
  · rw [pass_of_capped (Prog.ret.inj he), Runs.Scene.sigAt, Runs.Scene.sigAt, Runs.Scene.zAt, Runs.Scene.zAt, t₅, Sound.chal_true l top]
    rfl
  rw [t₅, ← Sound.eps_true l top]
  refine ⟨open', ends.imp_right fun ⟨u', m, D, p, eb, sm, ok⟩ => ?_⟩
  obtain ⟨-, -, u₂, L₂, e₂, el, sl, eD, -⟩ := F.band r u' a g D ⟨j, hj, sent.take p⟩ eb
  rw [low ((e₂ ▸ List.prefix_append _ _ : u₂ <+: u').trans p) el sl] at eD
  rcases u' with _ | ⟨y, u'⟩
  · cases eb
  obtain rfl := (List.cons_prefix_cons.1 p).1
  obtain ⟨g', ⟨e', -⟩ | ⟨D', e', em⟩⟩ := (T.seen _ sm).2.2 <;> cases ((Sound.stepAt_hints r _).trans eb).symm.trans e'
  exact eD ▸ em ▸ ok
/-- An answer gives no pair, or the pair of a party that enters Release. -/
def Gave (st st' : E.St) : Prop := st'.given = st.given ∨ ∃ r v a, Holds E.C st' r v ∧ E.stepAt r v = .release a ∧
  st'.given = (r.msg, E.sigAt r st'.values v a) :: st.given
theorem leaves_if {Q α : Type} {R : Q → Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : Prog Q R α} (ha : Leaves P a)
    (hb : Leaves P b) : Leaves P (if c then a else b) := by split_ifs <;> assumption
theorem host_gave (y) (st : E.St) : Leaves (fun z => Gave st z.2) (E.host (.inr y) st) := by
  cases y with
  | reply i n x =>
    rcases hr : (st.party i).runs[n]? with _ | ⟨r, v, _ | _⟩
    · simp only [Runs.Scene.host, host, hr]; exact .inl rfl
    · simp only [Runs.Scene.host, host, hr]; exact .inl rfl
    by_cases hi : i ∈ E.C
    · simp only [Runs.Scene.host, host, hr, if_pos hi]; exact .inl rfl
    by_cases ok : Runs.Allowed r v x st
    · rw [reply_eq hr hi ok]
      rcases q : E.stepAt r (v ++ [x]) with _ | _ | _ | _ | _ | _ | _ | _ | a | _
      any_goals exact .inl rfl
      refine .inr ⟨r, v ++ [x], a, ⟨i, hi, ⟨r, v ++ [x], false⟩, List.mem_of_getElem? (i := n) ?_, rfl, List.prefix_rfl⟩, q, rfl⟩
      have := (List.getElem?_eq_some_iff.1 hr).1
      simp [Runs.took, q, Local.act, Local.closeRun, Local.close, this]
    · simp only [Runs.Scene.host, host, hr, if_neg hi, challenges_host, pure_bind]
      refine (congrArg _ (if_neg fun m => ok fun k a g e => ?_)).mpr (.inl rfl)
      rw [← step_before x] at e
      have e' : r.step (fun a => scale (E.chal r (v ++ [x]) a).2 (low (image E.a.2 E.s))) v = _ := e
      rwa [e'] at m
  | start i r =>
    simp only [Runs.Scene.host, host]
    split_ifs
    · exact leaves_map (leaves_settle _ r _) fun _ ⟨_, _, _, e⟩ => .inl (e ▸ rfl)
    all_goals exact .inl rfl
  | look r v a named =>
    simp only [Runs.Scene.host, host, challenges_host, pure_bind]
    refine leaves_if ?_ (.inl rfl)
    split <;> (try split_ifs) <;> exact .inl rfl
  | go b z named =>
    simp only [Runs.Scene.host, host]; split
    · split_ifs
      exacts [leaves_then fun _ => .inl rfl, .inl rfl]
    · exact .inl rfl
  | approve | name | restart => exact .inl rfl
  | spoil => simp only [Runs.Scene.host, host]; split <;> exact .inl rfl
  | join | closeRun | verdict =>
    simp only [Runs.Scene.host, host]; split
    · split_ifs <;> exact .inl rfl
    · exact .inl rfl
  | _ => simp only [Runs.Scene.host, host]; split_ifs <;> exact .inl rfl
/-- A batch that goes on keeps the nonces of earlier attempts. -/
theorem went_nonce (T : Sound.Tied st) (w : Sound.Went st st') {x : Name} (g : Going st x.1) (i : IsAttempt st x) :
    st'.values.nonce x = st.values.nonce x := by
  obtain ⟨b, B, named, kp, f, g', ω, ζ, m, -, -, -, e, -⟩ := w
  have ne {c} (h : Going st c) : c ≠ b := fun x => MayGo.not_going m (x ▸ h)
  obtain ⟨a, c, -⟩ := T.attempt x g i
  rw [e]
  simp only [Held.nonce, Runs.laid, grown, here, if_neg (ne g), if_neg (ne a), if_neg (ne c)]
end Engine

variable {X : Setup}
theorem stocked_accepts (k₁ : size X.s.1 ≤ 4) (k₂ : size X.s.2 ≤ 4) {p} (h : Stocked X p) : Accepts X p.1 p.2 :=
  let ⟨_, h⟩ := h; pass_accepted X.H X.a k₂ p.1 h
theorem stocked_own {msg w1 ct n} (h : Stocked X (msg, assemble X.A X.t w1 ct (sampleInBall (X.H ct))
    (modq n + scale (sampleInBall (X.H ct)) (modq X.s.1)))) : stock X msg n = pure (some (assemble X.A X.t w1 ct (sampleInBall (X.H ct))
    (modq n + scale (sampleInBall (X.H ct)) (modq X.s.1)))) := by
  obtain ⟨n', h⟩ := h
  have e : modq n' = modq n := by
    have h : pass (fixedHash X.H) X.a.2 X.s (ExactSeeds.Proof.muOf X.H (.of X.a (image X.a.2 X.s)) msg) n' = _ := h
    simp only [pass, challengeOf_fixed, Prog.pure_eq, Prog.ret_seq, Prog.ret.injEq] at h
    split_ifs at h
    simp only [assemble, Option.some.injEq, Sig.mk.injEq] at h
    obtain ⟨e₁, e₂, -⟩ := h
    rw [e₁] at e₂
    exact add_right_cancel e₂
  refine Eq.trans ?_ h
  simp only [stock, pass, e]
theorem Ideal.start : Ideal (X := X) (.start (Held.empty _)) :=
  ⟨.start _, fun j r u W a g ⟨x, hx, _⟩ => by simp [State.start] at hx, .start, nofun⟩
theorem engine_eq (y) (st : X.St) : X.engine y st = law ((scene X).host (.inr y) st) := by cases y <;> rfl
theorem Ideal.engine (k₁ : size X.s.1 ≤ 4) (k₂ : size X.s.2 ≤ 4) {st : X.St} (h : Ideal st) (y) :
    ∀ r ∈ (X.engine y st).support, Ideal r.2 ∧ Lasts st r.2 := by
  intro z hz
  rw [engine_eq] at hz
  have V := X.fits.profile
  have hC := few X
  have K := h.reach.core V hC
  obtain e | n := Sound.sure_of_leaves (host_next X.C X.cap _ X.pk (scene X).vals (H := X.H) (fun _ => rfl) (.inr y) st) z hz
  · rw [e]; exact ⟨h, .refl _⟩
  have kind := Sound.host_kinds (E := scene X) hC (.inr y) st z hz
  have lasts : Lasts st z.2 := fun a ⟨g, r, hr, l⟩ => ⟨⟨n.keeps.going g, r, n.keeps.req hr, l⟩,
    kind.elim (fun q => by rw [q.1]) fun w => went_nonce h.tied w g ⟨r, hr, l⟩⟩
  have reach : Reach X.C X.cap (hintOf X.H X.pk) X.topOf z.2 := h.reach.step n fun a s => by
    obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 s
    obtain ⟨j, r, -, has, -, mem, -⟩ := K.settles.source e
    obtain ⟨p, i, -⟩ := ((K.runs j).has has).attempt _ mem
    exact congrArg (fun n => tops (X.A.app (modq n))) (lasts a ⟨K.batches.passed p, i⟩).2
  have tied := kind.elim (h.tied.quiet n.keeps) (h.tied.went V hC K n.keeps)
  refine ⟨⟨reach, h.seconds.step n, tied, fun p hp => ?_⟩, lasts⟩
  obtain e | ⟨r, v, a, holds, s, e⟩ := Sound.sure_of_leaves (host_gave (E := scene X) y st) z hz
  · exact h.given p (e ▸ hp)
  rcases List.mem_cons.1 (e ▸ hp) with rfl | hp
  · exact ⟨_, release_pass (E := scene X) V hC k₁ k₂ reach tied holds s⟩
  · exact h.given p hp
/-- Each step of the third middle game keeps these facts. -/
theorem Ideal.shown (k₁ : size X.s.1 ≤ 4) (k₂ : size X.s.2 ≤ 4) (μ : X.G.Streams) (x : X.In) {t : X.RightSt} (h : Ideal t.2.1.1) :
    ∀ r ∈ (X.shown μ x t).support, Ideal r.2.2.1.1 ∧ Lasts t.2.1.1 r.2.2.1.1 := by
  intro r hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  refine lawWith_inv (Inv := fun s : (X.St × VaultLog X.G) × X.Tb => Ideal s.1.1 ∧ Lasts t.2.1.1 s.1.1) (fun y s k w hw => ?_) _
    ⟨h, .refl _⟩ z hz
  rcases y with (y | y) | y <;> obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
  · obtain ⟨v', hv', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
    exact (k.1.engine k₁ k₂ y v' hv').imp_right k.2.trans
  · obtain ⟨v', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
    exact k
  · exact k
end ExactSeeds.Robust.Proof.Progress
