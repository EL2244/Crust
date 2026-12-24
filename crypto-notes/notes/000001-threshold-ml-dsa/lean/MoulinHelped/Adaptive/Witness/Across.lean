import MoulinHelped.Adaptive.Witness.Beside
import MoulinHelped.Adaptive.Witness.Three
/-! # A phase signs across a fall -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Correct (Tables Accepted)
open MoulinHelped.Witness (waveDg)
open MoulinHelped.Witness.Across (Shares PhaseRun PhaseMore phase_run phase_more)
variable {G : Setup} {C : Finset (Party G)} {g : Tables}

theorem answer_up {x : MoulinHelped.OnlineMove (G.static C)} {s s' y} (h : fixed g (MoulinHelped.State.answer MoulinHelped.realHooks x s) = .pure (y, s')) :
    ∃ y', (y', s'.up) ∈ (fixed g (@State.answer (Bad.of C) G _ _ (@realHooks (Bad.of C) G) x.up s.up)).support := by
  let _ := Bad.of C
  have := still_of_path (MoulinHelped.Witness.Path.single g (MoulinHelped.Witness.after_mem g MoulinHelped.World.empty s false x y s' h))
  rcases this with _ | ⟨_, _, r, _, _, _, m, ⟨⟩⟩
  simp only [host, answer, MoulinHelped.Move.up, StateT.run_map, Up.fixed_map] at m
  obtain ⟨_, m, e⟩ := (PMF.mem_support_map_iff _ _ _).1 m
  obtain ⟨q, m', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
  exact ⟨q.1, (show q.2 = s'.up from congrArg (·.2.2) e) ▸ m'⟩
theorem peer_without (z : Stand G) (j d i) : ∃ f : PrepRun G → PrepRun G, (z.without j).w.peerRun d i = (z.w.peerRun d i).map f ∧
    ∀ a, (f a).log = a.log ∧ (f a).result = a.result :=
  ⟨_, List.find?_map .., fun _ => ⟨rfl, rfl⟩⟩
theorem told_without (z : Stand G) (j d n) : told (z.without j).w d n = told z.w d n := sum_congr rfl fun i _ => by
  obtain ⟨f, q, e⟩ := peer_without z j d i
  rw [q]; cases z.w.peerRun d i <;> simp [e]
theorem told_up (w : MoulinHelped.World (G.static C)) (d n) : told w.up d.up n = MoulinHelped.Witness.More.dy w d n :=
  sum_congr (up_rounders ..) fun i _ => by
    rw [up_peerRun]
    rcases w.peerRun d i with _ | a
    · rfl
    · simp only [Option.map_some, Option.elim_some, upPrep, MoulinHelped.Run.up, ← List.map_reverse, List.getElem?_map]
      cases a.log.reverse[2]? <;> rfl
attribute [local irreducible] verify digest in
theorem forged_at {z : Stand G} {no i key v m σ} (h : z.s.stored[no]? = some (i, key, v)) (c : z.Counts (.forged no m σ))
    (acc : Accepted g (key.pk (g (Ora.a key.rho))) m σ) (onMu : Bool) : fixed g (stock false onMu (.forged no m σ) z) =
      .pure (decide (∀ y ∈ z.s.sessions, y.1 = key.keyNo → @State.Signed (Bad.of z.fallen) G z.s y.2.1 →
        if onMu then y.2.2.2 ≠ Hop.eval g (digest hash (key.pk (g (Ora.a key.rho))) m) else y.2.2.1 ≠ m)) := by
  have v : fixed g (verify hash (key.pk (g (Ora.a key.rho))) m σ) = _ := Hop.fixed_eval g (MoulinHelped.Witness.More.noDraw_verify _ _ _)
  have d : fixed g (digest hash (key.pk (g (Ora.a key.rho))) m) = _ := Hop.fixed_eval g (MoulinHelped.Witness.noDraw_digest _ _)
  have a : fixed g (verify hash (key.pk (g (Ora.a key.rho))) m σ >>= fun ok => pure (ok ∧ KeyOnly.weight σ.h ≤ 55)) = .pure True := acc
  rw [Up.fixed_bind, v, PMF.pure_bind, Up.fixed_pure] at a
  obtain ⟨ok, few⟩ := of_eq_true (MoulinHelped.Witness.pure_inj a)
  replace few : MoulinMajority.KeyOnly.weight σ.h ≤ 55 := few
  simp only [stock, Stand.wins, if_pos c, adversaryWins, h, Option.elim_some, Up.fixed_map, Up.fixed_bind, Up.fixed_call, PMF.pure_bind, v, d,
    Up.fixed_pure, PMF.pure_map, Win.Stock]
  exact congrArg PMF.pure (Bool.eq_iff_iff.2 (by simp only [Bool.and_eq_true, decide_eq_true_eq, ok, few, true_and, and_true]))
theorem three_signs (key : KeyInfo) (j : Party three) : j ∈ (Task.batch univ key ⟨4, 0, 0, {1, 2, 3}⟩ : Task three).signers :=
  mem_filter.2 ⟨mem_univ _, by revert j; decide⟩
theorem phase_three : ∃ g key s c w b s₀ s₁ s₂ s₃ s₄ e D₀ msg share x k σ ys, Shares (G := three.static ∅) g key s c s₀ ∧ s.1 ≠ 0 ∧
    PhaseRun (G := three.static ∅) 0 1 2 (.batch univ key ⟨4, 0, 0, {1, 2, 3}⟩) g key w b s₀ s₁ s₂ s₃ s₄ e D₀ msg share x k σ ys := phase_run
theorem more_three (n : ℕ) (hn : n ≤ 5) : ∃ g key s c w b s₀ s₁ s₂ s₃ s₄ e D₀ msg share x k σ ys, Shares (G := three.static ∅) g key s c s₀ ∧ s.1 ≠ 0 ∧
    PhaseRun (G := three.static ∅) 0 1 2 (.batch univ key ⟨4, 0, 0, {1, 2, 3}⟩) g key w b s₀ s₁ s₂ s₃ s₄ e D₀ msg share x k σ ys ∧
    ∃ o c', PhaseMore (G := three.static ∅) 2 g key w b s₀ s₁ s₂ s₃ s₄ e D₀ msg share σ ys s n o c' x k := phase_more n hn
theorem sent_up {s' : State G} {a : MoulinHelped.OnlineRun (G.static C)} (m : upOnline a ∈ s'.runs) {d : MoulinHelped.Transcript (G.static C)} {n}
    (e₂ : a.transcript.task = d.task) (e₃ : a.transcript.past.drop n = d.past) (e₄ : a.log.length = n + 1) {y} (my : y ∈ a.log.head?) :
    ∀ o : MoulinHelped.OutputShares, a.own.2 = o → Sent s' d.up a.party (n + 1) (upShares o) y.2.toCoordinator := by
  rintro _ rfl
  refine ⟨_, m, rfl, rfl, congrArg (·.up) e₂, ?_, by simpa [upOnline, MoulinHelped.Run.up] using e₄, _, by
    simp only [upOnline, MoulinHelped.Run.up, List.head?_map, Option.mem_def.1 my]; rfl, rfl⟩
  show (a.transcript.past.map _).drop n = _
  rw [← List.map_drop, e₃]; rfl
section
variable {key s w b s₀ s₁ s₂ s₃ s₄ e D₀ msg share x k σ ys n o c'}
  (h : PhaseRun (G := three.static ∅) 0 1 2 (.batch univ key ⟨4, 0, 0, {1, 2, 3}⟩) g key w b s₀ s₁ s₂ s₃ s₄ e D₀ msg share x k σ ys)
include h
theorem first_session : ∃ mu, (∀ onMu : Bool, ¬ if onMu then mu ≠ Hop.eval g (digest hash (key.up.pk (g (Ora.a key.up.rho))) msg) else msg ≠ msg) ∧
    s₁.sessions = (key.keyNo, waveDg D₀ [0] msg, msg, mu) :: s₀.sessions :=
  ⟨_, fun onMu => by cases onMu <;> exact fun u => u rfl, h.first.2.2.2⟩
theorem signs_at (hm : PhaseMore (G := three.static ∅) 2 g key w b s₀ s₁ s₂ s₃ s₄ e D₀ msg share σ ys s n o c' x k) {z₀ z : Stand three}
    (ew : z₀.w = w.up) (zw : z.w = (z₀.without 2).w) (f : z.falls = [2]) (bd : Beside 2 s₄.up z.s) {no v} (hno : z.s.stored[no]? = some (0, key.up, v))
    (cap : z.Capped) (ses : ∀ mu, s₁.sessions = (key.keyNo, waveDg D₀ [0] msg, msg, mu) :: s₀.sessions → (key.keyNo, (waveDg D₀ [0] msg).up, msg, mu) ∈ z.s.sessions) :
    Signs g z 2 univ key.up s ⟨4, 0, 0, {1, 2, 3}⟩ 0 no msg (waveDg D₀ [0] msg).up (fun i => upShares (o i)) σ := by
  let d : Transcript three := (waveDg D₀ [0] msg).up
  have fz : z.fallen = {2} := congrArg List.toFinset f
  have acc : Accepted g (key.up.pk (g (Ora.a key.up.rho))) msg σ := h.accepted
  have counts : z.Counts (.forged no msg σ) := ⟨cap, fun y my => by
    obtain rfl := Option.some.inj (hno.symm.trans my)
    rw [fz]; simp⟩
  refine ⟨share, x, k, c', three_signs _ _, f, congrArg (·.up) h.task, ⟨_, rfl, rfl⟩, fun i mi => ?_, fun i _ => ?_, ?_, ?_, hm.terms, hm.weight, hm.high,
    acc, h.others, fun v mv => ?_, ⟨_, hno, rfl⟩, counts, fun onMu => ⟨?_, ?_⟩⟩
  · obtain ⟨a, ma, rfl, e₀, e₂, e₃, e₄, y, my, e₅⟩ := hm.sent i
    obtain ⟨n, hn⟩ := List.getElem?_of_mem ma
    exact e₅ ▸ sent_up (List.mem_of_getElem? (bd.runs n _ (by rw [up_runs, List.getElem?_map, hn]; rfl) (mem_erase.1 mi).1))
      (d := waveDg D₀ [0] msg) e₂ e₃ e₄ my _ e₀
  · obtain ⟨a, ma, κ, mκ, r⟩ := h.shown i
    obtain ⟨f, q, ef⟩ := peer_without z₀ 2 d i
    refine ⟨f (upPrep a), zw ▸ q.trans (by rw [ew, up_peerRun, Option.mem_def.1 ma]; rfl), κ.up, ?_, r⟩
    rw [(ef _).2]; simp only [upPrep, MoulinHelped.Run.up, Option.mem_def.1 mκ]; rfl
  · rw [h.response]
    funext i
    have e (n) : told z.w d n = MoulinHelped.Witness.More.dy w (waveDg D₀ [0] msg) n := zw ▸ (told_without z₀ 2 d n).trans (by rw [ew]; exact told_up w _ n)
    rw [e, up_reply]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl rfl) rfl) rfl
  · have e (n) : told z.w d n = MoulinHelped.Witness.More.dy w (waveDg D₀ [0] msg) n := zw ▸ (told_without z₀ 2 d n).trans (by rw [ew]; exact told_up w _ n)
    have := hm.picked
    rw [h.task] at this
    simp only [d] at e
    simp only [e, up_reply]
    exact this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mv
    rcases mv with rfl | rfl | rfl
    exacts [h.less, hm.lessNonce, hm.lessKey]
  · rw [forged_at (z := z) hno counts acc]
    obtain ⟨mu, no', q⟩ := first_session h
    exact congrArg PMF.pure (decide_eq_false fun u => no' onMu (u _ (ses mu q) rfl fun i mi =>
      .inl ⟨_, bd.tags _ (List.mem_map_of_mem (f := upTag) (h.tagged i)) (show i ≠ 2 by simpa [corrupt_at, fz] using (mem_sdiff.1 mi).2), rfl, rfl⟩))
  · rw [forged_at (z := { z with s := { z.s with sessions := [] } }) hno counts acc]
    exact congrArg PMF.pure (decide_eq_true nofun)
end

theorem signs_across_fall : SignsAcrossFall := by
  obtain ⟨g, key, s, c, w, b, s₀, s₁, s₂, s₃, s₄, e, D₀, msg, share, x, k, σ, ys, hk, hs, h, o, c', hm⟩ := more_three 0 (by omega)
  obtain ⟨xs, hp⟩ := h.reached
  obtain ⟨xs₀, z₀, p₀, f₀, st, calm, o₀, -, fast⟩ := reach_three hp
  have ew : z₀.w = w.up := congrArg (·.1) st
  have er : z₀.s.runs = s₀.up.runs := congrArg (·.2.runs) st
  have et : z₀.s.tags = s₀.up.tags := congrArg (·.2.tags) st
  have holds := holds_up hk (y := z₀) (congrArg (·.2.stored) st)
  have load (j) : ∃ a, s₀.up.runs[e j]? = some a ∧ a.party = j ∧ a.transcript = D₀.up ∧ ∃ p, a.result = some (some p) := by
    obtain ⟨a, ha, e₁, e₂, p, e₃⟩ := h.loads j
    exact ⟨upOnline a, by rw [up_runs, List.getElem?_map, ha]; rfl, e₁, congrArg (·.up) e₂, p.up, by simp only [upOnline, MoulinHelped.Run.up, e₃]; rfl⟩
  have f₁ : (z₀.without 2).falls = [2] := by show z₀.falls ++ _ = _; rw [f₀]; rfl
  have b₀ : Beside 2 s₀.up (z₀.without 2).s := (show (static z₀).2 = s₀.up from congrArg (·.2) st) ▸ beside_without z₀ 2
  obtain ⟨⟨_, m₁⟩, l₁, a₁, -⟩ := h.first
  obtain ⟨⟨_, m₂⟩, l₂, a₂⟩ := h.second
  obtain ⟨_, m₃⟩ := h.third
  obtain ⟨_, m₁⟩ := answer_up m₁
  obtain ⟨_, m₂⟩ := answer_up m₂
  obtain ⟨_, m₃⟩ := answer_up m₃
  obtain ⟨u₀, r₀, n₀, -⟩ := load 0
  obtain ⟨u₁, r₁, n₁, -⟩ := load 1
  obtain ⟨u₂, r₂, n₂, -⟩ := load 2
  obtain ⟨sa, pa, ba, ⟨ta, ka, ca, ta₀, -, ta₁, -, ka₁, ca₀, ca₁, fa⟩, la⟩ := beside_sign f₁ b₀ r₀ (by rw [n₀]; decide)
    (by simp only [Stand.without, List.length_map, er]) (by simp [l₁]) m₁
  obtain ⟨sb, pb, bb, ⟨tb, kb, cb, tb₀, -, tb₁, -, kb₁, cb₀, cb₁, fb⟩, -⟩ := beside_sign (z := { z₀.without 2 with s := sa, opened := _ }) f₁ ba
    (a := u₁) (by rw [← r₁]; simp only [up_runs, List.getElem?_map, a₁]) (by rw [n₁]; decide) la (by simp [l₂]) m₂
  have bc : Beside 2 s₃.up sb := beside_skip bb (.inr ⟨_, _, rfl⟩) (fun a m => by
    obtain rfl : u₂ = a := Option.some.inj (r₂.symm.trans (by rw [← Option.mem_def.1 m]; simp only [up_runs, List.getElem?_map, a₂]))
    exact n₂) m₃
  let o₂ := (z₀.without 2).opened ++ [(u₀.party, u₀.transcript.task, [0].length)] ++ [(u₁.party, u₁.transcript.task, [0].length)]
  obtain ⟨zs, sd, pd, bd, td, -, kd, cd, cd', fd⟩ := beside_path (z := { z₀.without 2 with s := sb, opened := o₂ }) (xs := ys.map (·.up)) (fun x m => by
    obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨c, r, p, rfl⟩ := h.rest.2 x m'
    exact ⟨c, _, _, rfl⟩) (still_of_path (C := ∅) h.rest.1) f₁ bc
  let d : Transcript three := (waveDg D₀ [0] msg).up
  have dt : d.task = .batch univ key.up ⟨4, 0, 0, {1, 2, 3}⟩ := congrArg (·.up) h.task
  have m : three.members key.up.committee = univ := (show key.up.committee = 0 from hk.home) ▸ three_members
  obtain ⟨no, hno⟩ := List.getElem?_of_mem (kd _ (by
    rw [kb₁, ka₁]; exact List.mem_append_right _ (List.mem_append_right _ ((holds.2.2 0 (m ▸ mem_univ _) _).2 rfl))))
  let z : Stand three := { z₀.without 2 with s := sd, opened := o₂ }
  have few : (o₂.map (·.2.2)).sum ≤ 32 := by simp [o₂, Stand.without, o₀]
  have marks : sd.fast.marks = [] := by
    rw [show sd.fast = _ from fd, show sb.fast = _ from fb, show sa.fast = _ from fa]; exact congrArg (·.marks) fast
  have un : ∀ y ∈ z.s.tags, ¬ (y.1 = 2 ∧ y.2.1 = d) := fun y my q => by
    rcases td y my with u | u
    · simp only [tb₁, ta₁, List.mem_append] at u
      rcases u with u | u | u
      exacts [tb₀ y u q.1, ta₀ y u q.1, by
        obtain ⟨τ, mτ, rfl⟩ := List.mem_map.1 (et ▸ u : y ∈ s₀.up.tags)
        exact h.untagged τ mτ (transcript_up_inj.1 q.2)]
    · exact u q.1
  have quiet : z₀.s.sessions = [] := (congrArg (·.2.sessions) st).trans (by simp [upGame, h.quiet])
  refine ⟨three, g, xs₀, _, z₀, z, 2, univ, key.up, s, c, _, 0, no, msg, d, fun i => upShares (o i), σ, three_fit, p₀, f₀, holds, hs, quiet, fun i _ => ?_,
    (Path.fall (may_three f₀ 2)).append (pa.append (pb.append pd)),
    signs_at h hm (z := z) ew rfl f₁ bd hno (capped_few f₀ calm (without_runs z₀ 2) (by rw [show z.fallen = {2} from congrArg List.toFinset f₁]; decide) few) fun mu q₁ => ?_, un, fun onMu => ?_⟩
  · obtain ⟨a, ha, e₁, e₂, -⟩ := h.loads i
    obtain ⟨a', ha', e₃, p, e₄, e₅⟩ := hm.loads i
    obtain rfl := Option.some.inj (ha.symm.trans ha')
    exact ⟨upOnline a, er ▸ List.mem_map_of_mem (List.mem_of_getElem? ha), e₁, congrArg (·.up) e₂, congrArg upShares e₃, p.up,
      by simp only [upOnline, MoulinHelped.Run.up, e₄]; rfl, e₅⟩
  · have one : ca = [(key.keyNo, d, msg, mu)] := List.append_cancel_right (ca₀.symm.trans (by rw [up_sessions, q₁]; rfl))
    exact cd _ (by rw [cb₁, ca₁, one]; exact List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self))
  · have cap : Stand.Capped { z with falls := [] } := capped_few f₀ calm (without_runs z₀ 2) (notMem_empty _) few
    rw [forged_at (z := { z with falls := [] }) hno ⟨cap, fun _ _ => notMem_empty _⟩ h.accepted]
    refine congrArg PMF.pure (decide_eq_true fun y my _ u => ?_)
    have up (y) (m : y ∈ s₂.up.sessions ∨ y ∈ s₄.up.sessions) : y.2.1 = d := by
      simp only [up_sessions, ← List.mem_append, ← List.map_append] at m
      obtain ⟨y', m', rfl⟩ := List.mem_map.1 m
      exact congrArg (·.up) (hm.only y' m')
    have yd : y.2.1 = d := up y ((cd' y my).imp_left fun m => by
      rw [cb₁, ca₁, show (z₀.without 2).s.sessions = [] from quiet, List.append_nil] at m
      rw [cb₀, ca₀, ← List.append_assoc]; exact List.mem_append_left _ m)
    obtain ⟨τ, mτ, q⟩ | q := u 2 (mem_sdiff.2 ⟨by rw [yd, dt]; exact three_signs _ _, by rw [corrupt_at]; exact notMem_empty _⟩)
    · exact absurd ⟨q.1, q.2.trans yd⟩ (un τ mτ)
    · rw [show ({ z with falls := [] } : Stand three).s.fast.marks = [] from marks] at q; cases q

/-- The attempts that a move opens. -/
def opens : Move G → ℕ | .online (.sign _ ts _) => ts.length | _ => 0
theorem move_opens {z : Stand G} {x : Move G} (hx : ∀ c ts m v, x ≠ .online (.fastSign c ts m v)) {r y} (h : (r, y) ∈ (fixed g (z.answer (.move x))).support) :
    (y.opened.map (·.2.2)).sum ≤ (z.opened.map (·.2.2)).sum + opens x := by
  by_cases u : ∃ c ts m, x = .online (.sign c ts m)
  · obtain ⟨c, ts, m, rfl⟩ := u
    let _ := Bad.of z.fallen
    have l : Leaves (fun r => (r.1.2.map (·.2.2)).sum ≤ ts.length) (State.open realHooks c ts m z.s) := by
      simp only [State.open]
      repeat' split
      all_goals first | exact Nat.zero_le _ | exact leaves_map (fun _ _ => by simp) (leaves_any _)
    exact leaves_fixed (P := fun r => (r.2.opened.map (·.2.2)).sum ≤ (z.opened.map (·.2.2)).sum + ts.length) g
      (leaves_map (fun r v => by simpa using v) l) _ h
  · rw [move_opened (fun c ts m => ⟨fun e => u ⟨c, ts, m, e⟩, hx c ts m⟩) h]; exact Nat.le_add_right ..
theorem path_opens : ∀ {xs : List (Move G)} {z z' : Stand G}, (∀ x ∈ xs, ∀ c ts m v, x ≠ .online (.fastSign c ts m v)) → Path g z (xs.map .move) z' →
    (z'.opened.map (·.2.2)).sum ≤ (z.opened.map (·.2.2)).sum + (xs.map opens).sum
  | [], _, _, _, .nil _ => le_rfl
  | _ :: _, _, _, hx, .cons _ _ _ _ _ _ h h' => by
    have := path_opens (fun x m => hx x (List.mem_cons_of_mem _ m)) h'
    have := move_opens (hx _ List.mem_cons_self) h
    simp only [List.map_cons, List.sum_cons]; omega
/-- A static path of replies, with the number of runs. -/
theorem beside_same {j : Party G} {y y₂ : GameState G} {xs : List (Move G)} (hs : @Still G (Bad.of (G := G) ∅) g y xs y₂)
    (hx : ∀ x ∈ xs, ∃ c r p, x = .online (.next c r p)) : ∀ {z : Stand G}, z.falls = [j] → Beside j y.2 z.s →
    ∃ ys s₂', Path g z ys { z with s := s₂' } ∧ Beside j y₂.2 s₂' ∧ (∀ e ∈ z.s.stored, e ∈ s₂'.stored) ∧ (∀ e ∈ z.s.sessions, e ∈ s₂'.sessions) ∧
      s₂'.runs.length = z.s.runs.length := by
  induction hs with
  | nil y => exact fun _ h => ⟨[], _, .nil _, h, fun _ m => m, fun _ m => m, rfl⟩
  | cons x y r y' xs y'' h₁ _ ih =>
    intro z hz h
    obtain ⟨c, b, p, rfl⟩ := hx x List.mem_cons_self
    obtain ⟨w, s⟩ := y
    rw [@host_online G (Bad.of (G := G) ∅), Up.fixed_map, PMF.mem_support_map_iff] at h₁
    obtain ⟨⟨u, s₁⟩, h₁, e⟩ := h₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    replace ih := @ih fun x m => hx x (List.mem_cons_of_mem _ m)
    by_cases hc : ∀ a ∈ s.runs[c]?, a.party = j
    · exact ih hz (beside_skip h (.inl ⟨b, p, rfl⟩) hc h₁)
    · simp only [not_forall] at hc
      obtain ⟨a, ha, hj⟩ := hc
      obtain ⟨p', s₁', hp, hb, ⟨lt, ls, lss, -, -, -, -, u₂, -, v₂, -⟩, -, l⟩ := beside_next hz h ha hj h₁
      obtain ⟨ys, s₂', hp', hb', f₃, f₄, l'⟩ := ih (z := { z with s := s₁' }) hz hb
      simp only [u₂, v₂, List.mem_append] at f₃ f₄
      exact ⟨_, s₂', hp.append hp', hb', fun e u => f₃ e (.inr u), fun e u => f₄ e (.inr u), l'.trans l⟩

theorem signs_across_late_fall : SignsAcrossLateFall := by
  intro n hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := (mem_Icc.1 hn).1; omega⟩
  obtain ⟨g, key, s, c, w, b, s₀, s₁, s₂, s₃, s₄, e, D₀, msg, share, x, k, σ, ys, hk, hs, h, o, c', hm⟩ := more_three n (by have := (mem_Icc.1 hn).2; omega)
  obtain ⟨ya, yb, sm, rfl, pa, pb, ses, kept, mid⟩ := hm.cut
  obtain ⟨xs, hp⟩ := h.reached
  obtain ⟨xs₀, z₁, p₁, f₁, st₁, calm₁, o₁, -, fast⟩ := reach_three hp
  obtain ⟨⟨_, m₁⟩, -⟩ := h.first
  obtain ⟨⟨_, m₂⟩, -⟩ := h.second
  obtain ⟨_, m₃⟩ := h.third
  have one {s s' x y} (m : fixed g (MoulinHelped.State.answer MoulinHelped.realHooks x s) = .pure (y, s')) :=
    MoulinHelped.Witness.Path.single g (MoulinHelped.Witness.after_mem (G := three.static ∅) g w s b x y s' m)
  have still := still_of_path (C := ∅) (MoulinHelped.Witness.Path.append g (one m₁) (MoulinHelped.Witness.Path.append g (one m₂) (MoulinHelped.Witness.Path.append g (one m₃) pa)))
  have fz₁ : z₁.fallen = ∅ := by rw [Stand.fallen, f₁]; rfl
  have slow (u : Move three) (m : u ∈ ([MoulinHelped.Move.online (.sign (e 0) [0] msg)] ++ ([MoulinHelped.Move.online (.sign (e 1) [0] msg)] ++
      ([MoulinHelped.Move.online (.sign (e 2) [0] msg)] ++ ya))).map
      (MoulinHelped.Move.up (G := three) (C := ∅))) (c ts m' v) : u ≠ .online (.fastSign c ts m' v) := by
    obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m
    simp only [List.mem_append, List.mem_singleton] at mx
    rcases mx with rfl | rfl | rfl | m
    exacts [nofun, nofun, nofun, by obtain ⟨c, r, p, rfl⟩ := h.rest.2 x (List.mem_append_left _ m); nofun]
  obtain ⟨zs, z₀, sub, p₀, f₀, st, calm, -⟩ := path_of_still three_alone calm₁ (g := g) (congrArg (·.waits) fast) slow (by rw [fz₁, st₁]; exact still)
  replace f₀ := f₀.trans f₁
  have few : (z₀.opened.map (·.2.2)).sum ≤ 32 := by
    have a := path_opens (fun x m => slow x (sub.subset m)) p₀
    have b := (sub.map opens).sum_le_sum fun _ _ => Nat.zero_le _
    have z : ((ya.map (MoulinHelped.Move.up (G := three) (C := ∅))).map opens).sum = 0 := List.sum_eq_zero fun i m => by
      obtain ⟨_, m', rfl⟩ := List.mem_map.1 m
      obtain ⟨x, m'', rfl⟩ := List.mem_map.1 m'
      obtain ⟨c, r, p, rfl⟩ := h.rest.2 x (List.mem_append_left _ m'')
      rfl
    simp only [List.map_append, List.sum_append, z] at b
    simp [o₁, opens, MoulinHelped.Move.up, MoulinHelped.OnlineMove.up] at a b ⊢
    omega
  have f₂ : (z₀.without 2).falls = [2] := by show z₀.falls ++ _ = _; rw [f₀]; rfl
  have b₀ : Beside 2 sm.up (z₀.without 2).s := (show (static z₀).2 = sm.up from congrArg (·.2) st) ▸ beside_without z₀ 2
  obtain ⟨us, sd, pd, bd, kd, cd, ld⟩ := beside_same (still_of_path (C := ∅) pb) (fun x m => by
    obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨c, r, p, rfl⟩ := h.rest.2 x (List.mem_append_right _ m')
    exact ⟨c, _, _, rfl⟩) f₂ b₀
  obtain ⟨no, hno⟩ := List.getElem?_of_mem (kd (0, key.up, curve 1 c (three.point 0)) (by
    rw [show (z₀.without 2).s.stored = sm.up.stored from congrArg (·.2.stored) st, up_stored]
    exact List.mem_map.2 ⟨_, kept _ ((hk.stored 0 _).2 rfl), rfl⟩))
  have cap : Stand.Capped { z₀.without 2 with s := sd } :=
    capped_few f₀ calm (without_runs z₀ 2) (by rw [show Stand.fallen { z₀.without 2 with s := sd } = {2} from congrArg List.toFinset f₂]; decide) few
  refine ⟨three, g, _, _, z₀, { z₀.without 2 with s := sd }, 2, univ, key.up, s, _, 0, no, msg, (waveDg D₀ [0] msg).up, fun i => upShares (o i), σ, three_fit,
    p₁.append p₀, f₀, hk.finds, hs, fun i _ => ?_, (Path.fall (may_three f₀ 2)).append pd, ld.trans (List.length_map _),
    signs_at h hm (z₀ := z₀) (z := { z₀.without 2 with s := sd }) (congrArg (·.1) st) rfl f₂ bd hno cap fun mu q => cd _ ?_⟩
  · obtain ⟨a, ma, rfl, e₀, e₂, e₃, e₄⟩ := mid i
    obtain ⟨y, l, q⟩ := List.exists_cons_of_length_pos (show 0 < a.log.length by omega)
    exact ⟨_, sent_up (s' := z₀.s) (by rw [show z₀.s.runs = sm.up.runs from congrArg (·.2.runs) st, up_runs]; exact List.mem_map_of_mem ma)
      (d := waveDg D₀ [0] msg) e₂ e₃ e₄ (y := y) (by rw [q]; rfl) _ e₀⟩
  · rw [show (z₀.without 2).s.sessions = sm.up.sessions from congrArg (·.2.sessions) st, up_sessions]
    exact List.mem_map.2 ⟨_, ses _ (q ▸ List.mem_cons_self), rfl⟩
end MoulinHelped.Adaptive.Witness
