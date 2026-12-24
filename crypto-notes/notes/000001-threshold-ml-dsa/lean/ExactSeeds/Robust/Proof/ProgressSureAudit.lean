import ExactSeeds.Robust.Proof.ProgressSureAuditValues
import ExactSeeds.Robust.Proof.StepReplyPass
/-! Progress: an audit whose tally is fixed lists attempts that the stock signer turns down. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
open Shares (Seat Place)
open Taking

variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {s : X.Party} {L : X.BoxLog} {x : X.G.Log} {W : VaultLog X.G}
  {u v : X.G.Sight} {m : X.Mem} {T : X.Tb} {st : X.St} {a : ℕ} {r : Request X.Γ} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins}
/-- The entry that stands behind an attempt of an audit. -/
theorem member (h : X.Leads m T v) {l} (q : v.key = .inr l) {z} (hz : l[a]? = some z) : a < 5 ∧ ∃ u s, X.InRun m T u ∧ X.Closes T u s ∧
    s.1 = z ∧ u.O = v.O ∧ (∀ c w, (v.seen a).got (.plain c w) = s.2.2.got (.plain c w)) ∧
    ∀ V : X.Vals, ∀ cubic c w, V.plain (v.seen a) cubic c w = V.plain s.2.2 cubic c w := by
  obtain ⟨z, zs, g, n, t, p⟩ := h.inAudit (Sched.audit_au q)
  have A := path_after p
  have task : v.task = .audit ((z :: zs).map (·.1)) := after_task A
  cases (Sched.key_inr.1 q).symm.trans task
  have l : a < (z :: zs).length := by simpa only [List.length_map] using (List.getElem?_eq_some_iff.1 hz).1
  have e : (z :: zs).getD a z = (z :: zs)[a] := List.getD_eq_getElem _ _ l
  obtain ⟨u, k, c⟩ := n.2 _ (List.getElem_mem l)
  have b : X.Before m T u (auditing X.t z zs g) := .inr ⟨z, zs, g, n, t, rfl, _, List.getElem_mem l, c⟩
  rw [← e] at c
  have got c w : (v.seen a).got (.plain c w) = ((z :: zs).getD a z).2.2.got (.plain c w) :=
    got_same A fun u' a₁ _ k => ((Grown.holds_lt ⟨_, n.first g, a₁⟩ k).2.2.2 ((after_key a₁).2.2.2.2.1.trans auditing_au)).2.2 c w rfl
  have rest := after_audit (a := a) A rfl
  have first := arm_audit (a := a) (y := g) (l := (z :: zs).map (·.1))
    (u := ⟨.audit ((z :: zs).map (·.1)), [], 0, 0, g.1, g.1, Classical.arbitrary _, fun a => ((z :: zs).getD a z).2.2⟩) rfl
  refine ⟨l.trans_le n.1.1, u, _, k, c, ?_, b.O.symm.trans (path_O p).symm, got, fun V => plain_congr V
    (plainPart_eq (after_names A a) ⟨rest.1.trans first.1, rest.2.1.trans first.2.1, rest.2.2.trans first.2.2⟩ got)⟩
  rw [List.getElem?_map, List.getElem?_eq_getElem l] at hz
  rw [e]
  exact Option.some.inj hz
theorem bySlot_eq {α : Type} [Zero α] (side : Bool) (f : PerSlot α) : bySlot (X := X) side (fun z => f z.1 z.2) = onSlots X.Γ.σ side f := by
  funext P j
  unfold bySlot onSlots
  split_ifs <;> rfl

section Rows
variable (g : X.Grown v) (key : v.key = .inl r) (l : a < r.attempts.length)
  (parts : st.values.parts (v.seen a).name = ((v.seen a).kept, (v.seen a).fresh))
include g key l parts
/-- True rows of Top give the true high bits. -/
theorem top_exact {w} (e : v.view[0]? = some (.tops w))
    (t : ∀ k i, (X.vals μ m st).truth v a (.plain .two (.top k i)) = (v.seen a).got (.plain .two (.top k i))) :
    w a = X.topOf (r.name a) st.values := by
  rw [g.tops (Pass.au_false key) e a, tops_iff, Pass.name g key l]
  exact fun k i => (t k i).symm.trans (truth_top _ _ parts k i)
/-- True rows of Fetch, Shift and Mark on one side give the true marks. -/
theorem mark_exact (side : Bool) {w u φ} (vw : v.view = .tops w :: u) (top : w a = X.topOf (r.name a) st.values)
    (e : v.view[if side then 4 else 2]? = some (.marks φ))
    (hot : ∀ z : Seat X.Γ.σ, ∃ l < 32, (st.values.slots (v.seen a).name z.1 z.2).B = unit (some l))
    (t₁ : ∀ z h, OnSide side z.1 → (X.vals μ m st).truth v a (.plain .short (.fetch z h)) = (v.seen a).got (.plain .short (.fetch z h)))
    (t₂ : ∀ z, OnSide side z.1 → (X.vals μ m st).truth v a (.plain .short (.shift z)) = (v.seen a).got (.plain .short (.shift z)))
    (t₃ : ∀ z, OnSide side z.1 → (X.vals μ m st).truth v a (.plain .two (.mark z)) = (v.seen a).got (.plain .two (.mark z))) :
    φ a = (scene X).markV r st.values side a ((scene X).shiftV r st.values side a) := by
  have ec : (v.seen a).c = ((scene X).chal r [.tops ((scene X).top0 r st.values)] a).2 := by
    rw [← Sound.chal_true (E := scene X) (u := u) l top, Sound.chal_eq, ← vw, ← g.chal key a]
  rw [g.marks (Pass.au_false key) side e a, Runs.Scene.markV, ← bySlot_eq, Pass.name g key l]
  refine Pass.slots_congr fun z b => (t₃ z b).symm.trans ((truth_mark _ _ parts z (hot z)).trans (congrArg _ ?_))
  rw [Runs.Scene.shiftV, onSlots, if_pos ⟨b, z.2.2⟩, Pass.name g key l, ← ec]
  refine (t₂ z b).symm.trans (truth_shift _ _ parts z 0 fun h => ?_)
  split_ifs
  · rfl
  · exact (sub_eq_zero.2 (t₁ z h b).symm).symm
end Rows

/-- If the rows that a refusal leaves are true, the replies that decide it are the true values. -/
theorem shut_exact (o : Order p pend) (f : Filled p.st) (I : Ideal p.st) (h : X.Leads p.m p.T u) (tk : X.Takes u e y) (key : u.key = .inl r)
    (l : a < r.attempts.length) (d : u.Ends X.t) {j} (hj : j ∉ X.C) (sent : HasSent p.st j r u.view)
    (t : ∀ c z, Refusal.Left ⟨r, u.view ++ [u.said X.t e], a⟩ c z →
      (X.vals μ p.m p.st).truth (X.next u e y) a (.plain c z) = ((X.next u e y).seen a).got (.plain c z))
    (kind : (∃ side, u.step X.t = .mark side) ∨ (∃ g, u.step X.t = .low a g) ∨ ∃ g D, u.step X.t = .band a g D) :
    Exact (E := scene X) p.st r u.view (u.said X.t e) a := by
  have gu := h.grown
  have un : X.After u (X.next u e y) := .single ⟨e, y, tk, rfl⟩
  have gn : X.Grown (X.next u e y) := let ⟨u₀, f₀, a₀⟩ := gu; ⟨u₀, f₀, a₀.trans un⟩
  have kn : (X.next u e y).key = .inl r := key
  have F := I.reach.facts X.fits.profile (few X)
  have pu := (o.parts f h (j := j) (by unfold Entered; rwa [key]) (Pass.count_eq key ▸ l)).1
  have pn : p.st.values.parts ((X.next u e y).seen a).name = (((X.next u e y).seen a).kept, ((X.next u e y).seen a).fresh) := pu
  have vn : (X.next u e y).view = u.view ++ [u.said X.t e] ++ (u.took X.t e (X.ch u e)).skips X.t := by
    rw [next_view, Sight.replies, if_pos d, List.append_assoc]
  have st' {s} (k : (scene X).stepAt r u.view = s) : u.step X.t = s := (gu.step key).trans ((Sound.stepAt_hints (E := scene X) r _).symm.trans k)
  have left {side} (k : u.step X.t = .mark side) : u.view.length = (if side then 4 else 2) ∧ ∀ c z,
      (if side then Covers r.short .first c z else LowPart c z) → Refusal.Left ⟨r, u.view ++ [u.said X.t e], a⟩ c z := by
    have k' := (gu.step key).symm.trans k
    cases side
    · obtain ⟨_, _, ev⟩ := step_mark_false.1 k'
      simp [Refusal.Left, Sight.said, k, ev]
    · obtain ⟨_, _, _, _, ev, -⟩ := step_mark_true.1 k'
      simp [Refusal.Left, Sight.said, k, ev]
  have top (w u') (ev : u.view = .tops w :: u') : w a = X.topOf (r.name a) p.st.values := by
    obtain ⟨side, k⟩ | ⟨g, k⟩ | ⟨g, D, k⟩ := kind
    · refine top_exact gn kn l pn (by rw [vn, ev]; rfl) fun b b' => t _ _ ((left k).2 _ _ ?_)
      cases side <;> trivial
    · obtain ⟨⟨_, _, _, _, _, _, _, e₁, -, e₂, -, -, e₃, -⟩, -⟩ := F.low r _ a g ⟨j, hj, sent⟩ ((gu.step key).symm.trans k)
      cases ev.symm.trans e₁
      rw [name_eq e₂, e₃]
    · obtain ⟨⟨_, _, _, _, _, _, _, e₁, -, e₂, -, -, e₃, -⟩, -⟩ := F.band r _ a g D ⟨j, hj, sent⟩ ((gu.step key).symm.trans k)
      cases ev.symm.trans e₁
      rw [name_eq e₂, e₃]
  have held {z} (q : u.Holds X.t a (.plain .long z)) (c : Refusal.Left ⟨r, u.view ++ [u.said X.t e], a⟩ .long z) :
      e.on a (.plain .long z) = (X.vals μ p.m p.st).truth u a (.plain .long z) :=
    (got_held gu tk .refl q).symm.trans ((t _ _ c).symm.trans (truth_stays _ gu un q))
  refine ⟨top, fun side φ k ex => ?_, fun g L k ex => ?_, fun g D b k ex => ?_⟩
  · have k := st' k
    obtain ⟨len, cov⟩ := left k
    obtain ⟨w, u', ev⟩ : ∃ w u', u.view = .tops w :: u' := by
      have k' := (gu.step key).symm.trans k
      cases side
      exacts [let ⟨_, _, ev⟩ := step_mark_false.1 k'; ⟨_, _, ev⟩, let ⟨_, _, _, _, ev, _⟩ := step_mark_true.1 k'; ⟨_, _, ev⟩]
    have live := Sound.live_attempt (E := scene X) (I.reach.core X.fits.profile (few X)) sent.has l
    obtain ⟨g₁, g₂, -⟩ := I.tied.attempt _ live.1 live.2
    refine mark_exact gn kn l pn side (by rw [vn, ev]; rfl) (top w u' ev) ?_ (fun z => ?_) (fun z _ b => t _ _ (cov _ _ ?_))
      (fun z b => t _ _ (cov _ _ ?_)) fun z b => t _ _ (cov _ _ ?_)
    · rw [vn, ← len, ← ex]
      simp
    · rw [← Pass.name gn kn l]
      obtain ⟨_ | _ | _, i⟩ := z
      exacts [f.hot _ _ _ live.1, f.hot _ _ _ g₁, f.hot _ _ _ g₂]
    all_goals cases side <;> first | trivial | exact b.2 rfl
  · have k := st' k
    simp only [Sight.said, k, Reply.low.injEq] at ex
    obtain ⟨w, _, _, _, _, _, ev, -⟩ := low_shape ((gu.step key).symm.trans k)
    funext b
    rw [← ex]
    refine (held (z := .low b) ⟨g, k⟩ (by simp [Refusal.Left, Sight.said, k, Covers])).trans ((truth_low _ _ pu b).trans ?_)
    rw [Runs.Scene.lowAt, Pass.name gu key l, Sound.chal_eq, ← gu.chal key a, List.getD_eq_getElem?_getD, gu.gate key (.inl k),
      ← gu.tops (w := w) (Pass.au_false key) (by rw [ev]; rfl) a, ev]
    rfl
  · have k := st' k
    simp only [Sight.said, k, Reply.band.injEq] at ex
    funext i
    rw [← ex, Runs.Scene.bandAt]
    by_cases c : i ∈ D
    · refine (held (z := .band i) ⟨g, D, k, c⟩ (by simp [Refusal.Left, Sight.said, k, Covers])).trans ((truth_band _ _ i).trans ?_)
      rw [gu.doubt k, List.getD_eq_getElem?_getD, gu.gate key (.inr (.inl ⟨D, k⟩))]
      rfl
    · rw [if_neg c]
      refine Pass.on_zero tk fun ⟨_, _, q, c'⟩ => c ?_
      cases k.symm.trans q
      exact c'

theorem audit_turned (k₁ : size X.s.1 ≤ 4) (k₂ : size X.s.2 ≤ 4) (o : Order p pend) (t : Tied μ p s L x W) (I : Ideal p.st) (l : p.Leads u)
    {ls} (key : u.key = .inr ls) (rv : u.Reveals X.t) (c : Taking.Cleared p u) :
    ∀ y ∈ ls, Live p.st y.name ∧ y.name ∈ y.req.attempts ∧ Turned X y.req.msg (p.st.values.nonce y.name) := by
  intro z hz
  obtain ⟨hu, tight⟩ := c rv
  have gu := Leads.grown l
  obtain r₀ | ⟨v, lv, stp⟩ := Leads.back l
  · exact ((gu.first r₀).not_reveals rv).elim
  obtain ⟨k, a, g, su⟩ := rv
  have gv := Leads.grown lv
  have q := before_reveal gv (Pass.follows stp) su
  have kv : v.key = .inr ls := stp.key ▸ key
  rw [stp.prev] at tight
  obtain ⟨-, k', a', lt, e', -⟩ := gv.check q
  rw [e'] at q
  obtain ⟨j, hj⟩ := Setup.honest hu.2.1
  have K := I.reach.core X.fits.profile (few X)
  obtain ⟨sent, la, v', x', ev, ref⟩ := (K.audits j).audits ls ((o.of_said l (hu.2.2 j hj)).2.2.1.audit key) z hz
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hz
  obtain ⟨five, w, _, run, ⟨e, y, tk, -, r, b, kw, lb, d, -, rfl⟩, rfl, eO, got, plain⟩ := member lv kv hi
  dsimp only at sent la ev ref got plain
  obtain ⟨rfl, e₂⟩ := List.append_inj' ev rfl
  obtain rfl := List.singleton_injective e₂
  refine ⟨Sound.live_attempt (E := scene X) K sent.has la, Runs.name_mem la, exact_turned k₁ k₂ I sent la ref
    (shut_exact (μ := μ) (y := y) o t.filled I run.leads tk kw la d (mem_sdiff.1 hj).2 (sent.take (List.prefix_append _ _)) (fun c z cov => ?_) ?_)⟩
  · have cov : (v.test k' a').covers ⟨i, five⟩ c z := by
      rw [Sched.test_covers, Sched.cov_audit kv]
      exact ⟨_, hi, cov⟩
    have := (rows_iff gv lt).1 (t.sound v _ c lv q tight ⟨_, z, cov⟩).1 _ z cov
    rw [Sched.seen_audit kv, plain, got] at this
    rw [← this, Vals.truth, show (X.next w e y).full = v.full from (show w.full = v.full by simp only [Sight.full, eO])]
  · rw [run.leads.grown.step kw]
    obtain ⟨side, _, k, -⟩ | ⟨g, _, k, -⟩ | ⟨g, D, _, k, -⟩ := refuses_step ref
    all_goals have k' := stepAt_of (List.prefix_append _ _) k nofun
    exacts [.inl ⟨_, k'⟩, .inr (.inl ⟨_, k'⟩), .inr (.inr ⟨_, _, k'⟩)]
end ExactSeeds.Robust.Proof.Progress
