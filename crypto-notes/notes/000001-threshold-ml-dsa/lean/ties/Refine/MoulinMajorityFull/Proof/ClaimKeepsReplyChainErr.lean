import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStoreDisk
import Refine.MoulinMajorityFull.Proof.ClaimKeepsRun
import Refine.MoulinMajorityFull.Proof.JoinHedge
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → Approvals.D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

theorem err_call (X : Tables) (y : Handle) (cm pr : Bytes) (n : ℕ) (box : Box) (q : SignerQ B W)
    (hc : q.calls < 2 ^ 39) (hn : y.1 = q.number) (hs : q.party.host.sound = true) {o : ℕ} {ch : Chain (DutyQ B W)}
    (hw : q.party.waiting y.2 = some (o, n, ch)) (hmax : n < Aeneas.Std.Usize.max) {y' : EndQ} {c' : Chain (DutyQ B W)}
    (hstep : ch.step (pq.run X) (q.party.host.enter box) (some (cm, pr, n)) = .ok (.ended y', c', q.party.host.enter box))
    (hsrc : y' ≠ .source) (hfitL : ∀ w, c'.left = some (some w) → w.length ≤ Aeneas.Std.Usize.max) :
    SignerQ.call pq X (.step y cm pr n) box q =
      .ok (SignerQ.stepShown (stepSettled q box y o n c' (.ended y') (q.party.host.enter box)).1, errQ q box y.2 o) := by
  have hafter : ∀ (m : PartyQ (DutyQ B W) B ApprovalsQ), m.afterStep (.ended y') (q.party.host.enter box) =
      { m with host := q.party.host.enter box } := by
    intro m; cases y' <;> first | rfl | exact absurd rfl hsrc
  rw [q_call_settled pq X y cm pr n box q hc hn hs hw hmax hstep ⟨fun m hm => (by cases hm), hfitL⟩
    (by rw [hafter]; exact hs), marking_ended]
  congr 2
  unfold stepSettled errQ SignerQ.entered
  rw [hafter]
  rw [settle_ended_snd]

theorem q_call_source (X : Tables) (y : Handle) (cm pr : Bytes) (n : ℕ) (box : Box) (q : SignerQ B W)
    (hc : q.calls < 2 ^ 39) (hn : y.1 = q.number) (hs : q.party.host.sound = true) {o : ℕ} {ch : Chain (DutyQ B W)}
    (hw : q.party.waiting y.2 = some (o, n, ch)) (hmax : n < Aeneas.Std.Usize.max) {c' : Chain (DutyQ B W)} {h₁ : Host}
    (hstep : ch.step (pq.run X) (q.party.host.enter box) (some (cm, pr, n)) = .ok (.ended .source, c', h₁))
    (hfit : PartyQ.Fits (D := DutyQ B W) (B := B) (.ended .source) c') :
    SignerQ.call pq X (.step y cm pr n) box q = .ok (.sent none, diedQ q h₁) := by
  rw [q_step_advance pq X y cm pr n box q hc hn hs hw hmax]
  have hs1 : ({ (q.entered box).party with waiting := Function.update (q.entered box).party.waiting y.2 none }).host.sound = true := hs
  rw [advance_of_step (pq.run X) ({ (q.entered box).party with waiting := Function.update (q.entered box).party.waiting y.2 none })
    y.2 o (n + 1) ch _ hs1 hstep hfit]
  simp only [PartyQ.afterStep, PartyQ.sound, Host.fail, Bool.false_eq_true, if_false]
  first | rfl | (simp only [Functor.map, Aeneas.Std.bind_ok, pure]; rfl)

theorem filed_none_src {X : Tables} {dL : Duty G} {s s' : OnState G} {c : ℕ} {γ : Type} {pp : Paused G γ} {cm : Bytes}
    {h1 h₁ : Host} {l' : Line} (hF : Filed X dL s s' c pp cm h1 (.done (.error .source) l')) (hl : l'.host = some h₁)
    (h1s : h1.sound = true) (h₁s : h₁.sound = false) : s'.1.2.2.2.stored = s.1.2.2.2.stored ∧ s'.1.1.stored = s.1.1.stored := by
  rcases hF with ⟨a, b, -⟩ | ⟨key, share, l, H, -, -, -, -, -, -, -, hif⟩
  · exact ⟨a, b⟩
  · exfalso
    simp only at hif
    split_ifs at hif with hr
    · obtain ⟨L, hL⟩ := hif
      cases hL
    · obtain ⟨L, hL, hh⟩ := hif
      simp only [Next.line, Option.mem_def, Option.some.injEq] at hL
      subst hL
      rw [hl] at hh
      have := congrArg (fun x => x.map Host.sound) hh
      simp only [Option.map_some, Option.some.injEq] at this
      rw [h₁s, h1s] at this
      exact absurd this (by decide)

theorem errQ_waiting (q : SignerQ B W) (box : Box) (n0 o c : ℕ) (h : ((errQ q box n0 o).party.waiting c).isSome) :
    (q.party.waiting c).isSome := by
  unfold errQ PartyQ.dropSteps at h
  simp only at h
  by_cases e : c = n0
  · subst e; simp at h
  · rw [Function.update_of_ne e] at h
    cases hq : q.party.waiting c with
    | none => rw [hq] at h; simp at h
    | some x => rfl

def failKept (X : Tables) (rn : RunOf G) (cm pr : Bytes) : RunOf G :=
  { rn.heard X cm pr with round := (rn.heard X cm pr).round + 1 }

theorem procTied_addStale {K : Kem} {X : Tables} {s : St G} {d : Hosts G} {os : OnState G} {h : Party G}
    {p : Proc G} {q : SignerQ B W} (hpt : ProcTied pq K X s d os h p q) {n0 : ℕ} {r : RunOf G}
    (hfresh : n0 ≤ p.started) (hnot : ∀ e ∈ p.runs, e.1 ≠ n0) (hw : q.party.waiting n0 = none)
    (hcl : ∀ l, os.1.1.links[r.c]? = some l → l.isOpen = false)
    (hfar : ∀ c o f ch, q.party.waiting c = some (o, f, ch) → c ≠ r.owner ∧ o ≠ r.owner)
    (hrdy : q.party.ready r.owner = none) (hown : r.owner ≤ p.started) (hfl : r.round ≤ p.calls) :
    ProcTied pq K X s d os h { p with runs := (n0, r) :: p.runs } q := by
  refine { hpt with
    mem := PartyTie.moved' hpt.mem s ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl hpt.mem.keygens ⟨rfl, rfl, rfl⟩
    runs := fun c o f ch hc => ?_
    closed := fun e he hwe => ?_
    nodup := ?_
    fresh := fun e he => ?_
    traced := fun e he hwe => ?_
    owners := fun e he => ?_
    rounds := fun e he => ?_ }
  · obtain ⟨rr, hrr, e1, e2, e3, e4⟩ := hpt.runs c o f ch hc
    exact ⟨rr, List.mem_cons_of_mem _ hrr, e1, e2, e3, e4⟩
  · rcases List.mem_cons.1 he with rfl | he
    · exact ⟨hcl, hfar, hrdy⟩
    · exact hpt.closed e he hwe
  · simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, hpt.nodup⟩
    obtain ⟨e, he, he1⟩ := List.mem_map.1 hm
    exact hnot e he he1
  · rcases List.mem_cons.1 he with rfl | he
    · exact hfresh
    · exact hpt.fresh e he
  · rcases List.mem_cons.1 he with rfl | he
    · simp [hw] at hwe
    · exact hpt.traced e he hwe
  · rcases List.mem_cons.1 he with rfl | he
    · exact hown
    · exact hpt.owners e he
  · rcases List.mem_cons.1 he with rfl | he
    · exact hfl
    · exact hpt.rounds e he

theorem approvedTied_addStale {X : Tables} {hist : List Point} {d : Hosts G} {h : Party G} {p : Proc G}
    {q : SignerQ B W} (ha : ApprovedTied X hist d h p q) {n0 : ℕ} {r : RunOf G} (hk : r.kind ≠ 5) :
    ApprovedTied X hist d h { p with runs := (n0, r) :: p.runs } q := by
  refine { ha with
    phases := fun r0 a hw hs => ?_
    phasesHeld := fun r0 a hw hs e he h1 h2 => ?_
    runsOnline := fun e he h1 h2 => ?_ }
  · obtain ⟨e, he, e1, e2, e3⟩ := ha.phases r0 a hw hs
    exact ⟨e, List.mem_cons_of_mem _ he, e1, e2, e3⟩
  · rcases List.mem_cons.1 he with rfl | he
    · exact absurd h2 hk
    · exact ha.phasesHeld r0 a hw hs e he h1 h2
  · rcases List.mem_cons.1 he with rfl | he
    · exact absurd h1 hk
    · exact ha.runsOnline e he h1 h2

theorem err_drop_goal (hG : G.Ok) (hk : k.Ok) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M)
    {d : Drawn} {h : Party G} {y : Handle} {cm pr : Bytes} {n : ℕ}
    {f : Fault} {c m0 : ℕ} {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
    {hist : List Point} {u : Fin 3 → Sixty} {q : SignerQ B W} {p : Proc G} {rn : RunOf G}
    (ha : ReplyAt k N fin out last pq r M d h y cm pr n f c m0 w t hist q p rn)
    (hns : ¬ ((rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind ∧
      (f.taken = true ∨ ¬ f.writes = true ∨ (t.st.put h { p with calls := p.calls + 1 }).Has h rn.storedUnder)))
    {shown : Shown} {s' : St G} {d' : Hosts G} {b' : Lower k last} {pts : List Point}
    (hfw : Forwarded N fin out k last (Tables.of k r d) t u h y cm pr n f c p rn shown s' d' b' pts)
    (hstop : ¬ Stop (Tables.of k r d) (.ask h (.step y cm pr n) f c) u hist pts)
    {o : ℕ} {ch : Chain (DutyQ B W)} (hwq' : q.party.waiting y.2 = some (o, n, ch))
    {γ : Type} {P : Prg (γ × Here G)} {pp : Paused G γ}
    {R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop}
    {view : γ → Ending} {dL : Duty G} {tL : MoulinMajority.Task G} {ch0 : Chooser} {key : Bytes}
    (hfr : FrameAt k N fin out last pq (Tables.of k r d) h y cm pr n t u p rn ch (q.party.host.enter ⟨u, f, w.disk h, c⟩) c
      shown s' d' b' pts P pp R view dL tL ch0 key)
    (hsd : s' = t.st.put h (({ p with calls := p.calls + 1 } : Proc G).dropOwner o))
    (hcall : SignerQ.call pq (Tables.of k r d) (.step y cm pr n) ⟨u, f, w.disk h, c⟩ q =
      .ok (shown, errQ q ⟨u, f, w.disk h, c⟩ y.2 o))
    (hsh : ∀ y0 v, shown ≠ .started (some y0) v) (hsr : ∀ rb, shown ≠ .report rb)
    (hy1 : ∀ m, (replyMove k (Tables.of k r d) ch0 rn cm pr t u p.hedge (upTo 3 c)).1 = some m → m.length ≤ 1)
    (hnor : (Beside.below ((s', d', unfeed b') : Beside k N fin out last)).1.2.2.2.stored = t.below.1.2.2.2.stored ∧
      (Beside.below ((s', d', unfeed b') : Beside k N fin out last)).1.1.stored = t.below.1.1.stored) :
    ReplyGoal k N fin out last pq r d h y cm pr n f c m0 w hist u q shown pts (s', d', unfeed b') := by
  have ht := ha.ht
  obtain ⟨hpt0, hc0, hk1, hk2, hf0⟩ := (ht.procs h).2 q p ha.hwq ha.hp
  have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup ha.hlk
  obtain ⟨rr, hrr, r1, r2, r3, -⟩ := hpt0.runs y.2 o n ch hwq'
  have hrr' : rr = (y.2, rn) := eq_of_fst_nodup hpt0.nodup hrr hmem r1
  subst hrr'
  obtain ⟨hlb, hl1, hl2⟩ := ht.linksOnce
  have hone : ∀ e ∈ p.runs, e ≠ (y.2, rn) → e.2.c ≠ rn.c := fun e he hne hc =>
    hne (hl1 h p h p ha.hp ha.hp e he (y.2, rn) hmem hc).2
  have hyc : ∀ b rd, p.ready.lookup b = some rd → rd.c ≠ rn.c := fun b rd hrd hc =>
    hl2 h p h p ha.hp ha.hp (y.2, rn) hmem b rd hrd hc.symm
  have hlt : ∀ e ∈ p.runs, e.2.c < t.below.1.1.links.length := fun e he => by
    have := (hlb h p ha.hp).1 e he
    show e.2.c < t.wires.links.length
    rw [ht.wire.links]; exact this
  subst hsd
  have hbelow : Beside.below ((t.st.put h (({ p with calls := p.calls + 1 } : Proc G).dropOwner o), d', unfeed b') :
      Beside k N fin out last) = joined (wireAt k (Tables.of k r d) (fun i _ p => ch0 i p) (.reply rn.c cm pr)
        (t.below.hedged p.hedge (upTo 3 c)).1.1 ((t.below.hedged p.hedge (upTo 3 c)).1.2.2, (t.below.hedged p.hedge (upTo 3 c)).2) ⟨List.ofFn u, 0⟩).2.1 := by
    rw [hfr.below]; rfl
  obtain ⟨hshare, hstate, hmet, hwl, hwrecs, hbt⟩ := replyMove_frame ht hbelow hnor
  obtain ⟨l2, hrp⟩ := hfr.respond
  obtain ⟨hd, hlen, hother⟩ := respond_fixed k last hrp hy1
  have hA0 : Apart (t.below.hedged p.hedge (upTo 3 c)) := ht.apart
  have hN0 : NamesIn (t.below.hedged p.hedge (upTo 3 c)) := ht.runsIn
  obtain ⟨-, -, hF⟩ := wire_framed k (Tables.of k r d) (fun i _ p => ch0 i p) hA0 hN0 (.reply rn.c cm pr) ⟨List.ofFn u, 0⟩
  rw [← hbelow] at hF
  obtain ⟨hpt, hready, happ⟩ := err_drop_carry k pq (hist' := hist ++ pts) (box := ⟨u, f, w.disk h, c⟩) (s' := t.st.put h (({ p with calls := p.calls + 1 } : Proc G).dropOwner o)) (d' := d')
    hpt0 (ht.ready h q p ha.hwq ha.hp) (ht.approvals h q p ha.hwq ha.hp) (fun z hz => List.mem_append_left _ hz)
    hf0.symm hwq' hmem r2 hone hyc hF hN0 hstate.1 hlt hd.2.2.1 hd.2.2.2.1 hother ⟨rfl, rfl, rfl⟩ le_rfl
  have hav0 : ∀ e ∈ (({ p with calls := p.calls + 1 } : Proc G).dropOwner o).runs, some rn.c ≠ some e.2.c := by
    intro e he hc
    simp only [Proc.dropOwner, List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨he, h1, h2⟩ := he
    by_cases e0 : e = (y.2, rn)
    · subst e0; exact h2 r2
    · exact hone e he e0 (Option.some_inj.mp hc).symm
  unfold ReplyGoal
  rw [hcall]
  refine ⟨take_keep_fst _ _ _ _ _ rfl (ht.fit h), ?_⟩
  have hgood : ∀ z ∈ hist ++ pts, ¬ Bad (Tables.of k r d) z := by
    intro z hz hb
    rcases List.mem_append.1 hz with hz | hz
    · exact ht.good z hz hb
    · exact hstop ⟨rfl, Or.inr (Or.inl ⟨z, hz, hb⟩)⟩
  have hfiles : (errQ q ⟨u, f, w.disk h, c⟩ y.2 o).party.host.files = w.disk h := by
    simp [errQ, PartyQ.dropSteps, Host.enter]
  have htk : (errQ q ⟨u, f, w.disk h, c⟩ y.2 o).Takes (Tables.of k r d) :=
    takes_call _ q pq _ _ (ht.takes h q ha.hwq) _ hcall
  have hbd : (errQ q ⟨u, f, w.disk h, c⟩ y.2 o).party.Bounded :=
    bounded_call pq _ _ _ q (ht.bounded h q ha.hwq) _ hcall
  exact tied_reply rfl ht (fun z hz => List.mem_append_left _ hz) hgood ha.hwq ha.hp hfiles rfl
    ⟨by show q.keyGens ≤ m0 + 1; omega, by show q.party.keyGens ≤ m0 + 1; omega⟩ htk hbd rfl rfl rfl rfl (fun _ h => h)
    (fun e he => Or.inl (by simp only [Proc.dropOwner, List.mem_filter] at he; exact he.1))
    (fun b rd hb => by
      simp only [Proc.dropOwner] at hb; rw [lookup_drop'] at hb; split_ifs at hb; exact hb)
    ⟨(y.2, rn), hmem, rfl⟩ rfl hbelow hshare hstate hmet hwl hwrecs hbt hd hlen hother hpt hready happ hsh (Or.inl hsr)
    (fun e1 he1 hc _ => absurd (by rw [hc]) (hav0 e1 he1)) (fun e1 _ _ hw1 => errQ_waiting q _ y.2 o e1.1 hw1)
    (fun L e he => by simp only [Ledger.step, he])

theorem err_keep_goal (hG : G.Ok) (hk : k.Ok) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M)
    {d : Drawn} {h : Party G} {y : Handle} {cm pr : Bytes} {n : ℕ}
    {f : Fault} {c m0 : ℕ} {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
    {hist : List Point} {u : Fin 3 → Sixty} {q : SignerQ B W} {p : Proc G} {rn : RunOf G}
    (ha : ReplyAt k N fin out last pq r M d h y cm pr n f c m0 w t hist q p rn)
    (hns : ¬ ((rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind ∧
      (f.taken = true ∨ ¬ f.writes = true ∨ (t.st.put h { p with calls := p.calls + 1 }).Has h rn.storedUnder)))
    {shown : Shown} {s' : St G} {d' : Hosts G} {b' : Lower k last} {pts : List Point}
    (hfw : Forwarded N fin out k last (Tables.of k r d) t u h y cm pr n f c p rn shown s' d' b' pts)
    (hstop : ¬ Stop (Tables.of k r d) (.ask h (.step y cm pr n) f c) u hist pts)
    {o : ℕ} {ch : Chain (DutyQ B W)} (hwq' : q.party.waiting y.2 = some (o, n, ch))
    {γ : Type} {P : Prg (γ × Here G)} {pp : Paused G γ}
    {R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop}
    {view : γ → Ending} {dL : Duty G} {tL : MoulinMajority.Task G} {ch0 : Chooser} {key : Bytes}
    (hfr : FrameAt k N fin out last pq (Tables.of k r d) h y cm pr n t u p rn ch (q.party.host.enter ⟨u, f, w.disk h, c⟩) c
      shown s' d' b' pts P pp R view dL tL ch0 key)
    (hOA : OwnersApart t.st) (hk5 : rn.kind ≠ 5)
    (hcl : Closed rn.c (replyMove k (Tables.of k r d) ch0 rn cm pr t u p.hedge (upTo 3 c)))
    (hsd : s' = t.st.put h { p with calls := p.calls + 1, runs := assoc p.runs y.2 (failKept (Tables.of k r d) rn cm pr) })
    (hcall : SignerQ.call pq (Tables.of k r d) (.step y cm pr n) ⟨u, f, w.disk h, c⟩ q =
      .ok (shown, errQ q ⟨u, f, w.disk h, c⟩ y.2 o))
    (hsh : ∀ y0 v, shown ≠ .started (some y0) v) (hsr : ∀ rb, shown ≠ .report rb)
    (hy1 : ∀ m, (replyMove k (Tables.of k r d) ch0 rn cm pr t u p.hedge (upTo 3 c)).1 = some m → m.length ≤ 1)
    (hnor : (Beside.below ((s', d', unfeed b') : Beside k N fin out last)).1.2.2.2.stored = t.below.1.2.2.2.stored ∧
      (Beside.below ((s', d', unfeed b') : Beside k N fin out last)).1.1.stored = t.below.1.1.stored) :
    ReplyGoal k N fin out last pq r d h y cm pr n f c m0 w hist u q shown pts (s', d', unfeed b') := by
  have ht := ha.ht
  obtain ⟨hpt0, hc0, hk1, hk2, hf0⟩ := (ht.procs h).2 q p ha.hwq ha.hp
  have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup ha.hlk
  obtain ⟨rr, hrr, r1, r2, r3, -⟩ := hpt0.runs y.2 o n ch hwq'
  have hrr' : rr = (y.2, rn) := eq_of_fst_nodup hpt0.nodup hrr hmem r1
  subst hrr'
  obtain ⟨hlb, hl1, hl2⟩ := ht.linksOnce
  have hone : ∀ e ∈ p.runs, e ≠ (y.2, rn) → e.2.c ≠ rn.c := fun e he hne hc =>
    hne (hl1 h p h p ha.hp ha.hp e he (y.2, rn) hmem hc).2
  have hyc : ∀ b rd, p.ready.lookup b = some rd → rd.c ≠ rn.c := fun b rd hrd hc =>
    hl2 h p h p ha.hp ha.hp (y.2, rn) hmem b rd hrd hc.symm
  have hlt : ∀ e ∈ p.runs, e.2.c < t.below.1.1.links.length := fun e he => by
    have := (hlb h p ha.hp).1 e he
    show e.2.c < t.wires.links.length
    rw [ht.wire.links]; exact this
  obtain ⟨ho1, ho2, ho3⟩ := hOA h p ha.hp
  have hoy : rn.owner = y.2 := ho1 (y.2, rn) hmem hk5
  have hoo : o = y.2 := r2.symm.trans hoy
  subst hoo
  set rK : RunOf G := failKept (Tables.of k r d) rn cm pr with hrK
  obtain ⟨hhown, hhc, -, hhk, hhseat⟩ := heard_same (Tables.of k r d) rn cm pr
  have hfilt : p.runs.filter (fun x => x.1 ≠ y.2 ∧ x.2.owner ≠ y.2) = drop' p.runs y.2 := by
    unfold drop'
    apply List.filter_congr
    intro x hx
    by_cases e1 : x.1 = y.2
    · simp [e1]
    · have hxo : x.2.owner ≠ y.2 := by
        by_cases hkx : x.2.kind = 5
        · exact ho2 (y.2, rn) hmem x hx hkx
        · rw [ho1 x hx hkx]; exact e1
      simp [e1, hxo]
  have hrdy : drop' p.ready y.2 = p.ready := by
    unfold drop'
    apply List.filter_eq_self.2
    intro x hx
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (lookup_isSome_of_mem hx)
    have := (ho3 x.1 v hv).2 (y.2, rn) hmem
    simp only [decide_eq_true_eq]
    exact fun e => this e.symm
  have hpD : (({ p with calls := p.calls + 1 } : Proc G).dropOwner y.2) =
      { p with calls := p.calls + 1, runs := drop' p.runs y.2 } := by
    simp only [Proc.dropOwner]
    rw [hfilt, hrdy]
  have hpK : ({ p with calls := p.calls + 1, runs := assoc p.runs y.2 rK } : Proc G) =
      { (({ p with calls := p.calls + 1 } : Proc G).dropOwner y.2) with runs := (y.2, rK) ::
        (({ p with calls := p.calls + 1 } : Proc G).dropOwner y.2).runs } := by
    rw [hpD]
    rfl
  rw [hpK] at hsd
  subst hsd
  have hbelow : Beside.below ((t.st.put h { (({ p with calls := p.calls + 1 } : Proc G).dropOwner y.2) with runs := (y.2, rK) ::
        (({ p with calls := p.calls + 1 } : Proc G).dropOwner y.2).runs }, d', unfeed b') :
      Beside k N fin out last) = joined (wireAt k (Tables.of k r d) (fun i _ p => ch0 i p) (.reply rn.c cm pr)
        (t.below.hedged p.hedge (upTo 3 c)).1.1 ((t.below.hedged p.hedge (upTo 3 c)).1.2.2, (t.below.hedged p.hedge (upTo 3 c)).2) ⟨List.ofFn u, 0⟩).2.1 := by
    rw [hfr.below]; rfl
  obtain ⟨hshare, hstate, hmet, hwl, hwrecs, hbt⟩ := replyMove_frame ht hbelow hnor
  obtain ⟨l2, hrp⟩ := hfr.respond
  obtain ⟨hd, hlen, hother⟩ := respond_fixed k last hrp hy1
  have hA0 : Apart (t.below.hedged p.hedge (upTo 3 c)) := ht.apart
  have hN0 : NamesIn (t.below.hedged p.hedge (upTo 3 c)) := ht.runsIn
  obtain ⟨-, -, hF⟩ := wire_framed k (Tables.of k r d) (fun i _ p => ch0 i p) hA0 hN0 (.reply rn.c cm pr) ⟨List.ofFn u, 0⟩
  rw [← hbelow] at hF
  obtain ⟨hpt, hready, happ⟩ := err_drop_carry k pq (hist' := hist ++ pts) (box := ⟨u, f, w.disk h, c⟩) (s' := t.st.put h { (({ p with calls := p.calls + 1 } : Proc G).dropOwner y.2) with runs := (y.2, rK) ::
        (({ p with calls := p.calls + 1 } : Proc G).dropOwner y.2).runs }) (d' := d')
    hpt0 (ht.ready h q p ha.hwq ha.hp) (ht.approvals h q p ha.hwq ha.hp) (fun z hz => List.mem_append_left _ hz)
    hf0.symm hwq' hmem hoy hone hyc hF hN0 hstate.1 hlt hd.2.2.1 hd.2.2.2.1 hother ⟨rfl, rfl, rfl⟩ le_rfl
  have hav0 : ∀ e ∈ (({ p with calls := p.calls + 1 } : Proc G).dropOwner y.2).runs, some rn.c ≠ some e.2.c := by
    intro e he hc
    simp only [Proc.dropOwner, List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨he, h1, h2⟩ := he
    by_cases e0 : e = (y.2, rn)
    · subst e0; exact h2 r2
    · exact hone e he e0 (Option.some_inj.mp hc).symm
  unfold ReplyGoal
  rw [hcall]
  refine ⟨take_keep_fst _ _ _ _ _ rfl (ht.fit h), ?_⟩
  have hgood : ∀ z ∈ hist ++ pts, ¬ Bad (Tables.of k r d) z := by
    intro z hz hb
    rcases List.mem_append.1 hz with hz | hz
    · exact ht.good z hz hb
    · exact hstop ⟨rfl, Or.inr (Or.inl ⟨z, hz, hb⟩)⟩
  have hfiles : (errQ q ⟨u, f, w.disk h, c⟩ y.2 y.2).party.host.files = w.disk h := by
    simp [errQ, PartyQ.dropSteps, Host.enter]
  have htk : (errQ q ⟨u, f, w.disk h, c⟩ y.2 y.2).Takes (Tables.of k r d) :=
    takes_call _ q pq _ _ (ht.takes h q ha.hwq) _ hcall
  have hbd : (errQ q ⟨u, f, w.disk h, c⟩ y.2 y.2).party.Bounded :=
    bounded_call pq _ _ _ q (ht.bounded h q ha.hwq) _ hcall
  have hnotD : ∀ e ∈ (({ p with calls := p.calls + 1 } : Proc G).dropOwner y.2).runs, e.1 ≠ y.2 := by
    intro e he
    simp only [Proc.dropOwner, List.mem_filter, decide_eq_true_eq] at he
    exact he.2.1
  have hwq0 : (errQ q ⟨u, f, w.disk h, c⟩ y.2 y.2).party.waiting y.2 = none := by
    simp [errQ, PartyQ.dropSteps]
  have hfar : ∀ c' o' f' ch', (errQ q ⟨u, f, w.disk h, c⟩ y.2 y.2).party.waiting c' = some (o', f', ch') →
      c' ≠ rK.owner ∧ o' ≠ rK.owner := by
    intro c' o' f' ch' hc'
    show c' ≠ (rn.heard (Tables.of k r d) cm pr).owner ∧ o' ≠ (rn.heard (Tables.of k r d) cm pr).owner
    rw [hhown, hoy]
    simp only [errQ, PartyQ.dropSteps] at hc'
    split at hc'
    · split_ifs at hc' with hif
      push Not at hif
      obtain rfl := Option.some_inj.mp hc'
      exact hif
    · cases hc'
  have hrdy0 : (errQ q ⟨u, f, w.disk h, c⟩ y.2 y.2).party.ready rK.owner = none := by
    show _ = none
    rw [show rK.owner = y.2 from hhown.trans hoy]
    simp [errQ, PartyQ.dropSteps]
  have hcl' : ∀ l, (Beside.below ((t.st.put h { (({ p with calls := p.calls + 1 } : Proc G).dropOwner y.2) with
      runs := (y.2, rK) :: (({ p with calls := p.calls + 1 } : Proc G).dropOwner y.2).runs }, d', unfeed b') :
        Beside k N fin out last)).1.1.links[rK.c]? = some l → l.isOpen = false := by
    intro l hl
    rw [hfr.below] at hl
    exact hcl l (by rw [show rK.c = rn.c from hhc] at hl; exact hl)
  have hptK := procTied_addStale pq hpt (n0 := y.2) (r := rK) (hpt0.fresh _ hmem) hnotD hwq0 hcl' hfar hrdy0
    (by rw [show rK.owner = y.2 from hhown.trans hoy]; exact hpt0.fresh _ hmem)
    (by show (rn.heard (Tables.of k r d) cm pr).round + 1 ≤ p.calls + 1
        have h1 := hpt0.rounds (y.2, rn) hmem
        have h2 : (rn.heard (Tables.of k r d) cm pr).round = rn.round := by
          unfold RunOf.heard; split_ifs
          · rfl
          all_goals (simp only []; unfold RunOf.keyed; split_ifs <;> rfl)
        simp only at h1; omega)
  have happK := approvedTied_addStale happ (n0 := y.2) (r := rK) (by show (rn.heard (Tables.of k r d) cm pr).kind ≠ 5; rw [hhk]; exact hk5)
  exact tied_reply rfl ht (fun z hz => List.mem_append_left _ hz) hgood ha.hwq ha.hp hfiles rfl
    ⟨by show q.keyGens ≤ m0 + 1; omega, by show q.party.keyGens ≤ m0 + 1; omega⟩ htk hbd rfl rfl rfl rfl (fun _ h => h)
    (fun e he => by
      rcases List.mem_cons.1 he with rfl | he
      · refine Or.inr ⟨hhc, by show k.host (rn.heard (Tables.of k r d) cm pr).party = h; rw [hhseat]; exact (ht.hosted h p ha.hp).1 (y.2, rn) hmem,
          by show (rn.heard (Tables.of k r d) cm pr).party ∉ G.corrupt; rw [hhseat]; exact (ht.honestParties h p ha.hp).1 (y.2, rn) hmem,
          fun hk14 => ?_, fun e' he' hce => ?_⟩
        · have hk14' : rn.kind = 1 ∨ rn.kind = 4 := by
            have : (rn.heard (Tables.of k r d) cm pr).kind = 1 ∨ (rn.heard (Tables.of k r d) cm pr).kind = 4 := hk14
            rwa [hhk] at this
          have hhm : (rn.heard (Tables.of k r d) cm pr).storedUnder = rn.storedUnder := by
            unfold RunOf.storedUnder; rw [hhk]
            unfold RunOf.heard; split_ifs
            all_goals first | rfl | (simp only []; unfold RunOf.keyed; split_ifs <;> rfl)
          show (rn.heard (Tables.of k r d) cm pr).storedUnder.length = 64
          rw [hhm]; exact ht.homes h p ha.hp (y.2, rn) hmem hk14'
        · rcases List.mem_cons.1 he' with rfl | he'
          · rfl
          · exact absurd (by rw [hce]) (hav0 e' he')
      · exact Or.inl (by simp only [Proc.dropOwner, List.mem_filter] at he; exact he.1))
    (fun b rd hb => by
      simp only [Proc.dropOwner] at hb; rw [lookup_drop'] at hb; split_ifs at hb; exact hb)
    ⟨(y.2, rn), hmem, rfl⟩ rfl hbelow hshare hstate hmet hwl hwrecs hbt hd hlen hother hptK hready happK hsh (Or.inl hsr)
    (fun e1 he1 hc hw1 => by
      rcases List.mem_cons.1 he1 with rfl | he1
      · simp [hwq0] at hw1
      · exact absurd (by rw [hc]) (hav0 e1 he1))
    (fun e1 _ _ hw1 => errQ_waiting q _ y.2 y.2 e1.1 hw1)
    (fun L e he => by simp only [Ledger.step, he])

theorem reply_err (hG : G.Ok) (hk : k.Ok) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M)
    {d : Drawn} {h : Party G} {y : Handle} {cm pr : Bytes} {n : ℕ}
    {f : Fault} {c m0 : ℕ} {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
    {hist : List Point} {u : Fin 3 → Sixty} {q : SignerQ B W} {p : Proc G} {rn : RunOf G}
    (ha : ReplyAt k N fin out last pq r M d h y cm pr n f c m0 w t hist q p rn)
    (hns : ¬ ((rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind ∧
      (f.taken = true ∨ ¬ f.writes = true ∨ (t.st.put h { p with calls := p.calls + 1 }).Has h rn.storedUnder)))
    {shown : Shown} {s' : St G} {d' : Hosts G} {b' : Lower k last} {pts : List Point}
    (hfw : Forwarded N fin out k last (Tables.of k r d) t u h y cm pr n f c p rn shown s' d' b' pts)
    (hstop : ¬ Stop (Tables.of k r d) (.ask h (.step y cm pr n) f c) u hist pts)
    {o : ℕ} {ch : Chain (DutyQ B W)} (hwq' : q.party.waiting y.2 = some (o, n, ch))
    {γ : Type} {P : Prg (γ × Here G)} {pp : Paused G γ}
    {R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop}
    {view : γ → Ending} {dL : Duty G} {tL : MoulinMajority.Task G} {ch0 : Chooser} {key : Bytes}
    (hfr : FrameAt k N fin out last pq (Tables.of k r d) h y cm pr n t u p rn ch (q.party.host.enter ⟨u, f, w.disk h, c⟩) c
      shown s' d' b' pts P pp R view dL tL ch0 key)
    (hOA : OwnersApart t.st)
    {e' : Halt} {l' : Line}
    (he : next (Tables.of k r d) (pp.prog (some (cm, pr, n))) (stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩)) = .done (.error e') l') :
    ReplyGoal k N fin out last pq r d h y cm pr n f c m0 w hist u q shown pts (s', d', unfeed b') := by
  have hS := hfr.settles
  have hQ := hfr.qstep
  rw [he] at hS hQ
  obtain ⟨y', hstep, hkind⟩ := hQ
  cases e' with
  | fail =>
    obtain ⟨hpt0, -, -, -, -⟩ := (ha.ht.procs h).2 q p ha.hwq ha.hp
    have hn' : y.1 = q.number := ha.hlive.2.trans hpt0.number.symm
    have hs : q.party.host.sound = true := by
      have h1 := hpt0.mem.dead
      cases e : q.party.host.sound with
      | true => rfl
      | false => rw [ha.hlive.1, e] at h1; exact absurd h1 (by decide)
    have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup ha.hlk
    obtain ⟨rr, hrr, r1, r2, -, -⟩ := hpt0.runs y.2 o n ch hwq'
    have hrr' : rr = (y.2, rn) := eq_of_fst_nodup hpt0.nodup hrr hmem r1
    subst hrr'
    have hown : (rn.heard (Tables.of k r d) cm pr).owner = o := (heard_same _ rn cm pr).1.trans r2
    have hJ := Joined.stores k (Tables.of k r d) (fun i _ p => ch0 i p) hfr.joined ha.ht.coreBare cm pr n
      (q.party.host.enter ⟨u, f, w.disk h, c⟩) ⟨List.ofFn u, 0⟩ none
    rw [show (⟨[], some (q.party.host.enter ⟨u, f, w.disk h, c⟩), [], none, none, false⟩ : Line) =
      stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩) from rfl, he] at hJ
    have hA := hfr.agree
    rw [he] at hA
    have hsrc : y' ≠ .source := by rintro rfl; simp [endKindQ] at hkind
    obtain ⟨hlh, hll, hcase⟩ := hS
    rw [hlh] at hstep
    simp only [Option.getD_some] at hstep
    have hcall := err_call pq (Tables.of k r d) y cm pr n ⟨u, f, w.disk h, c⟩ q ha.hqc hn' hs hwq' hfr.hmax hstep hsrc
      (fun w hw => by simp [hll] at hw)
    have hsh : SignerQ.stepShown (stepSettled q ⟨u, f, w.disk h, c⟩ y o n
        { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := l'.left } (.ended y')
        (q.party.host.enter ⟨u, f, w.disk h, c⟩)).1 = .sent none := by
      unfold stepSettled PartyQ.settle
      cases y' <;> simp [PartyQ.leftOf, hll, SignerQ.stepShown]
    rcases hcase with hdrop | ⟨hcl, hk5, hkeep⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj hdrop
      rw [hown, put_put'] at e2
      refine err_drop_goal k N fin out last pq r M hG hk hw64 hpq hR ha hns hfw hstop hwq' hfr e2 ?_ ?_ ?_ ?_ ?_
      · rw [hcall, hsh, e1]
      · rw [e1]; intro y0 v hv; cases hv
      · rw [e1]; intro rb hb; cases hb
      · intro m hm
        rcases hA with h0 | h0 | ⟨-, b, h0⟩ <;> rw [h0] at hm <;> cases hm <;> simp
      · have := filed_none hJ (by decide) hlh
        rw [hfr.below]; exact this
    · obtain ⟨e1, e2⟩ := Prod.mk.inj hkeep
      rw [put_put'] at e2
      have hk5' : rn.kind ≠ 5 := by rw [← (heard_same _ rn cm pr).2.2.2.1]; exact hk5
      refine err_keep_goal k N fin out last pq r M hG hk hw64 hpq hR ha hns hfw hstop hwq' hfr hOA hk5' hcl e2 ?_ ?_ ?_ ?_ ?_
      · rw [hcall, hsh, e1]
      · rw [e1]; intro y0 v hv; cases hv
      · rw [e1]; intro rb hb; cases hb
      · intro m hm
        rcases hA with h0 | h0 | ⟨-, b, h0⟩ <;> rw [h0] at hm <;> cases hm <;> simp
      · have := filed_none hJ (by decide) hlh
        rw [hfr.below]; exact this
  | complaint =>
    obtain ⟨hpt0, -, -, -, -⟩ := (ha.ht.procs h).2 q p ha.hwq ha.hp
    have hn' : y.1 = q.number := ha.hlive.2.trans hpt0.number.symm
    have hs : q.party.host.sound = true := by
      have h1 := hpt0.mem.dead
      cases e : q.party.host.sound with
      | true => rfl
      | false => rw [ha.hlive.1, e] at h1; exact absurd h1 (by decide)
    have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup ha.hlk
    obtain ⟨rr, hrr, r1, r2, -, -⟩ := hpt0.runs y.2 o n ch hwq'
    have hrr' : rr = (y.2, rn) := eq_of_fst_nodup hpt0.nodup hrr hmem r1
    subst hrr'
    have hown : (rn.heard (Tables.of k r d) cm pr).owner = o := (heard_same _ rn cm pr).1.trans r2
    have hJ := Joined.stores k (Tables.of k r d) (fun i _ p => ch0 i p) hfr.joined ha.ht.coreBare cm pr n
      (q.party.host.enter ⟨u, f, w.disk h, c⟩) ⟨List.ofFn u, 0⟩ none
    rw [show (⟨[], some (q.party.host.enter ⟨u, f, w.disk h, c⟩), [], none, none, false⟩ : Line) =
      stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩) from rfl, he] at hJ
    have hA := hfr.agree
    rw [he] at hA
    have hsrc : y' ≠ .source := by rintro rfl; simp [endKindQ] at hkind
    obtain ⟨hlh, b, hll, hdrop⟩ := hS
    rw [hlh] at hstep
    simp only [Option.getD_some] at hstep
    have hy4 : y' = .failed 4 := by
      unfold endKindQ at hkind
      split at hkind <;> simp_all
    subst hy4
    have hcall := err_call pq (Tables.of k r d) y cm pr n ⟨u, f, w.disk h, c⟩ q ha.hqc hn' hs hwq' hfr.hmax hstep (by decide)
      (fun w hw => by
        simp only [hll, Option.some.injEq] at hw; subst hw
        simp [Aeneas.Std.Usize.max, Aeneas.Std.UScalarTy.numBits, Aeneas.Std.Usize.numBits, hw64])
    have hsh : SignerQ.stepShown (stepSettled q ⟨u, f, w.disk h, c⟩ y o n
        { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := l'.left } (.ended (.failed 4))
        (q.party.host.enter ⟨u, f, w.disk h, c⟩)).1 = .sent (some [b]) := by
      unfold stepSettled PartyQ.settle
      simp only [PartyQ.leftOf, hll]
      simp [SignerQ.stepShown, msgOf]
    obtain ⟨e1, e2⟩ := Prod.mk.inj hdrop
    rw [hown, put_put'] at e2
    refine err_drop_goal k N fin out last pq r M hG hk hw64 hpq hR ha hns hfw hstop hwq' hfr e2 ?_ ?_ ?_ ?_ ?_
    · rw [hcall, hsh, e1]
    · rw [e1]; intro y0 v hv; cases hv
    · rw [e1]; intro rb hb; cases hb
    · intro m hm
      obtain ⟨m', hl', hg⟩ := hA
      rw [hll] at hl'
      simp only [Option.some.injEq] at hl'
      rw [hg] at hm; cases hm; rw [← hl']; simp
    · have := filed_none hJ (by decide) hlh
      rw [hfr.below]; exact this
  | source =>
    obtain ⟨hpt0, -, -, -, -⟩ := (ha.ht.procs h).2 q p ha.hwq ha.hp
    have hn' : y.1 = q.number := ha.hlive.2.trans hpt0.number.symm
    have hs : q.party.host.sound = true := by
      have h1 := hpt0.mem.dead
      cases e : q.party.host.sound with
      | true => rfl
      | false => rw [ha.hlive.1, e] at h1; exact absurd h1 (by decide)
    have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup ha.hlk
    have ht := ha.ht
    obtain ⟨⟨h₁, hl, hsnd, hfl, hsd⟩, hss⟩ := hS
    have hy' : y' = .source := by unfold endKindQ at hkind; split at hkind <;> simp_all
    subst hy'
    rw [hl] at hstep
    simp only [Option.getD_some] at hstep
    have hfit := reply_fits hfr.short hfr.noSpent hfr.at' hfr.meets1 hfr.good1 hstep
    have hcall := q_call_source pq (Tables.of k r d) y cm pr n ⟨u, f, w.disk h, c⟩ q ha.hqc hn' hs hwq' hfr.hmax hstep hfit
    have hhe : h₁.hedge = (q.party.host.enter ⟨u, f, w.disk h, c⟩).hedge :=
      next_done_hedge (Tables.of k r d) _ _ _ _ _ he hl
    have hwide : rn.Wide := by
      have := Send.RoundPlanAll.turn hfr.plan cm pr n (q.party.host.enter ⟨u, f, w.disk h, c⟩) hs
      unfold TurnAll at this; dsimp only at this; rw [he] at this; exact this.1
    obtain ⟨τ, hτ, hTO⟩ := hpt0.traced (y.2, rn) hmem (by simp [hwq'])
    have hns' : ∀ τ', t.held.traces[rn.c]? = some τ' → ¬ τ'.Stores := by
      intro τ' h' hst
      rw [show t.held.traces[rn.c]? = some τ from hτ] at h'
      obtain rfl := Option.some_inj.mp h'
      obtain ⟨hk1, hfl1⟩ := hwide
      obtain ⟨-, -, -, hnot5, -⟩ := hTO
      obtain ⟨-, hn1, -, hmk, -⟩ := hnot5 (by rw [hk1]; decide)
      have hmk' : τ.makes = true := by rw [hmk]; simp [hk1]
      obtain ⟨-, hnn⟩ := hst
      rw [hmk'] at hnn
      simp only [if_true] at hnn
      rw [reply_wire_k14 (Or.inl hk1), hfl1, hnn] at hn1
      simp [wideAt] at hn1
    obtain ⟨l2, hrp⟩ := hfr.respond
    obtain ⟨hd, hlen, hother⟩ := respond_fixed_ns k last hrp hns'
    have hJ := Joined.stores k (Tables.of k r d) (fun i _ p => ch0 i p) hfr.joined ht.coreBare cm pr n
      (q.party.host.enter ⟨u, f, w.disk h, c⟩) ⟨List.ofFn u, 0⟩ none
    rw [show (⟨[], some (q.party.host.enter ⟨u, f, w.disk h, c⟩), [], none, none, false⟩ : Line) =
      stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩) from rfl, he] at hJ
    have hnor := filed_none_src hJ hl hs hsnd
    obtain ⟨e1, e2⟩ := Prod.mk.inj hss
    rw [put_put'] at e2
    subst e2
    have hbelow : Beside.below ((t.st.put h (diedP p), d', unfeed b') : Beside k N fin out last) =
        joined (wireAt k (Tables.of k r d) (fun i _ p => ch0 i p) (.reply rn.c cm pr)
          (t.below.hedged p.hedge (upTo 3 c)).1.1 ((t.below.hedged p.hedge (upTo 3 c)).1.2.2, (t.below.hedged p.hedge (upTo 3 c)).2) ⟨List.ofFn u, 0⟩).2.1 := by
      rw [hfr.below]; rfl
    obtain ⟨hshare, hstate, hmet, hwl, hwrecs, hbt⟩ := replyMove_frame ht hbelow (by rw [hbelow]; exact hnor)
    have hA0 : Apart (t.below.hedged p.hedge (upTo 3 c)) := ht.apart
    have hN0 : NamesIn (t.below.hedged p.hedge (upTo 3 c)) := ht.runsIn
    obtain ⟨-, -, hF⟩ := wire_framed k (Tables.of k r d) (fun i _ p => ch0 i p) hA0 hN0 (.reply rn.c cm pr) ⟨List.ofFn u, 0⟩
    rw [← hbelow] at hF
    have hpt := procTied_died (s' := t.st.put h (diedP p)) (d' := d') (os' := Beside.below ((t.st.put h (diedP p), d', unfeed b') : Beside k N fin out last))
      hpt0 ⟨rfl, rfl, rfl⟩ le_rfl hd.2.2.1 (by rw [hsd]; rfl)
      (by rw [hfl]; show w.disk h = q.party.host.files; exact ((ht.procs h).2 q p ha.hwq ha.hp).2.2.2.2.symm)
      (by rw [hhe]; rfl) hF.seeds
    unfold ReplyGoal
    rw [hcall]
    refine ⟨(take_keep_fst _ _ _ _ _ (by show h₁.files = w.disk h; rw [hfl]; rfl) (ht.fit h)).trans e1.symm, ?_⟩
    have hgood : ∀ z ∈ hist ++ pts, ¬ Bad (Tables.of k r d) z := by
      intro z hz hb
      rcases List.mem_append.1 hz with hz | hz
      · exact ht.good z hz hb
      · exact hstop ⟨rfl, Or.inr (Or.inl ⟨z, hz, hb⟩)⟩
    have htk : (diedQ q h₁).Takes (Tables.of k r d) := takes_call _ q pq _ _ (ht.takes h q ha.hwq) _ hcall
    have hbd : (diedQ q h₁).party.Bounded := bounded_call pq _ _ _ q (ht.bounded h q ha.hwq) _ hcall
    have happ0 := (ht.approvals h q p ha.hwq ha.hp).mono (hist' := hist ++ pts) (fun z hz => List.mem_append_left _ hz) hd.2.2.2.1
    exact tied_reply rfl ht (fun z hz => List.mem_append_left _ hz) hgood ha.hwq ha.hp
      (by show h₁.files = w.disk h; rw [hfl]; rfl) rfl
      ⟨by show q.keyGens ≤ m0 + 1; have := (ht.procs h).2 q p ha.hwq ha.hp; omega,
        by show q.party.keyGens ≤ m0 + 1; have := (ht.procs h).2 q p ha.hwq ha.hp; omega⟩ htk hbd rfl rfl rfl rfl
      (fun _ h => h) (fun e he => by simp [diedP] at he) (fun b rd hb => by simp [diedP] at hb)
      ⟨(y.2, rn), hmem, rfl⟩ rfl hbelow hshare hstate hmet hwl hwrecs hbt hd hlen hother hpt
      ⟨fun b rb hb => by simp [diedQ] at hb, fun b rd hd hb => by simp [diedP] at hb⟩
      { happ0 with
        phases := fun r0 a hw hs0 => by simp [diedQ] at hs0
        size := by show p.approved.length ≤ p.calls + 1; have := happ0.size; omega
        phasesHeld := fun r0 a hw hs0 => by simp [diedQ] at hs0
        runsOnline := fun e0 he0 => by simp [diedP] at he0 }
      (by intro y0 v hv; cases hv) (Or.inl (by intro rb hb; cases hb))
      (fun e1 he1 => by simp [diedP] at he1) (fun e1 he1 => by simp [diedP] at he1)
      (fun L e he => by simp only [Ledger.step, he])
  | disk => exact reply_disk k N fin out last pq r M hG hk hw64 hpq hR ha hns hfw hstop hwq' hfr he
  | disclosed => exact hS.elim
end Refine.MoulinMajorityFull
