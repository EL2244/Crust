import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyChainWait
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyPackedHelperChain
open Common Refine.MoulinMajorityFull.Send MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → Approvals.D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

theorem kept_helper (rn : RunOf G) (X : Tables) (c p : Bytes) (t : MoulinMajority.Task G) (m : Bytes) (hk : rn.kind = 2)
    (hf : rn.round + 2 ≤ packedPassAt) :
    let r' := (rn.heard X c p).kept t m
    r'.c = rn.c ∧ r'.kind = 2 ∧ r'.round = rn.round + 1 ∧ r'.owner = rn.owner ∧ r'.party = rn.party ∧
      r'.parts = rn.parts ∧ r'.slots = rn.slots ∧ r'.passed = rn.passed := by
  intro r'
  obtain ⟨ho, hc, hpa, hk', hse⟩ := heard_same X rn c p
  obtain ⟨hs, -, hp, hfl⟩ := heard_packed X rn c p
  have hnS : ¬ (rn.heard X c p).Stores := by
    intro hS; have := hS.1; rw [hk', hk] at this; rcases this with e | e <;> exact absurd e (by decide)
  have hnp : ¬ (t.slots ≠ 0 ∧ (rn.heard X c p).kind = 2 ∧ (rn.heard X c p).slots ≠ 0 ∧ ¬ (rn.heard X c p).passed = true ∧
      (rn.heard X c p).round = packedPassAt) := by
    rintro ⟨-, -, -, -, e⟩; rw [hfl] at e; omega
  have e : r' = { (rn.heard X c p) with round := (rn.heard X c p).round + 1 } := by
    show (rn.heard X c p).kept t m = _
    unfold RunOf.kept
    rw [if_neg hnS, if_neg hnp, if_neg (by rw [hk', hk]; simp)]
  rw [e]
  exact ⟨hc, hk'.trans hk, by rw [hfl], ho, hse, hpa, hs, hp⟩

theorem after_k0 (t : MoulinMajority.Task G) : t.afterCommit.slots = 0 := by
  rcases t with ρ | ⟨S, key, ⟨K, _ | k', w⟩⟩ | ⟨S, key, ρ⟩ <;> simp [Task.afterCommit, Task.slots]

theorem kept_helper_task (rn : RunOf G) (X : Tables) (c p : Bytes) (t t' : MoulinMajority.Task G) (m : Bytes) (hk : rn.kind = 2)
    (hf : rn.round + 2 ≤ packedPassAt) : (rn.heard X c p).kept t m = (rn.heard X c p).kept t' m := by
  obtain ⟨-, -, -, hk', -⟩ := heard_same X rn c p
  obtain ⟨-, -, -, hfl⟩ := heard_packed X rn c p
  have hnS : ¬ (rn.heard X c p).Stores := by
    intro hS; have := hS.1; rw [hk', hk] at this; rcases this with e | e <;> exact absurd e (by decide)
  have e (t0 : MoulinMajority.Task G) : (rn.heard X c p).kept t0 m = { (rn.heard X c p) with round := (rn.heard X c p).round + 1 } := by
    unfold RunOf.kept
    rw [if_neg hnS, if_neg (by rintro ⟨-, -, -, -, e⟩; rw [hfl] at e; omega), if_neg (by rw [hk', hk]; simp)]
  rw [e t, e t']

theorem wire_helper (r : RunOf G) (hp : r.passed = false) : r.wire = r.round := by
  unfold RunOf.wire; simp [hp]

theorem chainTied_waits_helper {X : Tables} {pq : QParts B W} {γ : Type} {P : Prg (γ × Here G)} {pp : Paused G γ}
    {R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop} {view : γ → Ending} {dL : Duty G}
    {tL : MoulinMajority.Task G} {rn : RunOf G} {ch : Chain (DutyQ B W)} {rs rs' : List (ℕ × Bytes × Bytes)} {cm pr : Bytes} {n : ℕ}
    {h1 : Host} {m : Option Bytes} {k' : Got → Common.Prog Query Query.Ans (Except Halt (γ × Here G))} {l' : Line}
    {g : Moved G}
    (hR : ∀ t L b, R t L b → ∃ o, t = .Ok o)
    (hmeet : ∀ past h, ShortPast (Line.start past (some h)) →
      Meets X id endKindQ (pq.run X ch.duty (Line.start past (some h))) P (Line.start past (some h)) R)
    (hrisky : ∀ z ∈ pointsAsked X P.run (Line.start ch.tape none), Risky z → ¬ Bad X z)
    (hns : NoSpent P.run) (hsw : ShortWords P.run)
    (hls : rn.ListedAll rs tL) (hsub : ∀ x ∈ rs, x ∈ rs') (htape : ShortPast (Line.start ch.tape none))
    (hview : ViewOf pq X rn R view) (hwr : rn.Writes rs dL tL) (hC : ChainAt X P ch pp)
    (hfp : RoundPlanAll X view dL tL rn pp.prog) (hat : rn.At tL pp.H)
    (hs1 : h1.sound = true) (hF : FineAll X rn.c pp cm pr n h1 g)
    (hA : Agree k (outOf view) tL.attempts h1 (fun s' p' => JoinedH k.K (outOf view) s' rn.c p')
      (fun s' _ _ => ∃ l, s'.1.1.links[rn.c]? = some l ∧ l.isOpen = false) g
      (next X (pp.prog (some (cm, pr, n))) (stepLine h1)))
    (he : next X (pp.prog (some (cm, pr, n))) (stepLine h1) = .wait m k' l')
    (hgood : ∀ z ∈ pointsAsked X (pp.prog (some (cm, pr, n))) (stepLine h1), Risky z → ¬ Bad X z)
    (hshort : 8 * cm.length + 64 ≤ Aeneas.Std.Usize.max ∧ 8 * pr.length + 64 ≤ Aeneas.Std.Usize.max ∧
      n ≤ Aeneas.Std.Usize.max)
    (hhelp : Linking.Helper pp.H.l.task pp.H.l.party)
    (hhf : rn.kind = 2 ∧ rn.slots ≠ 0 ∧ rn.passed = false ∧ rn.round + 2 ≤ packedPassAt)
    (hstay : ∀ l, g.2.1.1.links[rn.c]? = some l → l.isOpen = true → l.task = pp.H.l.task) :
    ChainTied pq k.K X rs' (joined g.2.1) ((rn.heard X cm pr).kept tL (m.getD []))
      { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := none } := by
  have hpass : ¬ (rn.kind = 2 ∧ rn.slots ≠ 0 ∧ ¬ rn.passed = true ∧ rn.round = packedPassAt) := by
    rintro ⟨-, -, -, e⟩; have := hhf.2.2.2; omega
  have hA1 := Agree.planAll hfp hat hs1 hF (fun s' p' hj => JoinedH.link hj) hA hpass hstay
  have hg1 : g.1 = some (m.getD []) := by have := hA; rw [he] at this; exact this.1
  rw [he] at hA1
  obtain ⟨-, p', hk', ⟨hJ, hfp', hat'⟩, -⟩ := hA1
  rw [hg1] at hfp' hat'
  simp only [Option.getD_some] at hfp' hat'
  obtain ⟨m₀, l₀, hw⟩ := hC
  have hl0 : l₀.left = none := by
    have := upto_waits_left X P.run (Line.start ch.tape none); rw [hw] at this; exact this
  have hn := resume_next X pp.prog (some (cm, pr, n)) h1 l₀.left
  rw [hl0, show ({ Line.start [] (some h1) with left := none } : Line) = stepLine h1 from rfl, he] at hn
  obtain ⟨l'', hw', -⟩ := chain_waits X P.run ch.tape m₀ pp.prog l₀ hw (some (cm, pr, n)) h1 m k' _ (by rw [hl0]; exact hn)
  have hpts := chain_points_next X P.run ch.tape m₀ pp.prog l₀ hw (some (cm, pr, n)) h1 m k' _ (by rw [hl0]; exact hn)
  rw [hl0] at hpts
  obtain ⟨hc', hkind', hfl', -, hseat', hpar', hsl', hps'⟩ := kept_helper rn X cm pr tL (m.getD []) hhf.1 hhf.2.2.2
  have hhelp' : Linking.Helper p'.H.l.task p'.H.l.party := by
    rw [hat'.1, hat'.2.1, hseat', ← hat.1, ← hat.2.1]; exact hhelp
  refine ⟨γ, P, p', R, view, dL, tL, hR, hmeet, ⟨m, l'', by rw [← hk']; exact hw'⟩, by rw [hc']; exact Or.inr ⟨hhelp', hJ⟩,
    fun _ => ⟨hkind', by rw [hsl']; exact hhf.2.1, by rw [hps']; exact hhf.2.2.1, by rw [hfl']; have := hhf.2.2.2; omega⟩,
    ?_, hns, hsw, hfp', hat', ?_, (hls.kept X cm pr (m.getD []) hps').mono hsub, ?_, ?_, (hwr.kept X cm pr (m.getD [])).mono hsub⟩
  · intro z hz hrz
    simp only at hz
    rw [hpts] at hz
    rcases List.mem_append.1 hz with hz | hz
    · exact hrisky z hz hrz
    · exact hgood z hz hrz
  · intro hk14; rw [hkind'] at hk14; rcases hk14 with e | e <;> exact absurd e (by decide)
  · intro c' p'' n' hmem
    change Answer.got (some (c', p'', n')) ∈ ch.tape ++ Answer.got (some (cm, pr, n)) :: l'.made at hmem
    rcases List.mem_append.1 hmem with h2 | h2
    · exact htape c' p'' n' h2
    · rcases List.mem_cons.1 h2 with h3 | h3
      · simp only [Answer.got.injEq, Option.some.injEq, Prod.mk.injEq] at h3
        obtain ⟨rfl, rfl, rfl⟩ := h3
        exact hshort
      · exact absurd h3 (next_made_noGot X _ h1 he _)
  · unfold ViewOf at hview ⊢; rw [hpar']; exact hview

theorem reply_wait_helper (_hG : G.Ok) (_hk : k.Ok) (_hw64 : System.Platform.numBits = 64) (_hpq : pq.Sound) (_hR : Reach k M)
    {d : Drawn} {h : Party G} {y : Handle} {cm pr : Bytes} {n : ℕ}
    {f : Fault} {c m0 : ℕ} {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
    {hist : List Point} {u : Fin 3 → Sixty} {q : SignerQ B W} {p : Proc G} {rn : RunOf G}
    (ha : ReplyAt k N fin out last pq r M d h y cm pr n f c m0 w t hist q p rn)
    (_hns : ¬ ((rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind ∧
      (f.taken = true ∨ ¬ f.writes = true ∨ (t.st.put h { p with calls := p.calls + 1 }).Has h rn.storedUnder)))
    {shown : Shown} {s' : St G} {d' : Hosts G} {b' : Lower k last} {pts : List Point}
    (_hfw : Forwarded N fin out k last (Tables.of k r d) t u h y cm pr n f c p rn shown s' d' b' pts)
    (hstop : ¬ Stop (Tables.of k r d) (.ask h (.step y cm pr n) f c) u hist pts)
    {o : ℕ} {ch : Chain (DutyQ B W)} (hwq' : q.party.waiting y.2 = some (o, n, ch))
    {γ : Type} {P : Prg (γ × Here G)} {pp : Paused G γ}
    {R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop}
    {view : γ → Ending} {dL : Duty G} {tL : MoulinMajority.Task G} {ch0 : Chooser} {key : Bytes}
    (hfr : FrameAtH k N fin out last pq (Tables.of k r d) h y cm pr n t u p rn ch (q.party.host.enter ⟨u, f, w.disk h, c⟩) c
      shown s' d' b' pts P pp R view dL tL ch0 key)
    {m : Option Bytes} {k' : Got → Common.Prog Query Query.Ans (Except Halt (γ × Here G))} {l' : Line}
    (he : next (Tables.of k r d) (pp.prog (some (cm, pr, n))) (stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩)) = .wait m k' l') :
    ReplyGoal k N fin out last pq r d h y cm pr n f c m0 w hist u q shown pts (s', d', unfeed b') := by
  have hSt0 : ¬ (rn.heard (Tables.of k r d) cm pr).Stores := by
    intro hS0
    obtain ⟨-, -, -, hk0, -⟩ := heard_same (Tables.of k r d) rn cm pr
    have := hS0.1; rw [hk0, hfr.run.1] at this; rcases this with e | e <;> exact absurd e (by decide)
  have hflt : rn.round + 2 ≤ packedPassAt := by
    have h1 := hfr.run.2.2.2
    by_contra hc
    exact hfr.noWait (by omega) _ _ _ he
  have hS := hfr.settles
  rw [he] at hS
  obtain ⟨h₁, hl1, hs1, hsd1, hfw1, ha1⟩ := hS
  have hQ := hfr.qstep
  rw [he] at hQ
  simp only [hl1, Option.getD_some] at hQ
  obtain ⟨hpt, hcalls, hkg1, hkg2, hfiles⟩ := (ha.ht.procs h).2 q p ha.hwq ha.hp
  have hn' : y.1 = q.number := ha.hlive.2.trans hpt.number.symm
  have hs : q.party.host.sound = true := by
    have h1 := hpt.mem.dead
    cases e : q.party.host.sound with
    | true => rfl
    | false => rw [ha.hlive.1, e] at h1; exact absurd h1 (by decide)
  have hmax : n < Aeneas.Std.Usize.max := hfr.hmax
  have hfit : PartyQ.Fits (D := DutyQ B W) (B := B) (.waiting m)
      { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := none } :=
    reply_fits hfr.short hfr.noSpent hfr.at' hfr.meets1 hfr.good1 hQ
  have hcall := q_wait_call pq (X := Tables.of k r d) y cm pr n ⟨u, f, w.disk h, c⟩ q ha.hqc hn' hs hwq' hmax hQ hfit hs1
  unfold ReplyGoal
  rw [hcall]
  by_cases hSt : (rn.heard (Tables.of k r d) cm pr).Stores
  · exact absurd hSt hSt0
  rw [if_neg hSt] at hfw1 ha1
  obtain ⟨e1, e2⟩ := Prod.mk.inj ha1
  have hf1 : h₁.files = w.disk h := hfw1
  refine ⟨(take_keep_fst w h _ _ _ hf1 (ha.ht.fit h)).trans e1.symm, ?_⟩
  have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup ha.hlk
  obtain ⟨rr, hrr, r1, r2, r3, -⟩ := hpt.runs y.2 o n ch hwq'
  obtain rfl : rr = (y.2, rn) := eq_of_fst_nodup hpt.nodup hrr hmem r1
  simp only at r2 r3
  obtain ⟨τ, hτ, hTO⟩ := hpt.traced (y.2, rn) hmem (by simp [hwq'])
  have hτ' : t.held.traces[rn.c]? = some τ := hτ
  have hclt : rn.c < t.held.traces.length := by
    rcases Nat.lt_or_ge rn.c t.held.traces.length with hl | hl
    · exact hl
    · rw [List.getElem?_eq_none hl] at hτ'; cases hτ'
  set r' := (rn.heard (Tables.of k r d) cm pr).kept tL (m.getD []) with hr'
  obtain ⟨hc', hk', hown', hseat', hparts', -, -⟩ := kept_heard_fields rn (Tables.of k r d) cm pr tL (m.getD [])
  have hfl' : r'.round = rn.round + 1 := (kept_helper rn (Tables.of k r d) cm pr tL (m.getD []) hfr.run.1 hflt).2.2.1
  have hg1 : (replyMove k (Tables.of k r d) ch0 rn cm pr t u p.hedge (upTo 3 c)).1 = some (m.getD []) := by
    have := hfr.agree; rw [he] at this; exact this.1
  have hnotSt : ¬ τ.Stores := by
    rintro ⟨hj, hnn⟩
    apply hSt
    obtain ⟨-, -, h5, hnot5, -, -⟩ := hTO
    by_cases hk5 : rn.kind = 5
    · rw [h5 hk5] at hj; exact absurd hj (by decide)
    obtain ⟨-, hn1, -, hmk, hjn⟩ := hnot5 hk5
    have hk14 : rn.kind = 1 ∨ rn.kind = 4 := hjn.1 hj
    change τ.makes = decide (rn.kind = 1) at hmk
    change τ.n + 1 = rn.wire at hn1
    rw [reply_wire_k14 hk14] at hn1
    have hh := heard_heard (X := Tables.of k r d) (c := cm) (p := pr) hk5
    obtain ⟨hk2, -, hf2, -, -⟩ := hh
    refine ⟨by rw [hk2]; exact hk14, ?_⟩
    rw [hk2, hf2, ← hn1, hnn]
    unfold storesAt
    rcases hk14 with e | e <;> simp [hmk, e]
  obtain ⟨l2, hrp⟩ := hfr.respond
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, hm⟩ := hrp
  simp only [hτ'] at hm
  rw [if_neg (by simp [hTO.1]), if_neg (fun hh => hnotSt hh.1)] at hm
  obtain ⟨htr, q0, y0, l2', hlow, hcase⟩ := hm
  have hdisk : d'.disk = t.held.disk := by
    rcases y0 with _ | mm
    · rw [hg1] at hcase; exact absurd hcase.1 (by simp)
    · obtain ⟨-, -, hdk⟩ := hcase
      rw [hdk, if_neg (fun hh => hnotSt hh.1)]
  have hlen : d'.traces.length = t.held.traces.length := by rw [htr, List.length_set]
  have hother : ∀ c', c' ≠ rn.c → d'.traces[c']? = t.held.traces[c']? := by
    intro c' hne; rw [htr, List.getElem?_set_ne (Ne.symm hne)]
  have hτn : ∃ τ' ∈ d'.traces[rn.c]?, TraceOf τ' r' := by
    refine ⟨_, ?_, by
      rw [hr', ← kept_helper_task rn (Tables.of k r d) cm pr tL.afterCommit tL (m.getD []) hfr.run.1 hflt]
      exact traceOf_kept (Tables.of k r d) hTO cm pr tL.afterCommit (m.getD []) (after_k0 tL)
        ((ha.side.packs h p ha.hp).1 (y.2, rn) (mem_of_lookup ha.hlk)).wire_one⟩
    rw [htr, List.getElem?_set_self hclt]; rfl
  have hA0 : Apart (t.below.hedged p.hedge (upTo 3 c)) := ha.ht.apart
  have hN0 : NamesIn (t.below.hedged p.hedge (upTo 3 c)) := ha.ht.runsIn
  obtain ⟨hA1, hN1, hF1⟩ := wire_framed k (Tables.of k r d) (fun i _ p => ch0 i p) hA0 hN0 (.reply rn.c cm pr)
    ⟨List.ofFn u, 0⟩
  have hbelow : Beside.below (((t.st.put h { p with calls := p.calls + 1, runs := assoc p.runs y.2 r' }), d', unfeed b') :
      Beside k N fin out last) = joined (wireAt k (Tables.of k r d) (fun i _ p => ch0 i p) (.reply rn.c cm pr)
        (t.below.hedged p.hedge (upTo 3 c)).1.1 ((t.below.hedged p.hedge (upTo 3 c)).1.2.2, (t.below.hedged p.hedge (upTo 3 c)).2)
        ⟨List.ofFn u, 0⟩).2.1 := by
    rw [hfr.below]; rfl
  have hFiled := JoinedH.stores k (Tables.of k r d) (fun i _ p => ch0 i p) (d := dL) hfr.joined cm pr n
    (q.party.host.enter ⟨u, f, w.disk h, c⟩) none ⟨List.ofFn u, 0⟩
  rw [show (⟨[], some (q.party.host.enter ⟨u, f, w.disk h, c⟩), [], none, none, false⟩ : Line) =
    stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩) from rfl, he] at hFiled
  have hnor : (Beside.below (((t.st.put h { p with calls := p.calls + 1, runs := assoc p.runs y.2 r' }), d', unfeed b') :
      Beside k N fin out last)).1.2.2.2.stored = t.below.1.2.2.2.stored ∧
      (Beside.below (((t.st.put h { p with calls := p.calls + 1, runs := assoc p.runs y.2 r' }), d', unfeed b') :
      Beside k N fin out last)).1.1.stored = t.below.1.1.stored := by
    rw [hbelow]
    rcases hFiled with ⟨hr1, hr2, -⟩ | ⟨key, share, l, H, -, -, -, -, -, -, -, hw⟩
    · exact ⟨hr1, hr2⟩
    · exfalso
      simp only at hw
      split_ifs at hw with hrf
      · obtain ⟨L, hL⟩ := hw; cases hL
      · obtain ⟨L, hL, hLh⟩ := hw
        simp only [Next.line, Option.mem_def, Option.some.injEq] at hL
        subst hL
        rw [hl1] at hLh
        obtain rfl := Option.some_inj.mp hLh
        have hfe := congrFun hf1.symm (Rust.fix 64 (storedAt (Tables.of k r d) dL key share H).rh)
        simp only [Function.update_self] at hfe
        unfold Host.Refuses at hrf
        simp only [not_or, Bool.not_eq_false] at hrf
        have hlk := hrf.1
        simp only [Host.lacks, Host.enter, Bool.and_eq_true, Option.isNone_iff_eq_none] at hlk
        rw [hlk.1] at hfe
        cases hfe
  obtain ⟨hshare, hstate, hmet, hwl, hwrecs, hbt⟩ := replyMove_frame ha.ht hbelow hnor
  obtain ⟨hlb, hl1', hl2'⟩ := ha.ht.linksOnce
  have hone : ∀ e ∈ p.runs, e.1 ≠ y.2 → rn.c ≠ e.2.c := by
    intro e he' hne hce
    have := (hl1' h p h p ha.hp ha.hp (y.2, rn) hmem e he' hce).2
    exact hne (by rw [← this])
  have hlt : ∀ e ∈ p.runs, e.2.c < (t.below.hedged p.hedge (upTo 3 c)).1.1.links.length := by
    intro e he'
    have h1 := (hlb h p ha.hp).1 e he'
    have hw := ha.ht.wire.links
    show e.2.c < t.wires.links.length
    rw [hw]; exact h1
  have hrdne : ∀ b rd, p.ready.lookup b = some rd → some rn.c ≠ some rd.c := fun b rd hb hce =>
    hl2' h p h p ha.hp ha.hp (y.2, rn) hmem b rd hb (Option.some_inj.mp hce)
  have hhedge : h₁.hedge = q.party.host.hedge := by
    have := next_hedge_gen (Tables.of k r d) (pp.prog (some (cm, pr, n))) q.party.host.hedge
      (stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩)) (fun h0 hh0 => by
        simp only [Option.some.injEq] at hh0; subst hh0; rfl)
    rw [he] at this
    exact this h₁ hl1
  have hgoodS : ∀ z ∈ pointsAsked (Tables.of k r d) (pp.prog (some (cm, pr, n)))
      (stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩)), Risky z → ¬ Bad (Tables.of k r d) z := by
    obtain ⟨m₀, l₀, hw⟩ := hfr.at'
    have hl0 : l₀.left = none := by
      have := upto_waits_left (Tables.of k r d) P.run (Line.start ch.tape none); rw [hw] at this; exact this
    have hp2 := chain_points (Tables.of k r d) P.run ch.tape m₀ pp.prog l₀ hw (some (cm, pr, n))
      (q.party.host.enter ⟨u, f, w.disk h, c⟩)
    rw [hl0] at hp2
    intro z hz hrz
    exact hfr.good1 z (by rw [hp2]; exact List.mem_append_right _ hz) hrz
  have hshort : 8 * cm.length + 64 ≤ Aeneas.Std.Usize.max ∧ 8 * pr.length + 64 ≤ Aeneas.Std.Usize.max ∧
      n ≤ Aeneas.Std.Usize.max := hfr.short1 cm pr n (by simp [Line.start])
  have hstay : ∀ l, (replyMove k (Tables.of k r d) ch0 rn cm pr t u p.hedge (upTo 3 c)).2.1.1.links[rn.c]? = some l →
      l.isOpen = true → l.task = pp.H.l.task := by
    have hA := hfr.agree; rw [he] at hA; exact JoinedH.stay_of hA hfr.fine
  have hCT := chainTied_waits_helper k (pq := pq) (rs' := t.st.committees) hfr.hR hfr.meets hfr.risky hfr.noSpent hfr.short
    hfr.listed (fun x hx => hx) hfr.tape hfr.viewOf hfr.writes hfr.at' hfr.plan hfr.place
    (h1 := q.party.host.enter ⟨u, f, w.disk h, c⟩) hs hfr.fine hfr.agree he hgoodS hshort hfr.helper
    ⟨hfr.run.1, hfr.run.2.1, hfr.run.2.2.1, hflt⟩ hstay
  have hpt'' := procTied_replied (procTied_hedged hpt p.hedge (upTo 3 c)) hmem hwq' hF1 hN0 (by rw [← hbelow]; exact hnor.1)
    hone hlt (hown'.trans r2) hc' hCT (by
      have e1 : r'.wire = n + 1 := by
        rw [wire_helper r' ((kept_helper rn (Tables.of k r d) cm pr tL (m.getD []) hfr.run.1 hflt).2.2.2.2.2.2.2.trans hfr.run.2.2.1),
          hfl', ← wire_helper rn hfr.run.2.2.1, r3]
      exact e1)
    (s' := t.st.put h { p with calls := p.calls + 1, runs := assoc p.runs y.2 r' }) ⟨rfl, rfl, rfl⟩ hs hs1
    (hsd1.trans rfl) hhedge (hf1.trans hfiles.symm) rfl (by have h1 := hpt.rounds (y.2, rn) hmem; have h3 : ((rn.heard (Tables.of k r d) cm pr).kept tL (m.getD [])).round = rn.round + 1 := hfl'; simp only at h1; omega)
    d3 hother hτn
  have hready'' := readyTied_replied hF1 hN0 (readyTied_hedged (ha.ht.ready h q p ha.hwq ha.hp) p.hedge (upTo 3 c))
    (p' := { p with calls := p.calls + 1, runs := assoc p.runs y.2 r' })
    (q' := { q with party := { q.party with host := h₁, waiting := Function.update q.party.waiting y.2 (some (o, n + 1, { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := none })) }, calls := q.calls + 1 })
    rfl rfl rfl (fun b rd hb => hother rd.c (fun hh => hrdne b rd hb (by rw [hh]))) hrdne
  have happ'' := approvedTied_replied (hist' := hist ++ pts) (ha.ht.approvals h q p ha.hwq ha.hp)
    (fun z hz => List.mem_append_left _ hz) d4
    hpt.nodup hwq' hmem (r' := r') (f' := n + 1)
    (c' := { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := none })
    (h₁ := h₁) hk' (fun hk5 => by
      simp only [hr', RunOf.kept, RunOf.heard, if_pos hk5]
      split_ifs with hS5 <;> first | exact ⟨rfl, rfl⟩ | (exfalso; rcases hS5.1 with e | e <;> omega))
  have hgoodH : ∀ z ∈ hist ++ pts, ¬ Bad (Tables.of k r d) z := by
    intro z hz hb
    rcases List.mem_append.1 hz with hz | hz
    · exact ha.ht.good z hz hb
    · exact hstop ⟨rfl, Or.inr (Or.inl ⟨z, hz, hb⟩)⟩
  rw [e2, put_put]
  exact tied_reply (ht' := rfl) (ht := ha.ht) (hh := fun z hz => List.mem_append_left _ hz) (hgood := hgoodH)
    (hq := ha.hwq) (hp := ha.hp) (hf := hf1) (hro := by rfl) (hkg := ⟨by show q.keyGens ≤ m0 + 1; omega,
      by show q.party.keyGens ≤ m0 + 1; omega⟩) (htk := takes_call _ q pq _ _ (ha.ht.takes h q ha.hwq) _ hcall)
    (hbd := by have hb := bounded_call pq _ _ _ q (ha.ht.bounded h q ha.hwq) _ hcall; exact hb) (hstarted := by rfl)
    (hab := by rfl) (hcalls := by rfl) (hnum := by rfl) (happr := fun x hx => hx)
    (hruns := fun e he' => by
      rcases mem_assoc.1 he' with rfl | ⟨he0, hne⟩
      · refine Or.inr ⟨hc', ?_, ?_, fun hk14 => ?_, fun e' he'' hce => ?_⟩
        · rw [hseat']; exact (ha.ht.hosted h p ha.hp).1 (y.2, rn) hmem
        · rw [hseat']; exact (ha.ht.honestParties h p ha.hp).1 (y.2, rn) hmem
        · rw [kept_heard_home]; exact ha.ht.homes h p ha.hp (y.2, rn) hmem (by rw [← hk']; exact hk14)
        · rcases mem_assoc.1 he'' with rfl | ⟨he1, hne1⟩
          · rfl
          · exact absurd hce.symm (hone e' he1 hne1)
      · exact Or.inl he0)
    (hrd := fun b rd hb => hb) (hlc := ⟨(y.2, rn), hmem, rfl⟩) (hmv := by rfl) (hbelow := hbelow)
    (hshare := hshare) (hstate := hstate) (hmet := hmet) (hwl := hwl) (hwrecs := hwrecs) (hbt := hbt)
    (hd := ⟨d1, d2, d3, d4, hdisk, d5, d6, d7⟩) (hlen := hlen) (hother := hother)
    (hpt := by rw [hbelow]; exact hpt'') (hready := by rw [hbelow]; exact hready'') (happ := happ'')
    (hz := fun y v hv => by cases hv) (hzr := Or.inl fun rb hb => by cases hb)
    (hnamed := fun e hem hce hwt => by
      rcases mem_assoc.1 hem with rfl | ⟨he0, hne⟩
      · obtain ⟨l, hl, hSame, -⟩ := hfr.joined0.link
        have hA := hfr.agree
        rw [he] at hA
        obtain ⟨-, p'', -, hJ', -⟩ := hA
        obtain ⟨l'', hl'', -, hop⟩ := hJ'.link
        refine runNamed_kept (X := Tables.of k r d)
          (ha.ht.named h q p ha.hwq ha.hp (y.2, rn) hmem (by simp [hwq'])) cm pr (m.getD []) tL hl ?_ ?_ ?_
        · intro l' hl'
          rw [hbelow] at hl'
          have e3 : l' = l'' := Option.some_inj.mp (hl'.symm.trans hl'')
          subst e3
          rw [hstay l' hl'' hop, hSame.t]
        · intro y0 hy0
          have := hnor.2
          rw [this]; exact hy0
        · intro hs1
          have hs0 : rn.Stores := hs1
          exfalso; apply hSt
          have hk5 : rn.kind ≠ 5 := by rcases hs0.1 with e0 | e0 <;> omega
          obtain ⟨hk2, -, hf2, -, -⟩ := heard_heard (X := Tables.of k r d) (c := cm) (p := pr) hk5
          exact ⟨by rw [hk2]; exact hs0.1, by rw [hk2, hf2]; exact hs0.2⟩
      · exact absurd hce (hone e he0 hne).symm)
    (hwait := fun e he he0 hwt => by
      by_cases e1 : e.1 = y.2
      · rw [e1, hwq']; rfl
      · simpa [Function.update_of_ne e1] using hwt)
    (hx := fun L e he' => by simp only [Ledger.step, he'])
end Refine.MoulinMajorityFull
