import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyEnds
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyPackedHelper
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyPackedHelperFrame
import Refine.MoulinMajorityFull.Proof.JoinHelperStay
import Refine.MoulinMajorityFull.Proof.JoinLinkedHelperSettle
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

theorem keyed_packed (r : RunOf G) (cm pr : Bytes) : (r.keyed cm pr).slots = r.slots ∧ (r.keyed cm pr).w = r.w ∧
    (r.keyed cm pr).passed = r.passed ∧ (r.keyed cm pr).round = r.round := by
  unfold RunOf.keyed; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem heard_packed (X : Tables) (rn : RunOf G) (cm pr : Bytes) : (rn.heard X cm pr).slots = rn.slots ∧
    (rn.heard X cm pr).w = rn.w ∧ (rn.heard X cm pr).passed = rn.passed ∧ (rn.heard X cm pr).round = rn.round := by
  unfold RunOf.heard
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl⟩
  all_goals exact keyed_packed _ _ _
theorem signers_key (S : Finset (Party G)) (key key' : KeyInfo) (K : Size) :
    (Task.batch S key K).signers = (Task.batch S key' K).signers := by
  rcases K with ⟨K, _ | sl, w⟩ <;> rfl

theorem chain_frame_helper (_hG : G.Ok) (_hk : k.Ok) (hw64 : System.Platform.numBits = 64) (_hpq : pq.Sound) (_hR : Reach k M)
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
    {view : γ → Ending} {dL : Duty G} {tL : MoulinMajority.Task G}
    (hR' : ∀ t L b, R t L b → ∃ o, t = .Ok o)
    (hmeet : ∀ past h, ShortPast (Line.start past (some h)) →
      Meets (Tables.of k r d) id endKindQ (pq.run (Tables.of k r d) ch.duty (Line.start past (some h))) P (Line.start past (some h)) R)
    (hC : ChainAt (Tables.of k r d) P ch pp) (hJ : JoinedH k.K (outOf view) t.below rn.c pp)
    (hhelp : Linking.Helper pp.H.l.task pp.H.l.party)
    (hrisky : ∀ z ∈ pointsAsked (Tables.of k r d) P.run (Line.start ch.tape none), Risky z → ¬ Bad (Tables.of k r d) z)
    (hnsp : NoSpent P.run) (hsw : ShortWords P.run) (hfp : RoundPlanAll (Tables.of k r d) view dL tL rn pp.prog)
    (hat : rn.At tL pp.H) (hls : rn.ListedAll t.st.committees tL) (htape : ShortPast (Line.start ch.tape none))
    (hview : ViewOf pq (Tables.of k r d) rn R view) (hwrites : rn.Writes t.st.committees dL tL)
    (hhf : rn.kind = 2 ∧ rn.slots ≠ 0 ∧ rn.passed = false ∧ rn.round + 1 ≤ packedPassAt) :
    ∃ (ch0 : Chooser) (key : Bytes),
      FrameAtH k N fin out last pq (Tables.of k r d) h y cm pr n t u p rn ch (q.party.host.enter ⟨u, f, w.disk h, c⟩) c
        shown s' d' b' pts P pp R view dL tL ch0 key := by
  obtain ⟨τ, hτ, hTO, ch0, hch0, y0, q0, pts2, l2, q', hby, hafter, hpts, ⟨q1, hl2⟩, hrp⟩ :=
    chain_below k N fin out last pq r M ha hns hfw hwq'
  have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup ha.hlk
  obtain ⟨hpt, hcalls, hkg1, hkg2, hfiles⟩ := (ha.ht.procs h).2 q p ha.hwq ha.hp
  have hwire := lowerBy_wireAt' k last (Tables.of k r d) ch0 (.reply rn.c cm pr) ((feedBelow t u).hedged p.hedge (upTo 3 c)) 0
  rw [hby] at hwire
  obtain ⟨hy0, hb'⟩ := hwire
  simp only at hy0 hb'
  have hpp := lowerBy_pts k last (Tables.of k r d) ch0 (.reply rn.c cm pr) ((feedBelow t u).hedged p.hedge (upTo 3 c)) 0
  rw [hby] at hpp
  simp only at hpp
  refine ⟨ch0,
    (if (rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind then
      keyAtX (Tables.of k r d) ((rn.digestAt (Tables.of k r d) cm).keyed cm pr).rho
        ((rn.digestAt (Tables.of k r d) cm).keyed cm pr).t else []), ?_⟩
  have hJh : JoinedH k.K (outOf view) (t.below.hedged p.hedge (upTo 3 c)) rn.c pp := joinedH_hedged hJ p.hedge (upTo 3 c)
  have hX : Fits k (Tables.of k r d) := ⟨rfl⟩
  have h0 : CoreBare (t.below.hedged p.hedge (upTo 3 c)) := ha.ht.coreBare
  have hseat : pp.H.l.party = rn.party := hat.2.1
  have hhost : k.host rn.party = h := (ha.ht.hosted h p ha.hp).1 (y.2, rn) hmem
  have hH : HostIs k (q.party.host.enter ⟨u, f, w.disk h, c⟩) pp.H.l.party
      ((t.below.hedged p.hedge (upTo 3 c)).1.2.2, (t.below.hedged p.hedge (upTo 3 c)).2) ⟨List.ofFn u, 0⟩ := by
    refine hostIs_at_reply k q u f (w.disk h) c pp.H.l.party _ _ _ ?_ ?_
    · rw [hseat, hhost]; exact hpt.seeded.1
    · show (p.hedge, upTo 3 c) = (q.party.host.hedge, upTo 3 c); rw [hpt.seeded.2]
  have hfeed : (List.ofFn u).length = 3 := by simp
  have hcl : (q.party.host.enter ⟨u, f, w.disk h, c⟩).calls + 4 < 2 ^ 64 := ha.hpass.2
  have htt : pp.H.l.task = tL := hat.1
  have hbad : ∀ z ∈ pts, ¬ Bad (Tables.of k r d) z := fun z hz hb => hstop ⟨rfl, Or.inr (Or.inl ⟨z, hz, hb⟩)⟩
  have hshort1 : ShortPast (Line.start (ch.tape ++ [.got (some (cm, pr, n))]) (some (q.party.host.enter ⟨u, f, w.disk h, c⟩))) := by
    intro c' p' n' hm'
    rcases List.mem_append.1 hm' with hm' | hm'
    · exact htape c' p' n' hm'
    · simp only [List.mem_singleton, Answer.got.injEq, Option.some.injEq, Prod.mk.injEq] at hm'
      obtain ⟨rfl, rfl, rfl⟩ := hm'
      have hs := ha.hwpass.2.1
      have hn := ha.hwpass.2.2.1
      simp only [Public.strings, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
      simp only [Public.nums, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hn
      have hmax : Aeneas.Std.Usize.max = 2 ^ 64 - 1 := by
        simp [Aeneas.Std.Usize.max, Aeneas.Std.UScalarTy.numBits, Aeneas.Std.Usize.numBits, hw64]
      rw [hmax]
      refine ⟨by omega, by omega, by omega⟩
  have hgood1 : ∀ z ∈ pointsAsked (Tables.of k r d) P.run (Line.start (ch.tape ++ [.got (some (cm, pr, n))])
      (some (q.party.host.enter ⟨u, f, w.disk h, c⟩))), Risky z → ¬ Bad (Tables.of k r d) z := by
    obtain ⟨m, l₀, hw⟩ := hC
    have hl0 : l₀.left = none := by
      have := upto_waits_left (Tables.of k r d) P.run (Line.start ch.tape none); rw [hw] at this; exact this
    rw [chain_points (Tables.of k r d) P.run ch.tape m pp.prog l₀ hw (some (cm, pr, n)) (q.party.host.enter ⟨u, f, w.disk h, c⟩), hl0]
    intro z hz hr
    rcases List.mem_append.1 hz with hz | hz
    · exact hrisky z hz hr
    · apply hbad z
      have hin := JoinedH.points k (Tables.of k r d) (fun i _ p => ch0 i p) hX hJh cm pr n
        (q.party.host.enter ⟨u, f, w.disk h, c⟩) none ⟨List.ofFn u, 0⟩ hH hfeed z hz hr
      rw [hpts, hl2, hpp]
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inr hin))

  have hFA := JoinedH.fineAll k (Tables.of k r d) (fun i _ p => ch0 i p) hX hJh h0 cm pr n
    (q.party.host.enter ⟨u, f, w.disk h, c⟩) ⟨List.ofFn u, 0⟩ hH hfeed hcl
  refine {
    hR := hR'
    meets := hmeet
    risky := hrisky
    noSpent := hnsp
    short := hsw
    listed := hls
    tape := htape
    joined0 := hJ
    helper := hhelp
    run := hhf
    noWait := JoinedH.no_wait_end (fun i _ p => ch0 i p) hX hJh hhelp h0 cm pr n (q.party.host.enter ⟨u, f, w.disk h, c⟩)
      ⟨List.ofFn u, 0⟩ hH hfeed hcl hat (by rw [hhf.1]; decide)
    viewOf := hview
    writes := hwrites
    hmax := by
      have h1 := hpt.rounds (y.2, rn) hmem
      have h2 : w.calls h < 2 ^ 39 := ha.hwpass.2.2.2.2.1
      rw [hcalls] at h2
      have h3 : rn.wire = n := ha.hfl
      have h3' := reply_wire_le rn
      have hmax : Aeneas.Std.Usize.max = 2 ^ 64 - 1 := by
        simp [Aeneas.Std.Usize.max, Aeneas.Std.UScalarTy.numBits, Aeneas.Std.Usize.numBits, hw64]
      simp only at h1
      rw [hmax]; omega
    short1 := hshort1
    meets1 := hmeet _ _ hshort1
    good1 := hgood1
    at' := hC
    joined := hJh
    plan := hfp
    place := hat
    below := hb'
    points := ⟨q0, q1 ++ q', by rw [hpts, hl2, hpp]; simp⟩
    respond := ⟨l2, hy0 ▸ hrp⟩
    settles := ?_
    agree := ?_
    fine := hFA
    pointsIn := ?_
    qstep := ?_ }
  ·
    have hsound : q.party.host.sound = true := by
      have h1 := hpt.mem.dead
      cases e : q.party.host.sound with
      | true => rfl
      | false => rw [ha.hlive.1, e] at h1; exact absurd h1 (by decide)
    have hEnt : EnteredAt f rn (q.party.host.enter ⟨u, f, w.disk h, c⟩) := by
      refine ⟨hsound, ?_, rfl, ?_, ?_⟩
      · cases hf : f.fails <;> simp [Host.enter, hf]
      · intro hW
        have hu : ¬ (∃ i, u i = 0) := fun hz => hstop ⟨rfl, Or.inl hz⟩
        push Not at hu
        have h0' := hu 0
        by_contra hall
        push Not at hall
        exact h0' (funext fun j => by simpa [Host.enter, Box.tape] using hall j)
      · intro hS
        exfalso
        rcases hS.1 with e | e <;> rw [hhf.1] at e <;> exact absurd e (by decide)
    have hAll : ∀ h' : Host, h'.seed = (q.party.host.enter ⟨u, f, w.disk h, c⟩).seed →
        h'.hedge = (q.party.host.enter ⟨u, f, w.disk h, c⟩).hedge →
        h'.calls = (q.party.host.enter ⟨u, f, w.disk h, c⟩).calls → h'.tape = (q.party.host.enter ⟨u, f, w.disk h, c⟩).tape →
        Agree k (outOf view) tL.attempts h' (fun s' p' => JoinedH k.K (outOf view) s' rn.c p')
          (fun s' _ _ => ∃ l, s'.1.1.links[rn.c]? = some l ∧ l.isOpen = false)
          (replyMove k (Tables.of k r d) ch0 rn cm pr t u p.hedge (upTo 3 c))
          (next (Tables.of k r d) (pp.prog (some (cm, pr, n))) (stepLine h')) := by
      intro h' e1 e2 e3 e4
      have hH' : HostIs k h' pp.H.l.party ((t.below.hedged p.hedge (upTo 3 c)).1.2.2, (t.below.hedged p.hedge (upTo 3 c)).2) ⟨List.ofFn u, 0⟩ :=
        ⟨e1.trans hH.seed, by rw [e2, e3]; exact hH.hedge, fun m hm => by rw [e4]; exact hH.reads m hm⟩
      have hA := JoinedH.reply k (Tables.of k r d) (fun i _ p => ch0 i p) hX hJh hhelp h0 cm pr n h' none ⟨List.ofFn u, 0⟩
        hH' hfeed (by rw [e3]; exact hcl)
      rw [htt] at hA
      exact hA
    have hRd : rn.Reads (t.st.put h { p with calls := p.calls + 1 }) tL :=
      hls.reads (fun x hx x' hx' e => ha.ht.committees.inj x hx x' hx' e)
    have htOk : tL.Ok := by
      obtain ⟨rest, ⟨l, e, a, kf, lock, hl, hS, -, -, -, -, -, -, -, -, -, hOk, -⟩, -, -⟩ := hJ
      rw [← htt, ← hS.t]; exact hOk
    have hhk : Linking.Helper tL rn.party := by rw [← htt, ← hseat]; exact hhelp
    have hkk : tL.slots ≠ 0 := Linking.Helper.packed hhk
    have hnk : rn.party ∉ tL.signers := (Finset.mem_sdiff.1 hhk).2
    obtain ⟨hs1, hw1, hp1, hf1⟩ := heard_packed (Tables.of k r d) rn cm pr
    obtain ⟨-, -, hparts1, hk1, hseat1⟩ := heard_same (Tables.of k r d) rn cm pr
    have hpass : ¬ (rn.kind = 2 ∧ rn.slots ≠ 0 ∧ ¬ rn.passed ∧ rn.round = packedPassAt) := by
      rintro ⟨-, -, -, e⟩; have := hhf.2.2.2; omega
    have hhelp' : rn.kind = 2 ∧ rn.slots ≠ 0 ∧ rn.passed = false ∧ tL.slots ≠ 0 ∧ rn.party ∉ tL.signers :=
      ⟨hhf.1, hhf.2.1, hhf.2.2.1, hkk, hnk⟩
    have hend : rn.round + 1 = packedPassAt → ∀ o : Option Bytes,
        (t.st.put h { p with calls := p.calls + 1 }).after h { p with calls := p.calls + 1 } f y.2
          (rn.heard (Tables.of k r d) cm pr) (if (rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind then
            keyAtX (Tables.of k r d) ((rn.digestAt (Tables.of k r d) cm).keyed cm pr).rho
              ((rn.digestAt (Tables.of k r d) cm).keyed cm pr).t else []) cm pr o =
        (.sent (leaving (o.getD [])), (t.st.put h { p with calls := p.calls + 1 }).put h
          ({ p with calls := p.calls + 1 }.dropOwner rn.owner)) := by
      intro hfe o
      have hnk' : ¬ ∃ t' ∈ (rn.heard (Tables.of k r d) cm pr).task (t.st.put h { p with calls := p.calls + 1 }),
          (rn.heard (Tables.of k r d) cm pr).party ∈ t'.signers := by
        rintro ⟨t', ht', hmem'⟩
        obtain ⟨S, key', K, e, htk⟩ := hRd (Or.inl hhf.1)
        have htask : (rn.heard (Tables.of k r d) cm pr).task (t.st.put h { p with calls := p.calls + 1 }) =
            rn.task (t.st.put h { p with calls := p.calls + 1 }) := by
          simp only [RunOf.task, hparts1, hs1, hw1, hp1]
        rw [htask, htk] at ht'
        obtain rfl := Option.some_inj.mp ht'
        rw [hseat1, ← signers_key S key' _ K, ← e] at hmem'
        exact hnk hmem'
      have hx := after_helper_end (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 } f y.2
        (rn.heard (Tables.of k r d) cm pr) (if (rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind then
            keyAtX (Tables.of k r d) ((rn.digestAt (Tables.of k r d) cm).keyed cm pr).rho
              ((rn.digestAt (Tables.of k r d) cm).keyed cm pr).t else []) cm pr
        (by rw [hk1]; exact hhf.1) (by rw [hs1]; exact hhf.2.1)
        (by rw [hp1]; exact hhf.2.2.1) (by rw [hf1]; exact hfe) hnk' o
      rw [(heard_same (Tables.of k r d) rn cm pr).1] at hx
      exact hx
    have hS := JoinedH.settles (k := k) htOk hfp hat hEnt hFA (fun _ => rfl) hAll
      (t.st.put h { p with calls := p.calls + 1 }) hRd h { p with calls := p.calls + 1 } y.2
      (if (rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind then
        keyAtX (Tables.of k r d) ((rn.digestAt (Tables.of k r d) cm).keyed cm pr).rho
          ((rn.digestAt (Tables.of k r d) cm).keyed cm pr).t else []) hpass hhelp' hend
      (JoinedH.no_wait_end (fun i _ p => ch0 i p) hX hJh hhelp h0 cm pr n (q.party.host.enter ⟨u, f, w.disk h, c⟩)
        ⟨List.ofFn u, 0⟩ hH hfeed hcl hat (by rw [hhf.1]; decide))
    rw [hafter, relay_heard, hy0]
    exact hS
  ·
    have hA := JoinedH.reply k (Tables.of k r d) (fun i _ p => ch0 i p) hX hJh hhelp h0 cm pr n
      (q.party.host.enter ⟨u, f, w.disk h, c⟩) none ⟨List.ofFn u, 0⟩ hH hfeed hcl
    rw [htt] at hA
    exact hA
  · exact JoinedH.points k (Tables.of k r d) (fun i _ p => ch0 i p) hX hJh cm pr n
      (q.party.host.enter ⟨u, f, w.disk h, c⟩) none ⟨List.ofFn u, 0⟩ hH hfeed
  · exact chain_next_step (Tables.of k r d) (pq.run (Tables.of k r d)) endKindQ P R endKindQ_err hR' hnsp ch pp hC
      (some (cm, pr, n)) (q.party.host.enter ⟨u, f, w.disk h, c⟩) (hmeet _ _ hshort1) hgood1

end Refine.MoulinMajorityFull
