import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyChainWait
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyPackedDone
import Refine.MoulinMajorityFull.Proof.JoinPlanAll
import Refine.MoulinMajorityFull.Proof.JoinSignerStay
open Common Refine.MoulinMajorityFull.Send MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → Approvals.D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

theorem heard_keeps_kind (X : Tables) (rn : RunOf G) (cm pr : Bytes) :
    (rn.heard X cm pr).kind = rn.kind ∧ (rn.heard X cm pr).round = rn.round := by
  rw [Send.heard_eq]; exact ⟨rfl, rfl⟩

theorem kept_before_pass (rn : RunOf G) (X : Tables) (cm pr : Bytes) (t t' : MoulinMajority.Task G) (m : Bytes) (hk : rn.kind = 2)
    (hf : rn.round < packedPassAt) : (rn.heard X cm pr).kept t m = (rn.heard X cm pr).kept t' m := by
  obtain ⟨e1, e2⟩ := heard_keeps_kind X rn cm pr
  have h5 : ¬ ((rn.heard X cm pr).kind = 5 ∧ (rn.heard X cm pr).round = 3) := fun x => by have := x.1; omega
  have hp (t : MoulinMajority.Task G) : ¬ (t.slots ≠ 0 ∧ (rn.heard X cm pr).kind = 2 ∧ (rn.heard X cm pr).slots ≠ 0 ∧
      ¬ (rn.heard X cm pr).passed = true ∧ (rn.heard X cm pr).round = packedPassAt) := fun x => by have := x.2.2.2.2; omega
  unfold RunOf.kept
  rw [if_neg (hp t), if_neg (hp t'), if_neg h5, if_neg h5]

theorem kept_at_pass (rn : RunOf G) (X : Tables) (cm pr : Bytes) (t : MoulinMajority.Task G) (m : Bytes) (hk : t.slots ≠ 0)
    (hf : rn.kind = 2 ∧ rn.slots ≠ 0 ∧ rn.passed = false ∧ rn.round = packedPassAt) :
    (rn.heard X cm pr).kept t m = { rn.heard X cm pr with round := packedPassAt, passed := true } := by
  obtain ⟨e1, e2⟩ := heard_keeps_kind X rn cm pr
  obtain ⟨e3, -, e4⟩ := heard_pack X rn cm pr
  exact kept_pass _ t m ⟨hk, e1.trans hf.1, e3 ▸ hf.2.1, by rw [e4, hf.2.2.1]; decide, e2.trans hf.2.2.2⟩

theorem kept_packed_counts (rn : RunOf G) (X : Tables) (cm pr : Bytes) (t : MoulinMajority.Task G) (m : Bytes) (hk : t.slots ≠ 0)
    (hf : rn.kind = 2 ∧ rn.slots ≠ 0 ∧ rn.passed = false ∧ rn.round ≤ packedPassAt) :
    ((rn.heard X cm pr).kept t m).wire = rn.wire + 1 ∧ ((rn.heard X cm pr).kept t m).round ≤ rn.round + 1 := by
  rcases Nat.lt_or_eq_of_le hf.2.2.2 with hlt | h18
  · rw [kept_before_pass rn X cm pr t (.keygen 0) m hf.1 hlt]
    exact ⟨kept_heard_wire rn X cm pr (.keygen 0) m rfl, (kept_heard rn X cm pr (.keygen 0) m rfl).2.2.1.le⟩
  · rw [kept_at_pass rn X cm pr t m hk ⟨hf.1, hf.2.1, hf.2.2.1, h18⟩]
    have e1 := (heard_keeps_kind X rn cm pr).1.trans hf.1
    refine ⟨?_, by show packedPassAt ≤ _; omega⟩
    unfold RunOf.wire
    rw [if_pos ⟨e1, rfl⟩, if_neg (fun x => by rw [hf.2.2.1] at x; exact absurd x.2 (by decide)), h18]

theorem chainTied_waits_signer {X : Tables} {pq : QParts B W} {γ : Type} {P : Prg (γ × Here G)} {pp : Paused G γ}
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
    (hA : Agree k (outOf view) tL.attempts h1 (fun s' p' => Joined k.K view dL s' rn.c p') (ReadyAt view rn.c) g
      (next X (pp.prog (some (cm, pr, n))) (stepLine h1)))
    (he : next X (pp.prog (some (cm, pr, n))) (stepLine h1) = .wait m k' l')
    (hgood : ∀ z ∈ pointsAsked X (pp.prog (some (cm, pr, n))) (stepLine h1), Risky z → ¬ Bad X z)
    (hshort : 8 * cm.length + 64 ≤ Aeneas.Std.Usize.max ∧ 8 * pr.length + 64 ≤ Aeneas.Std.Usize.max ∧
      n ≤ Aeneas.Std.Usize.max)
    (hkeep : rn.party ∈ tL.signers)
    (hhf : rn.kind = 2 ∧ rn.slots ≠ 0 ∧ rn.passed = false ∧ rn.round < packedPassAt)
    (hstay : ∀ l, g.2.1.1.links[rn.c]? = some l → l.isOpen = true → l.task = pp.H.l.task) :
    ChainTied pq k.K X rs' (joined g.2.1) ((rn.heard X cm pr).kept tL (m.getD []))
      { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := none } := by
  have hpass : ¬ (rn.kind = 2 ∧ rn.slots ≠ 0 ∧ ¬ rn.passed = true ∧ rn.round = packedPassAt) := by
    rintro ⟨-, -, -, e⟩; have := hhf.2.2.2; omega
  have hA1 := Agree.planAll hfp hat hs1 hF (fun s' p' hj => Joined.link hj) hA hpass hstay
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
  obtain ⟨hc', hkind', -, hseat', hpar', -, -⟩ := kept_heard_fields rn X cm pr tL (m.getD [])
  have hps' : ((rn.heard X cm pr).kept tL (m.getD [])).passed = rn.passed := by
    rw [kept_before_pass rn X cm pr tL (.keygen 0) (m.getD []) hhf.1 hhf.2.2.2]
    unfold RunOf.kept
    split_ifs with h1 h2
    all_goals first | exact (heard_pack X rn cm pr).2.2 | exact absurd rfl h2.1
  have hnh : ¬ Linking.Helper p'.H.l.task p'.H.l.party := by
    rw [hat'.1, hat'.2.1, hseat']
    exact fun hh => (Finset.mem_sdiff.1 hh).2 hkeep
  refine ⟨γ, P, p', R, view, dL, tL, hR, hmeet, ⟨m, l'', by rw [← hk']; exact hw'⟩,
    JoinedAny.of_joined hnh (by rw [hc']; exact hJ), fun hh => absurd hh hnh,
    ?_, hns, hsw, hfp', hat', ?_, (hls.kept X cm pr (m.getD []) hps').mono hsub, ?_, ?_, (hwr.kept X cm pr (m.getD [])).mono hsub⟩
  · intro z hz hrz
    simp only at hz
    rw [hpts] at hz
    rcases List.mem_append.1 hz with hz | hz
    · exact hrisky z hz hrz
    · exact hgood z hz hrz
  · intro hk14; rw [hkind', hhf.1] at hk14; rcases hk14 with e | e <;> exact absurd e (by decide)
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

theorem chainTied_waits_pass {X : Tables} {pq : QParts B W} {γ : Type} {P : Prg (γ × Here G)} {pp : Paused G γ}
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
    (hview : ViewOf pq X rn R view) (hC : ChainAt X P ch pp)
    (hfp : RoundPlanAll X view dL tL rn pp.prog) (hat : rn.At tL pp.H)
    (hs1 : h1.sound = true) (hF : FineAll X rn.c pp cm pr n h1 g)
    (hA : Agree k (outOf view) tL.attempts h1 (fun s' p' => Joined k.K view dL s' rn.c p') (ReadyAt view rn.c) g
      (next X (pp.prog (some (cm, pr, n))) (stepLine h1)))
    (he : next X (pp.prog (some (cm, pr, n))) (stepLine h1) = .wait m k' l')
    (hgood : ∀ z ∈ pointsAsked X (pp.prog (some (cm, pr, n))) (stepLine h1), Risky z → ¬ Bad X z)
    (hshort : 8 * cm.length + 64 ≤ Aeneas.Std.Usize.max ∧ 8 * pr.length + 64 ≤ Aeneas.Std.Usize.max ∧
      n ≤ Aeneas.Std.Usize.max)
    (hkeep : rn.party ∈ tL.signers)
    (hhf : rn.kind = 2 ∧ rn.slots ≠ 0 ∧ rn.passed = false ∧ rn.round = packedPassAt)
    (hgo : ∀ l, g.2.1.1.links[rn.c]? = some l → l.isOpen = true → l.task.slots = 0) :
    ChainTied pq k.K X rs' (joined g.2.1) ((rn.heard X cm pr).kept tL (m.getD []))
      { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := none } := by
  have hkL : tL.slots ≠ 0 := RunOf.listedAll_k hls hhf.1 hhf.2.2.1 hhf.2.1
  have hpass : rn.kind = 2 ∧ rn.slots ≠ 0 ∧ ¬ rn.passed = true ∧ rn.round = packedPassAt :=
    ⟨hhf.1, hhf.2.1, by rw [hhf.2.2.1]; decide, hhf.2.2.2⟩
  have hA0 : Agree k (outOf view) tL.attempts h1 (fun s' p' => Joined k.K view dL s' rn.c p' ∧ p'.H.l.task.slots = 0) (ReadyAt view rn.c) g
      (next X (pp.prog (some (cm, pr, n))) (stepLine h1)) := by
    have hB := hA
    rw [he] at hB ⊢
    obtain ⟨a, p', e, b, c'⟩ := hB
    obtain ⟨l, hl, same, o⟩ := b.link
    exact ⟨a, p', e, ⟨b, same.t ▸ hgo l hl o⟩, c'⟩
  have hA1 := plan_next_packed hfp hat hs1 hF
    (fun s' p' hj => let ⟨l, hl, same, o⟩ := Joined.link hj.1; ⟨l, hl, same, o, hj.2⟩) hA0 hkL hpass
  dsimp only at hA1
  have hg1 : g.1 = some (m.getD []) := by have := hA; rw [he] at this; exact this.1
  rw [he] at hA1
  obtain ⟨-, p', hk', ⟨⟨hJ, -⟩, hfp', hat'⟩, -⟩ := hA1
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
  obtain ⟨hc', hkind', -, hseat', hpar', -, -⟩ := kept_heard_fields rn X cm pr tL (m.getD [])
  have hkp := kept_at_pass rn X cm pr tL (m.getD []) hkL hhf
  obtain ⟨hfp'', -, hls'⟩ := after_pass_tie hls hhf.1 hhf.2.2.1 hhf.2.1 hfp' hat' (by rw [hkp]) (by rw [hseat']; exact hkeep)
    (hkind'.trans hhf.1) hpar' (kept_heard_slots rn X cm pr tL (m.getD [])) (kept_heard_w rn X cm pr tL (m.getD []))
  have hnh : ¬ Linking.Helper p'.H.l.task p'.H.l.party := by
    rw [hat'.1]; exact not_helper_k0 (Task.after_k_zero tL hkL)
  refine ⟨γ, P, p', R, view, dL, tL.afterCommit, hR, hmeet, ⟨m, l'', by rw [← hk']; exact hw'⟩,
    JoinedAny.of_joined hnh (by rw [hc']; exact hJ), fun hh => absurd hh hnh,
    ?_, hns, hsw, hfp'', hat', ?_, hls'.mono hsub, ?_, ?_,
    fun hk14 => by rw [hkind', hhf.1] at hk14; rcases hk14 with e | e <;> exact absurd e (by decide)⟩
  · intro z hz hrz
    simp only at hz
    rw [hpts] at hz
    rcases List.mem_append.1 hz with hz | hz
    · exact hrisky z hz hrz
    · exact hgood z hz hrz
  · intro hk14; rw [hkind', hhf.1] at hk14; rcases hk14 with e | e <;> exact absurd e (by decide)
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

theorem reply_wait_packed (hG : G.Ok) (hk : k.Ok) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M)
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
    {m : Option Bytes} {k' : Got → Common.Prog Query Query.Ans (Except Halt (γ × Here G))} {l' : Line}
    (he : next (Tables.of k r d) (pp.prog (some (cm, pr, n))) (stepLine (q.party.host.enter ⟨u, f, w.disk h, c⟩)) = .wait m k' l')
    (hpk : rn.kind = 2 ∧ rn.slots ≠ 0 ∧ rn.passed = false ∧ rn.round ≤ packedPassAt) :
    ReplyGoal k N fin out last pq r d h y cm pr n f c m0 w hist u q shown pts (s', d', unfeed b') := by
  have hSt0 : ¬ (rn.heard (Tables.of k r d) cm pr).Stores := by
    intro hS; have := hS.1; rw [(heard_keeps_kind (Tables.of k r d) rn cm pr).1, hpk.1] at this
    rcases this with e | e <;> exact absurd e (by decide)
  have hkL : tL.slots ≠ 0 := RunOf.listedAll_k hfr.listed hpk.1 hpk.2.2.1 hpk.2.1
  obtain ⟨hwire0, hfl'⟩ := kept_packed_counts rn (Tables.of k r d) cm pr tL (m.getD []) hkL hpk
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
  have hg1 : (replyMove k (Tables.of k r d) ch0 rn cm pr t u p.hedge (upTo 3 c)).1 = some (m.getD []) := by
    have := hfr.agree; rw [he] at this; exact this.1
  have hnotSt : ¬ τ.Stores := by
    rintro ⟨hj, -⟩
    have hk14 := (hTO.2.2.2.1 (by show rn.kind ≠ 5; rw [hpk.1]; decide)).2.2.2.2.1 hj
    change rn.kind = 1 ∨ rn.kind = 4 at hk14
    rw [hpk.1] at hk14
    rcases hk14 with e | e <;> exact absurd e (by decide)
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
    have hTK := traceOf_kept_wire (Tables.of k r d) hTO cm pr tL (m.getD []) hwire0
      ((ha.side.packs h p ha.hp).1 (y.2, rn) (mem_of_lookup ha.hlk)).wire_one
    refine ⟨_, ?_, hTK⟩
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
  have hFiled := Joined.stores k (Tables.of k r d) (fun i _ p => ch0 i p) hfr.joined ha.ht.coreBare cm pr n
    (q.party.host.enter ⟨u, f, w.disk h, c⟩) ⟨List.ofFn u, 0⟩ none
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
        simp only [stepLine, Line.start, Option.some.injEq] at hh0; subst hh0; rfl)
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
  have hhost : k.host rn.party = h := (ha.ht.hosted h p ha.hp).1 (y.2, rn) hmem
  have hH : HostIs k (q.party.host.enter ⟨u, f, w.disk h, c⟩) pp.H.l.party
      ((t.below.hedged p.hedge (upTo 3 c)).1.2.2, (t.below.hedged p.hedge (upTo 3 c)).2) ⟨List.ofFn u, 0⟩ := by
    refine hostIs_at_reply k q u f (w.disk h) c pp.H.l.party _ _ _ ?_ ?_
    · rw [hfr.place.2.1, hhost]; exact hpt.seeded.1
    · show (p.hedge, upTo 3 c) = (q.party.host.hedge, upTo 3 c); rw [hpt.seeded.2]
  have hcount := (hfr.place.2.2 (by rw [hpk.1]; decide)).2
  have hCT : ChainTied pq k.K (Tables.of k r d) t.st.committees
      (joined (replyMove k (Tables.of k r d) ch0 rn cm pr t u p.hedge (upTo 3 c)).2.1) ((rn.heard (Tables.of k r d) cm pr).kept tL (m.getD []))
      { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := none } := by
    rcases Nat.lt_or_eq_of_le hpk.2.2.2 with hlt18 | h18
    · exact chainTied_waits_signer k (pq := pq) (rs' := t.st.committees) hfr.hR hfr.meets hfr.risky hfr.noSpent hfr.short
        hfr.listed (fun x hx => hx) hfr.tape hfr.viewOf hfr.writes hfr.at' hfr.plan hfr.place
        (h1 := q.party.host.enter ⟨u, f, w.disk h, c⟩) hs hfr.fine hfr.agree he hgoodS hshort (hfr.keeps hkL)
        ⟨hpk.1, hpk.2.1, hpk.2.2.1, hlt18⟩
        (Joined.stay k (Tables.of k r d) (fun i _ p => ch0 i p) ⟨rfl⟩ hfr.joined cm pr _ _ hH (hfr.place.1 ▸ hkL)
          (by simp only [packedPassAt] at hlt18; omega))
    · exact chainTied_waits_pass k (pq := pq) (rs' := t.st.committees) hfr.hR hfr.meets hfr.risky hfr.noSpent hfr.short
        hfr.listed (fun x hx => hx) hfr.tape hfr.viewOf hfr.at' hfr.plan hfr.place
        (h1 := q.party.host.enter ⟨u, f, w.disk h, c⟩) hs hfr.fine hfr.agree he hgoodS hshort (hfr.keeps hkL)
        ⟨hpk.1, hpk.2.1, hpk.2.2.1, h18⟩
        (Joined.passes k (Tables.of k r d) (fun i _ p => ch0 i p) ⟨rfl⟩ hfr.joined ha.ht.coreBare cm pr n _ ⟨List.ofFn u, 0⟩ hH
          List.length_ofFn
          ha.hpass.2 (hfr.place.1 ▸ hkL) (by rw [hfr.place.1, hfr.place.2.1]; exact hfr.keeps hkL)
          (by simp only [packedPassAt] at h18; omega) he)
  have hwire : r'.wire = n + 1 := by rw [← r3]; exact hwire0
  have hpt'' := procTied_replied (procTied_hedged hpt p.hedge (upTo 3 c)) hmem hwq' hF1 hN0 (by rw [← hbelow]; exact hnor.1)
    hone hlt (hown'.trans r2) hc' hCT hwire
    (s' := t.st.put h { p with calls := p.calls + 1, runs := assoc p.runs y.2 r' }) ⟨rfl, rfl, rfl⟩ hs hs1
    (hsd1.trans rfl) hhedge (hf1.trans hfiles.symm) rfl (Nat.le_trans hfl' (Nat.succ_le_succ (hpt.rounds (y.2, rn) hmem)))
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
      · have hk2 : r'.kind = 2 := hk'.trans hpk.1
        exact ⟨fun x => absurd (hk2.symm.trans x) (by decide), fun x => absurd (hk2.symm.trans x) (by decide),
          fun x => x.1.elim (fun z => absurd (hk2.symm.trans z) (by decide)) fun z => absurd (hk2.symm.trans z) (by decide)⟩
      · exact absurd hce (hone e he0 hne).symm)
    (hwait := fun e he he0 hwt => by
      by_cases e1 : e.1 = y.2
      · rw [e1, hwq']; rfl
      · simpa [Function.update_of_ne e1] using hwt)
    (hx := fun L e he' => by simp only [Ledger.step, he'])
end Refine.MoulinMajorityFull
