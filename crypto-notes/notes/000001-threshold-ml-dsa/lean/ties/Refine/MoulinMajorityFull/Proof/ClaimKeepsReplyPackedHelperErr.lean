import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyChainErr
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyPackedHelperFrame
open Refine.MoulinMajorityFull.Send.RoundPlanAll MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

theorem err_drop_goalH (_hG : G.Ok) (_hk : k.Ok) (_hw64 : System.Platform.numBits = 64) (_hpq : pq.Sound) (_hR : Reach k M)
    {d : Drawn} {h : Party G} {y : Handle} {cm pr : Bytes} {n : ℕ}
    {f : Fault} {c m0 : ℕ} {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
    {hist : List Point} {u : Fin 3 → Sixty} {q : SignerQ B W} {p : Proc G} {rn : RunOf G}
    (ha : ReplyAt k N fin out last pq r M d h y cm pr n f c m0 w t hist q p rn)
    (_hns : ¬ ((rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind ∧
      (f.taken = true ∨ ¬ f.writes = true ∨ (t.st.put h { p with calls := p.calls + 1 }).Has h rn.storedUnder)))
    {shown : Shown} {s' : St G} {d' : Hosts G} {b' : Lower k last} {pts : List Point}
    (hfw : Forwarded N fin out k last (Tables.of k r d) t u h y cm pr n f c p rn shown s' d' b' pts)
    (hstop : ¬ Stop (Tables.of k r d) (.ask h (.step y cm pr n) f c) u hist pts)
    {o : ℕ} {ch : Chain (DutyQ B W)} (hwq' : q.party.waiting y.2 = some (o, n, ch))
    {γ : Type} {P : Prg (γ × Here G)} {pp : Paused G γ}
    {R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop}
    {view : γ → Ending} {dL : Duty G} {tL : MoulinMajority.Task G} {ch0 : Chooser} {key : Bytes}
    (hfr : FrameAtH k N fin out last pq (Tables.of k r d) h y cm pr n t u p rn ch (q.party.host.enter ⟨u, f, w.disk h, c⟩) c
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

theorem err_keep_goalH (_hG : G.Ok) (_hk : k.Ok) (_hw64 : System.Platform.numBits = 64) (_hpq : pq.Sound) (_hR : Reach k M)
    {d : Drawn} {h : Party G} {y : Handle} {cm pr : Bytes} {n : ℕ}
    {f : Fault} {c m0 : ℕ} {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
    {hist : List Point} {u : Fin 3 → Sixty} {q : SignerQ B W} {p : Proc G} {rn : RunOf G}
    (ha : ReplyAt k N fin out last pq r M d h y cm pr n f c m0 w t hist q p rn)
    (_hns : ¬ ((rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind ∧
      (f.taken = true ∨ ¬ f.writes = true ∨ (t.st.put h { p with calls := p.calls + 1 }).Has h rn.storedUnder)))
    {shown : Shown} {s' : St G} {d' : Hosts G} {b' : Lower k last} {pts : List Point}
    (hfw : Forwarded N fin out k last (Tables.of k r d) t u h y cm pr n f c p rn shown s' d' b' pts)
    (hstop : ¬ Stop (Tables.of k r d) (.ask h (.step y cm pr n) f c) u hist pts)
    {o : ℕ} {ch : Chain (DutyQ B W)} (hwq' : q.party.waiting y.2 = some (o, n, ch))
    {γ : Type} {P : Prg (γ × Here G)} {pp : Paused G γ}
    {R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop}
    {view : γ → Ending} {dL : Duty G} {tL : MoulinMajority.Task G} {ch0 : Chooser} {key : Bytes}
    (hfr : FrameAtH k N fin out last pq (Tables.of k r d) h y cm pr n t u p rn ch (q.party.host.enter ⟨u, f, w.disk h, c⟩) c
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

theorem reply_err_helper (hG : G.Ok) (hk : k.Ok) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M)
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
    (hfr : FrameAtH k N fin out last pq (Tables.of k r d) h y cm pr n t u p rn ch (q.party.host.enter ⟨u, f, w.disk h, c⟩) c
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
    have hJ := JoinedH.stores k (Tables.of k r d) (fun i _ p => ch0 i p) (d := dL) hfr.joined cm pr n
      (q.party.host.enter ⟨u, f, w.disk h, c⟩) none ⟨List.ofFn u, 0⟩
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
      refine err_drop_goalH k N fin out last pq r M hG hk hw64 hpq hR ha hns hfw hstop hwq' hfr e2 ?_ ?_ ?_ ?_ ?_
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
      refine err_keep_goalH k N fin out last pq r M hG hk hw64 hpq hR ha hns hfw hstop hwq' hfr hOA hk5' hcl e2 ?_ ?_ ?_ ?_ ?_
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
    have hJ := JoinedH.stores k (Tables.of k r d) (fun i _ p => ch0 i p) (d := dL) hfr.joined cm pr n
      (q.party.host.enter ⟨u, f, w.disk h, c⟩) none ⟨List.ofFn u, 0⟩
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
    refine err_drop_goalH k N fin out last pq r M hG hk hw64 hpq hR ha hns hfw hstop hwq' hfr e2 ?_ ?_ ?_ ?_ ?_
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
    have hs : q.party.host.sound = true := by
      have h1 := hpt0.mem.dead
      cases e : q.party.host.sound with
      | true => rfl
      | false => rw [ha.hlive.1, e] at h1; exact absurd h1 (by decide)
    have T := turn hfr.plan cm pr n (q.party.host.enter ⟨u, f, w.disk h, c⟩) hs
    unfold TurnAll at T
    dsimp only at T
    rw [he] at T
    have e := T.1.1
    rw [hfr.run.1] at e
    exact absurd e (by decide)
  | disk =>
    obtain ⟨hpt0, -, -, -, -⟩ := (ha.ht.procs h).2 q p ha.hwq ha.hp
    have hs : q.party.host.sound = true := by
      have h1 := hpt0.mem.dead
      cases e : q.party.host.sound with
      | true => rfl
      | false => rw [ha.hlive.1, e] at h1; exact absurd h1 (by decide)
    have T := turn hfr.plan cm pr n (q.party.host.enter ⟨u, f, w.disk h, c⟩) hs
    unfold TurnAll at T
    dsimp only at T
    rw [he] at T
    rcases T.1.1 with e | e <;> rw [hfr.run.1] at e <;> exact absurd e (by decide)
  | disclosed => exact hS.elim
end Refine.MoulinMajorityFull
