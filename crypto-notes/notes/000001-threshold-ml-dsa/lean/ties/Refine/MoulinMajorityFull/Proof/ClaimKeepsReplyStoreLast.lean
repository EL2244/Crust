import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyChain
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyChainDoneReportNamed
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStoreFresh
import Refine.MoulinMajorityFull.Proof.JoinReport
open Common MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}

theorem heard_keeps (X : Tables) (rn : RunOf G) (cm pr : Bytes) :
    (rn.heard X cm pr).kind = rn.kind ∧ (rn.heard X cm pr).round = rn.round ∧ (rn.heard X cm pr).party = rn.party ∧
      (rn.heard X cm pr).committee = rn.committee ∧ (rn.heard X cm pr).new = rn.new ∧ (rn.heard X cm pr).origin = rn.origin := by
  by_cases k5 : rn.kind = 5
  · unfold RunOf.heard; rw [if_pos k5]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold RunOf.heard RunOf.keyed
    rw [if_neg k5]
    dsimp only
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem heard_home_eq (X : Tables) (rn : RunOf G) (cm pr : Bytes) : (rn.heard X cm pr).storedUnder = rn.storedUnder := by
  obtain ⟨a, -, -, b, c, -⟩ := heard_keeps X rn cm pr
  simp only [RunOf.storedUnder, a, b, c]
theorem stores_of_heard {X : Tables} {rn : RunOf G} {cm pr : Bytes} (h : (rn.heard X cm pr).Stores) : rn.Stores := by
  obtain ⟨a, b, -⟩ := heard_keeps X rn cm pr
  unfold RunOf.Stores at h ⊢
  rwa [a, b] at h

theorem ite_of_both {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : α} (ha : P a) (hb : P b) :
    P (if c then a else b) := by
  by_cases h : c
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb
theorem after_stored (s : St G) (h : Party G) (p : Proc G) (f : Fault) (n : ℕ) (rn : RunOf G) (key cm pr : Bytes)
    (y : Option Bytes) : (s.after h p f n rn key cm pr y).2.stored = s.stored ∨
      (s.after h p f n rn key cm pr y).2.stored = ⟨rn.party, rn.storedUnder, rn.transcript, h, rn.rho, rn.t, key⟩ :: s.stored := by
  cases y with
  | none => exact Or.inl rfl
  | some m =>
    unfold St.after
    dsimp only
    repeat' refine ite_of_both (P := fun z : Shown × St G => z.2.stored = s.stored ∨
      z.2.stored = ⟨rn.party, rn.storedUnder, rn.transcript, h, rn.rho, rn.t, key⟩ :: s.stored) ?_ ?_
    all_goals first | exact Or.inl rfl | exact Or.inr rfl

theorem kept_report {X : Tables} {rn : RunOf G} {cm pr : Bytes} (t : MoulinMajority.Task G) (m : Bytes) {r0 : Saved}
    (hSt : (rn.heard X cm pr).Stores) (hroster : hashOf X r0.committee = (rn.heard X cm pr).storedUnder)
    (hcalled : r0.called = (rn.heard X cm pr).transcript) (hrho : r0.rho = (rn.heard X cm pr).rho)
    (hT : r0.t = (rn.heard X cm pr).t) (horigin : r0.origin = rn.origin) :
    r0.report X = ((rn.heard X cm pr).kept t m).report := by
  have ho := (heard_keeps X rn cm pr).2.2.2.2.2
  unfold RunOf.kept
  rw [if_pos hSt]
  show (⟨hashOf X r0.committee, r0.called, r0.rho, r0.t, r0.origin⟩ : Report) =
    ⟨(rn.heard X cm pr).storedUnder, (rn.heard X cm pr).transcript, (rn.heard X cm pr).rho, (rn.heard X cm pr).t, (rn.heard X cm pr).origin⟩
  rw [hroster, hcalled, hrho, hT, horigin, ho]

variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {pq : QParts B W} {r : Rest} {M : ℕ}
  {d : Drawn} {h : Party G} {y : Handle} {cm pr : Bytes} {n : ℕ} {f : Fault} {c m0 : ℕ}
  {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last} {hist : List Point}
  {u : Fin 3 → Sixty} {q : SignerQ B W} {p : Proc G} {rn : RunOf G}
  {shown : Shown} {s' : St G} {d' : Hosts G} {b' : Lower k last} {pts : List Point}

theorem store_key {X : Tables} (hfw : Forwarded N fin out k last X t u h y cm pr n f c p rn shown s' d' b' pts)
    (hfl0 : rn.wire = n) (hSt : (rn.heard X cm pr).Stores) {e : KeptShare G} (hs : s'.stored = e :: t.st.stored) :
    e.key = X.keyHash e.rho e.t := by
  obtain ⟨r1, b1, l1, -, y', l2, q', -, hres, -⟩ := hfw.hedge
  have hS := stores_of_heard hSt
  have hfl : rn.round = n := (reply_wire_k14 hS.1).symm.trans hfl0
  have k5 : rn.kind ≠ 5 := by rcases hS.1 with e0 | e0 <;> omega
  rw [if_neg k5, if_pos ⟨hS.1, hfl ▸ hS.2⟩] at hres
  have e1 := congrArg (fun a : Shown × St G => a.2.stored) hres
  rcases after_stored (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 } f y.2
    ((rn.digestAt X cm).keyed cm pr) (keyAtX X ((rn.digestAt X cm).keyed cm pr).rho ((rn.digestAt X cm).keyed cm pr).t)
    cm pr y' with e2 | e2
  · have e3 : e :: t.st.stored = t.st.stored := hs.symm.trans (e1.trans e2)
    exact absurd (congrArg List.length e3) (by simp)
  · have e3 := (List.cons.inj (hs.symm.trans (e1.trans e2))).1
    rw [e3]; rfl

theorem store_keySeen {X : Tables} (hfw : Forwarded N fin out k last X t u h y cm pr n f c p rn shown s' d' b' pts)
    (hfl0 : rn.wire = n) (hSt : (rn.heard X cm pr).Stores) (hist : List Point) :
    (Sum.inr (Fun.hash (encode (label "key" :: [List.ofFn (rn.heard X cm pr).rho, packT (rn.heard X cm pr).t,
      X.imageOf (rn.heard X cm pr).rho (rn.heard X cm pr).t]))) : Point) ∈ hist ++ pts := by
  have hS := stores_of_heard hSt
  have hfl : rn.round = n := (reply_wire_k14 hS.1).symm.trans hfl0
  have k5 : rn.kind ≠ 5 := by rcases hS.1 with e0 | e0 <;> omega
  rw [← relay_heard, if_neg k5]
  exact List.mem_append_right _ (hfw.keyAsked ⟨hS.1, hfl ▸ hS.2⟩)

section
variable (ha : ReplyAt k N fin out last pq r M d h y cm pr n f c m0 w t hist q p rn)
include ha

theorem store_partyHost : k.host (rn.heard (Tables.of k r d) cm pr).party = h := by
  rw [(heard_keeps _ rn cm pr).2.2.1]
  exact (ha.ht.hosted h p ha.hp).1 (y.2, rn) (mem_of_lookup ha.hlk)
theorem store_honest : (rn.heard (Tables.of k r d) cm pr).party ∉ G.corrupt := by
  rw [(heard_keeps _ rn cm pr).2.2.1]
  exact (ha.ht.honestParties h p ha.hp).1 (y.2, rn) (mem_of_lookup ha.hlk)
theorem store_fresh (hns : ¬ ((rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind ∧
      (f.taken = true ∨ ¬ f.writes = true ∨ (t.st.put h { p with calls := p.calls + 1 }).Has h rn.storedUnder)))
    (hSt : (rn.heard (Tables.of k r d) cm pr).Stores) :
    ∀ e' ∈ t.st.stored, e'.host = h → e'.committee ≠ (rn.heard (Tables.of k r d) cm pr).storedUnder := by
  intro e' he' hh hm
  have hS := stores_of_heard hSt
  rw [heard_home_eq] at hm
  exact hns ⟨hS.1, ((reply_wire_k14 hS.1).symm.trans ha.hfl) ▸ hS.2, Or.inr (Or.inr ⟨e', he', hm, hh⟩)⟩
theorem store_started {o : ℕ} {ch : Chain (DutyQ B W)} (hwq' : q.party.waiting y.2 = some (o, n, ch)) :
    y.2 ≤ q.party.started :=
  ((ha.ht.bounded h q ha.hwq).2.1 y.2 (by rw [hwq']; rfl)).2
theorem store_partyFresh (hns : ¬ ((rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind ∧
      (f.taken = true ∨ ¬ f.writes = true ∨ (t.st.put h { p with calls := p.calls + 1 }).Has h rn.storedUnder)))
    (hSt : (rn.heard (Tables.of k r d) cm pr).Stores)
    (hdr : (G.committee (rn.heard (Tables.of k r d) cm pr).party, (rn.heard (Tables.of k r d) cm pr).storedUnder) ∈ t.held.committees) :
    (∀ e' ∈ t.st.stored, e'.party ≠ (rn.heard (Tables.of k r d) cm pr).party) ∧ ∀ z ∈ t.state.stored, z.1 ≠ rn.party := by
  have h1 := party_fresh ha.ht (e := ⟨(rn.heard (Tables.of k r d) cm pr).party, (rn.heard (Tables.of k r d) cm pr).storedUnder, [], h, 0, 0, []⟩)
    (store_partyHost ha) (store_fresh ha hns hSt) hdr
  exact ⟨h1, (heard_keeps (Tables.of k r d) rn cm pr).2.2.1 ▸ core_fresh ha.ht h1⟩

theorem store_named {o : ℕ} {ch : Chain (DutyQ B W)} (hwq' : q.party.waiting y.2 = some (o, n, ch))
    {γ : Type} {P : Prg (γ × Here G)} {pp : Paused G γ}
    {R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop}
    {view : γ → Ending} {dL : Duty G} {tL : MoulinMajority.Task G} {ch0 : Chooser} {key : Bytes} {h1 : Host}
    (hfr : FrameAt k N fin out last pq (Tables.of k r d) h y cm pr n t u p rn ch h1 c shown s' d' b' pts P pp R view dL tL ch0 key)
    {m : Option Bytes} {k' : Got → Common.Prog Query Query.Ans (Except Halt (γ × Here G))} {l' : Line}
    (he : next (Tables.of k r d) (pp.prog (some (cm, pr, n))) (stepLine h1) = .wait m k' l')
    {os' : OnState G} (hos : os' = joined (wireAt k (Tables.of k r d) (fun i _ p => ch0 i p) (.reply rn.c cm pr)
      (t.below.hedged p.hedge (upTo 3 c)).1.1 ((t.below.hedged p.hedge (upTo 3 c)).1.2.2, (t.below.hedged p.hedge (upTo 3 c)).2) ⟨List.ofFn u, 0⟩).2.1)
    {keyR : KeyInfo} {share : Vals} {nm : Bytes} {keys : Party G → ℕ}
    (hrecC : os'.1.2.2.2.stored = (pp.H.l.party, keyR, share) :: (t.below.hedged p.hedge (upTo 3 c)).1.2.2.2.stored)
    (hrecW : os'.1.1.stored = (pp.H.l.party, nm, keyR, keys) :: (t.below.hedged p.hedge (upTo 3 c)).1.1.stored)
    (hnm : nm = (rn.heard (Tables.of k r d) cm pr).transcript)
    (hdisk : (rn.party, ((rn.heard (Tables.of k r d) cm pr).kept tL (m.getD [])).report) ∈ d'.disk) (hk0 : tL.slots = 0) :
    ∀ e0 ∈ assoc p.runs y.2 ((rn.heard (Tables.of k r d) cm pr).kept tL (m.getD [])), e0.2.c = rn.c → RunNamed os' d' e0.2 := by
  have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup ha.hlk
  intro e0 hem hce
  rcases List.mem_cons.1 hem with rfl | hem
  · obtain ⟨l, hl, hSame, -⟩ := hfr.joined0.link
    have hA := hfr.agree
    rw [he] at hA
    obtain ⟨-, p'', -, hJ', -⟩ := hA
    obtain ⟨l'', hl'', -, hop⟩ := hJ'.link
    subst hos
    obtain ⟨hAw, hKo⟩ := Joined.awaits k (Tables.of k r d) (fun i _ p => ch0 i p) hfr.joined cm pr ⟨List.ofFn u, 0⟩
      ha.ht.coreBare hrecC
    refine runNamed_kept (X := Tables.of k r d)
      (ha.ht.named h q p ha.hwq ha.hp (y.2, rn) hmem (by simp [hwq'])) cm pr (m.getD []) tL hl ?_ ?_ fun _ => ?_
    · intro l₁ hl₁
      obtain rfl : l₁ = l'' := Option.some_inj.mp (hl₁.symm.trans hl'')
      rw [((fine_of_fineAll (hfr.place.1 ▸ hk0) hfr.fine).2 l₁ hl'' hop).1, hSame.t]
    · intro y0 hy0
      rw [hrecW]; exact List.mem_cons_of_mem _ hy0
    · refine ⟨keyR, keys, hAw, by rw [hSame.t]; exact hKo, ?_, hdisk⟩
      rw [hrecW, ← hnm, ← hfr.place.2.1]; exact List.mem_cons_self
  · obtain ⟨he0, hne⟩ := List.mem_filter.1 hem
    have := (ha.ht.linksOnce.2.1 h p h p ha.hp ha.hp (y.2, rn) hmem e0 he0 hce.symm).2
    rw [← this] at hne
    simp at hne
end
end Refine.MoulinMajorityFull
