import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyRefused
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyRespond
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyTrace
import Refine.MoulinMajorityFull.Proof.ClaimKeepsRunWire
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartHedge
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordKeyStep
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

theorem after_none (s : St G) (h : Party G) (p : Proc G) (f : Fault) (n : ℕ) (r : RunOf G) (key cm pr : Bytes) :
    s.after h p f n r key cm pr none = (.sent none, s.put h (p.dropOwner r.owner)) := rfl

theorem owner_heard (X : Tables) (rn : RunOf G) (cm pr : Bytes) :
    (if rn.kind = 5 then rn else (rn.digestAt X cm).keyed cm pr).owner = rn.owner := by
  split_ifs
  · rfl
  · simp only [RunOf.keyed, RunOf.digestAt]; split_ifs <;> rfl

theorem respond_closed {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {c : ℕ} {cm pr : Bytes}
    {d : Hosts G} {b : Lower k last} {l : List Point} {y : Option Bytes} {d' : Hosts G} {b' : Lower k last}
    {l' : List Point} (hr : Approvals.Path (LowerAct k last X) (respond k c cm pr d) (b, l) (y, d') (b', l'))
    (hc : ∀ lk, b.1.1.links[c]? = some lk → lk.isOpen = false) :
    y = none ∧ b' = b ∧ d'.pk = d.pk ∧ d'.committees = d.committees ∧ d'.grants = d.grants ∧ d'.approved = d.approved ∧
      d'.spent = d.spent ∧ d'.opened = d.opened ∧ d'.vouched = d.vouched ∧ d'.disk = d.disk ∧
      d'.traces.length = d.traces.length ∧ (∀ c', c' ≠ c → d'.traces[c']? = d.traces[c']?) ∧
      (∀ τ, d.traces[c]? = some τ → τ.live = true → τ.joins = false →
        ∃ τ' ∈ d'.traces[c]?, τ'.live = true ∧ τ'.joins = false ∧ τ'.party = τ.party ∧ τ'.r.name = τ.r.name) ∧
      ∃ q, l' = l ++ q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hm⟩ := respond_post k last X c cm pr d b l y d' b' l' hr
  cases hτ : d.traces[c]? with
  | none =>
    rw [hτ] at hm
    obtain ⟨e1, e2, e3, e4, e5⟩ := hm
    exact ⟨e1, e4, h1, h2, h3, h4, h5, h6, h7, e3, by rw [e2], fun c' _ => by rw [e2], fun τ h0 => by simp at h0,
      [], by simp [e5]⟩
  | some τ =>
    rw [hτ] at hm
    dsimp only at hm
    by_cases hl : τ.live = true
    · rw [if_neg (by simp [hl])] at hm
      by_cases hs : τ.Stores ∧ d.read k (k.host τ.party) τ.new ≠ none
      · rw [if_pos hs] at hm
        obtain ⟨e1, e2, e3, e4, e5⟩ := hm
        refine ⟨e1, e4, h1, h2, h3, h4, h5, h6, h7, e3, by rw [e2]; simp, fun c' hc' => by rw [e2, List.getElem?_set_ne (Ne.symm hc')],
          fun τ0 h0 _ hj0 => ?_, [], by simp [e5]⟩
        obtain rfl := Option.some_inj.1 h0
        exact absurd hs.1.1 (by simp [hj0])
      · rw [if_neg hs] at hm
        obtain ⟨e2, q0, y0, l2, hlow, hy⟩ := hm
        obtain ⟨ey, eb, el⟩ := lowerAct_reply_closed k last X c cm pr b hc _ y0 b' l2 hlow
        subst ey
        obtain ⟨e1, e3, e5⟩ := hy
        refine ⟨e1, eb, h1, h2, h3, h4, h5, h6, h7, e3, by rw [e2]; simp, fun c' hc' => by rw [e2, List.getElem?_set_ne (Ne.symm hc')],
          fun τ0 h0 hl0 hj0 => ?_, q0, by rw [e5, el]⟩
        obtain rfl := Option.some_inj.1 h0
        rw [e2, List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.1 hτ).1)]
        exact ⟨_, rfl, hl0, hj0, rfl, by dsimp only; split_ifs <;> rfl⟩
    · rw [if_pos (by simp [hl])] at hm
      obtain ⟨e1, e2, e3, e4, e5⟩ := hm
      exact ⟨e1, e4, h1, h2, h3, h4, h5, h6, h7, e3, by rw [e2], fun c' _ => by rw [e2],
        fun τ0 h0 hl0 _ => by obtain rfl := Option.some_inj.1 h0; exact absurd hl0 hl, [], by simp [e5]⟩

theorem q_step_noRun' {X : Tables} (y : Handle) (cm pr : Bytes) (n : ℕ) (box : Box) (q : SignerQ B W)
    (hc : q.calls < 2 ^ 39) (hn : y.1 = q.number) (hs : q.party.host.sound = true)
    (hw : ∀ o fl ch, q.party.waiting y.2 = some (o, fl, ch) → fl ≠ n) :
    SignerQ.call pq X (.step y cm pr n) box q =
      .ok (.sent none, { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 }) := by
  unfold SignerQ.call
  rw [if_neg (not_not.2 hc)]
  show SignerQ.step _ _ y cm pr n = _
  unfold SignerQ.step SignerQ.own
  rw [if_pos hn]
  unfold PartyQ.step PartyQ.sound
  have hs1 : (q.party.host.enter box).sound = true := hs
  simp only [hs1, if_true]
  cases hwq : q.party.waiting y.2 with
  | none =>
    show (fun z => _) <$> (pure (Except.error EndQ.noRun, _) : Aeneas.Std.Result _) = _
    first | (simp only [Functor.map, Aeneas.Std.bind_ok, pure]; rfl) | (simp only [Functor.map, Aeneas.Std.bind_ok, pure])
  | some x =>
    obtain ⟨o, fl, ch⟩ := x
    have hne := hw o fl ch hwq
    simp only [if_pos hne]
    first | (simp only [Functor.map, Aeneas.Std.bind_ok, pure]; rfl) | (simp only [Functor.map, Aeneas.Std.bind_ok, pure])

theorem Tied.extend {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
    {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {pq : QParts B W} {X : Tables} {n : ℕ} {hist : List Point}
    {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t)
    (pts : List Point) (hg : ∀ z ∈ pts, ¬ Bad X z) : Tied k N fin out last X pq n (hist ++ pts) w t :=
  have hh : ∀ z ∈ hist, z ∈ hist ++ pts := fun _ hz => List.mem_append_left _ hz
  { ht with
    committees := ht.committees.congr rfl rfl hh
    approvals := fun h q p hq hp => (ht.approvals h q p hq hp).mono hh rfl
    good := fun z hz => (List.mem_append.1 hz).elim (ht.good z) (hg z)
    grantBytes := fun g hg' hn => (ht.grantBytes g hg' hn).mono hh
    approvalBytes := fun h q hq => (ht.approvalBytes h q hq).mono hh
    keysSeen := fun e he => hh _ (ht.keysSeen e he)
    joinSeen := fun h q hq a e he => let ⟨rho, T, e1, e2⟩ := ht.joinSeen h q hq a e he; ⟨rho, T, e1, hh _ e2⟩ }

theorem reply_closed (hpq : pq.Sound) (hR : Reach k M) {d : Drawn} {h : Party G} {y : Handle} {cm pr : Bytes} {n : ℕ}
    {f : Fault} {c m0 : ℕ} {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
    {hist : List Point} {u : Fin 3 → Sixty} {q : SignerQ B W} {p : Proc G} {rn : RunOf G}
    (ha : ReplyAt k N fin out last pq r M d h y cm pr n f c m0 w t hist q p rn)
    {shown : Shown} {s' : St G} {d' : Hosts G} {b' : Lower k last} {pts : List Point}
    (hfw : Forwarded N fin out k last (Tables.of k r d) t u h y cm pr n f c p rn shown s' d' b' pts)
    (hstop : ∀ z ∈ pts, ¬ Bad (Tables.of k r d) z) (hwq' : q.party.waiting y.2 = none) :
    ReplyGoal k N fin out last pq r d h y cm pr n f c m0 w hist u q shown pts (s', d', unfeed b') := by
  obtain ⟨ht, hm0, hwq, hp, hpass, hwpass, hqc, hlive, hlk, hfl⟩ := ha
  obtain ⟨r1, b1, l1, hhedge, y', l2, q', hresp, hres', hpts⟩ := hfw.hedge
  obtain ⟨rfl, rfl⟩ := lowerAct_hedge hhedge
  obtain ⟨hpt, hcalls, hk1, hk2, hf⟩ := (ht.procs h).2 q p hwq hp
  have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup hlk
  obtain ⟨hcl, hfar, hrdy⟩ := hpt.closed (y.2, rn) hmem hwq'
  obtain ⟨ey, eb, e1, e2, e3, e4, e5, e6, e7, e8, elen, eoth, elive, q0, el⟩ := respond_closed hresp hcl
  subst ey; subst eb
  rw [after_none, owner_heard] at hres'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hres'
  have hn' : y.1 = q.number := hlive.2.trans hpt.number.symm
  have hs : q.party.host.sound = true := by
    have h1 := hpt.mem.dead
    cases e : q.party.host.sound with
    | true => rfl
    | false => rw [hlive.1, e] at h1; exact absurd h1 (by decide)
  have hcall := q_step_noRun' (X := Tables.of k r d) pq y cm pr n ⟨u, f, w.disk h, c⟩ q hqc hn' hs
    (by intro o fl ch hw; rw [hwq'] at hw; cases hw)
  unfold ReplyGoal
  rw [hcall]
  refine ⟨take_keep_fst _ _ _ _ _ rfl (ht.fit h), ?_⟩
  have T1 := (tied_stale ht hwq hp (.step y cm pr n) (.sent none) ⟨u, f, w.disk h, c⟩ rfl
    (fun L e he => by simp only [Ledger.step, he]) (by intro y v hv; cases hv) (by intro rb hb; cases hb)
    (takes_call _ q pq _ _ (ht.takes h q hwq) _ hcall) hmem hwq' (fun _ => ⟨nofun, nofun⟩)).extend pts hstop
  have hlive' : ∀ (c' : ℕ) (τ : Trace G), t.held.traces[c']? = some τ → τ.live = true → τ.joins = false →
      ∃ τ' ∈ d'.traces[c']?, τ'.live = true ∧ τ'.joins = false ∧ τ'.party = τ.party ∧ τ'.r.name = τ.r.name := by
    intro c' τ hτ hl hj
    by_cases e : c' = rn.c
    · subst e; exact elive τ hτ hl hj
    · exact ⟨τ, by rw [eoth c' e]; exact hτ, hl, hj, rfl, rfl⟩
  have T2 := tied_traces T1 d' e1 e2 e3 e4 e8 e5 e6 e7 elen hlive' (by
    intro h₁ q₁ p₁ hq₁ hp₁ e he hs
    obtain ⟨hpt₁, -⟩ := (T1.procs h₁).2 q₁ p₁ hq₁ hp₁
    obtain ⟨τ, hτ, hto⟩ := hpt₁.traced e he hs
    refine ⟨τ, ?_, hto⟩
    have hne : e.2.c ≠ rn.c := by
      intro hc
      obtain ⟨-, hd1, -⟩ := ht.linksOnce
      by_cases eh : h₁ = h
      · rw [eh] at hp₁
        have e9 : p₁ = { p with calls := p.calls + 1 }.dropOwner rn.owner := by simpa [Beside.st, St.put] using hp₁.symm
        rw [e9] at he
        simp only [Proc.dropOwner, List.mem_filter, decide_eq_true_eq] at he
        have := (hd1 h p h p hp hp e he.1 (y.2, rn) hmem hc).2
        rw [this] at he
        exact he.2.2 rfl
      · have h0 : t.st.procs h₁ = some p₁ := by simpa [Beside.st, St.put, update_of_ne eh] using hp₁
        exact eh (hd1 h₁ p₁ h p h0 hp e he (y.2, rn) hmem hc).1
    rw [eoth _ hne]; exact hτ)
  have T3 := tied_hedged T2 p.hedge (upTo 3 c)
  have e0 : (((t.st.put h { p with calls := p.calls + 1 }).put h ({ p with calls := p.calls + 1 }.dropOwner rn.owner), d',
      unfeed ((feedBelow t u).hedged p.hedge (upTo 3 c))) : Beside k N fin out last) =
      Beside.hedged ((t.st.put h ({ p with calls := p.calls + 1 }.dropOwner rn.owner), d', t.2.2) : Beside k N fin out last) p.hedge (upTo 3 c) := by
    rw [put_put']; rfl
  rw [e0]
  exact T3

end Refine.MoulinMajorityFull
