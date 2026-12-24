import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyBranch
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyPackedPass
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyRespond
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStale
import Refine.MoulinMajorityFull.Proof.ClaimKeepsRunPts
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartHedge
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordKey
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordKeyStep
import Refine.MoulinMajorityFull.Proof.JoinPlanK0
import Refine.MoulinMajorityFull.Proof.JoinPlanSettleSigner
import Refine.MoulinMajorityFull.Proof.JoinSignerPass
import Refine.MoulinMajorityFull.Proof.LocalChain
import Refine.MoulinMajorityFull.Proof.LocalRulesNext
open Common Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → Approvals.D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

theorem hostIs_at_reply (q : SignerQ B W) (u : Fin 3 → Sixty) (fl : Fault) (disk : Dig → Option Bytes) (c : ℕ) (j : Party G)
    (wh : GameState G) (sf : Safe G) (rg : KemState G) (hseed : q.party.host.seed = rg.1 (k.host j))
    (hhedge : sf.hedge = (q.party.host.hedge, upTo 3 c)) :
    HostIs k (q.party.host.enter ⟨u, fl, disk, c⟩) j (wh, sf, rg) ⟨List.ofFn u, 0⟩ := by
  refine ⟨hseed, ⟨congrArg Prod.fst hhedge, fun _ => congrArg Prod.snd hhedge⟩, fun n hn => ?_⟩
  simp only [List.length_ofFn] at hn
  simp only [Host.enter, Box.tape, dif_pos hn]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hn]

theorem chain_step' {D O E β : Type} (X : Tables) (run : D → Line → Aeneas.Std.Result (Aeneas.Std.core.result.Result O E × Line))
    (kind : Aeneas.Std.core.result.Result O E → Halt → Prop) (P : Prg β) (R : Aeneas.Std.core.result.Result O E → Line → β → Prop)
    (hkind : ∀ t e, kind t e → ∃ y, t = .Err y) (hR : ∀ t L b, R t L b → ∃ o, t = .Ok o)
    (c : Chain D) (m : Option Bytes) (k : Got → Common.Prog Query Query.Ans (Except Halt β)) (l₀ : Line)
    (hc : upto X P.run (Line.start c.tape none) = (.waits m k, l₀)) (r : Got) (h : Host)
    (hm0 : Meets X id kind (run c.duty (Line.start (c.tape ++ [.got r]) (some h))) P (Line.start (c.tape ++ [.got r]) (some h)) R)
    (hgood : ∀ z ∈ pointsAsked X P.run (Line.start (c.tape ++ [.got r]) (some h)), Risky z → ¬ Bad X z) :
    match resume X k r h l₀.left with
    | (.waits m' _, l) => c.step run h (some r) = .ok (.waiting m', { c with tape := c.tape ++ .got r :: l.made, left := l.left }, l.host.getD h)
    | (.done (.ok b), l) => ∃ o, c.step run h (some r) = .ok (.done o, { c with tape := c.tape ++ .got r :: l.made, left := l.left }, l.host.getD h) ∧ R (.Ok o) l b
    | (.done (.error e), l) => ∃ y, c.step run h (some r) = .ok (.ended y, { c with tape := c.tape ++ .got r :: l.made, left := l.left }, l.host.getD h) ∧ kind (.Err y) e
    | (.stop, _) => True
    | (.spent, _) => True := by
  have hm := hm0
  unfold Meets at hm
  have hm := hm hgood
  rw [show (Line.start (c.tape ++ [.got r]) (some h)) = Line.start (c.tape ++ .got r :: []) (some h) from rfl,
    replay X P.run c.tape [] (some h) m k l₀ hc r, exec_upto] at hm
  have ho := upto_out X (k r) { Line.start [] (some h) with left := l₀.left } rfl
  unfold resume
  rcases hu : upto X (k r) { Line.start [] (some h) with left := l₀.left } with ⟨_ | _ | _ | _, l⟩
  · rename_i x
    rcases x with e | b
    · simp only [hu] at hm ho
      obtain ⟨t, L', hc', rfl, hr⟩ := hm
      obtain ⟨y, rfl⟩ := hkind _ _ hr
      refine ⟨y, ?_, hr⟩
      try simp only [id] at ho
      unfold Chain.step
      simp only [Option.map_some, Option.toList_some]
      erw [hc']
      simp only [Aeneas.Std.bind_tc_ok, id, List.append_assoc, List.singleton_append]
      obtain ⟨_, _, _, out, _, _⟩ := L'
      simp only at ho
      subst ho
      rfl
    · simp only [hu] at hm ho
      obtain ⟨t, L', hc', rfl, hr⟩ := hm
      obtain ⟨o, rfl⟩ := hR _ _ _ hr
      refine ⟨o, ?_, hr⟩
      try simp only [id] at ho
      unfold Chain.step
      simp only [Option.map_some, Option.toList_some]
      erw [hc']
      simp only [Aeneas.Std.bind_tc_ok, id, List.append_assoc, List.singleton_append]
      obtain ⟨_, _, _, out, _, _⟩ := L'
      simp only at ho
      subst ho
      rfl
  · simp only [hu] at hm ho
    obtain ⟨t, L', hc', rfl, _⟩ := hm (by rw [ho]; exact Option.some_ne_none _)
    try simp only [id] at ho
    unfold Chain.step
    simp only [Option.map_some, Option.toList_some]
    erw [hc']
    simp only [Aeneas.Std.bind_tc_ok, id, List.append_assoc, List.singleton_append]
    obtain ⟨_, _, _, out, _, _⟩ := L'
    simp only at ho
    subst ho
    rfl
  · trivial
  · trivial

theorem chain_next_step {D O E γ : Type} (X : Tables) (run : D → Line → Aeneas.Std.Result (Aeneas.Std.core.result.Result O E × Line))
    (kind : Aeneas.Std.core.result.Result O E → Halt → Prop) (P : Prg (γ × Here G))
    (R : Aeneas.Std.core.result.Result O E → Line → γ × Here G → Prop)
    (hkind : ∀ t e, kind t e → ∃ y, t = .Err y) (hR : ∀ t L b, R t L b → ∃ o, t = .Ok o)
    (hns : NoSpent P.run) (ch : Chain D) (p : Paused G γ) (hc : ChainAt X P ch p) (r : Got) (h : Host)
    (hm0 : Meets X id kind (run ch.duty (Line.start (ch.tape ++ [.got r]) (some h))) P (Line.start (ch.tape ++ [.got r]) (some h)) R)
    (hgood : ∀ z ∈ pointsAsked X P.run (Line.start (ch.tape ++ [.got r]) (some h)), Risky z → ¬ Bad X z) :
    match next X (p.prog r) (stepLine h) with
    | .wait m _ l' => ch.step run h (some r) =
        .ok (.waiting m, { ch with tape := ch.tape ++ .got r :: l'.made, left := none }, l'.host.getD h)
    | .done (.ok b) l' => ∃ o, ch.step run h (some r) =
        .ok (.done o, { ch with tape := ch.tape ++ .got r :: l'.made, left := l'.left }, l'.host.getD h) ∧ R (.Ok o) l' b
    | .done (.error e) l' => ∃ y, ch.step run h (some r) =
        .ok (.ended y, { ch with tape := ch.tape ++ .got r :: l'.made, left := l'.left }, l'.host.getD h) ∧ kind (.Err y) e
    | _ => False := by
  obtain ⟨m, l₀, hw⟩ := hc
  have hl0 : l₀.left = none := by have := upto_waits_left X P.run (Line.start ch.tape none); rw [hw] at this; exact this
  have hs := chain_step' X run kind P R hkind hR ch m p.prog l₀ hw r h hm0 hgood
  have hn := resume_next X p.prog r h l₀.left
  have hst := next_host X (p.prog r) h [] none l₀.left
  have hsp := (NoSpent.chain hns ⟨m, l₀, hw⟩ r).next (X := X) (stepLine h)
  rw [hl0] at hs hn hst
  rw [show ({ Line.start [] (some h) with left := none } : Line) = stepLine h from rfl] at hn
  rcases hnx : next X (p.prog r) (stepLine h) with ⟨v, l'⟩ | ⟨m', k', l'⟩ | l' | _
  · rw [hnx] at hn
    rw [hn] at hs
    rcases v with e | b
    · exact hs
    · exact hs
  · rw [hnx] at hn
    rw [hn] at hs
    exact hs
  · rw [show (⟨[], some h, [], none, none, false⟩ : Line) = stepLine h from rfl, hnx] at hst; exact hst.elim
  · rw [hnx] at hsp; exact hsp rfl

theorem chain_below {d : Drawn} {h : Party G} {y : Handle} {cm pr : Bytes} {n : ℕ}
    {f : Fault} {c m0 : ℕ} {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
    {hist : List Point} {u : Fin 3 → Sixty} {q : SignerQ B W} {p : Proc G} {rn : RunOf G}
    (ha : ReplyAt k N fin out last pq r M d h y cm pr n f c m0 w t hist q p rn)
    (hns : ¬ ((rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind ∧
      (f.taken = true ∨ ¬ f.writes = true ∨ (t.st.put h { p with calls := p.calls + 1 }).Has h rn.storedUnder)))
    {shown : Shown} {s' : St G} {d' : Hosts G} {b' : Lower k last} {pts : List Point}
    (hfw : Forwarded N fin out k last (Tables.of k r d) t u h y cm pr n f c p rn shown s' d' b' pts)
    {o : ℕ} {ch : Chain (DutyQ B W)} (hwq' : q.party.waiting y.2 = some (o, n, ch)) :
    ∃ τ, t.held.traces[rn.c]? = some τ ∧ TraceOf τ rn ∧ ∃ (ch0 : Chooser), Chooses ch0 ∧
      ∃ (y0 : Option Bytes) (q0 pts2 l2 q' : List Point),
      lowerBy k last (Tables.of k r d) ch0 (.reply rn.c cm pr) ((feedBelow t u).hedged p.hedge (upTo 3 c)) 0 = ((y0, b'), pts2) ∧
      (shown, s') = (t.st.put h { p with calls := p.calls + 1 }).after h { p with calls := p.calls + 1 } f y.2
        (if rn.kind = 5 then rn else (rn.digestAt (Tables.of k r d) cm).keyed cm pr)
        (if (rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind then
          keyAtX (Tables.of k r d) ((rn.digestAt (Tables.of k r d) cm).keyed cm pr).rho
            ((rn.digestAt (Tables.of k r d) cm).keyed cm pr).t else []) cm pr y0 ∧
      pts = l2 ++ q' ∧ (∃ q1, l2 = q0 ++ pts2 ++ q1) ∧
      RespondPost k last (Tables.of k r d) rn.c cm pr t.held ((feedBelow t u).hedged p.hedge (upTo 3 c)) [] y0 d' b' l2 := by
  obtain ⟨r1, b1, l1, hh, y', l2, q', hresp, hres, hpts⟩ := hfw.hedge
  obtain ⟨rfl, rfl⟩ := lowerAct_hedge hh
  have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup ha.hlk
  obtain ⟨hpt, -, -, -, -⟩ := (ha.ht.procs h).2 q p ha.hwq ha.hp
  obtain ⟨τ, hτ, hTO⟩ := hpt.traced (y.2, rn) hmem (by simp [hwq'])
  have hτ' : t.held.traces[rn.c]? = some τ := hτ
  refine ⟨τ, hτ', hTO, ?_⟩
  have hrp := respond_post k last (Tables.of k r d) rn.c cm pr t.held _ [] y' d' b' l2 hresp
  have hhost : k.host rn.party = h := (ha.ht.hosted h p ha.hp).1 (y.2, rn) hmem
  obtain ⟨hlv, hseat, h5, hnot5, hst14⟩ := hTO
  have hnotStore : ¬ (τ.Stores ∧ t.held.read k (k.host τ.party) τ.new ≠ none) := by
    rintro ⟨⟨hj, hnn⟩, hrd⟩
    by_cases hk5 : rn.kind = 5
    · rw [h5 hk5] at hj; exact absurd hj (by decide)
    obtain ⟨-, hn1, -, hmk, hjn⟩ := hnot5 hk5
    have hk14 : rn.kind = 1 ∨ rn.kind = 4 := hjn.1 hj
    obtain ⟨hnew, -, -⟩ := hst14.1 hk14
    have hfl' : n = storesAt rn.kind := by
      rw [← ha.hfl, ← hn1, hnn]
      unfold storesAt
      rcases hk14 with e | e <;> simp [hmk, e]
    apply hns ⟨hk14, hfl', Or.inr (Or.inr ?_)⟩
    rw [hseat, hhost] at hrd
    have := (read_iff_has k (ha.ht.disks h) τ.new).1 hrd
    rw [hnew] at this
    exact this
  have hrp2 := hrp
  obtain ⟨-, -, -, -, -, -, -, hm⟩ := hrp2
  simp only [hτ'] at hm
  rw [if_neg (by simp [hlv]), if_neg hnotStore] at hm
  obtain ⟨-, q0, y0, l2', hlow, hcase⟩ := hm
  obtain ⟨ch0, hch0, pts2, hby, hl2'⟩ := lowerAct_by k last (Tables.of k r d) _ _ _ _ _ _ hlow
  refine ⟨ch0, hch0, y0, q0, pts2, l2, q', hby, ?_, hpts, ?_, ?_⟩
  · cases y0 with
    | none => rw [← hcase.1]; exact hres
    | some m => rw [← hcase.1]; exact hres
  · cases y0 with
    | none => exact ⟨[], by rw [hcase.2.2, hl2']; simp⟩
    | some m => obtain ⟨q1, hq1⟩ := hcase.2.1; exact ⟨q1, by rw [hq1, hl2']; simp⟩
  · cases y0 with
    | none => rw [← hcase.1]; exact hrp
    | some m => rw [← hcase.1]; exact hrp

def replyMove (k : Kit G) (X : Tables) (ch0 : Chooser) (rn : RunOf G) (cm pr : Bytes) {N : ℕ} {fin : α → St G → Dn G β}
    {out : β → Approvals.D G (Bool × Win)} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} (t : Beside k N fin out last)
    (u : Fin 3 → Sixty) (hedge : Bytes) (c : ℕ) : Moved G :=
  wireAt k X (fun i _ p => ch0 i p) (.reply rn.c cm pr) ((feedBelow t u).hedged hedge c).1.1
    (((feedBelow t u).hedged hedge c).1.2.2, ((feedBelow t u).hedged hedge c).2.1.1, ((feedBelow t u).hedged hedge c).2.2)
    ⟨((feedBelow t u).hedged hedge c).2.1.2, 0⟩

structure FrameAt (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → Approvals.D G (Bool × Win))
    (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (X : Tables) (h : Party G) (y : Handle)
    (cm pr : Bytes) (n : ℕ) (t : Beside k N fin out last) (u : Fin 3 → Sixty) (p : Proc G) (rn : RunOf G)
    (ch : Chain (DutyQ B W)) (h1 : Host) (c : ℕ) (shown : Shown) (s' : St G) (d' : Hosts G) (b' : Lower k last)
    (pts : List Point) {γ : Type} (P : Prg (γ × Here G)) (pp : Paused G γ)
    (R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop)
    (view : γ → Ending) (dL : Duty G) (tL : MoulinMajority.Task G) (ch0 : Chooser) (key : Bytes) : Prop where
  hR : ∀ t L b, R t L b → ∃ o, t = .Ok o
  meets : ∀ past h, ShortPast (Line.start past (some h)) →
    Meets X id endKindQ (pq.run X ch.duty (Line.start past (some h))) P (Line.start past (some h)) R
  risky : ∀ z ∈ pointsAsked X P.run (Line.start ch.tape none), Risky z → ¬ Bad X z
  noSpent : NoSpent P.run
  short : ShortWords P.run
  stores : rn.kind = 1 ∨ rn.kind = 4 → rn.round ≤ storesAt rn.kind → StoresIn X rn.storedUnder (storesAt rn.kind - rn.round) pp.prog
  listed : rn.ListedAll t.st.committees tL
  tape : ShortPast (Line.start ch.tape none)
  joined0 : Joined k.K view dL t.below rn.c pp
  viewOf : ViewOf pq X rn R view
  writes : rn.Writes t.st.committees dL tL
  hmax : n < Aeneas.Std.Usize.max
  short1 : ShortPast (Line.start (ch.tape ++ [.got (some (cm, pr, n))]) (some h1))
  meets1 : Meets X id endKindQ (pq.run X ch.duty (Line.start (ch.tape ++ [.got (some (cm, pr, n))]) (some h1))) P
    (Line.start (ch.tape ++ [.got (some (cm, pr, n))]) (some h1)) R
  good1 : ∀ z ∈ pointsAsked X P.run (Line.start (ch.tape ++ [.got (some (cm, pr, n))]) (some h1)), Risky z → ¬ Bad X z
  at' : ChainAt X P ch pp
  joined : Joined k.K view dL (t.below.hedged p.hedge (upTo 3 c)) rn.c pp
  plan : RoundPlanAll X view dL tL rn pp.prog
  place : rn.At tL pp.H
  form : tL.slots = 0 ∨ rn.kind = 2 ∧ rn.slots ≠ 0 ∧ rn.passed = false ∧ rn.round ≤ packedPassAt
  keeps : tL.slots ≠ 0 → rn.party ∈ tL.signers
  below : b' = (((replyMove k X ch0 rn cm pr t u p.hedge (upTo 3 c)).2.1.1, ((), (replyMove k X ch0 rn cm pr t u p.hedge (upTo 3 c)).2.1.2.1)),
    (((replyMove k X ch0 rn cm pr t u p.hedge (upTo 3 c)).2.1.2.2.1, (replyMove k X ch0 rn cm pr t u p.hedge (upTo 3 c)).2.2.u),
      (replyMove k X ch0 rn cm pr t u p.hedge (upTo 3 c)).2.1.2.2.2))
  points : ∃ q0 q1, pts = q0 ++ (wireAtT k X (fun i _ p => ch0 i p) (.reply rn.c cm pr) ((feedBelow t u).hedged p.hedge (upTo 3 c)).1.1
    (((feedBelow t u).hedged p.hedge (upTo 3 c)).1.2.2, ((feedBelow t u).hedged p.hedge (upTo 3 c)).2.1.1,
      ((feedBelow t u).hedged p.hedge (upTo 3 c)).2.2) ⟨((feedBelow t u).hedged p.hedge (upTo 3 c)).2.1.2, 0⟩).2 ++ q1
  respond : ∃ l2, RespondPost k last X rn.c cm pr t.held ((feedBelow t u).hedged p.hedge (upTo 3 c)) []
    (replyMove k X ch0 rn cm pr t u p.hedge (upTo 3 c)).1 d' b' l2
  settles : Settles X view dL tL (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 } y.2
    (rn.heard X cm pr) key h1 (Closed rn.c (replyMove k X ch0 rn cm pr t u p.hedge (upTo 3 c))) (shown, s')
    (next X (pp.prog (some (cm, pr, n))) (stepLine h1))
  agree : Agree k (outOf view) tL.attempts h1 (fun s' p' => Joined k.K view dL s' rn.c p') (ReadyAt view rn.c)
    (replyMove k X ch0 rn cm pr t u p.hedge (upTo 3 c)) (next X (pp.prog (some (cm, pr, n))) (stepLine h1))
  fine : FineAll X rn.c pp cm pr n h1 (replyMove k X ch0 rn cm pr t u p.hedge (upTo 3 c))
  pointsIn : PointsIn X (pp.prog (some (cm, pr, n))) (stepLine h1)
    (wireAtT k X (fun i _ p => ch0 i p) (.reply rn.c cm pr) ((feedBelow t u).hedged p.hedge (upTo 3 c)).1.1
      (((feedBelow t u).hedged p.hedge (upTo 3 c)).1.2.2, ((feedBelow t u).hedged p.hedge (upTo 3 c)).2.1.1,
        ((feedBelow t u).hedged p.hedge (upTo 3 c)).2.2) ⟨((feedBelow t u).hedged p.hedge (upTo 3 c)).2.1.2, 0⟩).2
  qstep : match next X (pp.prog (some (cm, pr, n))) (stepLine h1) with
    | .wait m _ l' => ch.step (pq.run X) h1 (some (cm, pr, n)) =
        .ok (.waiting m, { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := none }, l'.host.getD h1)
    | .done (.ok b) l' => ∃ o', ch.step (pq.run X) h1 (some (cm, pr, n)) =
        .ok (.done o', { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := l'.left }, l'.host.getD h1) ∧
        R (.Ok o') l' b
    | .done (.error e') l' => ∃ y', ch.step (pq.run X) h1 (some (cm, pr, n)) =
        .ok (.ended y', { ch with tape := ch.tape ++ .got (cm, pr, n) :: l'.made, left := l'.left }, l'.host.getD h1) ∧
        endKindQ (B := B) (.Err y') e'
    | _ => False

theorem joined_tOk {β : Type} {K : Kem} {view : β → Ending} {d : Duty G} {s : OnState G} {c : ℕ} {p : Paused G β}
    (hJ : Joined K view d s c p) : p.H.l.task.Ok := by
  rcases hJ with ⟨rest, share, ⟨l, e, a, kf, lock, hl, hS, hSec, hat, ha, hEI, hwait, hEarly, hlock, hblind, hNP, hOk, _⟩, -, -⟩ |
    ⟨γ, keep, fin, rest, ⟨l, e, a, kf, lock, hl, hS, hSec, hat, ha, hLI, hwait, hLate, hlock, hOk, _⟩, -⟩
  · exact hS.t ▸ hOk
  · exact hS.t ▸ hOk

theorem relay_heard (X : Tables) (rn : RunOf G) (cm pr : Bytes) :
    (if rn.kind = 5 then rn else (rn.digestAt X cm).keyed cm pr) = rn.heard X cm pr := rfl

theorem not_helper_k0 {t : MoulinMajority.Task G} {i : Party G} (hk : t.slots = 0) : ¬ Linking.Helper t i := by
  unfold Linking.Helper
  intro h
  rcases t with ρ | ⟨S, key, ⟨K, _ | k, w⟩⟩ | ⟨S, key, ρ⟩ <;> simp_all [Task.signers, Task.slots]

theorem joined_keeps {β : Type} {K : Kem} {view : β → Ending} {d : Duty G} {s : OnState G} {c : ℕ} {p : Paused G β}
    (hJ : Joined K view d s c p) (hk : p.H.l.task.slots ≠ 0) (hnh : ¬ Linking.Helper p.H.l.task p.H.l.party) :
    p.H.l.party ∈ p.H.l.task.signers := by
  obtain ⟨S, key, K', hb⟩ : ∃ S key K', p.H.l.task = .batch S key K' := by
    rcases e : p.H.l.task with ρ | ⟨S, key, K'⟩ | ⟨S, key, ρ⟩
    · rw [e] at hk; exact absurd rfl hk
    · exact ⟨S, key, K', rfl⟩
    · rw [e] at hk; exact absurd rfl hk
  have hold : p.H.l.party ∈ p.H.l.task.parties := by
    rcases hJ with ⟨rest, share, ⟨l, e, a, kf, lock, hl, hS, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hseat, -⟩, -⟩ |
      ⟨γ, keep, fin, rest, hML, -⟩
    · rw [hS.party, hS.t, hb] at hseat
      rw [hb]
      simpa [Task.partyList, Task.receiverList, Task.receivers, Task.parties] using hseat
    ·
      obtain ⟨l, e, a, kf, lock, -, -, -, -, -, hLI, -⟩ := hML
      exact absurd hLI.k0 hk
  by_contra hn
  exact hnh (by unfold Linking.Helper; exact Finset.mem_sdiff.2 ⟨hold, hn⟩)

theorem chain_frame (hG : G.Ok) (hk : k.Ok) (hw64 : System.Platform.numBits = 64) (hpq : pq.Sound) (hR : Reach k M)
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
    (hC : ChainAt (Tables.of k r d) P ch pp) (hJ : Joined k.K view dL t.below rn.c pp)
    (hnh : ¬ Linking.Helper pp.H.l.task pp.H.l.party)
    (hrisky : ∀ z ∈ pointsAsked (Tables.of k r d) P.run (Line.start ch.tape none), Risky z → ¬ Bad (Tables.of k r d) z)
    (hnsp : NoSpent P.run) (hsw : ShortWords P.run) (hfpA : RoundPlanAll (Tables.of k r d) view dL tL rn pp.prog)
    (hat : rn.At tL pp.H)
    (hst : rn.kind = 1 ∨ rn.kind = 4 → rn.round ≤ storesAt rn.kind → StoresIn (Tables.of k r d) rn.storedUnder (storesAt rn.kind - rn.round) pp.prog)
    (hls : rn.ListedAll t.st.committees tL) (htape : ShortPast (Line.start ch.tape none))
    (hview : ViewOf pq (Tables.of k r d) rn R view) (hwrites : rn.Writes t.st.committees dL tL)
    (hle : rn.kind = 2 → rn.slots ≠ 0 → rn.passed = false → rn.round ≤ packedPassAt)
    (hw5 : rn.kind = 5 → rn.slots ≠ 0 → rn.passed = true) :
    ∃ (ch0 : Chooser) (key : Bytes),
      FrameAt k N fin out last pq (Tables.of k r d) h y cm pr n t u p rn ch (q.party.host.enter ⟨u, f, w.disk h, c⟩) c
        shown s' d' b' pts P pp R view dL tL ch0 key := by
  obtain ⟨τ, hτ, hTO, ch0, hch0, y0, q0, pts2, l2, q', hby, hafter, hpts, ⟨q1, hl2⟩, hrp⟩ :=
    chain_below k N fin out last pq r M ha hns hfw hwq'
  have hmem : (y.2, rn) ∈ p.runs := mem_of_lookup ha.hlk
  obtain ⟨hpt, hcalls, hkg1, hkg2, hfiles⟩ := (ha.ht.procs h).2 q p ha.hwq ha.hp
  have htt : pp.H.l.task = tL := hat.1
  have hform : tL.slots = 0 ∨ rn.kind = 2 ∧ rn.slots ≠ 0 ∧ rn.passed = false ∧ rn.round ≤ packedPassAt := by
    by_cases hk0 : tL.slots = 0
    · exact .inl hk0
    right
    have hkind : rn.kind = 2 ∨ rn.kind = 5 := by
      obtain ⟨I, hI, hall⟩ := hfpA
      have h1 := (hall rn pp.prog hI).1
      rcases tL with ρ | ⟨S, key, K'⟩ | ⟨S, key, ρ⟩
      · exact absurd rfl hk0
      · exact h1
      · exact absurd rfl hk0
    obtain ⟨S, key, K', e, -, -, hK⟩ := hls hkind
    have hsl : rn.slots ≠ 0 := by
      intro h0; rw [h0, if_pos rfl] at hK; subst hK
      split_ifs at e <;> subst e <;> simp [Task.afterCommit, Task.slots] at hk0
    have hps : rn.passed = false := by
      cases hp : rn.passed
      · rfl
      · rw [hp, if_pos rfl] at e; subst e
        exact absurd (Task.after_k_zero _ (by subst hK; simp [Task.slots, hsl])) hk0
    have hk2 : rn.kind = 2 := by
      rcases hkind with h2 | h5
      · exact h2
      · exact absurd (hw5 h5 hsl) (by rw [hps]; decide)
    exact ⟨hk2, hsl, hps, hle hk2 hsl hps⟩
  have hkeeps : tL.slots ≠ 0 → rn.party ∈ tL.signers := fun hk1 => by
    have := joined_keeps hJ (htt ▸ hk1) hnh
    rw [htt, hat.2.1] at this; exact this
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
  have hJh : Joined k.K view dL (t.below.hedged p.hedge (upTo 3 c)) rn.c pp :=
    hJ.frame (fun rest hE => mirrorE_hedged hE p.hedge (upTo 3 c)) (fun _ keep serve fin rest hL => mirrorL_hedged hL p.hedge (upTo 3 c))
      (fun _ e => e)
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
      have hin := Joined.points k (Tables.of k r d) (fun i _ p => ch0 i p) hX hJh cm pr n
        (q.party.host.enter ⟨u, f, w.disk h, c⟩) ⟨List.ofFn u, 0⟩ hH hfeed none z hz hr
      rw [hpts, hl2, hpp]
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inr hin))

  refine {
    hR := hR'
    meets := hmeet
    risky := hrisky
    noSpent := hnsp
    short := hsw
    stores := hst
    listed := hls
    tape := htape
    joined0 := hJ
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
    plan := hfpA
    place := hat
    form := hform
    keeps := hkeeps
    below := hb'
    points := ⟨q0, q1 ++ q', by rw [hpts, hl2, hpp]; simp⟩
    respond := ⟨l2, hy0 ▸ hrp⟩
    settles := ?_
    agree := ?_
    fine := ?_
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
        obtain ⟨hk14, hfS⟩ := hS
        have hnn : ¬ (f.taken = true ∨ ¬ f.writes = true ∨ (t.st.put h { p with calls := p.calls + 1 }).Has h rn.storedUnder) :=
          fun hx => hns ⟨hk14, by rw [← ha.hfl, reply_wire_k14 hk14]; exact hfS, hx⟩
        push Not at hnn
        obtain ⟨htk, hwr, hhas⟩ := hnn
        have hlen : rn.storedUnder.length = 64 := ha.ht.homes h p ha.hp (y.2, rn) hmem hk14
        have hdisk := has_iff_disk k (ha.ht.disks h) rn.storedUnder hlen
        have hhas' : ¬ t.st.Has h rn.storedUnder := hhas
        rw [hdisk] at hhas'
        unfold Host.Refuses
        rw [lacks_enter]
        simp only [Box.faults, Host.enter] at *
        simp_all
    have hAll : ∀ h' : Host, h'.seed = (q.party.host.enter ⟨u, f, w.disk h, c⟩).seed →
        h'.hedge = (q.party.host.enter ⟨u, f, w.disk h, c⟩).hedge →
        h'.calls = (q.party.host.enter ⟨u, f, w.disk h, c⟩).calls → h'.tape = (q.party.host.enter ⟨u, f, w.disk h, c⟩).tape →
        Agree k (outOf view) tL.attempts h' (fun s' p' => Joined k.K view dL s' rn.c p') (ReadyAt view rn.c)
          (replyMove k (Tables.of k r d) ch0 rn cm pr t u p.hedge (upTo 3 c))
          (next (Tables.of k r d) (pp.prog (some (cm, pr, n))) (stepLine h')) := by
      intro h' e1 e2 e3 e4
      have hH' : HostIs k h' pp.H.l.party ((t.below.hedged p.hedge (upTo 3 c)).1.2.2, (t.below.hedged p.hedge (upTo 3 c)).2) ⟨List.ofFn u, 0⟩ :=
        ⟨e1.trans hH.seed, by rw [e2, e3]; exact hH.hedge, fun m hm => by rw [e4]; exact hH.reads m hm⟩
      have hA : Agree k (outOf view) pp.H.l.task.attempts h' (fun s' p' => Joined k.K view dL s' rn.c p') (ReadyAt view rn.c)
          (replyMove k (Tables.of k r d) ch0 rn cm pr t u p.hedge (upTo 3 c))
          (next (Tables.of k r d) (pp.prog (some (cm, pr, n))) (stepLine h')) := by
        by_cases hk0 : pp.H.l.task.slots = 0
        · exact Joined.reply k (Tables.of k r d) (fun i _ p => ch0 i p) hX hJh h0 cm pr n h' ⟨List.ofFn u, 0⟩ hH' hfeed
            (by rw [e3]; exact hcl) none hk0
        · exact Joined.reply_packed k (Tables.of k r d) (fun i _ p => ch0 i p) hX hJh h0 cm pr n h' ⟨List.ofFn u, 0⟩ hH' hfeed
            (by rw [e3]; exact hcl) none hk0
      rw [htt] at hA
      exact hA
    have hgoodW : ∀ z ∈ (wireAtT k (Tables.of k r d) (fun i _ p => ch0 i p) (.reply rn.c cm pr) (t.below.hedged p.hedge (upTo 3 c)).1.1
        ((t.below.hedged p.hedge (upTo 3 c)).1.2.2, (t.below.hedged p.hedge (upTo 3 c)).2) ⟨List.ofFn u, 0⟩).2, ¬ Bad (Tables.of k r d) z := by
      intro z hz
      apply hbad z
      rw [hpts, hl2, hpp]
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inr hz))
    have hreads := hls.reads (fun x hx x' hx' e => ha.ht.committees.inj x hx x' hx' e)
    rw [hafter, relay_heard, hy0]
    rcases hform with hk0 | ⟨hk2, hsl, hps, hlt⟩
    · exact Joined.settles (fun i _ p => ch0 i p) hJh hH hfeed hgoodW (htt ▸ joined_tOk hJ) (RoundPlanAll.k0 hk0 hfpA) hat hEnt
        (Joined.fine k (Tables.of k r d) (fun i _ p => ch0 i p) hX hJh h0 cm pr n
          (q.party.host.enter ⟨u, f, w.disk h, c⟩) ⟨List.ofFn u, 0⟩ hH hfeed hcl (htt ▸ hk0))
        (fun _ => rfl) hAll (t.st.put h { p with calls := p.calls + 1 }) hreads h { p with calls := p.calls + 1 } y.2
        (if (rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind then
          keyAtX (Tables.of k r d) ((rn.digestAt (Tables.of k r d) cm).keyed cm pr).rho
            ((rn.digestAt (Tables.of k r d) cm).keyed cm pr).t else [])
        (fun x => RunOf.listedAll_k hls x.1 (by simpa using x.2.2.1) x.2.1 hk0)
    · have hk1 : tL.slots ≠ 0 := RunOf.listedAll_k hls hk2 hps hsl
      have hFA := Joined.fineAll k (Tables.of k r d) (fun i _ p => ch0 i p) hX hJh h0 cm pr n
        (q.party.host.enter ⟨u, f, w.disk h, c⟩) ⟨List.ofFn u, 0⟩ hH hfeed hcl (htt ▸ hk1)
      rcases Nat.lt_or_eq_of_le hlt with hlt | h18
      · exact settles_signer (htt ▸ joined_tOk hJ) hfpA hEnt.sound hFA
          (hAll (q.party.host.enter ⟨u, f, w.disk h, c⟩) rfl rfl rfl rfl) (t.st.put h { p with calls := p.calls + 1 }) hreads h
          { p with calls := p.calls + 1 } y.2 _ hk2 (hkeeps hk1) hlt
      · have h17 : pp.H.l.n = 17 := by
          have := (hat.2.2 (by rw [hk2]; decide)).2
          rw [h18] at this; unfold packedPassAt at this; omega
        exact Joined.settles_packed (fun i _ p => ch0 i p) hJh hH hfeed hgoodW (htt ▸ joined_tOk hJ) hfpA hat hEnt hFA
          (fun _ => rfl) hAll (t.st.put h { p with calls := p.calls + 1 }) hreads h { p with calls := p.calls + 1 } y.2 _
          hk1 (hkeeps hk1) ⟨hk2, hsl, by rw [hps]; decide, h18⟩
          (Joined.pass_view k (Tables.of k r d) hX hJh h0 cm pr n (q.party.host.enter ⟨u, f, w.disk h, c⟩) ⟨List.ofFn u, 0⟩
            hH hfeed hcl (htt ▸ hk1) (by rw [htt, hseat]; exact hkeeps hk1) h17)
  ·
    rw [← htt]
    by_cases hk0 : pp.H.l.task.slots = 0
    · exact Joined.reply k (Tables.of k r d) (fun i _ p => ch0 i p) hX hJh h0 cm pr n
        (q.party.host.enter ⟨u, f, w.disk h, c⟩) ⟨List.ofFn u, 0⟩ hH hfeed hcl none hk0
    · exact Joined.reply_packed k (Tables.of k r d) (fun i _ p => ch0 i p) hX hJh h0 cm pr n
        (q.party.host.enter ⟨u, f, w.disk h, c⟩) ⟨List.ofFn u, 0⟩ hH hfeed hcl none hk0
  · by_cases hk0 : pp.H.l.task.slots = 0
    · exact fineAll_of_fine (Joined.fine k (Tables.of k r d) (fun i _ p => ch0 i p) hX hJh h0 cm pr n
        (q.party.host.enter ⟨u, f, w.disk h, c⟩) ⟨List.ofFn u, 0⟩ hH hfeed hcl hk0)
    · exact Joined.fineAll k (Tables.of k r d) (fun i _ p => ch0 i p) hX hJh h0 cm pr n
        (q.party.host.enter ⟨u, f, w.disk h, c⟩) ⟨List.ofFn u, 0⟩ hH hfeed hcl hk0
  · exact Joined.points k (Tables.of k r d) (fun i _ p => ch0 i p) hX hJh cm pr n
      (q.party.host.enter ⟨u, f, w.disk h, c⟩) ⟨List.ofFn u, 0⟩ hH hfeed none
  · exact chain_next_step (Tables.of k r d) (pq.run (Tables.of k r d)) endKindQ P R endKindQ_err hR' hnsp ch pp hC
      (some (cm, pr, n)) (q.party.host.enter ⟨u, f, w.disk h, c⟩) (hmeet _ _ hshort1) hgood1

end Refine.MoulinMajorityFull
