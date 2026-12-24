import MoulinHelped.Witness.Bytes.CtlGateBytes
import MoulinHelped.Witness.Bytes.CtlGateStart
import MoulinHelped.Witness.Bytes.CtlStopWFrame
import MoulinHelped.Witness.Bytes.RunReplyStopE
open Common.Hop
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals
open Moulin.Proof.Box (Ora)
open MoulinHelped.ByteMove.Run (kit)

theorem sw_trace3 (d : Hosts KG) (tl : d.traces.length = 3) (P0 P1 P2 : List Bytes) (r0 r1 r2 : Report) (ro : Bytes)
    (x0 x1 x2 : List Bytes) (y0 y1 y2 : Bytes) :
    (ggStart (ggStart (ggStart d caS0 P0 r0 ro x0 (some y0)) caS1 P1 r1 ro x1 (some y1)) caS2 P2 r2 ro x2 (some y2)).traces[3]? =
      some { party := caS0, parts := P0, r := r0, new := ro, makes := false, joins := false } := by
  simp [ggStart, tl]

theorem sw_after {G : Setup} (d : Hosts G) (c : ℕ) (τ : Trace G) (dg : Bytes) (xs : List Bytes) (hc : d.traces[c]? = some τ) :
    (ggAfter d c τ dg xs).traces[c]? = some { τ with n := τ.n + 1, digest := dg } ∧
      (∀ c', c' ≠ c → (ggAfter d c τ dg xs).traces[c']? = d.traces[c']?) ∧ (ggAfter d c τ dg xs).disk = d.disk := by
  have hlt : c < d.traces.length := (List.getElem?_eq_some_iff.1 hc).1
  refine ⟨?_, fun c' hc' => ?_, rfl⟩
  · simp [ggAfter, List.getElem?_set_self hlt]
  · simp [ggAfter, List.getElem?_set_ne (Ne.symm hc')]

theorem sw_restart_trace {G : Setup} (k : Kit G) (h : Party G) (d : Hosts G) (c : ℕ) :
    (ggRestarted k h d).traces[c]? = (d.traces[c]?).map fun τ => { τ with live := τ.live && k.host τ.party ≠ h } := by
  simp [ggRestarted]

open MoulinHelped.ByteMove.Run.OnBytes (Script Round Sound yOf gbName gbParts gbT gbCommon gbPrivate gbSeat) in
theorem sws_reply_meetE {Lv : ℕ} {g : (z : (whole kit Lv).Z) → (whole kit Lv).V z} {tab : ByteMove.Wit.Tab kit} {h : Bytes → Dig}
    {S : Script} {Lo : ByteMove.Run.Low ByteMove.Run.Below S.g h}
    (htab : (fun v => (g (.inr v) : (game kit Lv).V v)) = tab)
    (Wk : ByteMove.Run.Walks) (sd : Sound tab Lo) (home : S.key.committee = 0) (st : ByteMove.Run.OnBytes.Steps S Lo)
    (hr : ∀ parts, hashOf h "rid" parts = List.ofFn S.rid) (en : ByteMove.Run.OnBytes.EndsE Lo)
    {w₃ : Wires KG} {m m₃ : ByteMove.Run.Below} {L₀ : Link KG} (ν : ByteMove.Run.Sit → Bytes) (nl : ∀ i, (ν i).length = 64)
    (mates : ∀ i, ∃ l ∈ w₃.links, l.party = i ∧ l.nonce = ν i) (hl : w₃.links[3]? = some L₀) (runs : (Lo.core m).1.runs.length = 3)
    (core3 : (Lo.core m₃).1 = (((Lo.core m).1.begun Task.plan (gbSeat 0 (by decide)) (gbT S)).begun Task.plan (gbSeat 1 (by decide))
      (gbT S)).begun Task.plan (gbSeat 2 (by decide)) (gbT S))
    (r1 : L₀.party = gbSeat 0 (by decide)) (r2 : L₀.task = gbT S) (r4 : L₀.runBelow = .inl 3) (r6 : L₀.n = 0) (r7 : L₀.attempts = 0)
    (r8 : L₀.start = 0) (r9 : L₀.last = {}) (r10 : L₀.isOpen) (r11 : L₀.nonce = ν (gbSeat 0 (by decide))) (r16 : L₀.fast = false)
    (named : ∀ x ∈ L₀.seeds, Lo.named m₃ x)
    {d₃ : Hosts KG} (τ : Trace KG) (hτ : d₃.traces[3]? = some τ) (hlv : τ.live = true) (hn : τ.n = 0)
    (hm : τ.makes = false) (hj : τ.joins = false) {l₀ l : Seen (flagOr kit Lv).V} (t : Tabled g l₀ l) {γ β : Type}
    {kk : Play.Reply (.inl (.inr (.reply 3 (gbCommon S ν) (gbPrivate S))) : Play KG) → Prog (Play KG) Play.Reply γ}
    {H : CoordinatorProg KG (β × List ℕ)} {s : Log KG} {Q : γ × Option β × Bool → Hosts KG → (game kit Lv).σ → Prop}
    (k : ∀ (y₃ y₄ : Bytes) (d₄ : Hosts KG) (w₄ w₅ : Wires KG) (m₄ m₅ : ByteMove.Run.Below) (lk : Link KG)
      (τ' : Trace KG) (l' : Seen (flagOr kit Lv).V), Tabled g l₀ l' → d₄.traces[3]? = some τ' → τ'.live = true →
      τ'.party = τ.party → τ'.n ≠ 0 → τ'.makes = false → τ'.joins = false → (∀ c, c ≠ 3 → d₄.traces[c]? = d₃.traces[c]?) →
      d₄.disk = d₃.disk → d₄.committees = d₃.committees → d₄.spent = d₃.spent →
      ByteMove.Wit.Answers kit tab ((w₃, m₃.1), m₃.2) (.reply 3 (gbCommon S ν) (gbPrivate S)) (some y₃) ((w₄, m₄.1), m₄.2) →
      ByteMove.Wit.Answers kit tab ((w₄, m₄.1), m₄.2) (.abort 3) (some y₄) ((w₅, m₅.1), m₅.2) →
      (Lo.core m₄).2 = (Lo.core m₃).2 → w₄.stored = w₃.stored → (Lo.core m₅).2 = (Lo.core m₄).2 → w₅.stored = w₄.stored →
      BStep kit Lv g (.abort 3) ((w₄, m₄.1), m₄.2) (some y₄) ((w₅, m₅.1), m₅.2) →
      w₅.links[3]? = some lk → lk.isOpen = false → w₅.links.length = w₃.links.length →
      SwGoes Lv g l₀ ((d₄, ((w₄, m₄.1), m₄.2)), l')
        (meetC kit true false (kk (some y₃)) H (s.after kit (.inr (.reply 3 (gbCommon S ν) (gbPrivate S))) (some y₃))) Q) :
    SwGoes Lv g l₀ ((d₃, ((w₃, m₃.1), m₃.2)), l) (meetC kit true false (.ask (.inl (.inr (.reply 3 (gbCommon S ν) (gbPrivate S)))) kk) H s) Q := by
  rw [sw_meet_pass]
  obtain ⟨y₃, y₄, w₄, w₅, m₄, m₅, lk, a₃, a₄, hlk, hop, hlen, ec3, er3, ec4, er4⟩ :=
    ByteMove.Run.OnBytes.gb_reply_stopE Wk sd home st hr en ν nl mates hl runs core3 r1 r2 r4 r6 r7 r8 r9 r10 r11 r16 named
  have b₃ := gb_of_answers kit (L := Lv) (g := g) (htab ▸ a₃)
  have b₄ := gb_of_answers kit (L := Lv) (g := g) (htab ▸ a₄)
  refine sws_step t (gw_first kit g 3 _ _ d₃ τ hτ hlv hn hm hj b₃) fun l' t' => ?_
  obtain ⟨e3, eo, ed⟩ := sw_after d₃ 3 τ _ _ hτ
  exact k y₃ y₄ _ w₄ w₅ m₄ m₅ lk _ l' t' e3 hlv rfl (by simp) hm hj eo ed rfl rfl a₃ a₄ ec3 er3 ec4 er4 b₄ hlk hop hlen
end MoulinHelped.OnBytes.Witness
