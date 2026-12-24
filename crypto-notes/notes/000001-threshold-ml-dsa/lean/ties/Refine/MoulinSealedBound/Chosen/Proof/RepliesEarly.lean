import Refine.MoulinSealedBound.Chosen.Proof.RepliesLate
import Refine.MoulinSealedBound.Proof.RepliesEarly
/-! # Key generation: the replies up to the commit point -/
noncomputable section
namespace Refine.MoulinSealedBound.Chosen
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Chosen MoulinMajority.Sealed.OnBytes.Chosen.Making
open MoulinMajority.Sealed.OnBytes.Chosen.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.Moulin (Here afterFirst keyIn Sound RoundOk)
open Refine.Moulin.ShutKey (Place InnerAt Shown keyAfter greeting)
open Refine.Moulin.Key (keepAt moveSent passed after24 after25 after26 after27 after28)
open MoulinMajority.Sealed.OnBytes (taggers unframe Face tagIn Listing lastEntry commits faceAt)
open MoulinMajority.ByteBlame.Road.Sight (Alike)
open MoulinMajority.Sessions (Memory Mac)
open MoulinMajority.Sealed.Core (sendP tookLate)
variable {G : Setup} {α : Type}
theorem follows_next {O Q β : Type} {R : Q → Type} {ok call ans fin} {s k} : ∀ (γ : List (Got G)) {p : PartySteps G O Q R β} {past live},
    Linking.Follows ok call ans fin p past live → p.after γ = .send s k → ∀ r l, ∃ past' live', Linking.Follows ok call ans fin (k r l) past' live' ∧
      past'.length = γ.length + past.length + 1
  | [], .send .., _, _, h, e => by cases e; exact fun r l => ⟨_, _, h.2 r l, by simp⟩
  | r :: γ, .send .., _, _, h, e => fun r' l => by
    obtain ⟨u, v, a, c⟩ := follows_next γ (h.2 r.1 r.2) e r' l
    exact ⟨u, v, a, by rw [c]; simp only [List.length_cons]; omega⟩
  | [], .done _, _, _, _, e | _ :: _, .done _, _, _, _, e | [], .fail, _, _, _, e | _ :: _, .fail, _, _, _, e | [], .ask .., _, _, _, e
  | _ :: _, .ask .., _, _, _, e => nomatch e
/-- The steps up to the commit point end on the reply to round 23. -/
theorem done_at {t : MoulinMajority.Task G} {ρ i γ s k r l κ} (ht : t = .keygen ρ) (hG : G.Ok) (ok : t.Ok) (hi : i ∈ t.parties)
    (e : (t.plan.party t i).after γ = .send s k) (q : k r l = .done κ) : γ.length = 22 ∧ ∀ o, Linking.Tidy (κ.out i o) := by
  obtain ⟨u, v, a, c⟩ := follows_next γ (Linking.shapes G t i hG ok (mem_union_left _ hi)).1 e r l
  rw [q] at a
  have := a.1
  rw [c, ht] at this
  exact ⟨by simpa [Linking.passAt] using this, a.2.1⟩
namespace Machine
variable {M : Machine G} {b : Purse G} {a : Held G} {H : Here G} {pl : Place G} {y inner : Bytes} {row : List Dig} {seed : Dig} {s} {c : Sessions.Batch G}
theorem Early.waiting {k} (e : M.Early b a H c) (g : M.Given b a H pl s y inner row seed) (w : c.wait = some k) : M.Waiting b a H c k (decide (H.l.n = 22)) := by
  have st := g.beside.1
  have tk : H.l.task = a.proc.t := g.shown.task.trans st.task.symm
  obtain ⟨pa, u, l, hl, r⟩ := e.last
  exact ⟨st, tk, tk ▸ g.shown.flies.ok.sound, g.shown.attempts, by simp only [faceOf, e.phases, e.batch, if_true], by simp only [lastEntry, e.phases, e.batch, hl]; rfl, w,
    ⟨pa, u, l, hl, r⟩, by rw [e.transcript], by rw [e.transcript, e.count]; simp, by rw [e.transcript]; exact Fixed.quiet_snoc e.quiet, by have := e.count; omega⟩
theorem replies_early {k} (g : M.Given b a H (.early k) s y inner row seed) (n0 : H.l.n ≠ 0) (armed)
    (wide : ∀ x, H.l.n = 22 → (keyAfter M.X H (M.seeds M.i) seed x (unframe inner).1 (row.flatMap List.ofFn)).wide = M.asks b (.wide a.proc.source (M.after b a inner row))) :
    M.RepliesAt b a H (.early k) armed y inner row seed := by
  obtain ⟨c, e, wt, s₀, fly⟩ := (if_neg n0).mp g.beside.2
  have w := e.waiting g wt
  have st := w.standing; have hG := g.suits.laid.ok; have ok := w.sound.task
  have mi : M.i ∈ a.proc.t.parties := st.parties ▸ st.member
  refine w.split g.shown.back g.passes armed (fun th r u tags z q => by rw [stepped_early e.batch (e.phases 0), q]) fun x hx q₀ => ?_
  have eo := (stepped_early e.batch (e.phases 0) (M.after b a inner row) _ _ _).trans (by rw [q₀])
  dsimp only at eo
  obtain ⟨-, pl, sp, named⟩ := g.shown.count
  have lst : (H.landingAt M.X x (unframe inner).1).lst = (M.heard b a H x inner).list := by rw [landing_lst, sp]; rfl
  have ek : k (M.heard b a H x inner) (H.landingAt M.X x (unframe inner).1).lst = k (H.landingAt M.X x (unframe inner).1).r (H.landingAt M.X x (unframe inner).1).lst := by
    by_cases one : H.l.n = 1
    · have : a.proc.past = [] := List.length_eq_zero_iff.1 (by have := e.count; omega)
      rw [e.transcript, this] at fly
      exact second_blind (second_of fly) ..
    · rw [w.heard_same one]
  obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈, t₉, t₁₀⟩ := key_later (X := M.X) n0 (M.seeds M.i) seed x (unframe inner).1 (row.flatMap List.ofFn)
  rw [w.digest g.suits.laid g.passes g.short] at t₆
  have wd := wide x
  have rq : (M.heard b a H x inner).request.1 = [] := rfl
  have dead := w.dead g.passes hx armed
  have sends := @w.sends _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g.passes hx armed
  have late := @w.sends_late _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g hx armed
  unfold Goes
  dsimp only
  rw [← ek]
  generalize keyAfter M.X H (M.seeds M.i) seed x (unframe inner).1 (row.flatMap List.ofFn) = H' at *
  generalize hc₁ : ({ c with
    transcript := ⟨a.proc.t, M.heard b a H x inner :: c.transcript.past⟩, wait := none
    own := ⟨c.own.streams, a.proc.t.receives c.transcript.past.length c.own.received ((H.linkAt M.X x (unframe inner).1).received x), c.own.dither⟩ } : Sessions.Batch G) = c₁ at eo
  have tr₁ : c₁.transcript = ⟨a.proc.t, (M.heard b a H x inner :: a.proc.past) ++ [({} : Broadcast G)]⟩ := by rw [← hc₁, e.transcript]; rfl
  have pa₁ : c₁.party = M.i := by rw [← hc₁]; exact e.last.1
  have len₁ : c₁.transcript.past.length = H.l.n + 1 := by rw [tr₁, e.count]; simp
  have str : c₁.own.streams = c.own.streams := by rw [← hc₁]
  have al : Alike a.proc.t M.i c₁.own H'.own := ⟨by rw [str, t₉]; exact e.own.keys, by rw [← hc₁, t₁₀, w.count, w.task, e.own.handed]; rfl,
    fun n hn => by rw [st.task] at hn; simp [Linking.Step.seedCount, Task.candidates, Task.attempts, Task.audits, Task.slots] at hn⟩
  have qt : ∀ r ∈ c₁.transcript.past, r.request.1 = [] := tr₁ ▸ Fixed.quiet_snoc (List.forall_mem_cons.2 ⟨rq, e.quiet⟩)
  have fly₁ : (a.proc.t.plan.party a.proc.t M.i).after (Packed.heardOf c₁.transcript.past.reverse) = k (M.heard b a H x inner) (H.landingAt M.X x (unframe inner).1).lst := by
    have : c₁.transcript.past = M.heard b a H x inner :: c.transcript.past := by rw [← hc₁]
    rw [this, List.reverse_cons, Packed.heardOf, List.map_append, PartySteps.after_append_st]
    erw [fly]; exact (PartySteps.after_nil _).trans (congrArg (k _) lst.symm)
  have rd := MoulinMajority.ByteBlame.Road.Sight.reads_member (i := M.i) hG ok a.proc.t.plan
  cases q : k (M.heard b a H x inner) (H.landingAt M.X x (unframe inner).1).lst with
  | fail => rw [q] at eo; exact dead (congrArg (·.1.1) eo)
  | ask => trivial
  | send m k' =>
    intro hm
    rw [q] at eo fly₁
    have body : m.body c₁.own = m.body H'.own := rd.after fly₁ al
    obtain ⟨shp, lis, -⟩ := early_key st.task hG ok mi fly₁
    rw [List.length_reverse, len₁] at shp lis
    have el := Fixed.sent_facts H' (m := m) (by rw [hm]; split; exacts [.inr rfl, .inl rfl])
    have tk' : (H'.sent' m).l.task = a.proc.t := by rw [el]; exact t₁.trans w.task
    have pt' : (H'.sent' m).l.party = M.i := by rw [el]; exact t₂.trans st.party
    have n' : (H'.sent' m).l.n = H.l.n + 1 := by rw [el]; exact t₃
    have z' : (H'.sent' m).l.attempts = 0 := by rw [el]; exact t₄.trans w.zero
    have fs : (H'.sent' m).l.fields = a.proc.t.rounds.getD (H.l.n + 1) [] := by rw [Link.fields, if_pos z', tk', n']
    have pk : (H'.sent' m).l.picks = [] := by rw [el]
    have la : (H'.sent' m).l.last = m.body c₁.own := by rw [el, body]
    have kn := knows_key (tk'.trans st.task) z' pk
    have sh : Linking.Shaped (H'.sent' m).l.task (H'.sent' m).l.party (fun _ => True) (H'.sent' m).l.fields m := by rw [tk', pt', fs]; exact shp
    let c₂ := Sessions.next c₁ c₁.own (.send m k'); let mem : Memory G := { a.proc.memory with batch := some c₂ }
    have last : (M.beneath b a).Last c₂ (H'.sent' m) (decide ((H'.sent' m).l.n = 22)) := ⟨pa₁, m, _, by rw [la]; rfl, rfl, rfl, rfl,
      by rw [hm, n', t₃]; by_cases z : H.l.n + 1 = 22 <;> simp only [z, if_true, if_false, decide_true, decide_false], pk, fitted_of (s := m) kn (by rw [tk', pt']; exact mi) sh (by rw [tk', pt', fs]; exact lis) rfl rfl rfl⟩
    obtain ⟨sn, sd⟩ := sends (c₂ := c₂) (m := mem) (H₂ := H'.sent' m) (st := none) (eo.trans (by rw [la]; rfl)) rfl e.count.symm
      (by simp only [Proc.waits, moved, mem, e.phases]; rfl) (tk'.trans w.task.symm) z' pt' n' (by rw [el]; exact t₅) (by rw [el]; exact t₆) t₇
      (by simp only [faceOf, mem, e.phases, if_true]) last (congrArg (·.task) tr₁) (len₁.trans n'.symm) qt (by rw [la]; exact canon_of kn sh trivial)
    rw [la, body] at sn
    refine ⟨_, sn, sd, (if_neg (by omega)).mpr ⟨c₂, ⟨rfl, e.phases, tr₁, by rw [n', e.count]; rfl, last, al, List.forall_mem_cons.2 ⟨rq, e.quiet⟩, fun j u v => ?_⟩, rfl, m, fly₁⟩⟩
    show (c₁.own.streams j).1 .online = (H'.own.streams j).1 .online ∧ (c₁.own.streams j).2 .online = (H'.own.streams j).2 .online
    rw [str, t₉]; exact e.pads j u v
  | done κ =>
    obtain ⟨n22, td⟩ := done_at st.task hG ok mi fly q
    rw [Packed.heardOf, List.length_map, List.length_reverse, w.count] at n22
    rw [q] at eo fly₁
    have out : MoulinMajority.ByteBlame.Road.Sight.Outs a.proc.t M.i κ := by have := reads_after rd (Packed.heardOf c₁.transcript.past.reverse); rwa [fly₁] at this
    have cm : commits a.proc.memory = true := by
      obtain ⟨-, u, l, hl, -, -, -, cs, -⟩ := e.last
      rw [decide_eq_true n22] at cs
      simp only [commits, e.phases, e.batch, hl, Option.isNone_none, Bool.true_and, Option.any_some, List.head?_cons]; exact cs
    have sid : (H'.reply 1).sid = a.proc.rid := by
      have : H'.reply 1 = H.reply 1 := by
        rw [Here.reply, Here.reply, t₈, List.reverse_cons, List.getD_append _ _ _ _ (by simp; omega)]
      rw [this]; exact List.ofFn_injective ((named n0).2.2.symm.trans (st.begun w.d0).1)
    have pad : padOver M.i a.proc.t.parties c₁.own.streams .online = padOver M.i a.proc.t.parties H'.own.streams .online := by
      unfold padOver
      refine if_congr Iff.rfl (sum_congr rfl fun j u => ?_) rfl
      have := e.pads j (mem_of_mem_erase u) (ne_of_mem_erase u)
      rw [str, t₉, this.1, this.2]
    have own : κ.out M.i c₁.own + Pi.single .pad (padOver M.i a.proc.t.parties c₁.own.streams .online) + Pi.single .wideMask (M.wideFor b a (M.after b a inner row)) = keepAt κ H' := by
      rw [keepAt, t₂, st.party, t₁, w.task, out _ _ al, pad, wideFor, if_pos cm, wd n22]
    have en : entered M.i a.proc.t a.proc.memory a.share a.proc.rid (M.wideFor b a (M.after b a inner row)) c₁ κ =
        onward a.proc.t { a.proc.memory with batch := some c₁ } ⟨M.i, c₁.transcript, keepAt κ H', [], none, none⟩
          ((fun _ => none) <$> keygenFinish a.proc.t M.i a.proc.rid (code a.proc.rid) (code a.proc.rid)) := by
      rw [← own]; have := st.task; revert this; generalize a.proc.t = t; rintro rfl; rfl
    dsimp only at eo
    rw [en, eval_onward, keying_renum] at eo
    have ms : moveSent H' = { body := fun o => { sum := Refine.Moulin.Key.moving a.proc.t M.i o } } := by rw [moveSent, t₁, t₂, w.task, st.party]
    obtain ⟨u, c₂, sn, sd, L₂, o₂, w₂, ut, ur⟩ := late (c₁ := ⟨M.i, c₁.transcript, keepAt κ H', [], none, none⟩) (st := none) (keep := keepAt κ H')
      (m₀ := { a.proc.memory with batch := some c₁ }) (H₁ := passed H') eo rfl e.count.symm rfl (tidy_keep (by rw [t₂, st.party]; exact td _)) rfl (congrArg (·.task) tr₁) len₁ qt rfl
      (by rw [n22]; exact (late_key st.task mi).1) t₁ (t₄.trans w.zero) (t₂.trans st.party) t₃ t₅ t₆ t₇
    dsimp only
    rw [ms, sid, t₁, t₂, w.task, st.party]
    exact ⟨u, sn, sd, ur.symm, .inl ⟨t₃.trans (by rw [n22]), by rw [ut]⟩, tidy_keep (by rw [t₂, st.party]; exact td _), c₂, L₂, o₂, w₂⟩
end Machine
end Refine.MoulinSealedBound.Chosen
