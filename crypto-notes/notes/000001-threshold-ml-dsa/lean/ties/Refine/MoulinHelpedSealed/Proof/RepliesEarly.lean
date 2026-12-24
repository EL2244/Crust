import Refine.MoulinHelpedSealed.Proof.RepliesBase
/-! # Replies before the commit point -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner
open Refine.Moulin
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
open Refine.Helped.Shut (Place InnerAt Shown shutAfter shutMessage shutView opened)
open Refine.Helped.Prep (sentL loadSent listedSent afterLoad afterListed keepOf passedAt poolAt lockAt)
open MoulinHelped.ByteBlame.Road.Sight (Alike Reads Outs)
variable {G : Setup} {V α : Type}
open Refine.Helped (Sound RoundOk Flies isTagged partyList afterFirst)
open Refine.MoulinHelpedSealed.Ev (onEarly tookEarly eval_reply eval_before sendP)
theorem octets_at {t : MoulinHelped.Task G} (hb : ∃ S key K, t = .batch S key K) {n R} (hn : 2 ≤ n) (h : .octets R ∈ t.rounds.getD n []) :
    n = 3 ∧ R = t.rounders.sort (· ≤ ·) := by
  obtain ⟨S, key, ⟨K, k, w⟩, rfl⟩ := hb
  by_cases c : n < 20
  · cases k <;> interval_cases n <;> simp_all [Task.rounds, checkRounds]
  · rw [List.getD_eq_default _ _ (by cases k <;> simp [Task.rounds, checkRounds] <;> omega)] at h; cases h
/-- An audit that names no candidate ends the steps. -/
theorem third_fails {t : MoulinHelped.Task G} {i} (hb : ∃ S key K, t = .batch S key K) (so : Sound t) {γ : List (Broadcast G)} {s k} (hγ : γ.length = 2)
    (e : (t.plan.party t i).after (Packed.heardOf γ) = .send s k) {r : Broadcast G} (hr : r.audited = ∅) (l) : k r l = .fail := by
  obtain ⟨S, key, K, et⟩ := hb
  have four := (Refine.Helped.Prep.IsBatch.attempts ⟨S, K, et⟩ so).1
  obtain ⟨r₁, r₂, rfl⟩ := List.length_eq_two.1 hγ
  have new : t.receivers = ∅ := et ▸ rfl
  by_cases z : t.slots ≠ 0
  · have q : ¬ (#r.audited = t.audits ∧ r.audited ⊆ range t.candidates) := fun u => by
      have := u.1; rw [hr, Task.audits, if_neg z] at this; simp at this
    obtain ⟨s', k', e', f⟩ : ∃ s' k', (t.plan.party t i).after (Packed.heardOf [r₁, r₂]) = .send s' k' ∧ k' r l = .fail :=
      ⟨_, _, by unfold Plan.party; simp only [exchange]; rw [if_pos z]; rfl, by
        show (MoulinHelped.require _ >>= _ : PreCommit G _) = _
        rw [MoulinHelped.require, if_neg q]; rfl⟩
    cases e.symm.trans e'; exact f
  · have q (p p' : Prop) : ¬ (p ∧ #r.audited = t.attempts ∧ p') := fun u => by have := u.2.1; rw [hr] at this; simp at this; omega
    obtain ⟨s', k', e', f⟩ : ∃ s' k', (t.plan.party t i).after (Packed.heardOf [r₁, r₂]) = .send s' k' ∧ k' r l = .fail :=
      ⟨_, _, by unfold Plan.party; simp only [exchange]; rw [if_neg z, if_pos new]; rfl, by
        show (MoulinHelped.require _ >>= _ : PreCommit G _) = _
        rw [MoulinHelped.require, if_neg (q _ _)]; rfl⟩
    cases e.symm.trans e'; exact f
theorem second_of {t : MoulinHelped.Task G} {i s k} (e : (t.plan.party t i).after (Packed.heardOf [({} : Broadcast G)]) = .send s k) : afterFirst t i = .send s k :=
  (PartySteps.after_nil _).symm.trans e
theorem reply_cons {l l' : List (Broadcast G)} {r r' : Broadcast G} (hl : l.length = l'.length) (old : ∀ n, 3 ≤ n → l.reverse.getD (n - 1) {} = l'.reverse.getD (n - 1) {})
    (new : 2 ≤ l.length → r = r') (n) (hn : 3 ≤ n) : (r :: l).reverse.getD (n - 1) {} = (r' :: l').reverse.getD (n - 1) {} := by
  simp only [List.reverse_cons]
  by_cases c : n - 1 < l.length
  · rw [List.getD_append _ _ _ _ (by simpa using c), List.getD_append _ _ _ _ (by simpa [← hl] using c), old n hn]
  · rw [List.getD_append_right _ _ _ _ (by simpa using c), List.getD_append_right _ _ _ _ (by simpa [← hl] using c)]
    simp only [List.length_reverse, ← hl]
    rcases e : n - 1 - l.length with _ | m
    · exact new (by omega)
    · rfl
theorem reads_after {t : MoulinHelped.Task G} {i β fin} {p : PreCommit G β} (h : Reads t i fin p) (γ : List (Got G)) : Reads t i fin (p.after γ) := by
  induction γ generalizing p with
  | nil => rw [PartySteps.after_nil]; exact h
  | cons r γ ih => cases p with
    | send s k => exact ih (h.2 ..)
    | _ => exact h
namespace Fixed
variable {F : Fixed G V} {a : Proc G} {H : Here G} {key : KeyInfo} {v : Vals} {y inner : Bytes} {row : List Dig} {s}
theorem Early.stepped {b lock} (e : F.Early a H b lock) {r : Broadcast G} (hr : r.request.1 = []) (u tags) : F.stepped a r u tags =
    match Sessions.took b r u fun j x => F.tests a.th (faceOf a.memory 0) j x (tags j) with
    | none => ((.quiet, 0), a.memory)
    | some (.inl z) => ((z, 0), { a.memory with batch := some { b with wait := none } })
    | some (.inr p) => onEarly F.X.ora (fun _ _ => 0) F.i F.store.1 a.memory (tookEarly F.i (F.runs (a.coins F.i r.sid)) b r u) p := by
  rw [Fixed.stepped, eval_reply, e.batch]
  dsimp only
  rw [if_neg (not_not.2 hr), e.phases]
  dsimp only
  rw [if_pos rfl, eval_before]
  rcases Sessions.took b r u _ with _ | _ | _ <;> rfl
/-- A reply that fails a test on bytes ends the batch before the commit point. -/
theorem Early.errors {b k lock} (e : F.Early a H b lock) (W : F.Waiting a H b k lock) (bk : H.ReadsBack F.X) (hp : F.Passes a y inner row) (armed) {u w} :
    H.testAt F.X (unframe inner).1 (unframe inner).2 = .error (u, w) → ∃ z, Drops a z (F.takes armed a (.reply y)) ∧ match w with
      | none => z = .nothing | some w => ∃ j ∈ a.t.parties, z = .complaint j ∧ w = le 1 (G.point j) := by
  intro T
  cases hx : H.l.cut (unframe inner).1 (unframe inner).2 with
  | none => rw [test_none hx] at T; cases T; exact ⟨_, W.uncut hp hx armed, rfl⟩
  | some x =>
    have tk := W.took bk hx
    rw [T] at tk
    rw [W.reply_eq hp hx armed]
    dsimp only
    rw [e.stepped rfl]
    rcases tk with ⟨rfl, o⟩ | ⟨j, m, rfl, o⟩ <;> rw [o] <;> dsimp only
    · rw [deposit_unready (by simp [moved, ready, e.phases])]; exact ⟨_, drops_moved W.d0 _ rfl _, rfl⟩
    · exact ⟨_, drops_moved W.d0 _ rfl _, j, m, rfl, rfl⟩
theorem sent_facts (H : Here G) {m : Outgoing G (PartyState G)} (h : m.step = .other ∨ m.step matches .commit) :
    (H.sent' m).l = { H.l with last := m.body H.own, picks := [] } := by
  obtain ⟨_, _, _, _, step⟩ := m
  cases step <;> simp at h <;> rfl
theorem replies_early (hF : F.Good) {k} (armed) (h : F.Beside key v a H (.early k)) (sh : Shown F.X key s H (.early k))
    (hy : y.length < 2 ^ 60) (hp : F.Passes a y inner row) : let c := unframe inner; let o := F.takes armed a (.reply y)
    match H.testAt F.X c.1 c.2 with
    | .error (_, w) => ∃ u, Drops a u o ∧ match w with
      | none => u = .nothing | some w => ∃ j ∈ a.t.parties, u = .complaint j ∧ w = le 1 (G.point j)
    | .ok x => F.Goes key v a H x c.1 (row.flatMap List.ofFn) o (.early k) := by
  dsimp only
  have hG := hF.suits.laid.ok
  obtain ⟨b, e, w, s₀, fly⟩ := h.placed
  have g := h.ground hF sh (by rw [e.task])
  obtain ⟨n0, nl, pl, sp, -, -⟩ := sh.count
  have W := e.waiting h g w (by unfold lockAt at nl; split at nl <;> omega)
  rcases T : H.testAt F.X (unframe inner).1 (unframe inner).2 with ⟨u, w'⟩ | x
  · exact e.errors W sh.back hp armed T
  obtain ⟨x', hx⟩ : ∃ x', H.l.cut (unframe inner).1 (unframe inner).2 = some x' := by
    cases hx : H.l.cut (unframe inner).1 (unframe inner).2
    · rw [test_none hx] at T; cases T
    · exact ⟨_, rfl⟩
  have tk := W.took sh.back hx
  rw [T] at tk
  obtain ⟨rfl, tk⟩ := tk
  have eo := W.reply_eq hp hx armed
  dsimp only at eo
  rw [e.stepped rfl, tk] at eo
  dsimp only at eo
  have d := e.depth
  have len : b.transcript.past.length = H.l.n := W.count
  have lst : (H.landingAt F.X x (unframe inner).1).lst = (F.heardAt a H x (unframe inner).1).list := by rw [landing_lst, sp]; rfl
  have dead (q : k (F.heardAt a H x (unframe inner).1) (H.landingAt F.X x (unframe inner).1).lst = .fail) : Drops a .nothing (F.takes armed a (.reply y)) := by
    rw [q] at eo
    refine eo ▸ ?_
    show Drops a _ (F.runs (Proc.deposit ..))
    rw [deposit_unready (by simp [moved, ready, onEarly, e.phases])]; exact drops_moved W.d0 _ rfl _
  show if _ then _ else _
  split <;> rename_i sn
  · refine dead (third_fails g.batch' g.whole (by rw [List.length_reverse, len, sn.1]) fly ?_ _)
    exact if_pos ⟨d.trans sn.1, fun u => sn.2.2 (by rw [e.task]; exact (served_iff ..).1 u)⟩
  have same (two : 2 ≤ H.l.n) : F.heardAt a H x (unframe inner).1 = (H.landingAt F.X x (unframe inner).1).r := heard_same W.n0 e.begun.rid (by omega) fun u =>
    (served_iff ..).2 (by_contra fun z => sn ⟨d ▸ u, g.many, by rw [e.task]; exact z⟩)
  have ek : k (F.heardAt a H x (unframe inner).1) (H.landingAt F.X x (unframe inner).1).lst = k (H.landingAt F.X x (unframe inner).1).r (H.landingAt F.X x (unframe inner).1).lst := by
    by_cases one : H.l.n = 1
    · have : a.past = [] := List.length_eq_zero_iff.1 (by have := e.count; omega)
      rw [e.transcript, this] at fly
      exact second_blind (second_of fly) ..
    · rw [same (by omega)]
  rw [← ek]
  generalize hr : F.heardAt a H x (unframe inner).1 = r at *
  have rq : r.request.1 = [] := hr ▸ rfl
  cases q : k r (H.landingAt F.X x (unframe inner).1).lst with
  | fail => exact dead q
  | done => trivial
  | ask => trivial
  | send m k' =>
  intro hm
  obtain ⟨f₁, f₂, f₃, f₄, -, -, f₇, f₈, f₉, f₁₀, f₁₁, f₁₂⟩ := shut_later (F := F) (x := x) W.n0 (unframe inner).1 (row.flatMap List.ofFn)
  have bg := W.begun' (x := x) hF hp hy r
  have al := alike_after e g.whole (e.task ▸ g.new) (e.task ▸ g.many) g.party g.hi (by
      obtain ⟨S, K, et⟩ := h.task; have := (mem_filter.1 (h.ok.1.1 h.ok.2.2.1)).2; exact this.symm) (x := x) (unframe inner).1 (row.flatMap List.ofFn) (r := r) fun u => by
    rw [← hr]; show List.ofFn (if _ then _ else _) = _
    rw [if_pos u]; exact ofFn_block (g.word (.inl (d ▸ u)) hx)
  generalize shutAfter F.X H [] x (unframe inner).1 (row.flatMap List.ofFn) = H' at *
  generalize hb₁ : tookEarly F.i (F.runs (a.coins F.i r.sid)) b r ((H.linkAt F.X x (unframe inner).1).received x) = b₁ at *
  have tr₁ : b₁.transcript = ⟨a.t, (r :: a.past) ++ [({} : Broadcast G)]⟩ := by rw [← hb₁, tookEarly, e.transcript]; rfl
  have pa₁ : b₁.party = F.i := by rw [← hb₁]; exact e.last.1
  have fly' : (a.t.plan.party a.t F.i).after (Packed.heardOf b₁.transcript.past.reverse) = .send m k' := by
    have : b₁.transcript.past = r :: b.transcript.past := by rw [← hb₁]; rfl
    rw [this, List.reverse_cons, Packed.heardOf, List.map_append, PartySteps.after_append_st]
    erw [fly]; exact (PartySteps.after_nil _).trans ((congrArg (k r) lst.symm).trans q)
  have len₁ : b₁.transcript.past.length = H'.l.n := by rw [tr₁, f₃, e.count]; simp
  have body : m.body b₁.own = m.body H'.own := (MoulinHelped.ByteBlame.Road.Sight.reads_member hG h.ok.1 a.t.plan).after fly' al
  obtain ⟨shp, lis, aud⟩ := early_fits hG ⟨h.ok.1, h.ok.2.1⟩ h.ok.2.2.1 fly'
  rw [List.length_reverse, len₁] at shp lis aud
  have st : m.step = .other ∨ m.step matches .commit := by
    by_cases lk : (m.step matches .commit) = true
    exacts [.inr lk, .inl ((if_neg lk).mp hm)]
  have el := sent_facts H' st
  rw [q] at eo
  let b' := Sessions.next b₁ b₁.own (.send m k'); let mem : Memory G := { a.memory with batch := some b' }; let B := F.moved a inner row r mem
  have tk' : (H'.sent' m).l.task = a.t := by rw [el]; exact f₁.trans e.task
  have pt' : (H'.sent' m).l.party = F.i := by rw [el]; exact f₂.trans g.party
  have n' : (H'.sent' m).l.n = H'.l.n := by rw [el]
  have z' : (H'.sent' m).l.attempts = 0 := by rw [el]; exact f₄.trans g.zero
  have g' : F.Ground B (H'.sent' m) := ⟨tk' ▸ g.whole, g.whole, tk' ▸ g.batch', g.batch', tk' ▸ e.task ▸ g.new, pt', tk' ▸ h.ok.2.2.1, tk' ▸ subset_rfl, g.home,
    fun j u u' => (congrFun f₈ j).trans (g.keys j u u'), z', tk' ▸ e.task ▸ g.many⟩
  have fs : (H'.sent' m).l.fields = a.t.rounds.getD H'.l.n [] := by rw [Link.fields, if_pos z', tk', n']
  have pk : (H'.sent' m).l.picks = [] := by rw [el]
  have la : (H'.sent' m).l.last = m.body b₁.own := by rw [el, body]
  have kn := g'.knows pk
  have last : F.Last b' (H'.sent' m) (m.step matches .commit) := ⟨pa₁, m, _, by rw [la]; rfl, rfl, rfl, rfl, rfl, pk,
    fitted_of (s := m) kn (by rw [tk', pt']; exact h.ok.2.2.1) (by rw [tk', pt', fs]; exact shp) (by rw [tk', pt', fs]; exact lis) rfl rfl rfl⟩
  have rp : ∀ n, 3 ≤ n → H'.reply n = b₁.transcript.reply n := by
    have : b₁.transcript.past = r :: b.transcript.past := by rw [← hb₁]; rfl
    intro n hn
    rw [Here.reply, Transcript.reply, f₁₁, this]
    exact reply_cons (pl.trans len.symm) e.replies (fun u => (same (pl ▸ u)).symm) n hn
  have au : 3 ≤ H'.l.n → H'.l.audited = (H'.reply 3).audited := fun u => by
    rw [f₁₂, Here.reply, f₁₁, List.reverse_cons]
    split
    · next two => rw [List.getD_append_right _ _ _ _ (by simp; omega)]; simp [pl, two]
    · rw [List.getD_append _ _ _ _ (by simp; omega)]; exact e.audited (by omega)
  obtain ⟨by₁, by₂⟩ := bytes_eq (a := B) g' last (tr₁ ▸ tk'.symm) (len₁.trans n'.symm) (tr₁ ▸ quiet_snoc (List.forall_mem_cons.2 ⟨rq, h.requests⟩))
    (rounding_early tk' (by rw [n', f₃, e.count]; rfl) z' (.inr (by
      show a.past.length + 1 + 1 < 18; have := e.count; unfold lockAt at nl; split at nl <;> omega))) (by omega) (List.cons_ne_nil _ _)
    (by rw [el]; exact (bg mem).th) (by rw [la]; exact canon_of kn (by rw [tk', pt', fs]; exact shp) trivial) (F.asks (.seeds a.source a.first)) fun S hS u => by
      obtain ⟨three, rfl⟩ := octets_at g.batch' (by omega) (fs ▸ hS)
      have rd : F.i ∈ a.t.rounders := by simpa using u
      obtain ⟨a₁, a₂, a₃⟩ := aud three rd
      have eA : (b₁.transcript.past.reverse.getD 2 {}).audited = H'.l.audited := by rw [au three.ge, rp 3 le_rfl]; rfl
      rw [eA] at a₁ a₂ a₃
      have cl := candidates_le g.whole
      obtain ⟨s₁, s₂⟩ := seeds_eq H'.l.audited (fun c m => by have := mem_range.1 (a₂ m); omega) (F.asks (.seeds a.source a.first))
        (fun c => ((H'.sent' m).l.last.seeds c).map fun _ => F.asks (.seeds a.source a.first) c) fun c => by
          have := a₃ b₁.own c
          rw [la]; split <;> rename_i u'
          · obtain ⟨_, e'⟩ := Option.isSome_iff_exists.1 (this.2 u'); rw [e']; rfl
          · rw [Option.not_isSome_iff_eq_none.1 fun z => u' (this.1 z)]; rfl
      refine ⟨s₁.trans ?_, s₂.trans (by rw [a₁]; rfl)⟩
      simp only [Here.entryAt, n', three, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false]
      rw [show (H'.sent' m).l.audited = H'.l.audited by rw [el]]
      refine List.flatMap_congr fun c hc => ?_
      have sd := seeds_at (H := H') (F := F) (by rw [f₁, e.task]; exact cl) (by rw [f₁, e.task]; exact (bg mem).seeds) c
      rw [f₁, e.task, if_pos (by rw [Linking.Step.seedCount, if_pos rd]; exact mem_range.1 (a₂ ((mem_sort _).1 hc)))] at sd
      rw [List.getD_eq_getElem?_getD, show (H'.sent' m).seeds = H'.seeds from rfl, sd]; rfl
  have msg : shutMessage F.X (H'.sent' m) (m.body H'.own) = (H'.sent' m).messageAt F.X (H'.sent' m).l.last := by
    rw [shutMessage, if_neg (by omega), if_neg (by omega), la, body]
  have cm : commits mem = (m.step matches .commit) := by
    simp only [commits, mem, e.phases, b', Sessions.next, Option.isNone_none, Bool.true_and, Option.any_some, List.head?_cons]; cases m.step <;> rfl
  have fc : faceOf mem 0 = faceAt b' := by simp only [faceOf, mem, e.phases, if_true]
  have early (lock) (hl : (m.step matches .commit) = lock) : F.Early B (H'.sent' m) b' lock :=
    ⟨⟨by rw [el]; exact (bg mem).rid, by rw [el]; exact (bg mem).th, by rw [el]; exact (bg mem).nonce, (bg mem).seeds⟩, rfl, e.phases, tk', tr₁,
      by rw [n', f₃, e.count]; rfl, hl ▸ last, al, rp, by rw [n', el]; exact au, fun j u => (congrFun f₉ j).trans (e.runs j u)⟩
  have beside {pl} (p : F.Placed key B (H'.sent' m) pl) : F.Beside key v B (H'.sent' m) pl :=
    ⟨h.task, h.ok, h.home, h.share, h.live, pt', g'.keys, (congrFun f₈ _).trans h.mine, List.forall_mem_cons.2 ⟨rq, h.requests⟩, h.quick, p⟩
  refine ⟨B, bg mem, ⟨rfl, moved_depth W.d0 r rfl, fun _ => rfl, fun _ => by rw [msg, ← by₁]; exact by₂,
    .sealed (F.asks (.close .view B.th (taggers B.t B.depth) (decide (F.i ∉ a.t.holders ∧ commits mem = true)) (B.bytes F.i F.D (m.body b₁.own)
      (F.asks (.seeds a.source a.first)) (F.tagsFor B.th (faceOf mem 0) (.sent (m.body b₁.own)))))), eo.trans ?_, ?_⟩, ?_⟩
  · show some (_, { B with live := decide ¬ (_ ∧ commits mem = true) }) = _
    congr 3
    refine Bool.eq_iff_iff.2 ?_
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    refine (@decide_eq_true_iff _ (_)).trans ?_
    rw [cm]; exact not_congr and_comm
  · rw [if_neg W.d0, msg, ← by₁, la, cm, fc, decide_eq_decide.2 and_comm]; rfl
  by_cases lk : (m.step matches .commit) = true
  · refine (if_pos lk).mpr fun sg κ hκ => ?_
    refine beside ⟨b', k', early true lk, rfl, hκ, ?_⟩
    have := (fly' ▸ reads_after (MoulinHelped.ByteBlame.Road.Sight.reads_member hG h.ok.1 a.t.plan) _ : Reads a.t F.i _ (.send m k')).2 {} 0
    rwa [hκ] at this
  · exact (if_neg lk).mpr (beside ⟨b', early false (Bool.eq_false_iff.2 lk), rfl, m, fly'⟩)
end Fixed
end Refine.MoulinHelpedSealed
