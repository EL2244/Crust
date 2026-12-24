import Refine.MoulinHelpedSealed.ChosenMoves.Proof.MoveRepliesKeys
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.MoveRepliesEarly
/-! # Resharing: the first reply, and the claims on the side of the process -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le number nums
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Refine.MoulinHelpedSealed.Keys (pointsOf)
open Moulin.Proof.Box (Ora)
open Refine.Helped (Here taskParts Sound RoundOk isTagged partyList greeted afterFirst)
open Refine.Helped.ShutKey (keyAfter greeting)
open Refine.Helped.ShutMove (InnerAt Shown listedKey)
open Refine.Helped.Reshare (Pos kept summing afterSum afterGreet afterDeal afterLock dealing locking moved storing' afterStore)
open MoulinHelped.Sealed.OnBytes (unframe total Mark Face tagIn Listing lastEntry commits faceAt others bytesOf hashIn xofIn prfIn Label want)
open MoulinHelped.ByteBlame.Road.Sight (Alike KeysAlike)
open MoulinHelped.Sessions (Memory Mac pairOf)
open Refine.MoulinHelpedSealed.Ev (sendP tookLate)
open Refine.HelpedLayer (first)
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}
open Rounds
open Refine.MoulinHelpedSealed.Keys (handedIn)
namespace Machine.Move
variable {M : Machine G} {b : Wallet G} {p : Refine.Helped.Reshare.Fixed G} {a : Held G} {H : Here G} {y inner : Bytes} {l : List Dig} {seed : Dig} {s}
theorem placed_all {t : MoulinHelped.Task G} (so : Sound t) : Sealed.OnBytes.ChosenMoves.placed t (everyone t) = partyList t := by
  have u : everyone t \ t.receivers = t.parties := by
    ext j; simp only [everyone, mem_sdiff, mem_union]; exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨.inl h, so.apart h⟩⟩
  rw [Sealed.OnBytes.ChosenMoves.placed, u, everyone, union_inter_cancel_right]; rfl
set_option maxHeartbeats 800000 in
theorem replies_first {k lock} (g : Given M b p a H (.early k lock) s y inner l) (n0 : H.l.n = 0) (armed) (one : Once (M.steps b armed a (.reply y)).2) :
    RepliesAt M (M.steps b armed a (.reply y)).2 p a H (.early k lock) (M.steps b armed a (.reply y)).1 inner l seed := by
  obtain ⟨su, kp, ⟨st, -, pc⟩, sh, hy, hp⟩ := g
  obtain ⟨⟨hb, ph, pa, ⟨view, vl, pr⟩, kn, ⟨secret, key₀, keys₀, eH⟩, fresh, oldk, snt⟩, rfl⟩ := (if_pos n0).mp pc
  have hG := su.laid.ok
  have ht := st.ht; have tp := st.task
  have d0 : a.proc.depth = 0 := st.depth.trans n0
  have tk : H.l.task = a.proc.t := sh.task.trans tp.symm
  have ok := (sh.flies (by omega)).ok
  have so : Sound a.proc.t := tk ▸ ok.sound
  have hi : M.i ∈ everyone a.proc.t := tp ▸ st.member
  have mem : M.i ∈ partyList a.proc.t := all_mem.2 hi
  have du : dueAt M b a = none := if_pos (by omega)
  have rw₀ : row a = partyList a.proc.t := placed_all so
  have dr := take_drop (M := M) ht st.live st.waits armed
  obtain ⟨nm, sm, len⟩ := names_move (M := M) su.laid st.ok kn.1 kn.2 vl
  rw [← pr] at nm sm len
  unfold RepliesAt
  dsimp only
  obtain ⟨c, ec⟩ : ∃ c, c = unframe inner := ⟨_, rfl⟩
  obtain ⟨o, eo⟩ : ∃ o, o = M.steps b armed a (.reply y) := ⟨_, rfl⟩
  rw [← ec]; rw [← eo] at one ⊢
  rw [steps, reads_passes ht hp, pure_bind] at eo
  dsimp only at eo
  rw [if_pos d0, ← ec] at eo
  rcases hx : H.l.cut c.1 c.2 with _ | x
  · rw [test_none hx, eo]
    have := first_uncut (M := M) (tk.trans ht) n0 sh.plain.2.1 hx
    rw [tk, st.party] at this
    rcases this with u | u
    · rw [u, dr]; exact drops_self
    · rw [u]; cases M.W.nonces a.proc.t c.1 <;> (dsimp only; rw [dr]; exact drops_self)
  obtain ⟨e₁, e₂, e₄, e₅⟩ := first_cut (M := M) (tk.trans ht) n0 sh.plain.2.1 su.sized ok (by rw [tk, st.party]; exact mem) hx
  rw [tk, st.party] at e₂ e₅; rw [tk] at e₁ e₄
  rw [e₁, e₂] at eo
  dsimp only at eo
  unfold Sealed.OnBytes.ChosenMoves.Seat.take at eo
  dsimp only at eo
  rw [if_pos ⟨st.live, d0, by rw [ht]; simp, e₂, by simp only [listing, rw₀, placed_all so]⟩] at eo
  have short := inner_short hp hy
  rw [du, ← ec, Option.elim_none, List.append_nil] at short
  have own : listing a inner l M.i = M.spot (.hash (.part c.2)) := by
    have := hp.own; rw [du, ← ec, Option.elim_none, List.append_nil] at this; exact this.trans (spot_part (short.2.trans (by norm_num))).symm
  have nc : H.l.nonce = List.ofFn a.proc.nonce := by rw [eH]; rfl
  have te : H.testAt M.X c.1 c.2 = if x.bytes M.i ≠ List.ofFn a.proc.nonce then .error (.changed, none) else .ok x := by
    unfold Here.testAt
    rw [hx]; dsimp only
    rw [st.party, (e₄ _ mem).2, show H.echo = ∅ by rw [eH]; rfl]
    refine if_congr ⟨fun ⟨z, m, u⟩ => ?_, fun u => ⟨_, rfl, fun e => u (e.trans nc)⟩⟩ rfl (by simp)
    cases m; exact fun e => u (e.trans nc.symm)
  rw [te]
  by_cases hn : x.bytes M.i = List.ofFn a.proc.nonce
  swap
  · rw [if_pos hn, eo, greet_changed fun u => hn ((e₄ _ mem).1.symm.trans (congrArg List.ofFn u))]; exact drops_self
  rw [if_neg (not_not.2 hn)]
  rw [runs_greet (key' := ⟨0, 0, p.key.committee, 0, 0⟩) ht rfl nm own (List.ofFn_injective ((e₄ _ mem).1.trans hn)), placed_all so] at eo
  dsimp only at eo
  obtain ⟨rid, hr⟩ : ∃ rid : Dig, M.spot (.hash (.rid a.proc.parts ((partyList a.proc.t).map fun j => block 64 (x.bytes j) 0))) = rid := ⟨_, rfl⟩
  rw [hr] at eo
  obtain ⟨th, hth⟩ : ∃ th : Dig, M.spot (.hash (.view rid (listing a inner l).common (listing a inner l).row)) = th := ⟨_, rfl⟩
  have em : afterFirst a.proc.t M.i = .send (dealing p.t M.i) (afterDeal p.t) := by rw [tp]; exact Refine.Helped.Reshare.first_eq (h := st.ok.2.2.2.2.2.ne_empty) ..
  rw [hth, em] at eo
  have few := so.size_le
  have hps : H.l.parts = a.proc.parts := by rw [eH]; rfl
  have er : H.ridAt M.X x = List.ofFn rid := by
    rw [← hr, spot_rid (fun q m => (sm q m).trans_lt (by norm_num)) (by rw [pr]; simp) (by rw [List.length_map, len]; omega), Here.ridAt, if_pos n0, tk, hps, List.map_map]
    exact congrArg (fun l => Helped.hashed M.X "rid" (_ ++ l)) (List.map_congr_left fun j u => (e₄ j u).1.symm)
  have ev : Refine.Helped.Shut.shutView M.X H x c.1 (l.flatMap List.ofFn) = List.ofFn th := by
    have rl : l.length < 2 ^ 32 := by rw [hp.count, rw₀]; omega
    rw [← hth, spot_view (c := (listing a inner l).common) (row := (listing a inner l).row) (by show (unframe inner).1.length < _; rw [← ec]; omega) rl,
      Refine.Helped.Shut.shutView, if_pos n0, er, ec]; rfl
  subst eo
  dsimp only at one ⊢
  let b₁ := noting M b a; let A := greetedBy M a (handedIn x) rid th
  have pd : ∀ j ∈ everyone a.proc.t, j ≠ M.i → Proper (A.ring j) a.proc.t.receivers M.i j ∧ Proper (A.ring j) a.proc.t.receivers j M.i := paired_after hG st _ rid th
  obtain ⟨ow₁, ky, -⟩ := (wishes G M b).2.2.2.1 b₁ a.ring grows_noting st.owns
  have km : p.kem = M.seeds M.i := st.fixed.2.1
  have T := Helped.took_afterAt M.X H (Refine.Helped.ShutKey.host p.kem seed) x c.1
  have nd : (keyAfter M.X H p.kem seed x c.1 (l.flatMap List.ofFn)).Named M.X := Helped.named_first (X := M.X) (x := x) (common := c.1) ok.sound n0 _
  have kf := Helped.keys_first M.X ok.sound (by rw [tk, st.party]; exact mem) n0 sh.plain.2.1 hx (Refine.Helped.ShutKey.host p.kem seed)
  rw [tk, st.party] at kf
  have ks (j) (hj : j ∈ everyone a.proc.t) (ne : j ≠ M.i) : (keyAfter M.X H p.kem seed x c.1 (l.flatMap List.ofFn)).keys j = List.ofFn (M.keyAt b₁ j (A.ring j)) := by
    by_cases mt : j ∈ mates M.i a.proc.t
    · refine (congrFun (Helped.keys_afterAt M.X n0 _ x c.1) j).trans ?_
      have := e₅ j (by rw [tp] at mt ⊢; exact (mates_iff st.ok st.member).1 mt) fun i y => Here.pairKeyAt M.X { H with l := H.linkAt M.X x c.1 } p.kem i y
      refine Eq.trans (by convert congrArg (Option.getD · (H.keys j)) this; rfl) ?_
      rw [km]
      exact key_after (H₀ := { H with l := H.linkAt M.X x c.1 }) st kp one mt (proper_ne (pd j hj ne).1 ne.symm) tk st.party hps (snt j mt)
    · have := kf j
      rw [if_neg (by rw [tp] at mt ⊢; exact fun u => mt ((mates_iff st.ok st.member).2 u))] at this
      obtain ⟨u, v⟩ := not_mate st.ok st.member (tp ▸ hj) ne (tp ▸ mt)
      rw [show A.ring j = a.ring j from if_neg mt, ky]
      exact this.trans (oldk u j v ne)
  have kself (u : M.i ∈ p.t.receivers) : (keyAfter M.X H p.kem seed x c.1 (l.flatMap List.ofFn)).keys M.i = [] := by
    have := kf M.i
    rw [if_neg (Helped.greeted_nodup so).2] at this
    exact this.trans (st.self u)
  have rn (j) (u : j ∈ H.l.task.partners H.l.party) : let H' := keyAfter M.X H p.kem seed x c.1 (l.flatMap List.ofFn)
      H'.runs j = H'.runKeyAt M.X (H'.keys j) j := by
    simp only [keyAfter, Refine.Helped.Shut.rehash, Here.afterAt, Here.tailAt, Here.landingAt, n0, if_true, Here.keyedAt]
    exact if_pos u
  have facts : let H' := keyAfter M.X H p.kem seed x c.1 (l.flatMap List.ofFn)
      H'.l.task = H.l.task ∧ H'.l.party = H.l.party ∧ H'.l.n = 1 ∧ H'.l.attempts = 0 ∧ H'.l.sid = H.ridAt M.X x ∧
      H'.l.digest = Refine.Helped.Shut.shutView M.X H x c.1 (l.flatMap List.ofFn) ∧ H'.handed = 0 ∧ H'.dith = 0 :=
    ⟨T.t, T.party, T.n.trans (by rw [n0]), by show (H.afterAt M.X _ x c.1).l.attempts = _; rw [T.link]; exact sh.plain.2.1,
      by show (H.afterAt M.X _ x c.1).l.sid = _; rw [T.link]; rfl, rfl,
      T.handed.trans (by rw [n0, tk, ht, Task.receives, if_pos (show (Task.reshare p.S p.key p.ρ : MoulinHelped.Task G).slots = 0 from rfl), if_neg (by omega), eH]; rfl),
      (T.dith (by omega)).trans (by rw [eH]; rfl)⟩
  show Goes M b₁ (Beside M) p a _ _ _ _ _
  unfold Goes
  dsimp only [afterGreet] at facts rn ⊢
  generalize keyAfter M.X H p.kem seed x c.1 (l.flatMap List.ofFn) = H' at *
  obtain ⟨t', pt, n1, at', sid, dg, hd, dt⟩ := facts
  rw [tk] at t' rn; rw [st.party] at pt rn; rw [er] at sid; rw [ev] at dg
  have nw : A.ring.new = a.proc.t.receivers := st.new.trans (by rw [tp])
  have rn' (j) (u : j ∈ a.proc.t.partners M.i) : H'.runs j = List.ofFn (runKey M b₁ A.ring rid j) := by
    have hj := mem_all (Helped.partners_sub u); have ne : j ≠ M.i := fun e => so.partners_nodup.2 (e ▸ u)
    rw [rn j u, ks j hj ne, runKey, nw, spot_run hG (pd j hj ne).1 (pd j hj ne).2 (proper_ne (pd j hj ne).1 ne.symm) st.some, Fixed.ofFn_first, Here.runKeyAt, Link.ends, t', pt, sid,
      ← number_eq, ← number_eq, funext (part_two st.some)]
  have arcs (j) (m : j ∈ (partyList a.proc.t).erase M.i) : (H'.own.streams j).1 = H'.arcAt M.X j M.i j ∧ (H'.own.streams j).2 = H'.arcAt M.X j j M.i :=
    ⟨funext₂ fun u n => pt ▸ (nd j (by rw [t', pt]; exact m) u n).1, funext₂ fun u n => pt ▸ (nd j (by rw [t', pt]; exact m) u n).2⟩
  have al : Alike a.proc.t M.i ⟨flows M b₁ A.ring rid, 0, 0⟩ H'.own := ⟨fun j m => by
    have hj := mem_all (List.mem_of_mem_erase m); have ne : j ≠ M.i := (so.nodup.mem_erase_iff.1 m).1
    rw [(arcs j m).1, (arcs j m).2]
    dsimp only
    rw [flows_eq, nw]
    refine ⟨fun q => ?_, fun q => ?_⟩
    · have := same_arc (M := M) (H := H') hG (by rw [t']; exact (pd j hj ne).1) (rn' j q) (M.spot (.keyed (M.keyAt b₁ j (A.ring j)) (.pad rid (marks (A.ring j) a.proc.t.receivers M.i j))))
      rw [t', pt] at this; exact this q
    · have := same_arc (M := M) (H := H') hG (by rw [t']; exact (pd j hj ne).2) (rn' j q) (M.spot (.keyed (M.keyAt b₁ j (A.ring j)) (.pad rid (marks (A.ring j) a.proc.t.receivers j M.i))))
      rw [t', pt] at this; exact this q,
    hd.symm, fun c _ => by show _ = H'.dith c; rw [dt]⟩
  let m := dealing p.t M.i
  have eb : m.body ⟨flows M b₁ A.ring rid, 0, 0⟩ = m.body H'.own := (reads_move hG st.ok M.i).1 _ _ (tp ▸ al)
  have f1 : (H'.sent' m).l.fields = [.deal true] := by
    show (if H'.l.attempts = 0 then H'.l.task.rounds.getD H'.l.n [] else _) = _
    rw [if_pos at', t', n1, ht]; rfl
  let run : Sessions.Batch G := ⟨M.i, ⟨a.proc.t, [{}]⟩, ⟨flows M b₁ A.ring rid, 0, 0⟩, [(m, m.body ⟨flows M b₁ A.ring rid, 0, 0⟩)], some (afterDeal p.t), none⟩
  let C : Held G := { A with proc.memory := { batch := some run } }
  have dp : C.proc.depth = 1 := by show a.proc.past.length + 1 = _; rw [pa]; rfl
  refine ⟨C, ⟨rfl, by rw [dp, d0], st.live, rfl, fun u => (u d0).elim, .deal (m.body ⟨flows M b₁ A.ring rid, 0, 0⟩) [] [], rfl, ?_⟩,
    ⟨tp, st.ok, st.member, st.fixed, st.listed, st.live, dp.trans n1.symm, fun _ => rfl, pt, fun j h u => ?_, st.new, kself, fun _ => ⟨sid, dg, tp ▸ ks⟩⟩, fun _ => pd,
    (if_neg (show (H'.sent' m).l.n ≠ 0 by show H'.l.n ≠ 0; omega)).mpr
      ⟨run, ⟨rfl, fun _ => rfl, by show _ = (⟨a.proc.t, a.proc.past ++ _⟩ : Transcript G); rw [pa]; rfl, by show H'.l.n = a.proc.past.length + 1; rw [pa]; exact n1,
        ⟨rfl, m, [], by show [(m, _)] = _; rw [eb]; rfl, rfl, rfl, rfl, rfl, rfl, by rw [show (H'.sent' m).l.n = 1 from n1]; exact fit_plain 1 (.inl rfl) _⟩, al,
        by show ∀ r ∈ a.proc.past, _; rw [pa]; nofun, fun j hj ne => ?_⟩, rfl, .inl ⟨n1, rfl⟩⟩⟩
  · rw [if_pos d0]
    have lf := (linkOf_batch (f := ⟨a.proc.t, [{}], m.step, m.echo, m.lists, m.spread⟩) (by simp) M.i).1
    show Word.octets (Sealed.OnBytes.body (Sealed.OnBytes.linkOf ⟨a.proc.t, [{}], m.step, m.echo, m.lists, m.spread⟩ M.i) (m.body ⟨flows M b₁ A.ring rid, 0, 0⟩) _ 0) = _
    have en (f) : (H'.sent' m).entryAt M.X (m.body H'.own) (.deal f) =
        ((MoulinHelped.Field.deal f).targets a.proc.t M.i).flatMap fun j => MoulinHelped.pack (dealForm a.proc.t f) ((m.body H'.own).deal f j) := by rw [← t', ← pt]; rfl
    have r1 : a.proc.t.rounds.getD 1 [] = [.deal true] := by rw [ht]; rfl
    rw [eb, Here.messageAt, f1, show (H'.sent' m).l.task = a.proc.t from t', show (H'.sent' m).l.party = M.i from pt, Sealed.OnBytes.body, lf, linkOf_task, linkOf_party]
    congr 1
    simp only [List.length_singleton, r1]
    by_cases dl : M.i ∈ a.proc.t.dealers <;> simp [Field.senders, dl, Here.tagsAt]
    exact (en _).symm
  · have e : ringAfter M a (handedIn x) j = some h := u
    by_cases mt : j ∈ mates M.i a.proc.t
    swap; · exact ow₁ j h ((if_neg mt).symm.trans e)
    have e' := (if_pos mt).symm.trans e
    have fr : h.from M.i j = (sealedTo M a j).1 ∧ h.1 = nameTo M a j := by cases e'; unfold Handle.from; split <;> exact ⟨rfl, rfl⟩
    refine ⟨fun _ n => ?_, fun n => ?_, by rw [Handle.bare, fr.2]; exact (congrArg Option.isSome (top_noted one)).trans rfl⟩
    · have m := (if_neg n).mp (snt j mt).2
      rw [fr.1, sealed_honest n, lookup_one (l := b₁.made) m fun u v e => one.1 u v _ m e]; rfl
    · rw [Handle.bare, fr.2, name_honest n]; exact Prod.ext ((name_honest n).symm.trans fr.2.symm) rfl
  · have mj : j ∈ (partyList a.proc.t).erase M.i := (List.mem_erase_of_ne ne).2 (all_mem.2 hj)
    show (flows M b₁ A.ring rid j).1 .online = (H'.own.streams j).1 .online ∧ (flows M b₁ A.ring rid j).2 .online = (H'.own.streams j).2 .online
    rw [flows_eq, (arcs j mj).1, (arcs j mj).2, nw]
    refine ⟨funext fun n => ?_, funext fun n => ?_⟩
    · simp only [update_self, Here.arcAt, if_true, t', part_two st.some, ks j hj ne, sid]
      exact spot_pad hG (pd j hj ne).1 st.some n
    · simp only [update_self, Here.arcAt, if_true, t', part_two st.some, ks j hj ne, sid]
      exact spot_pad hG (pd j hj ne).2 st.some n
end Machine.Move
open Machine Machine.Move in
theorem moveReplies : MoveReplies := fun G M hM => ⟨Beside M,
  { standing := fun _ _ _ _ _ h => h.1
    aged := fun _ _ _ _ _ n h => h.aged n
    lasts := fun _ _ _ _ _ _ g h => h.lasts wishes g
    first := fun b S key ρ view share κ keys u sent old new ok hi vl _ fn k₁ k₂ _ ow nw _ fr ky sn =>
      ⟨⟨rfl, ok, hi, ⟨rfl, rfl, rfl⟩, fn, rfl, rfl, fun d => (d rfl).elim, rfl, ow, nw, fun v => (fr v).2 _, fun d => (d rfl).elim⟩, fun d => (d rfl).elim,
        by
          unfold Placed
          dsimp only
          rw [if_pos (by rfl)]
          exact ⟨⟨rfl, fun _ => rfl, rfl, ⟨view, vl, rfl⟩, ⟨k₁, k₂⟩, ⟨_, _, _, rfl⟩, fun v => (fr v).1, ky, sn⟩, rfl⟩⟩
    others := fun _ _ _ _ _ armed _ h n => steps_other h.1.ht armed n
    fails := fun _ _ _ _ _ armed _ h hy no => steps_fails hM.laid.ok h.1.ht h.1.live h.1.waits (h.1.new.trans (by rw [h.1.task])) h.2.1 armed hy no
    replies := fun b p a H pos s armed y inner l seed k h sh hy hp => fun one => by
      have g : Given M b p a H pos s y inner l := ⟨hM, k, h, sh, hy, hp⟩
      show RepliesAt M (M.steps b armed a (.reply y)).2 p a H pos (M.steps b armed a (.reply y)).1 inner l seed
      by_cases z : H.l.n = 0
      · cases pos with
        | early k lock => exact replies_first g z armed one
        | late => have := sh.count.1; omega
        | stored => have : H.l.n = 8 := sh.count; omega
      rw [(wishes G M b).2.2.2.2 armed a _ (.inr (h.1.depth ▸ z))]
      cases pos with
      | early k lock => exact replies_early further g z armed
      | late => exact replies_late further g armed
      | stored => exact replies_stored further g armed
    rests := fun b p a armed y h => ⟨fun _ => ⟨h.task, h.ok, h.old, h.sound, h.live, h.depth, h.owns, h.new, h.paired, h.batch, h.run⟩,
      fun b' g => ⟨h.task, h.ok, h.old, h.sound, h.live, h.depth, ((wishes G M b).2.2.2.1 b' a.ring g h.owns).1, h.new, h.paired, h.batch, h.run⟩,
      steps_other h.task armed, fun z e hz => by
        subst e
        refine ⟨steps_fails hM.laid.ok h.task h.live (fun _ => h.waits) (h.new.trans (by rw [h.task])) (fun _ => h.paired) armed hz, fun inner l hp => ?_⟩
        rw [(wishes G M b).2.2.2.2 armed a _ (.inr (by have := h.depth; omega))]
        exact ⟨rfl, h.replies hM.laid.ok armed hz hp⟩⟩ }⟩
end Refine.MoulinHelpedSealed.ChosenMoves
