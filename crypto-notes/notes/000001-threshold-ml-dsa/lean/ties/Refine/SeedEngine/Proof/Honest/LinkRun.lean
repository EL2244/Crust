import Refine.SeedEngine.Proof.Honest.LinkRunSteps
import Refine.SeedEngine.Proof.Honest.Link
/-! # Dealers deal truly in a run -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.LinkRun
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Batch.Proof.Whole
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {T : Table} {aes : Cipher} {k : ℕ → keys.Keys} {done : ℕ} {g : Bytes} {x z x' y : ℕ → Party} {m reply : ℕ → Bytes}
  {c c' : Coordinator} {d : Dealer}

structure Base (P : Plan) (x : ℕ → Party) (c : Coordinator) (id : Bytes) (done : ℕ) : Prop where
  state : ∀ j ∈ allTargets P, (x j).plan = P ∧ (x j).me = j ∧ (x j).done = done ∧ (x j).rid = id
  next : c.next = some (done + 1)
/-- What holds of the link at all preparers. -/
structure All (P : Plan) (T : Table) (a : ℕ) (id : Bytes) (x : ℕ → Party) (n : ℕ) : Prop where
  did : ∃ g3, ∀ j ∈ members (preparers P), ∃ y, Did P T a id g3 j n (x j) y
  pre : ∀ d ∈ dealers P, ∀ u ∈ d.sums.val, T.values u.nu_bits.val = bitsOfN T.mem u
  reply : 2 * (a + 4) ≤ n → ∀ d ∈ dealers P, replyAt P T.mem d.list.val = (T.values (listWire P d)).sub (T.values (listMask P d))

theorem joined {key s q held b m y} (e1 : start key s q held P = .ok (b, m)) (e2 : b.take aes key b.kept = .ok (.ok (), y)) :
    y.plan = P ∧ y.me = key.me.val ∧ y.done = 0 ∧ y.rid = rid q held ∧
      (P.link.isSome → y.link = some (.start P) ∧ ∃ a, StartNeeds P key.me.val a ∧ y.mem = linkStart P key.me.val a) := by
  have st : b.plan = P ∧ b.me = key.me.val ∧ b.done = 0 ∧ b.rid = rid q held ∧ b.stage = .Joined := by
    unfold start at e1
    split at e1
    · rw [← (Prod.mk.inj (Except.ok.inj e1)).1]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · cases e1
  obtain ⟨s1, s2, s3, s5, s9⟩ := st
  obtain ⟨b', e3, e4⟩ := halts_map.1 e2
  obtain ⟨e5, e6⟩ := Prod.mk.inj (Party.ends_ok e4)
  rw [← e6]
  split at e3
  · unfold Party.joined at e3
    split at e3
    · rw [← halts_pure.1 e3] at e5; cases e5
    split at e3
    · rw [← halts_pure.1 e3] at e5; cases e5
    dsimp only at e3
    split at e3
    · rw [← halts_pure.1 (need_bind.1 e3).2]
      exact ⟨s1, s2, s3, s5, fun _ => ⟨by rw [s1], _, s1 ▸ s2 ▸ (need_bind.1 e3).1, by rw [s1, s2]⟩⟩
    · rename_i c
      rw [← halts_pure.1 e3]
      exact ⟨s1, s2, s3, s5, fun d => absurd (s1 ▸ d) c⟩
  · rw [if_neg (by rw [s9]; simp)] at e3
    rw [← halts_pure.1 e3] at e5; cases e5

theorem prepare_alike {b b' : Party} (e : b.prepare = .ok (.ok (), b')) : Alike b b' := by
  obtain ⟨u, w, s1, s2, -, rfl⟩ := prepare_parts e
  refine s1.1.trans (.trans (b := w) ?_ ⟨rfl, rfl, rfl, rfl, rfl, fun y h => ⟨y, h, rfl⟩⟩)
  split at s2
  · rcases weigh_parts s2 with ⟨-, e⟩ | ⟨t, i, a, -, -, -, e⟩ <;> rw [e]
    · exact .refl _
    · exact ⟨rfl, rfl, rfl, rfl, rfl, fun y h => ⟨y, h, rfl⟩⟩
  · rw [← halts_pure.1 s2]; exact .refl _

variable (ok : RunOk P) (hP : OnFields P) (L : LinkOk P) (dl : Dealing P) {l : Link} (hl : P.link = some l) {id : Bytes}
include ok hP L dl hl
theorem all_prepare {r} (B : Base P x c id done) (h : All P T l.after.val id x (2 * done))
    (e : ∀ j ∈ allTargets P, (x j).prepare = .ok (.ok (), z j) ∧ T.Covers j (z j).mem)
    (S : ∀ j ∈ allTargets P, (z j).done + 1 = r ∧ (z j).g = c.g) :
    r = done + 1 ∧ Base P z c id done ∧ All P T l.after.val id z (2 * done + 1) := by
  have al (j) (hj : j ∈ allTargets P) := prepare_alike (e j hj).1
  obtain ⟨g3, hd⟩ := h.did
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) hP.preparers_card)
  refine ⟨by rw [← (S j (target_of hj)).1, (al j (target_of hj)).done, (B.state j (target_of hj)).2.2.1],
    ⟨fun j hj => ?_, B.next⟩, ⟨if done = l.after.val + 3 then c.g else g3, fun j hj => ?_⟩, h.pre, fun _ => h.reply (by omega)⟩
  · obtain ⟨s1, s2, s3, s4⟩ := B.state j hj
    exact ⟨(al j hj).plan.trans s1, (al j hj).me.trans s2, (al j hj).done.trans s3, (al j hj).rid.trans s4⟩
  · have tj := target_of hj
    obtain ⟨s1, s2, s3, s4⟩ := B.state j tj
    obtain ⟨y, hy⟩ := hd j hj
    have := hy.prepare ok hP L dl hl s1 s2 s3 s4 hj (e j tj).1 (e j tj).2
    rwa [← (al j tj).g, (S j tj).2] at this

theorem all_going (F : FlowOk P) (pl : Placed P) (me : ∀ j ∈ allTargets P, (k j).me.val = j) (h : Going aes P k T x c) :
    ∃ id done, Base P x c id done ∧ All P T l.after.val id x (2 * done) := by
  induction h with
  | join s q held x m y u h cov =>
    have J (j) (hj : j ∈ allTargets P) := joined (h j hj).1 (h j hj).2
    refine ⟨rid q held, 0, ⟨fun j hj => ⟨(J j hj).1, (J j hj).2.1.trans (me j hj), (J j hj).2.2.1, (J j hj).2.2.2.1⟩, rfl⟩,
      ⟨[], fun j hj => ⟨_, ((J j (target_of hj)).2.2.2.2 L.link.1).1, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩,
      fun d hd v hv => ?_, by omega⟩
    have D := L.dealers d hd
    have t := target_of (owner_prepares hP L D)
    obtain ⟨-, a, nd, ea⟩ := (J _ t).2.2.2.2 L.link.1
    have cv := cov _ t
    rw [me _ t] at nd ea
    rw [ea, linkStart, dealsOnce_holds P dl.once d hd] at cv
    have a1 := cv.values v.nu.val
    have a2 := cv.values v.nu_bits.val
    rw [(enterN_at D a v hv).1] at a1
    rw [(enterN_at D a v hv).2] at a2
    rw [← a2 nofun]
    unfold bitsOfN nuAt
    rw [a1 (nd d hd rfl _ (List.mem_map_of_mem hv))]
    rfl
  | gift x c j b _ e ih =>
    obtain ⟨id, done, B, ⟨g3, hd⟩, h2, h3⟩ := ih
    refine ⟨id, done, ⟨fun i hi => ?_, B.next⟩, ⟨g3, fun i hi => ?_⟩, h2, h3⟩ <;> by_cases c : i = j
    · subst c; rw [Function.update_self]; cases e <;> exact B.state i hi
    · rw [Function.update_of_ne c]; exact B.state i hi
    · subst c
      rw [Function.update_self]
      obtain ⟨y, hy⟩ := hd i hi
      exact hy.gift hl (B.state i (target_of hi)).1 (B.state i (target_of hi)).2.2.1 e
    · rw [Function.update_of_ne c]; exact hd i hi
  | settle x c j _ e ih =>
    obtain ⟨id, done, B, ⟨g3, hd⟩, h2, h3⟩ := ih
    have : (x j).settle.2 = (x j).form := by
      unfold Party.settle at e ⊢
      split
      · rfl
      · rename_i d; rw [if_neg d] at e; cases e
    rw [this]
    refine ⟨id, done, ⟨fun i hi => ?_, B.next⟩, ⟨g3, fun i hi => ?_⟩, h2, h3⟩ <;> by_cases c : i = j
    · subst c; rw [Function.update_self]; exact B.state i hi
    · rw [Function.update_of_ne c]; exact B.state i hi
    · subst c
      rw [Function.update_self]
      obtain ⟨y, h⟩ := hd i hi
      exact ⟨y, h.link, h.quot, by omega, h.note, h.list, h.coin, h.rows⟩
    · rw [Function.update_of_ne c]; exact hd i hi
  | round x c z x' y m reply c' r _ e S hr ec took ih =>
    obtain ⟨id, done, B, A⟩ := ih
    obtain ⟨rfl, B', ⟨g3, hd⟩, h2, h3⟩ := all_prepare ok hP L dl hl B A e fun j hj => ⟨(S.state j hj).2.1, (S.state j hj).2.2.1⟩
    obtain ⟨g, nx, u⟩ := c
    obtain rfl : nx = some (done + 1) := B.next
    have facts (j) (hj : j ∈ allTargets P) : (y j).mem = (x' j).afterReply (reply j) ∧
        (∀ i < (places P (done + 1)).length, (x' j).openedAt (reply j) i ≠ none) ∧
        (y j).plan = P ∧ (y j).me = j ∧ (y j).done = done + 1 ∧ (y j).rid = id := by
      obtain ⟨b, a1, a2⟩ := S.round hj hr
      obtain ⟨s1, s2, s3, s4⟩ := B'.state j hj
      obtain ⟨-, -, -, parts, -, -, a3⟩ := Party.round_ok (s1 ▸ hP) (by rw [s1]; omega) a1
      have t : (x' j).stage = .Sent ∧ (x' j).plan = P ∧ (x' j).me = j ∧ (x' j).done = done ∧ (x' j).rid = id := by
        rw [a2, a3]; exact ⟨rfl, s1, s2, s3, s4⟩
      obtain ⟨o, link, cs, i, -, -, e2⟩ := took_facts (t.2.1 ▸ hP.unguarded) t.1 (took j hj).1
      rw [t.2.1, t.2.2.2.1] at o
      rw [e2]
      exact ⟨rfl, o, t.2.1, t.2.2.1, congrArg (· + 1) t.2.2.2.1, t.2.2.2.2⟩
    have thr : Through P T aes k done g z x' m reply fun j => (y j).mem :=
      ⟨S, hr, ⟨u, c', ec⟩, fun j hj => (e j hj).2, fun j hj => ⟨(took j hj).2, (facts j hj).1, (facts j hj).2.1⟩⟩
    refine ⟨id, done + 1, ⟨fun j hj => (facts j hj).2.2, ?_⟩, ⟨g3, fun j hj => ?_⟩, h2, fun _ d hd => ?_⟩
    · obtain ⟨_, c2, _, e1, e2, -⟩ := Honest.roundPasses_of padsCancel_holds aes P k _ g z x' m u S hr
      rw [← e2, ← (Prod.mk.inj (ec.symm.trans e1)).2]
    · obtain ⟨w, hw⟩ := hd j hj
      exact hw.take hP F pl L hl (target_of hj) thr (took j (target_of hj)).1
    · by_cases c : done = l.after.val + 3
      · have D := L.dealers d hd
        obtain ⟨lt, kind, ring, -⟩ := D.list
        have hp : d.list.val ∈ places P (done + 1) := (hP.mem_places (by omega) hr).2
          ⟨lt, by rw [((F.link l hl).2.2.2.2 d hd).2.2.2.2.2, c]⟩
        rw [after_public hP pl thr hp (Relay.unpacked_of_kind hP.toPlain lt (by rw [kind]; nofun) (by rw [kind]; nofun))
          (by rw [kind]; nofun) (by rw [IsLoose, kind]; nofun) (by rw [ring]; nofun) (list_facts hP D).2.2.2.2.1,
          Replies.input_sum S hr thr.before hp kind, (list_facts hP D).2.2.2.2.2]
      · exact h3 (by omega) d hd
omit ok hP L dl hl

theorem link_runs {r y} (ok : RunOk P) (hP : OnFields P) (F : FlowOk P) (pl : Placed P) (dl : Dealing P) (wi : T.Wired P)
    (me : ∀ j ∈ allTargets P, (k j).me.val = j) (go : Going aes P k T x c)
    (e : ∀ j ∈ allTargets P, (x j).prepare = .ok (.ok (), z j) ∧ T.Covers j (z j).mem)
    (S : ∀ j ∈ allTargets P, (z j).done + 1 = r ∧ (z j).g = c.g) (ha : HoldAll P z y) {l} (hl : P.link = some l) (hr : l.after.val + 4 < r) :
    (∃ g χ, ∀ d ∈ dealers P, DealsTruly P y g χ T.mem d ∧ DealerRows P T.values d) ∧
    (TiesHold P y T.mem 0 → ∑ s ∈ Finset.range P.terms.slots.val, gapOf P y T.mem s = 0) ∧
    (TiesHold P y T.mem 1 → ∑ s ∈ Finset.range P.terms.slots.val, gapOfP P y T.mem s = 0) := by
  obtain ⟨sh, hy⟩ := ha
  have L : LinkOk P := by have := ok.link; rw [if_pos (by simp [hl])] at this; exact this.1
  obtain ⟨id, done, B, al⟩ := all_going ok hP L dl hl F pl me go
  obtain ⟨rfl, -, ⟨g, hd⟩, pre, rep⟩ := all_prepare ok hP L dl hl B al e S
  have did (j) (hj : j ∈ members (preparers P)) : ∃ w, Did P T l.after.val id g j (2 * done + 1) (z j) w ∧
      bitsOfK P w = bitsOfK P y ∧ noteOf P w = noteOf P y ∧ enterList P w = enterList P y ∧ rowsOf P w = rowsOf P y := by
    obtain ⟨w, hw⟩ := hd j hj
    exact ⟨w, hw, same (hy j hj w hw.link).1 (hy j hj w hw.link).2⟩
  have given {w : ℕ} (hw : w < P.nodes.val.length) (h : (node P w).op ≠ .Given) : ¬ Spread P w := fun c => h ((pl.sums w hw).2.2.1 c)
  have truly (d) (hd : d ∈ dealers P) : DealsTruly P y g (coinOf P T id) T.mem d := by
    have D := L.dealers d hd
    obtain ⟨w, h, e0, e1, e2, -⟩ := did _ (owner_prepares hP L D)
    obtain ⟨w1, ⟨a, b, w2⟩, -⟩ := list_facts hP D
    refine ⟨fun u hu => ⟨pre d hd u hu, e0 ▸ h.quot (by omega) d hd rfl u hu, e1 ▸ h.note (by omega) d hd rfl u hu⟩,
      e2 ▸ h.list (by omega) d hd rfl, ?_, rep (by omega) d hd⟩
    have := (wi.shared _ w1.1 (given w1.1 (by rw [w2]; nofun))).1
    rwa [w1.2.1, w1.2.2] at this
  refine ⟨⟨g, coinOf P T id, fun d hd => ⟨truly d hd, ?_⟩⟩, gapZero_holds P y T.mem hP L wi.typed
    (fun i hi w hw => (wi.shared w ((L.ties i hi).2 w hw).1 (pl.link.2 i hi w hw)).1.there) fun d hd u hu => ⟨rfl, ((truly d hd).sums u hu).2.2⟩⟩
  have D := L.dealers d hd
  obtain ⟨⟨⟨L1, m1, -, -, p1, -, q1, -, s1⟩, L2, m2, -, -, p2, -, -, s2⟩, sl, -, lf⟩ := dl.wires d hd
  obtain ⟨hold1, hold2⟩ := honestRows_holds P y g (coinOf P T id) T.mem hP L dl.apart sh wi.typed d hd (fun _ _ => rfl) (truly d hd)
  obtain ⟨-, -, w3, w4, -⟩ := list_facts hP D
  obtain ⟨first, last⟩ := (linkShares_holds P y g (coinOf P T id) (seat T) T.mem (preparers P) P.terms.f.val dl.apart fun _ _ => rfl).1 d hd
    (by have := wi.shared _ w3.1 (given w3.1 (by rw [w4]; nofun)); rwa [Table.Shares, sl] at this)
    fun w hw => wi.shared w (by obtain ⟨_, t⟩ := Link.leaf_is L D hw; exact t.1) (lf w hw)
  have pts (j) (hj : j ∈ members (preparers P)) (w) (hw : w ∈ [d.left.val, d.right.val, d.claims.val, d.last.val]) :
      (rowsOf P y g (coinOf P T id) (seat T j)).points w = T.points j w := by
    obtain ⟨_, h, -, -, -, e3⟩ := did j hj
    rw [← e3, h.rows (by omega) d hd w hw]
  have card : P.terms.f.val < (members (preparers P)).card := by have := hP.parties.2.2.1; omega
  have val (w) (hw : w ∈ [d.left.val, d.right.val, d.claims.val]) : T.values w = (rowsOf P y g (coinOf P T id) T.mem).points w := by
    obtain ⟨a1, a2⟩ := pl.lines L1 m1 _ s1 w (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> simp [formWires, p1, q1])
    have wire : IsWire P w .K d.depth.val := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      exacts [D.rows.1.1, D.rows.2.1.1, D.rows.2.2.1.1]
    have := wi.shared w wire.1 a2
    rw [Table.Shares, wire.2.1, wire.2.2, a1] at this
    exact shares_unique hP card this ((first w hw).congr (fun j hj => pts j hj w (by simp at hw ⊢; tauto)) rfl)
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [val _ (by simp), val d.right.val (by simp), val d.claims.val (by simp), ← hold1]
    exact ((first _ (by simp)).1.mul_at (first d.right.val (by simp)).1 i).1.symm
  · have lt : ∀ j ∈ members (preparers P), j < P.terms.n.val := fun j hj => lt_of_member hP.preparers_lt hj
    have ap := fun a ha b hb => apartE hP.terms (lt a ha) (lt b hb)
    rw [(Joined.rows_at dl.apart hd T.mem).2.2.2] at hold2
    rw [Vec.ks, Link.list_range] at hold2
    refine Eq.trans (Finset.sum_congr rfl fun s hs => ?_) hold2
    have hs := Finset.mem_range.1 hs
    have a1 := (wi.spread d.last.val ⟨L2, m2, s2, by rw [p2]; rfl⟩ s hs).1.interp ap card
    have a2 := ((last s).congr (y' := fun j => (T.points j d.last.val).ks.getD s 0)
      (fun j hj => congrArg (fun v : Vec => v.ks.getD s 0) (pts j hj _ (by simp))) rfl).interp ap card
    rw [← a1, a2]
    dsimp only
    rw [(Joined.rows_at dl.apart hd T.mem).2.2.2]
    simp [Vec.ks, List.getD_eq_getElem?_getD, hs]
theorem _root_.Refine.SeedEngine.Batch.Proof.linkRuns_holds : LinkRuns := fun _ _ _ _ _ _ _ _ _ _ ok hP F pl dl wi ⟨⟨_, go, e⟩, S⟩ ha _ =>
  link_runs ok hP F pl dl wi (fun j hj => (S.outgoing.keys j hj).1) go e (fun j hj => ⟨(S.state j hj).2.1, (S.state j hj).2.2.1⟩) ha

end Refine.SeedEngine.Batch.Proof.LinkRun
