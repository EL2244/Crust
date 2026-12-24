import Refine.MoulinMajorityFull.Proof.LinkSendEnt
import Refine.MoulinMajorityFull.Proof.LinkSendFour
import Refine.MoulinMajorityFull.Proof.LinkSendHead
import Refine.MoulinMajorityFull.Proof.LinkSendReply
import Refine.MoulinMajorityFull.Proof.LinkSendSend
import Refine.MoulinMajorityFull.Proof.LocalCode
open Common Refine.MoulinMajorityFull.LinkSend _root_.Rust MoulinMajority
open moulin_majority_full.link
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup} [X : MoulinMajority.Rust.Ext]

theorem exec_afterSend (sent : Option Bytes) (lock : Bool) (H : Here G) (l : Line) :
    exec X.toTables (Run.prog (Here.afterSend sent lock) H) l =
      match l.trade sent with
      | (some none, l') => exec X.toTables (Run.prog (Here.ended lock : Run G (Last (Landing G))) H) l'
      | (some (some (c, p, _)), l') => exec X.toTables (Run.prog (Last.done <$> Here.takeHead c p) H) l'
      | (none, l') => (.stop, l') := by
  unfold Here.afterSend Here.waitPiece
  rw [LawfulMonad.bind_assoc]
  erw [exec_run_trade]
  rcases l.trade sent with ⟨_ | _ | ⟨c, p, n⟩, l'⟩
  · rfl
  · show exec X.toTables (Run.prog (Here.ended lock >>= _) H) l' = _
    rw [Here.ended_bind]
  · show exec X.toTables (Run.prog (pure (c, p) >>= _) H) l' = _
    rw [pure_bind]

omit X in
theorem exec_run_map {α β : Type} (T : Tables) (g : α → β) (x : Run G α) (H : Here G) (l : Line) :
    exec T (Run.prog (g <$> x) H) l = match exec T (Run.prog x H) l with
      | (.ok (.ok (a, H')), l') => (.ok (.ok (g a, H')), l') | (.ok (.error e), l') => (.ok (.error e), l')
      | (.stop, l') => (.stop, l') | (.spent, l') => (.spent, l') := by
  rw [map_eq_bind_pure_comp, exec_run_bind]
  rcases exec T (Run.prog x H) l with ⟨(e | ⟨a, H'⟩) | _ | _, l'⟩ <;> rfl

def isCommit : Step → Bool | .commit => true | _ => false

omit X in
theorem replyFields_eq (bare : Bool) (fs : List (MoulinMajority.Field G)) : replyFields bare fs = replyFieldsOf bare fs := by
  unfold replyFields replyFieldsOf
  cases bare
  · rfl
  · simp only [if_true]
    all_goals congr 1

theorem trade_meets {x : link.Link} {H : Here G} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s)
    {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)} {b : Message G} {echo : Finset (Party G)}
    {lists spread : Bool} {step : Step} (hF : RoundC X.toTables fs dt H b echo lists spread step)
    (hok : RoundOkS H s b echo lists spread step) (hfit : FormFits fs H step) (htf : TradeFits fs H s step)
    (hshort : ShortLine (lineOf x))
    {m : Bytes} (hm : Yields X.toTables ((H.staged step).message b) m) :
    Meets X.toTables lineOf endKind (x.trade fs dt)
      ((Here.afterSend (if (H.staged step).Sends then some m else none) (isCommit step)).run
        (sentRun H b echo lists spread step)) (lineOf x)
      (fun t x' v => ShortLine (lineOf x') ∧ x' = { x with line := x'.line } ∧ ∃ ld y, t = .Ok ld ∧ v.1 = Last.done y ∧
        SendOutC fs ld v.2 y ∧ HeadFrame H v.2 spread y ∧ TagsPass X.toTables H b echo lists spread step y ∧
        SendKept x x' H v.2 b step y ∧
        v.2.l.digest = List.ofFn (X.hashOf "view" [if H.l.n = 0 then v.2.l.sid else H.l.digest, bytes ld.reply.common.val.val]) ∧
        (H.l.n = 0 → v.2.l.sid = List.ofFn (X.hashOf "rid" (H.l.parts ++ (H.l.task.partyList ++ H.l.task.receiverList).map y.x.bytes))) ∧
        ∀ e ∈ ld.held.val, e.val = []) := by
  intro _
  obtain ⟨⟨msg, lst⟩, hml, hmsg, hlst⟩ := spec_imp_exists (Link.form_spec f.ok hx f.task f.points f.small hF hfit)
  have hmb : bytes msg.val = m := yields_eq hmsg hm
  obtain ⟨sd, hsd, hsdv⟩ := spec_imp_exists (wire_senders_spec (alloc.vec.Vec.deref fs))
  obtain ⟨rg, hrg, hrgv⟩ := spec_imp_exists (quorum_places_spec hx.group f.small sd)
  obtain ⟨hpl, hseat⟩ := place_of hx
  obtain ⟨kept, hfk⟩ := hF.fields
  have hsentEq : link.line.sent (sentCode rg x.place msg) = (if (H.staged step).Sends then some m else none) := by
    have hr' : x.quorum.val.places (sendersOf fs.val) = .ok rg := by rw [← Code.deref_val fs, ← hsdv]; exact hrg
    have hiff := places_senders_iff f.task hx.group f.small hfk htf.fromParty htf.newRounders hr' hpl
    rw [hseat] at hiff
    replace hiff := hiff.trans (show _ ↔ (H.staged step).Sends from
      ⟨fun ⟨g, m, s⟩ => ⟨g, (codeFields_sub _).subset m, s⟩, fun ⟨g, m, s⟩ => ⟨g, mem_codeFields_sent m s, s⟩⟩)
    unfold sentCode
    by_cases hS : (H.staged step).Sends
    · have hc := hiff.2 hS
      rw [if_pos hS, if_pos (by constructor <;> scalar_tac)]
      simp [link.line.sent, hmb]
    · rw [if_neg hS, if_neg (fun hc => hS (hiff.1 ⟨by scalar_tac, by scalar_tac⟩))]
      rfl
  erw [exec_afterSend]
  rw [← hsentEq]
  rcases htr : Line.trade (lineOf x) (link.line.sent (sentCode rg x.place msg)) with
    ⟨_ | _ | ⟨c, p, n⟩, l'⟩
  · intro _
    obtain ⟨y, hy, rfl⟩ := spec_imp_exists (trade_err_spec hml hsd hrg (wait_stop htr))
    exact ⟨_, _, hy, rfl, .fail, by simp [endKind]⟩
  · simp only []
    erw [(ended_ends (β := Last (Landing G)) X.toTables (isCommit step) (sentRun H b echo lists spread step) l').1]
    have hshow : (s = .shows ∧ H.bare = false) ↔ (H.l.task.attempts ≠ 0 ∧ H.l.n ≠ 0 ∧ H.l.runBelow.isLeft ∧ ¬ isCommit step = true ∧
        H.bare = false) := by
      have := hok.shows; cases step <;> simpa [isCommit] using this
    by_cases hc : (sentRun H b echo lists spread step).l.task.attempts ≠ 0 ∧ (sentRun H b echo lists spread step).l.n ≠ 0 ∧
        (sentRun H b echo lists spread step).l.runBelow.isLeft ∧ ¬ isCommit step = true ∧ (sentRun H b echo lists spread step).bare = false
    · rw [if_pos hc]; erw [if_pos hc]
      obtain ⟨hs1, hs2⟩ := hshow.2 hc
      have hmode : x.mode = DISCLOSES := by
        apply (UScalar.eq_equiv _ _).2
        rw [hx.mode]; unfold DISCLOSES; simp [modeOf, hs1, hs2]
      have hx' : LinkIs ({ x with line := l' } : link.Link) H s := linkIs_line hx l'
      obtain ⟨own, ho, hown⟩ := spec_imp_exists (link.Link.own_run_keys_spec f hx' hc.2.1 fun _ _ => htf.runs hs1)
      rw [if_neg (by rw [hs1]; decide)] at hown
      have hseeds : bytes x.seeds.val = H.seeds.flatten := hx.seeds hs1
      have hlen : x.seeds.val.length + own.val.length ≤ Usize.max := by
        rw [← bytes_length, ← bytes_length own.val, hseeds, hown, ← List.length_append]; exact htf.shows
      obtain ⟨y, hy, rfl⟩ := spec_imp_exists (trade_err_spec hml hsd hrg (wait_end_show htr hmode ho hlen))
      refine ⟨_, _, hy, ?_, by simp [endKind]⟩
      simp only [lineOf, hseeds, hown]
      rfl
    · rw [if_neg hc]; erw [if_neg hc]
      have hmode : x.mode ≠ DISCLOSES := by
        intro e
        have := congrArg UScalar.val e
        rw [hx.mode] at this
        unfold DISCLOSES at this
        unfold modeOf at this
        split_ifs at this with h1 h2
        · simp at this
        · exact hc (hshow.1 ⟨h2, by simpa using h1⟩)
        · simp at this
      obtain ⟨y, hy, rfl⟩ := spec_imp_exists (trade_err_spec hml hsd hrg (wait_end_fail htr hmode))
      exact ⟨_, _, hy, rfl, by simp [endKind]⟩
  · simp only []
    have hin : Answer.got (some (c, p, n)) ∈ (lineOf x).past := by
      obtain ⟨rest, e, -, -⟩ := trade_some htr; rw [e]; exact List.mem_cons_self
    obtain ⟨h1, h2, h3⟩ := hshort c p n hin
    obtain ⟨y0, hy0, rep, hy0e, hrc, hrp⟩ := spec_imp_exists (wait_reply htr (by omega) (by omega) h3)
    subst hy0e
    have hw : x.wait (sentCode rg x.place msg) ⦃ y => y = (.Ok rep, { x with line := l' }) ⦄ := by
      rw [hy0]; exact (spec_ok _).2 rfl
    have hmode : x.mode.val = 2 ↔ H.bare = true := by
      rw [hx.mode]; unfold modeOf; split_ifs <;> simp_all
    have hloop2 : ∀ ld cx, cutAt H.bare (sentRun H b echo lists spread step).l (bytes rep.common.val.val) (bytes rep.private.val) = some cx →
        ListedPasses cx (sentRun H b echo lists spread step).l.party (codeFields (H.staged step).l.fields) dt.val →
        LandedAt ld H.l.task (sentRun H b echo lists spread step).l.n kept (codeFields (H.staged step).l.fields) (bytes rep.common.val.val) (bytes rep.private.val) →
        ld.fields = fs → ld.place = x.place → H.bare = false →
        ∃ y, ({ x with line := l' } : link.Link).trade_loop2 ld 0#usize = Aeneas.Std.Result.ok y := by
      intro ld cx hcx _ hld hfs hpl' hb
      rw [hb] at hcx
      obtain ⟨y, hy, -⟩ := trade_t4 f hx hb hF hok htf.tagN (hF.cleared.first htf.first) htf.sorted (htf.keys hb) hld hfs hpl' hcx
        (spoiled_yields (sentRun H b echo lists spread step) cx) l'
      exact ⟨y, hy⟩
    obtain ⟨yc, hyc, hP⟩ := spec_imp_exists (trade_reply_spec hml hsd hrg hw f.ok hx.group f.small f.task
      (l := (sentRun H b echo lists spread step).l) rfl rfl rfl hF.cleared hfk H.bare hmode hpl hseat
      (by rw [filter_codeFields _ fun _ => rfl]; exact hok.listed) hlst
      (fun c hc => hfit.vecs c hc) ⟨common_count (l := (H.staged step).l) hF.cleared (htf.pieces H.bare).1 (by
        have := allParties_length_le f.ok f.task; have := Code.usize_big; simp only [allParties, List.length_append, Here.staged_t] at *; omega),
        by rw [reply_codeFields, replyFields_eq]; exact (htf.pieces H.bare).2⟩
      (by rw [Cleared.common (fs := (sentRun H b echo lists spread step).l.fields) hF.cleared, reply_codeFields, replyFields_eq]; exact htf.forms H.bare) (by rw [hrc, hrp]; exact ⟨h1, h2⟩) hloop2)
    rw [hrc, hrp] at hP
    erw [exec_run_map]
    rcases hcx : cutAt H.bare (sentRun H b echo lists spread step).l c p with _ | cx
    · rw [hcx] at hP
      erw [(takeHead_cut_none X.toTables c p (sentRun H b echo lists spread step) l' hcx).1]
      subst hP
      exact ⟨_, _, hyc, rfl, by simp [endKind]⟩
    · rw [hcx] at hP
      obtain ⟨ld, hld, hldf, hldp, hheld, hT2, hbareOk, hT4⟩ := hP
      obtain ⟨ent, hentY, hentIff⟩ := listed_ent hF hcx
      let badS := ((cx.ps.filter (spotTest (sentRun H b echo lists spread step) cx)).map (·.1.2)).toFinset
      have hbadY : Yields X.toTables (if (sentRun H b echo lists spread step).bare then pure ∅
          else (sentRun H b echo lists spread step).spoiled cx) (if H.bare then ∅ else badS) := by
        have hb0 : (sentRun H b echo lists spread step).bare = H.bare := rfl
        rw [hb0]
        by_cases hb : H.bare = true
        · simp only [hb, if_true]
          exact fun l => endsP_pure _ l
        · simp only [hb, Bool.false_eq_true, if_false]
          exact spoiled_yields _ cx
      erw [(takeHead_ends X.toTables c p (sentRun H b echo lists spread step) l' cx hcx ent hentY _ hbadY).1]
      by_cases hlp : ListedPasses cx H.l.party (codeFields (H.staged step).l.fields) dt.val
      · have hpass := hentIff.1 hlp
        rw [takeHeadOut_pass X.toTables c (sentRun H b echo lists spread step) cx ent _ l' hpass]
        have hnT2 := listsPass_headT2 hok.listsPass hcx hentY hpass
        unfold headOut
        rw [if_neg hnT2]
        rw [show (Finset.min _ : Option (Party G)) = blameOf (sentRun H b echo lists spread step)
          (sentRun H b echo lists spread step).echo (if H.bare = true then ∅ else badS) from rfl]
        rcases hj : blameOf (sentRun H b echo lists spread step) (sentRun H b echo lists spread step).echo
          (if H.bare = true then ∅ else badS) with _ | j
        · dsimp only
          have hyc' : yc = (.Ok ld, { x with line := l' }) := by
            by_cases hb : H.bare = true
            · exact hbareOk hlp hb
            · have hbf : H.bare = false := by simpa using hb
              obtain ⟨y, hy, hym⟩ := trade_t4 f hx hbf hF hok htf.tagN (hF.cleared.first htf.first) htf.sorted (htf.keys hbf) hld hldf hldp
                (by rw [← hbf]; exact hcx) (spoiled_yields _ cx) l'
              have hbl : blameOf (sentRun H b echo lists spread step) echo badS = none := by
                have h' := hj
                simp only [hbf, Bool.false_eq_true, if_false] at h'
                exact h'
              rw [hbl] at hym
              have := hT4 hlp hbf
              rw [hy] at this
              have e : y = yc := by simpa using this
              rw [← e]; exact hym
          subst hyc'
          refine ⟨_, _, hyc, rfl, trade_short htr hshort, rfl, ld, _, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, hheld⟩
          · exact ⟨kept, c, p, hld, (cutReads_of hcx hF.cleared).fits, hldf, by rw [hldp]; exact hx.place, hcx⟩
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              ⟨{ pk := fun _ => [] }, auditOf X.toTables (sentRun H b echo lists spread step).l cx, c, rfl⟩,
              fun hsp => by simp [headList, sentRun, hsp],
              fun hn => by simp [headLink, sidOf, sentRun, Here.staged, hn],
              rfl, fun hsp => by simp [headList, sentRun, hsp], rfl, rfl, rfl⟩
          · intro hbf
            refine ⟨badS, spoiled_yields _ cx, ?_⟩
            have h' := hj
            simp only [hbf, Bool.false_eq_true, if_false, blameOf] at h'
            exact Finset.min_eq_top.1 h'
          · refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
            have hout : l'.out = (lineOf x).out := by
              have h := htr
              unfold Line.trade at h
              by_cases hst : (lineOf x).stopped = true
              · simp [hst] at h
              · rcases hp : (lineOf x).past with _ | ⟨a, rest⟩
                · simp [hst, hp] at h
                · cases a <;> simp [hst, hp] at h
                  obtain ⟨-, rfl⟩ := h
                  rfl
            exact hout
          · rw [hld.bytesC]
            rfl
          · intro hn0
            show sidOf X.toTables (sentRun H b echo lists spread step).l cx = _
            unfold sidOf
            rw [if_pos (show (sentRun H b echo lists spread step).l.n = 0 from hn0)]
            rfl
        · by_cases hb : H.bare = true
          · simp [hb, blameOf] at hj
          have hbf : H.bare = false := by simpa using hb
          have hbl : blameOf (sentRun H b echo lists spread step) echo badS = some j := by
            have h' := hj
            simp only [hbf, Bool.false_eq_true, if_false] at h'
            exact h'
          obtain ⟨y, hy, hym⟩ := trade_t4 f hx hbf hF hok htf.tagN (hF.cleared.first htf.first) htf.sorted (htf.keys hbf) hld hldf hldp
            (by rw [← hbf]; exact hcx) (spoiled_yields _ cx) l'
          rw [hbl] at hym
          have hyc' : yc = y := by
            have := hT4 hlp hbf
            rw [hy] at this
            simpa using this.symm
          subst hyc'
          obtain ⟨hy1, hy2⟩ := hym
          dsimp only
          by_cases ht : (sentRun H b echo lists spread step).l.task.attempts = 0
          · rw [if_pos ht]
            have ht' : ¬ H.l.task.attempts ≠ 0 := fun h => h ht
            rw [if_neg ht'] at hy2
            refine ⟨yc.1, yc.2, by rw [hyc], ?_, ?_⟩
            · rw [hy2]; rfl
            · rw [hy1]; simp [endKind]
          · rw [if_neg ht]
            have ht' : H.l.task.attempts ≠ 0 := ht
            rw [if_pos ht'] at hy2
            refine ⟨yc.1, yc.2, by rw [hyc], ?_, ?_⟩
            · rw [hy2]; rfl
            · rw [hy1]; simp [endKind]
      · have hex : ∃ y, cx.listed H.l.party = some y ∧ y.2 ≠ ent := by
          by_contra hno
          exact hlp (hentIff.2 fun y hy => by_contra fun hne' => hno ⟨y, hy, hne'⟩)
        obtain ⟨y, hy, hne⟩ := hex
        rw [takeHeadOut_fail X.toTables c (sentRun H b echo lists spread step) cx ent _ l' y hy hne]
        have hyc2 := hT2 hlp
        subst hyc2
        exact ⟨_, _, hyc, rfl, by simp [endKind]⟩
end Refine.MoulinMajorityFull
