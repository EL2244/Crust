import Refine.MoulinMajorityFull.Proof.LinkSendCount
import Refine.MoulinMajorityFull.Proof.LinkSendMeets
import Refine.MoulinMajorityFull.Proof.LinkSendNonces
import MoulinMajority.Proof.LinkPureField
open Common Refine.MoulinMajorityFull.LinkSend _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup} [X : MoulinMajority.Rust.Ext]

theorem Link.send_kept_spec' (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hn : H.l.n ≠ 0)
    (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task)
    {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)} {b : Message G} {echo : Finset (Party G)}
    {lists spread : Bool} {step : Step} (hF : RoundC X.toTables fs dt H b echo lists spread step) (hok : RoundOkS H s b echo lists spread step)
    (hfit : FormFits fs H step) (htf : TradeFits fs H s step) (hshort : ShortLine x.line) :
    Meets X.toTables (·.line) endKind (x.exchange fs dt) (StateT.run (Here.sendHead b echo lists spread step) H) x.line
      (fun t x' v => LinkIs x' v.2 s ∧ ShortLine x'.line ∧ ∃ ld y, t = .Ok ld ∧ v.1 = Last.done y ∧ SendOutC fs ld v.2 y ∧
        HeadFrame H v.2 spread y ∧ TagsPass X.toTables H b echo lists spread step y ∧ SendKept x x' H v.2 b step y ∧
        (∀ e ∈ ld.held.val, e.val = []) ∧ x'.round.val = x.round.val + 1) := by
  have f : LinkFits H.l.task := ⟨ok, ht, hnp, hs⟩
  obtain ⟨⟨msg, lst⟩, hml, hmsg, -⟩ := spec_imp_exists (Link.form_spec ok hx ht hnp hs hF hfit)
  refine meets_sendHead hmsg hok.reply ?_
  have hlock : commitOf step = isCommit step := by cases step <;> rfl
  rw [hlock, ← bind_pure (Here.afterSend _ (isCommit step))]
  change Meets X.toTables lineOf endKind (x.exchange fs dt) _ (lineOf x) _
  unfold link.Link.exchange
  refine meets_run_bind' (trade_meets f hx hF hok hfit htf hshort hmsg) ?_ ?_
  · rintro t L₁ a H₁ ⟨hsh, hL1, ld, y, rfl, rfl, hfo, hhf, htp, hkp, hdg, hrid, hheld⟩
    obtain ⟨kept', c', p', hlI, hcI, hfsI, hplI, hcutI⟩ := hfo
    have hfx : L₁.round = x.round := by rw [hL1]
    have hflb : L₁.round.val + 1 ≤ Usize.max := by
      obtain ⟨c0, hc0, -⟩ := htf.fromParty
      obtain ⟨kept0, hfk⟩ := hF.fields
      have hne : (H.staged step).l.fields ≠ [] := by
        intro e; rw [e] at hfk
        have := hfk.length_eq; simp [codeFields] at this
        rw [this] at hc0; simp at hc0
      have hcnt := fields_count (H.staged step).l hne
      have hfl := hx.round
      have hb := Code.usize_big
      change H.l.n + 1 - H.l.start ≤ 2 ^ 16 at hcnt
      rw [hfx]; omega
    obtain ⟨d, hd, hdv⟩ := spec_imp_exists (landed_digest_at hlI L₁.digest)
    obtain ⟨fl, hfl1, hfl2⟩ := spec_imp_exists (Usize.add_spec (x := L₁.round) (y := 1#usize) (by simpa using hflb))
    show Meets X.toTables lineOf endKind _ (pure (Last.done y, H₁)) (lineOf L₁) _
    refine meets_pure (t := .Ok ld) (L' := { L₁ with digest := d, round := fl }) ?_ rfl ?_
    · simp [branch_ok, hd, hfl1]
    · obtain ⟨hpassed, hlast, hflds, hat, hout, hkeys, hdeals⟩ := hkp
      refine ⟨?_, hsh, ld, y, rfl, rfl, ⟨kept', c', p', hlI, hcI, hfsI, hplI, hcutI⟩, hhf, htp,
        ⟨hpassed, hlast, hflds, hat, hout, hkeys, hdeals⟩, hheld, by rw [← hfx]; exact hfl2⟩
      have hn1 : H₁.l.n ≠ 0 := by rw [hhf.next]; omega
      rw [hL1]
      try dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hhf.t]; exact hx.group
      · rw [hhf.t, hhf.party]; exact hx.place
      · intro hb p j hp hj hk
        rw [hhf.bare] at hb; rw [hhf.t] at hp; rw [hhf.party] at hj; rw [hhf.keys] at hk ⊢
        exact hx.keys hb p j hp hj hk
      · intro _; rw [hhf.sid hn]; exact hx.sid hn
      · intro _
        have hdx : L₁.digest = x.digest := by rw [hL1]
        rw [hdv, hdg, if_neg (by rw [hhf.n] at *; exact hn), ← hlI.bytesC]
        rw [hdx, hx.digest hn]
        exact bytes_arr _ _
      · have h1 : (1#usize).val = 1 := rfl
        rw [hfl2, h1, hfx, hhf.start, hhf.next, hhf.n]
        exact hx.round.imp (by omega) fun h => ⟨h.1, by omega⟩
      · intro hs hn' p j hp hj
        rw [hhf.t] at hp; rw [hhf.t, hhf.party] at hj; rw [hhf.runs]
        exact hx.runs hs hn p j hp hj
      · exact hx.erased
      · exact hx.early
      · intro h; rw [hhf.seeds]; exact hx.seeds h
      · rw [hx.mode]; unfold modeOf; rw [hhf.bare]
      · intro h
        obtain ⟨h1, -, h3⟩ := hx.showing h
        exact ⟨by rw [hhf.t]; exact h1, hn1, by rw [hat]; exact h3⟩
  · intro t L₁ h hk
    cases t with
    | Ok v => simp [endKind] at hk
    | Err e => exact ⟨.Err e, by simp [branch_err, residual_err], hk⟩

theorem Link.open_kept_spec' (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hn : H.l.n = 0)
    (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task) (task : task.Task)
    {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)} {b : Message G} {echo : Finset (Party G)}
    {lists spread : Bool} {step : Step} (hF : Round X.toTables fs dt H b echo lists spread step) (hok : RoundOk H s b echo lists spread step)
    (hfit : FormFits fs H step) (htf : TradeFits fs H s step) (hshort : ShortLine x.line)
    (hrid : ∀ (c : Slice U8) (ns : List Bytes), bytes c.val = ns.flatten → (∀ y ∈ ns, y.length = 64) →
      ns.length = (allParties H.l.task).length → task.rid c ⦃ r => bytes r.val = List.ofFn (X.hashOf "rid" (H.l.parts ++ ns)) ⦄)
    (hruns : s ≠ .committed → ∀ p j, partyOfPlace H.l.task p = some j → j ∈ H.l.task.partners H.l.party →
      blockAt 64 p (bytes x.run_keys.val) = H.runs j)
    (hstart : H.l.start = 0) (hnon : (H.staged step).l.fields.head? = some .nonces) :
    Meets X.toTables (·.line) endKind (x.open task fs dt) (StateT.run (Here.sendHead b echo lists spread step) H) x.line
      (fun t x' v => LinkIs x' v.2 s ∧ ShortLine x'.line ∧ ∃ ld y, t = .Ok ld ∧ v.1 = Last.done y ∧ SendOut fs ld v.2 y ∧
        HeadFrame H v.2 spread y ∧ TagsPass X.toTables H b echo lists spread step y ∧ SendKept x x' H v.2 b step y) := by
  have f : LinkFits H.l.task := ⟨ok, ht, hnp, hs⟩
  obtain ⟨⟨msg, lst⟩, hml, hmsg, -⟩ := spec_imp_exists (Link.form_spec ok hx ht hnp hs hF.toC hfit)
  refine meets_sendHead hmsg hok.reply ?_
  have hlock : commitOf step = isCommit step := by cases step <;> rfl
  rw [hlock, ← bind_pure (Here.afterSend _ (isCommit step))]
  change Meets X.toTables lineOf endKind (x.open task fs dt) _ (lineOf x) _
  unfold link.Link.open
  refine meets_run_bind' (trade_meets f hx hF.toC hok.weak hfit htf hshort hmsg) ?_ ?_
  · rintro t L₁ a H₁ ⟨hsh, hL1, ld, y, rfl, rfl, hfo, hhf, htp, hkp, hdg, hrd, -⟩
    obtain ⟨kept', c', p', hlI, hfsI, hplI, hcutI⟩ := hfo.plain (by rw [hkp.fields]; exact hF.fields.choose_spec)
    have hyn : y.n = 0 := by rw [hhf.n, hn]
    have hflds := hkp.fields
    have hlI' : LandedIs ld H.l.task 0 kept' (H.staged step).l.fields c' p' := by
      rw [← hflds, ← hyn, ← hhf.t]; exact hlI
    obtain ⟨pc, hpc⟩ : ∃ pc, cutBy (formsOf (·.common H.l.task) (H.staged step).l.fields) c' = some pc := by
      have h1 := (cutAt_isSome_iff _ _ c' p').1 (by rw [hcutI]; rfl)
      rw [hflds] at h1
      have h2 : ({ H₁.l with n := y.n } : Link G).task = H.l.task := hhf.t
      rw [h2] at h1
      exact Option.isSome_iff_exists.1 h1.1
    have hcf : CommonFits H.l.task (H.staged step).l.fields c' := (Linking.Pure.cut_length hpc).symm
    obtain ⟨s0, hs0, hs0v, hs0l⟩ := spec_imp_exists (open_common_nonces hlI' hcf (l := { H₁.l with n := y.n }) hhf.t hflds hcutI
      hnon)
    obtain ⟨ra, hra, hrav⟩ := spec_imp_exists (hrid s0 ((H.l.task.partyList ++ H.l.task.receiverList).map y.x.bytes) hs0v
      (by intro z hz; obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz; exact hs0l j hj) (by simp [allParties]))
    obtain ⟨d, hd, hdv⟩ := spec_imp_exists (landed_digest_spec hlI ra)
    show Meets X.toTables lineOf endKind _ (pure (Last.done y, H₁)) (lineOf L₁) _
    refine meets_pure (t := .Ok ld) (L' := { L₁ with rid := ra, digest := d, round := 2#usize }) ?_ rfl ?_
    · simp [branch_ok, hs0, hra, hd]
    · obtain ⟨hpassed, hlast, hflds', hat, hout, hkeys, hdeals⟩ := hkp
      refine ⟨?_, hsh, ld, y, rfl, rfl, ⟨kept', c', p', hlI, hfsI, hplI, hcutI⟩, hhf, htp,
        ⟨hpassed, hlast, hflds', hat, hout, hkeys, hdeals⟩⟩
      have hn1 : H₁.l.n ≠ 0 := by rw [hhf.next]; omega
      rw [hL1]
      try dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hhf.t]; exact hx.group
      · rw [hhf.t, hhf.party]; exact hx.place
      · intro hb p j hp hj hk
        rw [hhf.bare] at hb; rw [hhf.t] at hp; rw [hhf.party] at hj; rw [hhf.keys] at hk ⊢
        exact hx.keys hb p j hp hj hk
      · intro _; rw [hrd hn, hrav]
      · intro _
        rw [hdv, hdg, if_pos hn, hrd hn, ← hrav, ← hlI.bytesC]
        exact bytes_arr _ _
      · rw [hhf.start, hstart, hhf.next, hyn]; exact .inl rfl
      · intro hs' _ p j hp hj
        rw [hhf.t] at hp; rw [hhf.t, hhf.party] at hj; rw [hhf.runs]
        exact hruns hs' p j hp hj
      · exact hx.erased
      · exact hx.early
      · intro h; rw [hhf.seeds]; exact hx.seeds h
      · rw [hx.mode]; unfold modeOf; rw [hhf.bare]
      · intro h
        exact absurd hn (hx.showing h).2.1
  · intro t L₁ h hk
    cases t with
    | Ok v => simp [endKind] at hk
    | Err e => exact ⟨.Err e, by simp [branch_err, residual_err], hk⟩
end Refine.MoulinMajorityFull
