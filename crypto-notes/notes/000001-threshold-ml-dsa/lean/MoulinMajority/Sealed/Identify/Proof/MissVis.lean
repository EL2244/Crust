import MoulinMajority.Sealed.Identify.Proof.MissFrom
/-! # The misses of the game are visible in the record and in the later runs -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Miss
open Classical Finset Common Common.Hop Shared.Games Moulin Moulin.Proof
open MoulinMajority.Live (pubOf pins_of)
variable {G : Setup} {g : Oracles} {L : Rec G} {w : World G} {s : State G} {ds : List (Due G)} {d d' : Transcript G} {h : Party G → PartyState G} {o : Party G → OutputShares}

theorem reply_suffix (u : d.past <:+ d'.past) {k : ℕ} (hk : k - 1 < d.past.length) : d'.reply k = d.reply k := by
  obtain ⟨l, e⟩ := u
  rw [Transcript.reply, Transcript.reply, ← e, List.reverse_append, List.getD_append _ _ _ _ (by rwa [List.length_reverse])]
theorem after_long (long : 3 ≤ d.past.length) : 3 ≤ d.afterCommit.past.length := by
  unfold Transcript.afterCommit
  split_ifs
  · exact long
  · simp only [List.length_reverse, List.length_append, List.length_take]; omega
theorem due_of (hG : G.Ok) (W : Well w g s ds) {a : PrepRun G} {κ I} (ha : a ∈ w.runs) (hκ : a.result = some κ) (hI : a.transcript.sid = some I) :
    ∃ (no : ℕ) (D : Due G), ds[no]? = some D ∧ D.base.sid = some I ∧ κ.revealed = D.told ∧ a.transcript.upto D.base.past.length = D.base := by
  obtain ⟨no, D, v, hD, -, en, -, up, -⟩ := enters_holds G w ds a κ I hG W.sane W.owes ha hκ hI
  exact ⟨no, D, hD, by rw [← up, Transcript.rid_upto _ (Up.owes_get W.owes hD).long.1, hI], congrArg Entry.revealed en, up⟩
theorem due_one (W : Well w g s ds) {n n' : ℕ} {D D' : Due G} {I I'} (h : ds[n]? = some D) (h' : ds[n']? = some D') (e : D.base.sid = some I) (e' : D'.base.sid = some I')
    (same : I.after = I'.after) : D = D' := by
  cases due_same W h h' (by rw [Transcript.after_rid e, Transcript.after_rid e', same])
  exact Option.some.inj (h.symm.trans h')
/-- The session of a batch that sits. -/
theorem sits_due (hG : G.Ok) (W : Well w g s ds) (S : SitsAt (w, s) d h o) {I} (dI : d.sid = some I) : ∃ (no : ℕ) (D : Due G), ds[no]? = some D ∧ D.base.sid = some I ∧
    toldOf d = D.told ∧ d.upto D.base.past.length = D.base ∧ 3 ≤ d.past.length ∧ (∃ j, j ∈ d.task.signers \ G.corrupt) ∧
    (Rounds d.task → ∀ τ, (D.told τ).isSome → partOf d h τ = pubOf w D.base D.told τ) := by
  obtain ⟨⟨S, key, K, ht⟩, ok, all⟩ := S
  obtain ⟨j₀, hd⟩ : ∃ j, (honest d.task.signers).head? = some j := by
    obtain ⟨j, hj⟩ := honest_nonempty hG (ok.after hG)
    rw [Task.after_old] at hj
    exact Option.isSome_iff_exists.1 (List.isSome_head?.2 (List.ne_nil_of_mem ((mem_sort _).2 hj)))
  have m₀ : j₀ ∈ d.task.signers \ G.corrupt := (mem_sort _).1 (List.mem_of_mem_head? hd)
  obtain ⟨⟨a, ha, rfl, rfl, res, -⟩, -⟩ := all j₀ m₀
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 res
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
  have told : toldOf a.transcript = κ.revealed := by
    have := ((W.sane.runs c a hc).kept κ).1 hκ
    rw [toldOf, hd, Option.bind_some, show (a.transcript.task.plan.party a.transcript.task a.party).after a.transcript.gots = .done κ from this]; rfl
  obtain ⟨no, D, hD, sid, dt, up⟩ := due_of hG W ha hκ dI
  refine ⟨no, D, hD, sid, told.trans dt, up, (Glob.kept_spec W.sane.toTidy ha res).2, ⟨_, m₀⟩, fun R τ live => ?_⟩
  have P := Up.owes_get W.owes hD
  have bt : D.base.task = a.transcript.task := by rw [← up]; rfl
  have hn : a.transcript.task.receivers = ∅ := by rw [ht]; rfl
  have four := P.long.2 (bt ▸ hn)
  have held (i) (hi : i ∈ a.transcript.task.signers \ G.corrupt) : h i = w.holds a.transcript i := by
    obtain ⟨⟨b, hb, pb, tb, -, own⟩, -⟩ := all i hi
    rw [World.holds, mate_eq W.sane.toTidy hb pb (by rw [tb, dI]; rfl) (by rw [tb]), ← own]; rfl
  rw [← up, (Live.pubOf_upto (by omega)).1, pub_shown, partOf, told, dt,
    rounded_congr (shown_congr hG ok (bt ▸ P.told τ live) (y := fun j => (w.holds a.transcript j).received true j) fun _ j hj _ _ _ => by rw [held j hj])]
  refine congrArg (fun x => both x + _) (funext fun k => sum_congr rfl fun i hi => ?_)
  have hi' := mem_sdiff.2 ⟨Find.rounders_keepers hG ok hn hi, disjoint_left.1 R hi⟩
  rw [held i hi']
  exact (Correct.field_sent hG W hc hκ ht (sdiff_subset_sdiff (Task.keepers_subset _) (Subset.refl _) hi') _).symm
theorem toVis : ToVis := fun G g ⟨w, s, l⟩ L tag m k hG hz kept T ⟨count, each⟩ => by
  obtain ⟨ds, W, -⟩ := Correct.inv hG Correct.logged_carried hz kept
  dsimp only at W T count each ⊢
  have due {I} (tI : Tagged tag w I) : ∃ (no : ℕ) (D : Due G), ds[no]? = some D ∧ D.base.sid = some I ∧ tag (D.base.reply 1).sid (D.base.reply 2).sid ∧ 4 ≤ D.base.past.length := by
    obtain ⟨a, ma, sa, res, ⟨S, key, K, ht⟩, tg⟩ := tI
    obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 res
    obtain ⟨no, D, hD, sid, -, up⟩ := due_of hG W ma hκ sa
    have four := (Up.owes_get W.owes hD).long.2 (by rw [← up, Transcript.upto_t, ht]; rfl)
    exact ⟨no, D, hD, sid, by rwa [← up, Transcript.reply_upto _ (by omega), Transcript.reply_upto _ (by omega)], four⟩
  have later {d h o I} (sits : SitsAt (w, s) d h o) (dI : d.sid = some I) {j} (hj : j ∈ d.task.signers \ G.corrupt) : ∃ b ∈ s.runs, b.party = j ∧ b.own.2 = o j ∧
      b.transcript.sid = some I.after ∧ b.transcript.task = d.afterCommit.task ∧ d.afterCommit.past <:+ b.transcript.past := by
    obtain ⟨-, b, mb, pb, ob, tb, sf⟩ := sits.2.2 j hj
    have e := Transcript.after_rid dI
    exact ⟨b, mb, pb, ob, (rid_of_suffix tb sf (Transcript.rid_isSome.1 (by rw [e]; rfl))).trans e, tb, sf⟩
  refine ⟨count.trans (card_le_card_of_injOn (fun I => some I.after) (fun I hI => ?_) fun I hI I' hI' e => ?_), fun b hb tg => ?_⟩
  · have tI : Tagged tag w I := (mem_filter.1 (mem_coe.1 hI)).2
    obtain ⟨d, h, o, S, key, K, τ, dI, sits, ht, -⟩ := each I tI
    obtain ⟨_, D, hD, sid, tg, four⟩ := due tI
    obtain ⟨_, D', hD', sid', -, up, long, ⟨j, hj⟩, -⟩ := sits_due hG W sits dI
    cases due_one W hD hD' sid sid' rfl
    obtain ⟨b, mb, -, -, sb, tb, sf⟩ := later sits dI hj
    obtain ⟨K', aft, -⟩ := Task.after_batch ht
    have three := after_long long
    refine mem_coe.2 (List.mem_toFinset.2 (List.mem_map.2 ⟨b, List.mem_filter.2 ⟨mb, decide_eq_true ⟨⟨_, key, K', tb.trans ((Transcript.after_t _).trans aft)⟩, ?_⟩⟩, sb⟩))
    rwa [reply_suffix sf (by omega), reply_suffix sf (by omega), reply_past long (by omega), reply_past long (by omega),
      ← Transcript.reply_upto d (n := D.base.past.length) (by omega), ← Transcript.reply_upto d (k := 2) (n := D.base.past.length) (by omega), up]
  · obtain ⟨_, D, hD, sid, -⟩ := due (mem_filter.1 (mem_coe.1 hI)).2
    obtain ⟨_, D', hD', sid', -⟩ := due (mem_filter.1 (mem_coe.1 hI')).2
    cases due_one W hD hD' sid sid' (Option.some.inj e)
    exact Option.some.inj (sid.symm.trans sid')
  · obtain ⟨D, hD, F⟩ := run_due W hb
    obtain ⟨bt, tg⟩ := (tags_iff hG W hD F).1 tg
    obtain ⟨y, -, sy, P⟩ := W.owes.get hD
    have four := P.long.2 bt.new
    have bs : b.transcript.sid = D.base.afterCommit.sid := F.under.1.rid (Up.pays_after hG P).2.1
    obtain ⟨a, ha, res⟩ := W.entered b hb D hD
    obtain ⟨m₁, -, m₃, m₄⟩ := mate_spec ha
    obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 res
    obtain ⟨_, D', hD', sid', -, up'⟩ := due_of hG W m₁ hκ (m₄.trans sy)
    cases due_one W hD hD' sy sid' rfl
    obtain ⟨d, h, o, S, key, K, τ, dI, sits, ht, R, rep, first, miss⟩ := each y.1 ⟨a, m₁, m₄.trans sy, res, Transcript.t_of_rid m₃ m₄ ▸ bt,
      by rwa [← Transcript.reply_upto _ (n := D.base.past.length) (by omega), ← Transcript.reply_upto _ (k := 2) (n := D.base.past.length) (by omega), up']⟩
    obtain ⟨_, D', hD', sid', told, up, -, -, part⟩ := sits_due hG W sits dI
    cases due_one W hD hD' sy sid' rfl
    have td : D.base.task = d.task := by rw [← up]; rfl
    have live : (D.told τ).isSome := Option.isSome_iff_ne_none.2 (by simpa [told] using List.find?_some first)
    refine ⟨D.base, D.told, o, S, key, K, τ, bs.symm, four, td.trans ht, td ▸ R, rep, told ▸ first, fun j hj => ?_,
      by rw [part_pub hG W T P bt (td ▸ R) live, ← part R τ live, td]; exact miss⟩
    obtain ⟨c, b₀, n₀, hc, mate, len, up₀, κ', tl, u, k, sent, ends⟩ := seat W P (d := D.base.afterCommit) rfl (List.length_pos_iff.1 (Up.pays_after hG P).2.1) (j := j)
      (by rwa [Transcript.after_t, Task.after_old])
    rw [reply_past (by omega) (by omega)] at n₀
    obtain ⟨b', mb, pb, ob, sb, -⟩ := later sits dI (td ▸ hj)
    exact ⟨⟨c, n₀, by rw [T.1, List.getElem?_map, hc, ← mate_task mate]; rfl, got_base T hc len up₀⟩, ⟨u, k, κ', sent, ends, tl⟩, b', mb, pb, ob,
      sb.trans (bs.trans (Transcript.after_rid sy)).symm⟩
end MoulinMajority.Sealed.Identify.Miss
